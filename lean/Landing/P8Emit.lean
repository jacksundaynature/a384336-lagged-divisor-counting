import Landing.P8Layout

/-!
# Deliveries of large primes in A124056 (notes/09_seven_eight.md §4)

Part of the Lean proof that 8 occurs infinitely often in A124056 (modules P8Fast, P8Layout, P8Emit,
P8Steady, P8Final): notes/09_seven_eight.md §§3–5 of the repository factor-counting-sequence and
Proposition C of `notes/20_eight_eleven_thirteen.md` here. It uses the lemmas of `Landing.P7Port`, which
are adapted from pull request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there).

A *deliverer* is 3, 4, 5 or an odd prime that occurs infinitely often. Its visit of rank `r`
outputs `base d + r`, so it outputs every integer `≥ 4` exactly once (`delivers`). If every large
prime has at most five visits, six deliverers are impossible (`too_many`), and with exactly five
deliverers the visits of a large prime are exactly its five deliveries (`only_deliveries`,
`count_deliveries`).
-/
open Finset Filter

namespace A124056Seven

/-- The constant in the output of a deliverer: its visit of rank `r` outputs `base d + r`. -/
def base (d : ℕ) : ℕ := if d = 4 then 4 else 3

/-- A set of deliverers. -/
def Deliv (D : Finset ℕ) : Prop :=
  ∀ d ∈ D, ((3 ≤ d ∧ d ≤ 5) ∨ (Nat.Prime d ∧ 2 < d)) ∧ {i : ℕ | a i = d}.Infinite

lemma base_le (d : ℕ) : 3 ≤ base d ∧ base d ≤ 4 := by unfold base; split <;> omega

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma deliver_out {d i : ℕ} (hd : (3 ≤ d ∧ d ≤ 5) ∨ (Nat.Prime d ∧ 2 < d)) (he : a i = d) :
    a (i+1) = base d + c i d := by
  rcases hd with ⟨h1,h2⟩|⟨hp,h2⟩
  · exact list_out hc h1 h2 he
  · have h4 : d ≠ 4 := by rintro rfl; norm_num at hp
    rw [prime_out hc hp h2 he]
    simp [base, h4]

lemma delivers {d y : ℕ} (hd : (3 ≤ d ∧ d ≤ 5) ∨ (Nat.Prime d ∧ 2 < d))
    (hinf : {i : ℕ | a i = d}.Infinite) (hy : 4 ≤ y) :
    ∃ i, a i = d ∧ a (i+1) = y ∧ c i d = y - base d := by
  obtain ⟨n,hn⟩ := (high hc hinf y).exists
  have hb := base_le d
  obtain ⟨i,-,e,r⟩ := visit hc (show y - base d < c n d by omega)
  refine ⟨i,e,?_,r⟩
  rw [deliver_out hc hd e, r]
  omega

/-- A visit whose rank is two below the count at `n` has its output before `n`. -/
lemma pos_lt {d i n : ℕ} (he : a i = d) (h : c i d + 2 ≤ c n d) : i + 1 < n := by
  have h1 : i < n := by by_contra! h'; have := count_mono hc h' d; omega
  by_contra! h2
  have : n = i+1 := by omega
  subst this
  rw [add_visit hc, if_pos he] at h
  omega

/-- A visit whose rank is at least the count at `m` is at a position `≥ m`. -/
lemma pos_ge {d i m : ℕ} (he : a i = d) (h : c m d ≤ c i d) : m ≤ i := by
  by_contra! h'
  have := after_visit hc he h'
  omega

lemma visits_le {p N : ℕ} (T : Finset ℕ) (hT : ∀ j ∈ T, j < N ∧ a j = p) : #T ≤ c N p := by
  rw [hits hc]
  exact card_le_card fun j hj => mem_filter.mpr ⟨mem_range.mpr (hT j hj).1, (hT j hj).2⟩

lemma positions {D : Finset ℕ} (hD : Deliv D) {p : ℕ} (hp : 4 ≤ p) :
    ∃ w : ℕ → ℕ, ∀ d ∈ D, a (w d) = d ∧ a (w d + 1) = p ∧ c (w d) d = p - base d := by
  have h : ∀ d ∈ D, ∃ i, a i = d ∧ a (i+1) = p ∧ c i d = p - base d :=
    fun d hd => delivers hc (hD d hd).1 (hD d hd).2 hp
  choose! w hw using h
  exact ⟨w,hw⟩

omit hc in
lemma pos_inj {D : Finset ℕ} {w : ℕ → ℕ} (hw : ∀ d ∈ D, a (w d) = d) :
    Set.InjOn (fun d => w d + 1) D := by
  intro x hx y hy e
  have h : w x = w y := by simp only at e; omega
  rw [← hw x hx, ← hw y hy, h]

/-- Six deliverers would give a large prime six visits. -/
lemma too_many {D : Finset ℕ} (hD : Deliv D) (h6 : 6 ≤ #D) {p : ℕ} (hp4 : 4 ≤ p)
    (cap : ∀ n, c n p ≤ 5) : False := by
  obtain ⟨w,hw⟩ := positions hc hD hp4
  let T := D.image (fun d => w d + 1)
  have hT : #T = #D := card_image_of_injOn (pos_inj fun d hd => (hw d hd).1)
  have := visits_le hc (p:=p) (N:=T.sup id + 1) T (fun j hj => by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    exact ⟨Nat.lt_succ_of_le (le_sup (f:=id) hj), (hw d hd).2.1⟩)
  have := cap (T.sup id + 1)
  omega

/-- With five deliverers, every visit of a large prime is one of its five deliveries. -/
lemma only_deliveries {D : Finset ℕ} (h5 : #D = 5) {p : ℕ}
    (cap : ∀ n, c n p ≤ 5) {w : ℕ → ℕ} (hw : ∀ d ∈ D, a (w d) = d ∧ a (w d + 1) = p)
    {j : ℕ} (hj : a j = p) : ∃ d ∈ D, j = w d + 1 := by
  by_contra! h
  let T := insert j (D.image (fun d => w d + 1))
  have hnot : j ∉ D.image (fun d => w d + 1) := by
    simp only [mem_image, not_exists, not_and]
    exact fun d hd e => h d hd e.symm
  have hT : #T = 6 := by
    rw [card_insert_of_notMem hnot, card_image_of_injOn (pos_inj fun d hd => (hw d hd).1), h5]
  have := visits_le hc (p:=p) (N:=T.sup id + 1) T (fun i hi => by
    refine ⟨Nat.lt_succ_of_le (le_sup (f:=id) hi), ?_⟩
    rcases mem_insert.mp hi with rfl|hi
    · exact hj
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
      exact (hw d hd).2)
  have := cap (T.sup id + 1)
  omega

lemma count_deliveries {D : Finset ℕ} (h5 : #D = 5) {p : ℕ}
    (cap : ∀ n, c n p ≤ 5) {w : ℕ → ℕ} (hw : ∀ d ∈ D, a (w d) = d ∧ a (w d + 1) = p)
    (N : ℕ) : c N p = #(D.filter (fun d => w d + 1 < N)) := by
  rw [hits hc]
  have e : (range N).filter (fun i => a i = p) =
      (D.filter (fun d => w d + 1 < N)).image (fun d => w d + 1) := by
    ext j
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hjN,hj⟩
      obtain ⟨d,hd,rfl⟩ := only_deliveries hc h5 cap hw hj
      exact ⟨d,⟨hd,hjN⟩,rfl⟩
    · rintro ⟨d,⟨hd,hdN⟩,rfl⟩
      exact ⟨hdN,(hw d hd).2⟩
  rw [e, card_image_of_injOn (fun x hx y hy e =>
    pos_inj (fun d hd => (hw d hd).1) (mem_filter.mp hx).1 (mem_filter.mp hy).1 e)]

/-- **Lemma 6** of note 09: if a value `v > 2` never outputs a prime `≥ b`, then the prime
counting function at its count is bounded by the counts of its proper divisors. -/
lemma no_large_prime_out {v b n : ℕ} (h : 2 < v)
    (hp : ∀ i, a i = v → Nat.Prime (a (i+1)) → a (i+1) < b) :
    (c n v).primeCounting ≤ ∑ d ∈ v.divisors.erase v, c n d + b := by
  have hm := missing_primes hc (n:=n) h hp
  dsimp only at hm
  rw [← add_sum_erase _ _ (Nat.mem_divisors_self _ (by omega))] at hm
  have := Nat.monotone_primeCounting (show c n v ≤ c n v + ∑ d ∈ v.divisors.erase v, c n d by omega)
  omega

end Counts
end A124056Seven
