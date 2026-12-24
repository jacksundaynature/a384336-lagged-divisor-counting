import Landing.P8Emit

/-!
# Tools for the steady interval (notes/09_seven_eight.md §5)

Part of the Lean proof that 8 occurs infinitely often in A124056 (modules P8Fast, P8Layout, P8Emit,
P8Steady, P8Final): notes/09_seven_eight.md §§3–5 of the repository factor-counting-sequence and
Proposition C of `notes/20_eight_eleven_thirteen.md` here. It uses the lemmas of `Landing.P7Port`, which
are adapted from pull request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there).

`lvl t x = ⌊log₂ x⌋ / t` is the exponent of `x` in units of `t` (the function `φ` of the note).
`lower_count`: deliveries made before `n` are visits before `n`. `no_visit_between`: a value
whose deliveries all lie outside `[n, m)` has no visit there. `product_visit`: the visits of
`pq` in `[n, m)` when `p` and `q` have none there. `avoid4`: a choice of `β` outside four short
intervals.
-/
open Finset Filter

namespace A124056Seven

/-- The exponent of `x` in units of `t`. -/
def lvl (t x : ℕ) : ℕ := Nat.log 2 x / t

lemma lvl_mono {t x y : ℕ} (h : x ≤ y) : lvl t x ≤ lvl t y :=
  Nat.div_le_div_right (Nat.log_mono_right h)

lemma le_lvl {t x Y : ℕ} (ht : 0 < t) (h : 2^(Y*t) ≤ x) : Y ≤ lvl t x := by
  unfold lvl
  rw [Nat.le_div_iff_mul_le ht]
  exact Nat.le_log_of_pow_le (by decide) h

lemma lvl_le {t x Y : ℕ} (ht : 0 < t) (h : x ≤ 2^(Y*t)) : lvl t x ≤ Y := by
  unfold lvl
  have h1 := Nat.log_mono_right (b:=2) h
  rw [Nat.log_pow (by decide)] at h1
  exact (Nat.div_le_div_right h1).trans (by rw [Nat.mul_div_cancel _ ht])

lemma pow_lvl {t x : ℕ} (h : 1 ≤ lvl t x) : 2^(lvl t x * t) ≤ x := by
  have hx : x ≠ 0 := by rintro rfl; simp [lvl] at h
  exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans
    (Nat.pow_log_le_self 2 hx)

lemma lt_pow_lvl {t x : ℕ} (ht : 0 < t) : x < 2^((lvl t x + 1) * t) := by
  have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  have h2 : Nat.log 2 x < (lvl t x + 1) * t := by
    unfold lvl; rw [add_mul, one_mul]; exact Nat.lt_div_mul_add ht
  exact h1.trans_le (Nat.pow_le_pow_right (by decide) h2)

/-- Six points spaced by 60000 meet at most one point of each of four intervals of length
50400. -/
lemma avoid4 (L : Finset ℕ) (hL : #L ≤ 4) :
    ∃ j < 6, ∀ l ∈ L, ¬ (l ≤ 400000 + 60000*j ∧ 400000 + 60000*j ≤ l + 50400) := by
  by_contra! h
  choose! f hf using h
  obtain ⟨l,-,hlt⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s:=range 6) (t:=L) (f:=f)
    (n:=1) (fun j hj => (hf j (mem_range.mp hj)).1) (by rw [card_range]; omega)
  obtain ⟨j1,h1,j2,h2,hne⟩ := one_lt_card.mp hlt
  obtain ⟨h1,e1⟩ := mem_filter.mp h1
  obtain ⟨h2,e2⟩ := mem_filter.mp h2
  have a1 := (hf j1 (mem_range.mp h1)).2
  have a2 := (hf j2 (mem_range.mp h2)).2
  rw [e1] at a1
  rw [e2] at a2
  omega

lemma fresh_many {P Q A : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hlt : ∀ p ∈ P, ∀ q ∈ Q, p < q) (hq : ∀ q ∈ Q, Nat.Prime q) :
    #P * #Q ≤ #(((P ×ˢ Q).image (fun x : ℕ × ℕ => x.1*x.2)) \ A) + #A := by
  have hinj : #((P ×ˢ Q).image (fun x : ℕ × ℕ => x.1*x.2)) = #P * #Q := by
    rw [card_image_of_injOn, card_product]
    rintro ⟨p,q⟩ h1 ⟨r,u⟩ h2 he
    obtain ⟨h1,h1'⟩ := mem_product.mp h1
    obtain ⟨h2,h2'⟩ := mem_product.mp h2
    have hh := ordered_product (hp p h1) (hp r h2) (hq u h2')
      (hlt p h1 q h1') (hlt r h2 u h2') he
    exact Prod.ext hh.1 hh.2
  rw [← hinj]
  exact card_le_card_sdiff_add_card

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

/-- The deliverers that have delivered `v` before `n` give as many visits of `v` before `n`. -/
lemma lower_count {D : Finset ℕ} (hD : Deliv D) {v : ℕ} (hv : 4 ≤ v) (n : ℕ) :
    #(D.filter (fun d => v + 2 ≤ c n d)) ≤ c n v := by
  obtain ⟨w,hw⟩ := positions hc hD hv
  have hT : #((D.filter (fun d => v + 2 ≤ c n d)).image (fun d => w d + 1)) =
      #(D.filter (fun d => v + 2 ≤ c n d)) :=
    card_image_of_injOn (pos_inj fun d hd => (hw d (mem_filter.mp hd).1).1)
  rw [← hT]
  apply visits_le hc
  intro j hj
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
  obtain ⟨hdD,hdn⟩ := mem_filter.mp hd
  obtain ⟨e1,e2,e3⟩ := hw d hdD
  exact ⟨pos_lt hc e1 (by rw [e3]; omega), e2⟩

/-- If every delivery of `v` is before `n` or after `m`, then `v` has no visit in `[n, m)`. -/
lemma no_visit_between {D : Finset ℕ} (hD : Deliv D) (h5 : #D = 5) {v n m : ℕ} (hv : 4 ≤ v)
    (cap : ∀ N, c N v ≤ 5) (hnm : n ≤ m)
    (hall : ∀ d ∈ D, v + 2 ≤ c n d ∨ c m d + 4 ≤ v) : c n v = c m v := by
  obtain ⟨w,hw⟩ := positions hc hD hv
  have hle := count_mono hc hnm v
  by_contra hne
  obtain ⟨j,hj,ej,rj⟩ := visit hc (show c n v < c m v by omega)
  have hnj : n ≤ j := by
    by_contra! h; have := after_visit hc ej h; omega
  obtain ⟨d,hd,rfl⟩ := only_deliveries hc h5 cap (fun d hd => ⟨(hw d hd).1,(hw d hd).2.1⟩) ej
  obtain ⟨e1,e2,e3⟩ := hw d hd
  have hb := base_le d
  rcases hall d hd with h|h
  · have := pos_lt hc e1 (show c (w d) d + 2 ≤ c n d by omega); omega
  · have := pos_ge hc e1 (show c m d ≤ c (w d) d by omega); omega

/-- The visit of rank `r` of a new product `pq` in `[n, m)`, when the counts of `p` and `q` do not
change in `[n, m)`. -/
lemma product_visit {p q n m r : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hl : p < q)
    (h0 : c n (p*q) = 0) (hr : r < c m (p*q)) (hpc : c n p = c m p) (hqc : c n q = c m q) :
    ∃ i < m, a i = p*q ∧ a (i+1) = 3 + c n p + c n q + r := by
  obtain ⟨i,hi,ei,ri⟩ := visit hc hr
  have hni : n ≤ i := by by_contra! h; exact nvis hc h0 h ei
  have := count_mono hc hni p
  have := count_mono hc hi.le p
  have := count_mono hc hni q
  have := count_mono hc hi.le q
  refine ⟨i,hi,ei,?_⟩
  rw [pair_out hc hp hq hl.ne ei]
  omega

end Counts
end A124056Seven
