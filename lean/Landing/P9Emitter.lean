import Landing.P9Base

/-!
# Emitters (notes/11_nine.md, before §1)

Part of the Lean proof that 9 occurs infinitely often in A124056 (modules P9Fast to P9Final): notes/11_nine.md
of the repository factor-counting-sequence. It uses the lemmas of `Landing.P7Port`, which are adapted from pull
request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there), and those of `Landing.P8Fast` to
`Landing.P8Final`. The comparison of time intervals with sizes of primes and the forced consecutive outputs of a
product of primes come from the argument of @Valdemar1703 for 7.

An *emitter* is a value `v ≥ 3` that occurs infinitely often while no proper divisor `d ≥ 3` of `v`
does. Every value `≥ 3` that occurs infinitely often is a multiple of an emitter (`emitter_dvd`).
From some point on, the visit of rank `r` of an emitter outputs `K + r` (`emitter_out`), so an
emitter outputs every large integer (`emitter_delivers`). If `r + 3` occurs only finitely often,
there are at most `r` emitters (`emitters_le`).
-/
open Finset Filter

namespace A124056Seven

/-- `v` occurs infinitely often. -/
def Inf (v : ℕ) : Prop := {i : ℕ | a i = v}.Infinite

/-- An emitter: `v ≥ 3` occurs infinitely often, and no proper divisor `d ≥ 3` of `v` does. -/
def Emitter (v : ℕ) : Prop := 3 ≤ v ∧ Inf v ∧ ∀ d ∈ v.divisors, 3 ≤ d → d < v → ¬ Inf d

lemma emitter_dvd {v : ℕ} (h3 : 3 ≤ v) (hi : Inf v) : ∃ e, Emitter e ∧ e ∣ v := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    by_cases h : ∀ d ∈ v.divisors, 3 ≤ d → d < v → ¬ Inf d
    · exact ⟨v, ⟨h3, hi, h⟩, dvd_rfl⟩
    · push Not at h
      obtain ⟨d, hd, h3d, hlt, hid⟩ := h
      obtain ⟨e, he, hed⟩ := ih d hlt h3d hid
      exact ⟨e, he, hed.trans (Nat.dvd_of_mem_divisors hd)⟩

lemma prime_emitter {p : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) (hi : Inf p) : Emitter p := by
  refine ⟨h3, hi, fun d hd h3d hlt => ?_⟩
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mem_divisors hd) with h|h <;> omega

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma finite_bounded {d : ℕ} (hf : {i : ℕ | a i = d}.Finite) : ∃ K, ∀ n, c n d ≤ K := by
  refine ⟨hf.toFinset.card, fun n => ?_⟩
  rw [hits hc]
  apply card_le_card
  intro i hi
  rw [Set.Finite.mem_toFinset]
  exact (mem_filter.mp hi).2

/-- From some point on, the visit of rank `r` of an emitter outputs `K + r`. -/
lemma emitter_out {v : ℕ} (he : Emitter v) :
    ∃ K N0, ∀ i ≥ N0, a i = v → a (i+1) = K + c i v := by
  obtain ⟨h3, hi, hd⟩ := he
  have hst : ∀ d ∈ v.divisors.erase v, ∃ L, ∀ n ≥ L, c n d = c L d := by
    intro d hd'
    obtain ⟨hne, hdv⟩ := mem_erase.mp hd'
    have hdle := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hdv)
    by_cases h3d : 3 ≤ d
    · have hf : {i : ℕ | a i = d}.Finite := Set.not_infinite.mp (hd d hdv h3d (by omega))
      obtain ⟨K, hK⟩ := finite_bounded hc hf
      exact stabilizes (fun i j h => count_mono hc h d) hK
    · refine ⟨3, fun n hn => ?_⟩
      have hd0 := Nat.pos_of_mem_divisors hdv
      rcases (show d = 1 ∨ d = 2 by omega) with rfl|rfl
      · rw [ones hc (i:=n) (by omega), ones hc (i:=3) (by omega)]
      · rw [twos hc (i:=n) (by omega), twos hc (i:=3) (by omega)]
  choose! L hL using hst
  refine ⟨(∑ d ∈ v.divisors.erase v, c ((v.divisors.erase v).sup L) d) + 1,
    (v.divisors.erase v).sup L, fun i hi e => ?_⟩
  rw [outcome hc e, ← add_sum_erase _ _ (Nat.mem_divisors_self _ (by omega)), add_visit hc,
    if_pos e]
  have : ∑ d ∈ v.divisors.erase v, c (i+1) d =
      ∑ d ∈ v.divisors.erase v, c ((v.divisors.erase v).sup L) d := by
    apply sum_congr rfl
    intro d hd'
    rw [hL d hd' (i+1) (le_trans (le_sup hd') (by omega)), hL d hd' _ (le_sup hd')]
  rw [this]
  ring

/-- An emitter outputs every large integer. -/
lemma emitter_delivers {v : ℕ} (he : Emitter v) :
    ∃ Y0, ∀ y ≥ Y0, ∃ i, a i = v ∧ a (i+1) = y := by
  obtain ⟨K, N0, hK⟩ := emitter_out hc he
  refine ⟨K + c N0 v, fun y hy => ?_⟩
  obtain ⟨n, hn⟩ := (high hc he.2.1 (y - K + 1)).exists
  obtain ⟨i, hi, ei, ri⟩ := visit hc (show y - K < c n v by omega)
  have hiN : N0 ≤ i := pos_ge hc ei (by omega)
  exact ⟨i, ei, by rw [hK i hiN ei, ri]; omega⟩

/-- If `r + 3` occurs only finitely often, there are at most `r` emitters. -/
lemma emitters_le {E : Finset ℕ} (hE : ∀ e ∈ E, Emitter e) {r : ℕ}
    (hf : {i : ℕ | a i = r+3}.Finite) : #E ≤ r := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 (prime_cap hc (r:=r) hf)
  have h : ∀ e ∈ E, ∃ Y0, ∀ y ≥ Y0, ∃ i, a i = e ∧ a (i+1) = y :=
    fun e he => emitter_delivers hc (hE e he)
  choose! Y hY using h
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + E.sup Y + 4)
  have hw : ∀ e ∈ E, ∃ i, a i = e ∧ a (i+1) = p :=
    fun e he => hY e he p (by have := le_sup (f:=Y) he; omega)
  choose! w hw' using hw
  have hT : #(E.image (fun e => w e + 1)) = #E :=
    card_image_of_injOn (pos_inj fun e he => (hw' e he).1)
  have hv := visits_le hc (p:=p) (N:=(E.image (fun e => w e + 1)).sup id + 1)
    (E.image (fun e => w e + 1)) (fun j hj => by
      obtain ⟨e,he,rfl⟩ := mem_image.mp hj
      exact ⟨Nat.lt_succ_of_le (le_sup (f:=id) hj), (hw' e he).2⟩)
  have := hB p (by omega) hp ((E.image (fun e => w e + 1)).sup id + 1)
  omega

end Counts
end A124056Seven
