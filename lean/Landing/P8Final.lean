import Landing.P8Steady
import FactorCounting.Bridge

/-!
# 8 occurs infinitely often in A124056 (notes/09_seven_eight.md §5, Theorem 2)

Part of the Lean proof that 8 occurs infinitely often in A124056 (modules P8Fast, P8Layout, P8Emit,
P8Steady, P8Final): notes/09_seven_eight.md §§3–5 of the repository factor-counting-sequence and
Proposition C of `notes/20_eight_eleven_thirteen.md` here. It uses the lemmas of `Landing.P7Port`, which
are adapted from pull request lefttosolve2/open-math-agents#281431 by @Valdemar1703 (credits there).

Assume that 8 occurs only finitely often. By `layout_contra` (Proposition C) 11 or 13 occurs
infinitely often; call it `e`. With 3, 4, 5, 7 and `e` there are five deliverers, so the other
one of 11 and 13, and 17, occur only finitely often (`too_many`). Time `k` is the position where
the count of 3 reaches `2^((2000000 + 10000 k) t)`. Among the 200 intervals between the times
`0, …, 200`, one is steady: the exponents of the counts of 7 and `e` grow by at most 50000 units
in it. `interval_contra` derives a contradiction in a steady interval.
-/
open Finset Filter

set_option maxRecDepth 400000

namespace A124056Seven

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

/-- The contradiction in a steady interval `[n, m)` (§5 of the note). -/
lemma interval_contra {D : Finset ℕ} (hD : Deliv D) (hD5 : #D = 5) {e o : ℕ}
    (hDe : ∀ d ∈ D, d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 7 ∨ d = e)
    (h3D : 3 ∈ D) (h4D : 4 ∈ D) (h5D : 5 ∈ D) (heD : e ∈ D)
    (he : e = 11 ∨ e = 13) (heo : e + o = 24) {B t : ℕ}
    (cap : ∀ p ≥ B, Nat.Prime p → ∀ i, c i p ≤ 5)
    (hBo : ∀ u ≥ B, ∀ i, a i = u → a (i+1) ≠ o)
    (hB17 : ∀ u ≥ B, ∀ i, a i = u → a (i+1) ≠ 17)
    (h14 : ∀ i, a i = 14 → Nat.Prime (a (i+1)) → a (i+1) < B)
    (hf : ∀ u n, 2*u+50 ≤ t → 2^((u+20)*t) ≤ c n 3 → 2^(u*t) ≤ c n 5)
    (ht : B + 10000000 ≤ t)
    {n m X : ℕ} (hnm : n ≤ m) (hX : 2000000 ≤ X) (hX' : X ≤ 3990000)
    (hn3 : c n 3 = 2^(X*t)) (hm3 : c m 3 = 2^((X+10000)*t))
    (st7 : lvl t (c m 7) ≤ lvl t (c n 7) + 50000)
    (ste : lvl t (c m e) ≤ lvl t (c n e) + 50000) : False := by
  have t0 : 0 < t := by omega
  have he11 : 11 ≤ e := by omega
  -- the counts of 3, 4 and 5
  have big345 : ∀ N Y, 2000000 ≤ Y → Y ≤ 4000000 → c N 3 = 2^(Y*t) →
      ∀ d ∈ D, d ≤ 5 → ∀ Z, Z + 20 ≤ Y → 2^(Z*t) ≤ c N d := by
    intro N Y h1 h2 hN d hd hd5 Z hZ
    have hZ' : 2^(Z*t) ≤ 2^((Y-20)*t) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
    rcases hDe d hd with h|h|h|h|h
    · rw [h, hN]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
    · rw [h]
      exact hZ'.trans (four_fast hc (t:=t) (n:=N) (u:=Y-20) (by omega) (by omega)
        (by rw [hN]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))))
    · rw [h]
      exact hZ'.trans (hf (Y-20) N (by omega)
        (by rw [hN]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))))
    · omega
    · omega
  have n345 : ∀ d ∈ D, d ≤ 5 → ∀ Z, Z + 20 ≤ X → 2^(Z*t) ≤ c n d :=
    big345 n X hX (by omega) hn3
  have m345 : ∀ d ∈ D, d ≤ 5 → ∀ Z, Z + 20 ≤ X + 10000 → 2^(Z*t) ≤ c m d :=
    big345 m (X+10000) (by omega) (by omega) hm3
  -- comparisons
  have small {v b Y x : ℕ} (hv : v ≤ 2^(b*t)) (hb : b + 1 ≤ Y) (hY : 2^(Y*t) ≤ x) :
      v + 2 ≤ x := by
    have h1 := scale_grow (t:=t) (by omega) (show b < b+1 by omega)
    have h2 := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.mul_le_mul_right t hb)
    have h3 := Nat.one_le_two_pow (n:=b*t)
    omega
  have large {v b Y x : ℕ} (hv : 2^((b-200)*t)+1 ≤ v) (hb : Y + 300 ≤ b)
      (hY : x < 2^((Y+1)*t)) : x + 4 ≤ v := by
    have h1 := scale_grow (t:=t) (by omega) (show Y+1 < b-200 by omega)
    omega
  -- classes of primes
  let cls (b : ℕ) := (2^(b*t)).primesLE.filter (fun p => 2^((b-200)*t)+1 ≤ p)
  have mem_cls {b p : ℕ} (hb : 400000 ≤ b) (h : p ∈ cls b) :
      Nat.Prime p ∧ 2^((b-200)*t)+1 ≤ p ∧ p ≤ 2^(b*t) ∧ B + 4 < p := by
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨h3,h4⟩ := Nat.mem_primesLE.mp h1
    have := Nat.lt_two_pow_self (n:=t)
    have := Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show t ≤ (b-200)*t from Nat.le_mul_of_pos_left _ (by omega))
    exact ⟨h4,h2,h3,by omega⟩
  have card_cls {b : ℕ} (hb : 400000 ≤ b) (hb' : b ≤ 4100000) :
      11 * 2^((b-100)*t) ≤ #(cls b) :=
    class_card (t:=t) (lo:=b-200) (hi:=b) (by omega) (by omega) (by omega)
  have dlv {N v : ℕ} (hv : 4 ≤ v) (E : Finset ℕ) (hE : E ⊆ D)
      (h : ∀ d ∈ E, v + 2 ≤ c N d) : #E ≤ c N v :=
    (card_le_card fun d hd => mem_filter.mpr ⟨hE hd, h d hd⟩).trans (lower_count hc hD hv N)
  have sub345 : ({3,4,5} : Finset ℕ) ⊆ D := by
    intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl|rfl|rfl
    exacts [h3D, h4D, h5D]
  have three {b p : ℕ} (hb : 400000 ≤ b) (hbX : b + 21 ≤ X) (hp : p ∈ cls b) : 3 ≤ c n p := by
    obtain ⟨pp,p1,p2,pB⟩ := mem_cls hb hp
    refine le_trans (by decide) (dlv (N:=n) (v:=p) (by omega) {3,4,5} sub345 fun d hd => ?_)
    exact small p2 (le_refl (b+1)) (n345 d (sub345 hd)
      (by simp only [mem_insert, mem_singleton] at hd; omega) (b+1) (by omega))
  -- a class whose primes have no delivery in `[n, m)`
  have quiet {b p : ℕ} (hb : 400000 ≤ b) (hbX : b + 21 ≤ X) (hp : p ∈ cls b)
      (hcond : ∀ d, d = 7 ∨ d = e → b + 1 ≤ lvl t (c n d) ∨ lvl t (c m d) + 300 ≤ b) :
      c n p = c m p := by
    obtain ⟨pp,p1,p2,pB⟩ := mem_cls hb hp
    apply no_visit_between hc hD hD5 (by omega) (cap p (by omega) pp) hnm
    intro d hd
    have hcd : d ≤ 5 ∨ d = 7 ∨ d = e := by rcases hDe d hd with h|h|h|h|h <;> omega
    rcases hcd with hd5|hd7
    · exact Or.inl (small p2 (le_refl (b+1)) (n345 d hd hd5 (b+1) (by omega)))
    · rcases hcond d hd7 with h|h
      · exact Or.inl (small p2 h (pow_lvl (by omega)))
      · exact Or.inr (large p1 h (lt_pow_lvl t0))
  -- the choice of `β`
  obtain ⟨j,hj,hav⟩ := avoid4 ({lvl t (c n 7), lvl t (c n e), X + 5000 - lvl t (c n 7) - 50400,
    X + 5000 - lvl t (c n e) - 50400} : Finset ℕ) card_le_four
  have hav1 := hav _ (mem_insert_self _ _)
  have hav2 := hav _ (mem_insert_of_mem (mem_insert_self _ _))
  have hav3 := hav _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
  have hav4 := hav _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
    (mem_singleton_self _))))
  have cond1 : ∀ d, d = 7 ∨ d = e → 400000 + 60000*j + 1 ≤ lvl t (c n d) ∨
      lvl t (c m d) + 300 ≤ 400000 + 60000*j := by
    rintro d (h|h) <;> rw [h] <;> omega
  have cond2 : ∀ d, d = 7 ∨ d = e → X + 5000 - (400000 + 60000*j) + 1 ≤ lvl t (c n d) ∨
      lvl t (c m d) + 300 ≤ X + 5000 - (400000 + 60000*j) := by
    rintro d (h|h) <;> rw [h] <;> omega
  -- the products of the two classes
  obtain ⟨S,hS,hS'⟩ := products_bound hc (n:=n) (B:=B) (t:=t) (x:=X) (by omega) (by omega)
    (by omega) hn3 cap
  have lt12 {p q : ℕ} (hp : p ∈ cls (400000 + 60000*j))
      (hq : q ∈ cls (X + 5000 - (400000 + 60000*j))) : p < q := by
    have h1 := (mem_cls (by omega) hp).2.2.1
    have h2 := (mem_cls (by omega) hq).2.1
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.mul_le_mul_right t
      (show 400000 + 60000*j ≤ X + 5000 - (400000 + 60000*j) - 200 by omega))
    omega
  have pair {p q : ℕ} (hp : p ∈ cls (400000 + 60000*j))
      (hq : q ∈ cls (X + 5000 - (400000 + 60000*j))) (hno : p*q ∉ S) :
      (∃ i < m, a i = p*q ∧ a (i+1) = e) ∧ (e = 13 → ∃ i < m, a i = p*q ∧ a (i+1) = 14) ∧
      (e = 11 → c n p + c n q ≤ 7) := by
    obtain ⟨pp,p1,p2,pB⟩ := mem_cls (by omega) hp
    obtain ⟨qp,q1,q2,qB⟩ := mem_cls (by omega) hq
    have hlt := lt12 hp hq
    have h0 : c n (p*q) = 0 :=
      Nat.eq_zero_of_not_pos fun h => hno (hS' p (by omega) q hlt pp qp h)
    have hpq : p*q ≤ 2^((X+5000)*t) := by
      refine (Nat.mul_le_mul p2 q2).trans ?_
      rw [← pow_add, ← add_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
    have hpq' : p ≤ p*q := Nat.le_mul_of_pos_right _ qp.pos
    have h3 : 3 ≤ c m (p*q) := delivered hc (n:=m) (x:=X+10000) (by omega) (by omega)
      (by omega) hf hm3 (by omega)
      (hpq.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))))
    have qp' := quiet (by omega) (by omega) hp cond1
    have qq' := quiet (by omega) (by omega) hq cond2
    have lp := three (by omega) (by omega) hp
    have lq := three (by omega) (by omega) hq
    have cp := cap p (by omega) pp n
    have cq := cap q (by omega) qp n
    obtain ⟨i0,hi0,e0,o0⟩ := product_visit hc pp qp hlt h0 (r:=0) (by omega) qp' qq'
    obtain ⟨i1,hi1,e1,o1⟩ := product_visit hc pp qp hlt h0 (r:=1) (by omega) qp' qq'
    obtain ⟨i2,hi2,e2,o2⟩ := product_visit hc pp qp hlt h0 (r:=2) (by omega) qp' qq'
    have n0 := hBo _ (by omega) i0 e0
    have n1 := hBo _ (by omega) i1 e1
    have n2 := hBo _ (by omega) i2 e2
    rcases he with h|h
    · subst h
      have ho : o = 13 := by omega
      subst ho
      refine ⟨?_, fun h => absurd h (by decide), fun _ => by omega⟩
      rcases (show c n p + c n q = 6 ∨ c n p + c n q = 7 by omega) with h|h
      · exact ⟨i2,hi2,e2,by omega⟩
      · exact ⟨i1,hi1,e1,by omega⟩
    · subst h
      have ho : o = 11 := by omega
      subst ho
      refine ⟨?_, fun _ => ?_, fun h => absurd h (by decide)⟩
      · rcases (show c n p + c n q = 9 ∨ c n p + c n q = 10 by omega) with h|h
        · exact ⟨i1,hi1,e1,by omega⟩
        · exact ⟨i0,hi0,e0,by omega⟩
      · rcases (show c n p + c n q = 9 ∨ c n p + c n q = 10 by omega) with h|h
        · exact ⟨i2,hi2,e2,by omega⟩
        · exact ⟨i1,hi1,e1,by omega⟩
  -- many fresh products
  obtain ⟨F,hF⟩ : ∃ F, F = ((cls (400000 + 60000*j) ×ˢ cls (X + 5000 - (400000 + 60000*j))).image
    (fun x : ℕ × ℕ => x.1*x.2)) \ S := ⟨_, rfl⟩
  have memF {v : ℕ} (hv : v ∈ F) : ∃ p ∈ cls (400000 + 60000*j),
      ∃ q ∈ cls (X + 5000 - (400000 + 60000*j)), v = p*q ∧ p*q ∉ S := by
    rw [hF] at hv
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hv
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp h1
    exact ⟨p,(mem_product.mp hpq).1,q,(mem_product.mp hpq).2,rfl,h2⟩
  have hFc : 120 * 2^((X+4800)*t) ≤ #F := by
    have h1 := fresh_many (P:=cls (400000 + 60000*j)) (Q:=cls (X + 5000 - (400000 + 60000*j)))
      (A:=S) (fun p hp => (mem_cls (by omega) hp).1) (fun p hp q hq => lt12 hp hq)
      (fun q hq => (mem_cls (by omega) hq).1)
    have c1 := card_cls (b:=400000 + 60000*j) (by omega) (by omega)
    have c2 := card_cls (b:=X + 5000 - (400000 + 60000*j)) (by omega) (by omega)
    have h2 := Nat.mul_le_mul c1 c2
    have e1 : 11 * 2^((400000 + 60000*j - 100)*t) *
        (11 * 2^((X + 5000 - (400000 + 60000*j) - 100)*t)) = 121 * 2^((X+4800)*t) := by
      rw [show X+4800 = (400000 + 60000*j - 100) + (X + 5000 - (400000 + 60000*j) - 100) by omega,
        add_mul, pow_add]
      ring
    rw [e1] at h2
    rw [hF]
    have := scale_grow (t:=t) (by omega) (show X+61 < X+4800 by omega)
    omega
  have hFpos : 0 < #F := by have := Nat.one_le_two_pow (n:=(X+4800)*t); omega
  -- a value output by every fresh product
  have through1 {u : ℕ} (hu : ∀ v ∈ F, ∃ i < m, a i = v ∧ a (i+1) = u) :
      2^((X+4800)*t) ≤ c m u := by
    have h := through hc (S:={u}) (P:=F) (n:=m) (fun v hv => by
      obtain ⟨i,hi,ei,oi⟩ := hu v hv
      exact ⟨i,hi,ei,by rw [oi]; exact mem_singleton_self _⟩)
    rw [sum_singleton, add_visit hc] at h
    have := Nat.one_le_two_pow (n:=(X+4800)*t)
    split at h <;> omega
  have hme : 2^((X+4800)*t) ≤ c m e := through1 fun v hv => by
    obtain ⟨p,hp,q,hq,rfl,hno⟩ := memF hv
    exact (pair hp hq hno).1
  have lme := le_lvl t0 hme
  rcases he with h11|h13
  · -- `e = 11`: 11 has delivered both classes by `n`, so `σ ≥ 8`
    subst h11
    obtain ⟨v,hv⟩ := card_pos.mp hFpos
    obtain ⟨p,hp,q,hq,rfl,hno⟩ := memF hv
    have h7 := (pair hp hq hno).2.2 rfl
    have sub : ({3,4,5,11} : Finset ℕ) ⊆ D := by
      intro d hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl
      exacts [h3D, h4D, h5D, heD]
    have four {b r : ℕ} (hb : 400000 ≤ b) (hbl : b + 1 ≤ X - 45200) (hr : r ∈ cls b) :
        4 ≤ c n r := by
      obtain ⟨rp,r1,r2,rB⟩ := mem_cls hb hr
      refine le_trans (by decide) (dlv (N:=n) (v:=r) (by omega) {3,4,5,11} sub fun d hd => ?_)
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl|rfl|rfl|rfl
      · exact small r2 (le_refl (b+1)) (n345 3 h3D (by decide) (b+1) (by omega))
      · exact small r2 (le_refl (b+1)) (n345 4 h4D (by decide) (b+1) (by omega))
      · exact small r2 (le_refl (b+1)) (n345 5 h5D (by decide) (b+1) (by omega))
      · exact small r2 (by omega) (pow_lvl (by omega))
    have := four (by omega) (by omega) hp
    have := four (by omega) (by omega) hq
    omega
  · -- `e = 13`: 13 and 14 have large counts at `m`, hence 7 too (Lemma 6)
    subst h13
    have hm14 : 2^((X+4800)*t) ≤ c m 14 := through1 fun v hv => by
      obtain ⟨p,hp,q,hq,rfl,hno⟩ := memF hv
      exact (pair hp hq hno).2.1 rfl
    have l6 := no_large_prime_out hc (v:=14) (b:=B) (n:=m) (by decide) h14
    have hdiv : (14:ℕ).divisors.erase 14 = {1,2,7} := by decide
    rw [hdiv, sum_insert (by decide), sum_insert (by decide), sum_singleton] at l6
    have a1 := at_most_three hc (v:=1) (by decide) (by decide) m
    have a2 := at_most_three hc (v:=2) (by decide) (by decide) m
    have hpi := pi_scale (t:=t) (s:=X+4799) (by omega) (by omega)
    rw [show X+4799+1 = X+4800 by omega] at hpi
    have hmono := Nat.monotone_primeCounting hm14
    have g1 := scale_grow (t:=t) (by omega) (show X+4798 < X+4799 by omega)
    have g2 := Nat.lt_two_pow_self (n:=t)
    have g3 := Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show t ≤ (X+4798)*t from Nat.le_mul_of_pos_left _ (by omega))
    have hm7 : 2^((X+4798)*t) ≤ c m 7 := by omega
    have ln7 : X - 45202 ≤ lvl t (c n 7) := by have := le_lvl t0 hm7; omega
    have lne : X - 45200 ≤ lvl t (c n 13) := by omega
    -- a product `pq` of two primes delivered five times by `n`
    obtain ⟨b4,hb4⟩ : ∃ b4, b4 + 596600 = X := ⟨X - 596600, by omega⟩
    obtain ⟨p,hp,q,hq,hno⟩ := fresh_cross (P:=cls 600000) (Q:=cls (b4)) (A:=S) (t:=t)
      (k:=600000-100) (l:=b4-100) (s:=X+61) (by omega) (by omega)
      (fun p hp => (mem_cls (by omega) hp).1) (fun q hq => (mem_cls (by omega) hq).1)
      (by
        intro p hp q hq
        have h1 := (mem_cls (by omega) hp).2.2.1
        have h2 := (mem_cls (by omega) hq).2.1
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.mul_le_mul_right t
          (show 600000 ≤ b4 - 200 by omega))
        omega)
      (by have := card_cls (b:=600000) (by omega) (by omega); omega)
      (by have := card_cls (b:=b4) (by omega) (by omega); omega) hS
    obtain ⟨pp,p1,p2,pB⟩ := mem_cls (by omega) hp
    obtain ⟨qp,q1,q2,qB⟩ := mem_cls (by omega) hq
    have hlt : p < q := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.mul_le_mul_right t
        (show 600000 ≤ b4 - 200 by omega))
      omega
    have h0 : c n (p*q) = 0 :=
      Nat.eq_zero_of_not_pos fun h => hno (hS' p (by omega) q hlt pp qp h)
    have five {b r : ℕ} (hb : 400000 ≤ b) (hbl : b + 1 ≤ X - 45202) (hr : r ∈ cls b) :
        c n r = 5 ∧ c m r = 5 := by
      obtain ⟨rp,r1,r2,rB⟩ := mem_cls hb hr
      have h5 := dlv (N:=n) (v:=r) (by omega) D (Subset.refl D) fun d hd => by
        have hcd : d ≤ 5 ∨ d = 7 ∨ d = 13 := by rcases hDe d hd with h|h|h|h|h <;> omega
        rcases hcd with h|h|h
        · exact small r2 (le_refl (b+1)) (n345 d hd h (b+1) (by omega))
        · rw [h]; exact small r2 (by omega) (pow_lvl (by omega))
        · rw [h]; exact small r2 (by omega) (pow_lvl (by omega))
      have := cap r (by omega) rp n
      have := cap r (by omega) rp m
      have := count_mono hc hnm r
      omega
    obtain ⟨cp,cp'⟩ := five (by omega) (by omega) hp
    obtain ⟨cq,cq'⟩ := five (by omega) (by omega) hq
    have hpq : p*q ≤ 2^((X+3400)*t) := by
      refine (Nat.mul_le_mul p2 q2).trans ?_
      rw [← pow_add, ← add_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
    have hpq' : p ≤ p*q := Nat.le_mul_of_pos_right _ qp.pos
    have h5 := dlv (N:=m) (v:=p*q) (by omega) D (Subset.refl D) fun d hd => by
      have hcd : d ≤ 5 ∨ d = 7 ∨ d = 13 := by rcases hDe d hd with h|h|h|h|h <;> omega
      rcases hcd with h|h|h
      · exact small hpq (by omega) (m345 d hd h (X+3401) (by omega))
      · rw [h]; exact small hpq (show X+3400+1 ≤ X+4798 by omega) hm7
      · rw [h]; exact small hpq (show X+3400+1 ≤ X+4800 by omega) hme
    obtain ⟨i,hi,ei,oi⟩ := product_visit hc pp qp hlt h0 (n:=n) (m:=m) (r:=4) (by omega) (by omega) (by omega)
    exact hB17 _ (by omega) i ei (by omega)

/-- If 3, 4, 5 and 7 occur infinitely often and 8 does not, the steady interval gives a
contradiction (`e` is the one of 11 and 13 that occurs infinitely often, `o` the other). -/
lemma eight_core (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h7 : {i : ℕ | a i = 7}.Infinite) (h8 : {i : ℕ | a i = 8}.Finite) {e o : ℕ}
    (he : e = 11 ∨ e = 13) (heo : e + o = 24) (hei : {i : ℕ | a i = e}.Infinite)
    (hoth : {i : ℕ | a i = o}.Finite) (h17 : {i : ℕ | a i = 17}.Finite) : False := by
  have hDe : ∀ d ∈ ({3,4,5,7,e} : Finset ℕ), d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 7 ∨ d = e := by
    intro d hd
    simpa only [mem_insert, mem_singleton] using hd
  have hD5 : #({3,4,5,7,e} : Finset ℕ) = 5 := by rcases he with h|h <;> subst h <;> decide
  have hD : Deliv ({3,4,5,7,e} : Finset ℕ) := by
    intro d hd
    rcases hDe d hd with h|h|h|h|h <;> rw [h]
    · exact ⟨Or.inl ⟨le_rfl, by decide⟩, h35 3 le_rfl (by decide)⟩
    · exact ⟨Or.inl ⟨by decide, by decide⟩, h35 4 (by decide) (by decide)⟩
    · exact ⟨Or.inl ⟨by decide, le_rfl⟩, h35 5 (by decide) le_rfl⟩
    · exact ⟨Or.inr ⟨by norm_num, by decide⟩, h7⟩
    · exact ⟨Or.inr ⟨by rcases he with h|h <;> rw [h] <;> norm_num, by omega⟩, hei⟩
  obtain ⟨B1,hB1⟩ := eventually_atTop.1 (prime_cap hc (r:=5) h8)
  obtain ⟨B2,hB2⟩ := eventually_atTop.1 (after_last hoth)
  obtain ⟨B3,hB3⟩ := eventually_atTop.1 (after_last h17)
  have cap : ∀ p ≥ B1+B2+B3+4, Nat.Prime p → ∀ i, c i p ≤ 5 :=
    fun p hp hpr => hB1 p (by omega) hpr
  have h14 : ∀ i, a i = 14 → Nat.Prime (a (i+1)) → a (i+1) < B1+B2+B3+4 := by
    intro i ei hp
    by_contra! hge
    obtain ⟨w,hw⟩ := positions hc hD (show 4 ≤ a (i+1) by omega)
    obtain ⟨d,hd,hdi⟩ := only_deliveries hc hD5 (cap _ hge hp)
      (fun d hd => ⟨(hw d hd).1,(hw d hd).2.1⟩) (rfl : a (i+1) = a (i+1))
    have h1 : i = w d := by omega
    have hd' := (hw d hd).1
    rw [← h1, ei] at hd'
    rcases hDe d hd with h|h|h|h|h <;> omega
  obtain ⟨t,hf,ht⟩ := ((five_fast hc h8).and
    (eventually_ge_atTop (B1+B2+B3+4+10000000))).exists
  have h3 := h35 3 le_rfl (by decide)
  have hex : ∀ k, ∃ n, c n 3 = 2^((2000000 + 10000*k)*t) := fun k => clock_exact hc h3 _
  choose nn hnn using hex
  have hmono : ∀ k, nn k ≤ nn (k+1) := by
    intro k
    by_contra! h
    have := count_mono hc h.le 3
    rw [hnn, hnn] at this
    have := Nat.pow_lt_pow_right (show 1 < 2 by decide)
      (show (2000000 + 10000*k)*t < (2000000 + 10000*(k+1))*t from
        Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    omega
  have upper : ∀ k ≤ 200, ∀ d, 1 ≤ d → d ≤ 14 →
      lvl t (c (nn k) d) ≤ 2000000 + 10000*k + 56 := by
    intro k hk d h1 h2
    apply lvl_le (by omega)
    exact fixed_upper14 hc (s:=2000000 + 10000*k) (by omega) (by omega) (by omega)
      (hnn k).le d h1 h2
  have m7 : ∀ k, lvl t (c (nn k) 7) ≤ lvl t (c (nn (k+1)) 7) :=
    fun k => lvl_mono (count_mono hc (hmono k) 7)
  have me : ∀ k, lvl t (c (nn k) e) ≤ lvl t (c (nn (k+1)) e) :=
    fun k => lvl_mono (count_mono hc (hmono k) e)
  have steady : ∃ k < 200, lvl t (c (nn (k+1)) 7) + lvl t (c (nn (k+1)) e) ≤
      lvl t (c (nn k) 7) + lvl t (c (nn k) e) + 50000 := by
    by_contra! h
    have hh : ∀ k ≤ 200, lvl t (c (nn 0) 7) + lvl t (c (nn 0) e) + 50001*k ≤
        lvl t (c (nn k) 7) + lvl t (c (nn k) e) := by
      intro k
      induction k with
      | zero => intro; simp
      | succ k ih => intro hk; have := h k (by omega); have := ih (by omega); omega
    have := hh 200 le_rfl
    have := upper 200 le_rfl 7 (by decide) (by decide)
    have := upper 200 le_rfl e (by omega) (by omega)
    omega
  obtain ⟨k,hk,hst⟩ := steady
  have := m7 k
  have := me k
  have hm3 := hnn (k+1)
  rw [show 2000000 + 10000*(k+1) = 2000000 + 10000*k + 10000 by ring] at hm3
  exact interval_contra hc hD hD5 hDe (by simp) (by simp) (by simp) (by simp) he heo
    cap (fun u hu => hB2 u (by omega)) (fun u hu => hB3 u (by omega)) h14 hf ht (hmono k)
    (by omega) (by omega) (hnn k) hm3 (by omega) (by omega)

/-- **8 occurs infinitely often** in A124056, given that 3, 4, 5 and 7 do. -/
theorem eight_recurs (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h7 : {i : ℕ | a i = 7}.Infinite) : {i : ℕ | a i = 8}.Infinite := by
  intro h8
  obtain ⟨B1,hB1⟩ := eventually_atTop.1 (prime_cap hc (r:=5) h8)
  obtain ⟨p,hpB,hp⟩ := Nat.exists_infinite_primes (B1+4)
  have capp : ∀ n, c n p ≤ 5 := hB1 p (by omega) hp
  -- six deliverers are impossible
  have six : ∀ x y : ℕ, Nat.Prime x → Nat.Prime y → 7 < x → x < y →
      {i : ℕ | a i = x}.Infinite → {i : ℕ | a i = y}.Infinite → False := by
    intro x y hx hy hx7 hxy hxi hyi
    have hD : Deliv ({3,4,5,7,x,y} : Finset ℕ) := by
      intro d hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with h|h|h|h|h|h <;> rw [h]
      · exact ⟨Or.inl ⟨le_rfl, by decide⟩, h35 3 le_rfl (by decide)⟩
      · exact ⟨Or.inl ⟨by decide, by decide⟩, h35 4 (by decide) (by decide)⟩
      · exact ⟨Or.inl ⟨by decide, le_rfl⟩, h35 5 (by decide) le_rfl⟩
      · exact ⟨Or.inr ⟨by norm_num, by decide⟩, h7⟩
      · exact ⟨Or.inr ⟨hx, by omega⟩, hxi⟩
      · exact ⟨Or.inr ⟨hy, by omega⟩, hyi⟩
    have h6 : 6 ≤ #({3,4,5,7,x,y} : Finset ℕ) := by
      rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
        card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
        card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
        card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
        card_pair (by omega)]
    exact too_many hc hD h6 (by omega : 4 ≤ p) capp
  have p11 : Nat.Prime 11 := by norm_num
  have p13 : Nat.Prime 13 := by norm_num
  have p17 : Nat.Prime 17 := by norm_num
  rcases Set.finite_or_infinite {i : ℕ | a i = 11} with h11|h11 <;>
    rcases Set.finite_or_infinite {i : ℕ | a i = 13} with h13|h13
  · exact layout_contra hc h35 h8 h11 h13
  · rcases Set.finite_or_infinite {i : ℕ | a i = 17} with h17|h17
    · exact eight_core hc h35 h7 h8 (Or.inr rfl) (by norm_num) h13 h11 h17
    · exact six 13 17 p13 p17 (by decide) (by decide) h13 h17
  · rcases Set.finite_or_infinite {i : ℕ | a i = 17} with h17|h17
    · exact eight_core hc h35 h7 h8 (Or.inl rfl) (by norm_num) h11 h13 h17
    · exact six 11 17 p11 p17 (by decide) (by decide) h11 h17
  · exact six 11 13 p11 p13 (by decide) (by decide) h11 h13

end Counts
end A124056Seven

/-- **8 occurs infinitely often in OEIS A124056** (notes/09_seven_eight.md, Theorem 2). -/
theorem FactorCounting.Parent.eight_infinite : {n : ℕ | FactorCounting.F n = 8}.Infinite :=
  A124056Seven.eight_recurs (c := fun n v => ((List.range n).map A124056Seven.a).count v)
    (fun _ _ => rfl) A124056Seven.three_to_five FactorCounting.Parent.seven_infinite

/-! The same statement for the official definition `OMA.S_mo_376929.F` (A124056 with offset 0). -/

theorem FactorCounting.Parent.eight_infinite_official :
    {n : ℕ | OMA.S_mo_376929.F n = 8}.Infinite := by
  rw [← FactorCounting.F_eq_official]
  exact FactorCounting.Parent.eight_infinite
