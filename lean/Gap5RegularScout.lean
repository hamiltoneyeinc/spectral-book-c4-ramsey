import UniversalRamsey
import Mathlib.Data.Nat.Sqrt

open Finset
namespace UniversalCompass.BookGraph

variable {N m n : ℕ}

private def inside (G : BookGraph N m n) (i : Fin N) :=
  ∑ j, G.A i j * ∑ k, G.A i k * G.E k j

private def defectSq (G : BookGraph N m n) (p : ℤ) (i : Fin N) :=
  ∑ j, (G.E i j - G.x p j)^2

private def incident (G : BookGraph N m n) (i : Fin N) :=
  ∑ j, G.A i j * G.E i j

private lemma inside_nn (G : BookGraph N m n) (i : Fin N) : 0 ≤ G.inside i := by
  have nn (j) : 0 ≤ G.A i j := by rcases G.zero_one i j with h|h <;> omega
  exact sum_nonneg fun j _ => mul_nonneg (nn j)
    (sum_nonneg fun k _ => mul_nonneg (nn k) (G.E_nonneg k j))

-- Sum the commutator on the red neighbours, then complete a square in each column.
private lemma neighbourhood (G : BookGraph N m n) (p : ℤ) (i : Fin N) :
    let t := G.x p i
    let c := (m : ℤ) - G.hC p
    G.inside i + G.defectSq p i + (G.aC p + 2*t)*G.incident i =
      (G.bC p + t)*(G.w i - G.T p) + (p + 2*t - c + G.aC p)*G.S p i -
      (G.hC p - t)*t + G.U p i + c*(p+t)*t := by
  intro t c
  have pt (j) :
      G.A i j * (∑ k, (G.A i k * G.E k j - G.E i k * G.A k j)) +
        G.E i j * G.A2 i j + (G.E i j - G.x p j)^2 +
        (G.aC p + 2*t)*(G.A i j * G.E i j) =
      (G.bC p + t)*G.E i j + G.x p j^2 - G.E i j * G.x p j +
        (G.S p i + c*t)*G.A i j - G.A i j * G.S p j - c*(G.A i j * G.x p j) := by
    rw [G.commutator_eq p]
    by_cases h : i = j
    · subst j
      simp [E, G.loopless]
    rw [G.A2_eq p, if_neg h]
    unfold t c aC
    rcases G.zero_one i j with e|e <;> rw [e] <;> ring
  have swap : (∑ j, G.A i j * ∑ k, G.E i k * G.A k j) = ∑ j, G.E i j * G.A2 i j := by
    simp only [A2, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [G.symm j k]
    ring
  have e := sum_congr (s₁ := univ) rfl (fun j _ => pt j)
  simp only [sum_sub_distrib, mul_sub (G.A i _), sum_add_distrib, ← mul_sum, swap,
    G.A2x_identity p] at e
  have d : G.deg i = p + t := by unfold t x; ring
  unfold inside defectSq incident
  unfold t c at *
  unfold deg w T Q R S at *
  linear_combination e + ((∑ j, G.A i j * G.x p j) + ((m : ℤ) - G.hC p)*G.x p i)*d

private lemma convexInt (x : ℤ) : x ≤ x^2 := by
  rcases le_or_gt x 0 with h|h
  · exact h.trans (sq_nonneg _)
  nlinarith [show 1 ≤ x by omega]

section Red
variable (G : BookGraph (4*m + 11) m (m + 5))
local notation "V" => Fin (4*m + 11)
local notation "p" => (2*(m : ℤ)+4)
local notation "vN" => (4*(m : ℤ)+11)

private lemma params5 :
    G.bC p = m + 3 ∧ G.aC p = 4 ∧ G.hC p = m + 1 ∧ G.cC p = 2 ∧ G.LC p = -2 := by
  dsimp [cC, LC, aC, hC, bC]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

private lemma row5 (i : V) :
    G.w i = 2 + G.T p - 2*G.x p i - G.x p i^2 - 2*G.S p i := by
  rw [G.compass_row p, G.params5.2.2.2.1, G.params5.2.2.2.2]
  ring

theorem gap5_regular_data (reg : ∀ i, G.deg i = p) (i j : V) :
    G.w i = 2 ∧
    G.A2 i j = (m : ℤ)+3 - 4*G.A i j + (if i = j then (m : ℤ)+1 else 0) - G.E i j ∧
    (∑ k, G.A i k * G.E k j) = ∑ k, G.E i k * G.A k j := by
  have z (k) : G.x p k = 0 := sub_eq_zero.mpr (reg k)
  have c := G.commutator_eq p i j
  rw [sum_sub_distrib] at c
  refine ⟨?_, ?_, sub_eq_zero.mp ?_⟩
  · simp [G.row5, T, S, z]
  · simp [G.A2_eq p, G.params5.1, G.params5.2.1, G.params5.2.2.1, z]
  · simpa [S, z] using c

private lemma budget5 : G.T p < vN ∧ G.Q p ≤ vN := by
  have ht : G.T p ≤ G.Q p := sum_le_sum fun i _ => convexInt _
  have hw : 0 ≤ G.W := sum_nonneg fun i _ => G.w_nonneg i
  rw [G.compass_global p, G.params5.2.2.2.1, G.params5.2.2.2.2] at hw
  push_cast at hw
  have bound : 0 ≤ 2*vN + G.T p - 3*G.Q p := by linarith only [hw]
  let f := fun i j => if i < j then G.A i j else 0
  have h (i j) : G.A i j = f i j + f j i := by
    rcases lt_trichotomy i j with a|a|a
    · simp [f, a, a.not_gt]
    · subst j; simp [f, G.loopless]
    · simp [f, a, a.not_gt, G.symm j i]
  have he : (∑ i, G.deg i) = 2 * ∑ i, ∑ j, f i j := by
    simp only [deg, h, sum_add_distrib]
    rw [sum_comm (f := fun i j => f j i), two_mul]
  have e : G.T p = (∑ i, G.deg i) - vN*p := by
    simp [T, x, sum_sub_distrib]
  rw [he] at e
  have evenT : G.T p = 2*((∑ i, ∑ j, f i j) - vN*((m : ℤ)+2)) := by rw [e]; ring
  omega

private lemma redSum5 (i : V) (hi : 1 ≤ G.x p i) :
    let t := G.x p i
    2*G.defectSq p i ≤ 3*(G.T p - G.w i) + 2*G.U p i -
      (2*m+9+2*t)*(t^2+2*t-2) - (6*m+10)*t := by
  intro t
  have hr : 0 ≤ G.incident i := by
    apply sum_nonneg
    intro j _
    rcases G.zero_one i j with e|e <;> simp [e, G.E_nonneg]
  have e := G.neighbourhood p i
  obtain ⟨b,a,h,_⟩ := G.params5
  dsimp only at e
  rw [a,b,h] at e
  unfold t
  have nn := add_nonneg (G.inside_nn i) (mul_nonneg (by omega : 0 ≤ 4 + 2*G.x p i) hr)
  linear_combination 2*e + (2*m+9+2*G.x p i)*(G.row5 i) + 2*nn

theorem gap5_no_positive_offset (v : V) : G.x p v ≤ 0 := by
  obtain ⟨ht,hq⟩ := G.budget5
  have mx (i : V) : G.x p i ≤ 1 := by
    by_contra! h
    have le : G.T p - G.w i ≤ G.defectSq p i := by
      rw [T, w, ← sum_sub_distrib]
      apply sum_le_sum
      intro j _
      linarith only [convexInt (G.x p j - G.E i j)]
    have u : G.U p i ≤ G.Q p := by
      apply sum_le_sum
      intro j _
      rcases G.zero_one i j with e|e <;> simp [e, sq_nonneg]
    have a : 6 ≤ G.x p i^2 + 2*G.x p i - 2 := by nlinarith [show 2 ≤ G.x p i by omega]
    have b := mul_le_mul_of_nonneg_left a (by omega : 0 ≤ 2*(m : ℤ)+9+2*G.x p i)
    have c := mul_le_mul_of_nonneg_left (show 2 ≤ G.x p i by omega) (by omega : 0 ≤ 6*(m : ℤ)+10)
    have e := G.redSum5 i (by omega)
    dsimp only at e
    linarith only [e, le, u, b, c, ht, hq, G.w_nonneg i, h, Nat.cast_nonneg (α := ℤ) m]
  by_contra! h
  have hv : G.x p v = 1 := by have := mx v; omega
  have le : G.Q p - G.w v ≤ G.defectSq p v := by
    rw [Q, w, ← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    nlinarith [convexInt (G.E v j), mul_nonneg (G.E_nonneg v j) (sub_nonneg.mpr (mx j))]
  have u : G.U p v - G.S p v ≤ G.Q p - G.T p := by
    rw [U,S,Q,T,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    rcases G.zero_one v j with e|e <;> rw [e] <;> linarith [convexInt (G.x p j)]
  have e := G.redSum5 v h
  dsimp only at e
  have r := G.row5 v
  rw [hv] at e r
  linarith only [e,r,u,le,ht,G.w_nonneg v]

end Red

private def other (G : BookGraph N m n) : BookGraph N n m where
  A i j := if i = j then 0 else 1 - G.A i j
  symm i j := by
    by_cases h : i = j
    · subst j; rfl
    rw [if_neg h, if_neg (Ne.symm h), G.symm]
  loopless i := by simp
  zero_one i j := by
    rcases G.zero_one i j with e|e <;> split <;> omega
  red_book i j ne h := by
    rw [if_neg ne] at h
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (G.blue_book i j ne (by omega))
    intro k _
    by_cases ki : k = i
    · subst k; simp
    by_cases kj : k = j
    · subst k; simp
    rcases G.zero_one i k with a|a <;> rcases G.zero_one k j with b|b <;>
      simp [ki, Ne.symm ki, kj, a, b]
  blue_book i j ne h := by
    rw [if_neg ne] at h
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (G.red_book i j ne (by omega))
    intro k _
    by_cases ki : k = i
    · subst k; simp [G.loopless]
    by_cases kj : k = j
    · subst k; simp [G.loopless]
    rcases G.zero_one i k with a|a <;> rcases G.zero_one k j with b|b <;>
      simp [ki, Ne.symm ki, kj, a, b]

section Blue
local notation "V" => Fin (4*m + 11)
local notation "q" => (2*(m : ℤ)+6)
variable (H : BookGraph (4*m + 11) (m + 5) m)

private def cost5 (i j : V) :=
  (H.E i j - H.x q j)^2 + (2*H.x q i - 2)*(H.A i j * H.E i j) +
    H.A i j * H.x q j - H.A i j * H.x q j^2

private lemma blueBalance (i : V) :
    let t := H.x q i
    H.inside i + ∑ j, H.cost5 i j = t^2 - (t-2)*(t+1)*(t+m+2) := by
  intro t
  have par : H.bC q = m+2 ∧ H.aC q = -2 ∧ H.hC q = m+4 ∧ H.cC q = 2 ∧ H.LC q = 0 := by
    dsimp [cC, LC, aC, hC, bC]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring
  obtain ⟨b,a,h,c,l⟩ := par
  have e := H.neighbourhood q i
  have r := H.compass_row q i
  dsimp only at e
  rw [b,a,h] at e
  push_cast at e
  rw [c,l] at r
  unfold t cost5
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  unfold defectSq incident S U at e
  unfold S at r
  linear_combination e + ((m : ℤ)+2+H.x q i)*r

private lemma blueCost (i j : V) (nn : 0 ≤ H.x q j) (le : H.x q j ≤ H.x q i)
    (hi : 2 ≤ H.x q i) : 0 ≤ H.cost5 i j := by
  unfold cost5
  rcases H.zero_one i j with a|a
  · simp [a, sq_nonneg]
  rw [a]
  by_cases y : H.x q j = H.x q i
  · rw [y]
    nlinarith [sq_nonneg (H.E i j - 1)]
  linarith only [nn, sq_nonneg (H.E i j),
    mul_nonneg (show 0 ≤ H.x q i - H.x q j - 1 by omega) (H.E_nonneg i j)]

private lemma blueMax (nn : ∀ i, 0 ≤ H.x q i) (v : V) : H.x q v ≤ 2 := by
  obtain ⟨i,_,mx⟩ := exists_max_image univ (H.x q) ⟨v, mem_univ _⟩
  apply (mx v (mem_univ v)).trans
  by_contra! h
  have lo := single_le_sum (f := H.cost5 i) (fun j hj => H.blueCost i j (nn j)
    (mx j hj) (by omega)) (mem_univ i)
  have d : H.cost5 i i = H.x q i^2 := by simp [cost5, H.loopless, E]
  rw [d] at lo
  have e := H.blueBalance i
  dsimp only at e
  have hp : 0 < (H.x q i - 2)*(H.x q i + 1)*(H.x q i + m + 2) :=
    mul_pos (mul_pos (by omega) (by omega)) (by omega)
  linarith only [lo, e, hp, H.inside_nn i]

variable (G : BookGraph (4*m + 11) m (m + 5))

private lemma reverse5 (i : V) : G.other.x q i = -G.x (2*m+4) i := by
  have pt (j) : G.other.A i j = 1 - G.A i j - (if i = j then 1 else 0) := by
    by_cases e : i = j
    · subst j; simp [other, G.loopless]
    simp [other,e]
  simp only [x, deg, pt, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem gap5_offset_range (i : V) :
    -2 ≤ G.x (2*m+4) i ∧ G.x (2*m+4) i ≤ 0 := by
  have up := G.gap5_no_positive_offset
  have lo := G.other.blueMax (fun j => by rw [G.reverse5]; exact neg_nonneg.mpr (up j)) i
  rw [G.reverse5] at lo
  exact ⟨by omega,up i⟩

-- Equality in the blue bound forces the entire blue neighbourhood to have zero deficit.
theorem gap5_blue_equality (nn : ∀ j, 0 ≤ H.x q j) (i : V) (hi : H.x q i = 2) :
    (∀ j, i ≠ j → H.E i j = H.x q j) ∧
    (∀ j, H.A i j = 1 → H.x q j = 0 ∧ H.w j = 0) := by
  have zero (j : V) (ne : i ≠ j) : H.cost5 i j = 0 := by
    have nonneg (k : V) (_ : k ∈ univ) : 0 ≤ H.cost5 i k :=
      H.blueCost i k (nn k) (hi.symm ▸ H.blueMax nn k) hi.ge
    have lo := single_le_sum (f := H.cost5 i) (s := univ.erase i)
      (fun k _ => nonneg k (mem_univ _)) (mem_erase.mpr ⟨ne.symm,mem_univ j⟩)
    have e := H.blueBalance i
    have d : H.cost5 i i = H.x q i^2 := by simp [cost5, H.loopless, E]
    dsimp only at e
    rw [← add_sum_erase _ _ (mem_univ i), d, hi] at e
    linarith only [lo, e, H.inside_nn i, nonneg j (mem_univ j)]
  have z (j : V) (a : H.A i j = 1) : H.x q j = 0 ∧ H.E i j = 0 := by
    have ne : i ≠ j := by rintro rfl; rw [H.loopless] at a; omega
    have e := zero j ne
    unfold cost5 at e
    rw [a,hi] at e
    have y := H.blueMax nn j
    have b := nn j
    have d := H.E_nonneg i j
    have : H.x q j = 0 := by
      by_contra bad
      rcases (show H.x q j = 1 ∨ H.x q j = 2 by omega) with f|f <;>
        rw [f] at e <;> nlinarith [sq_nonneg (H.E i j - 1)]
    rw [this] at e
    exact ⟨this,by nlinarith⟩
  have ex (j : V) (ne : i ≠ j) : H.E i j = H.x q j := by
    rcases H.zero_one i j with a|a
    · have e := zero j ne
      simp [cost5,a] at e
      exact sub_eq_zero.mp e
    exact (z j a).2.trans (z j a).1.symm
  have sx : H.S q i = 0 ∧ H.U q i = 0 := by
    constructor <;> apply sum_eq_zero <;> intro j _ <;>
      rcases H.zero_one i j with a|a
    · simp [a]
    · simp [a,(z j a).1]
    · simp [a]
    · simp [a,(z j a).1]
  have r : H.R q i = H.Q q - 4 := by
    rw [R, Q, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => H.x q j^2) (mem_univ i)]
    have e : (∑ j ∈ univ.erase i, H.E i j * H.x q j) =
        ∑ j ∈ univ.erase i, H.x q j^2 := by
      apply sum_congr rfl
      intro j hj
      rw [ex j (mem_erase.mp hj).1.symm, pow_two]
    rw [e,hi,show H.E i i = 0 by simp [E]]
    ring
  have w := H.compass_row q i
  have a := H.two_Aw_identity q i
  rw [hi, sx.1] at w
  rw [hi,sx.2,r,w] at a
  have aw : (∑ j, H.A i j * H.w j) = 0 := by
    dsimp [cC, LC, aC, hC, bC] at a
    linarith only [a]
  refine ⟨ex, fun j edge => ⟨(z j edge).1, ?_⟩⟩
  have lo := single_le_sum (f := fun k => H.A i k * H.w k) (s := univ)
    (fun k _ => mul_nonneg (by rcases H.zero_one i k with f|f <;> omega) (H.w_nonneg k)) (mem_univ j)
  rw [aw,edge,one_mul] at lo
  exact le_antisymm lo (H.w_nonneg j)

private lemma otherDeficit (i j : V) : G.other.E i j = G.E i j := by
  by_cases ne : i = j
  · subst j; simp [E]
  have pt (k : V) : G.other.A i k * G.other.A k j =
      G.A i k * G.A k j + 1 - G.A i k - G.A j k -
      (if i = k then 1 - G.A i j else 0) - (if k = j then 1 - G.A i j else 0) := by
    by_cases h : i = k
    · subst k; simp [other, ne, G.loopless, G.symm j i]
    by_cases f : k = j
    · subst k; simp [other, ne, G.loopless]
    simp only [other, h, f, if_false, G.symm j k]
    ring
  have pair : G.other.A2 i j = G.A2 i j + ↑(4*m+11) - G.deg i - G.deg j -
      (1 - G.A i j) - (1 - G.A i j) := by
    simp only [A2, deg, pt, sum_sub_distrib, sum_add_distrib, sum_ite_eq, sum_ite_eq',
      mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have d (k : V) : G.other.deg k = 4*m + 10 - G.deg k := by
    have e := G.reverse5 k
    unfold x at e
    linarith
  have b : G.other.A i j = 1 - G.A i j := if_neg ne
  unfold E
  rw [if_neg ne,if_neg ne,b,pair,d,d]
  rcases G.zero_one i j with a|a <;> norm_num [a] <;> ring

theorem gap5_bottom_saturation (i : V) (hi : G.x (2*m+4) i = -2) :
    (∀ j, i ≠ j → G.E i j = -G.x (2*m+4) j) ∧
    (∀ j, i ≠ j → G.A i j = 0 → G.x (2*m+4) j = 0 ∧ G.w j = 0) := by
  have nn (j) : 0 ≤ G.other.x q j := by
    rw [G.reverse5]
    exact neg_nonneg.mpr (G.gap5_no_positive_offset j)
  obtain ⟨e,z⟩ := G.other.gap5_blue_equality nn i (by rw [G.reverse5,hi]; decide)
  refine ⟨fun j ne => by rw [← G.otherDeficit, e j ne, G.reverse5], ?_⟩
  intro j ne a
  have b : G.other.A i j = 1 := by simp [other,ne,a]
  simpa only [G.reverse5,neg_eq_zero,w,G.otherDeficit] using z j b

end Blue

section Arithmetic
-- The product over orders >= 3 dividing k.  Odd and even indices both
-- satisfy the same second-order recurrence, starting at indices 1 and 2.
private def productPair (t base : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, base)
  | i+1 => let z := productPair t base i; (z.2, t*z.2 - z.1)

private def primitiveStep (t k : ℕ) (xs : List (ℕ × ℕ)) : ℕ :=
  if k == 1 then t - 2 else if k == 2 then t + 2 else
    let total := (productPair t (t + k%2) ((k-1)/2)).1
    total / xs.foldl (fun acc e =>
      if e.1 >= 3 && k % e.1 == 0 then acc * e.2 else acc) 1

def gap5Norms (t : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k+1 => let xs := gap5Norms t k; (k+1, primitiveStep t (k+1) xs) :: xs

private def squareEntry (e : ℕ × ℕ) := e.2.sqrt * e.2.sqrt == e.2

set_option maxHeartbeats 2000000 in
theorem gap5_square_norms :
    (gap5Norms 13 43).filter squareEntry = [] ∧
    (gap5Norms 15 51).filter squareEntry = [(3,16)] := by
  decide +kernel

-- Conditional on the trace contributions from the simultaneous eigenspaces.
theorem gap5_trace_obstruction (size : m = 8 ∨ m = 10) (r : ℕ → ℤ)
    (paired : ∀ e ∈ gap5Norms (m+5) (4*m+11), r e.1 ≠ 0 → ∃ k : ℕ, k*k = e.2)
    (three : m = 10 → (8 : ℤ) ∣ r 3)
    (tr : ((gap5Norms (m+5) (4*m+11)).map (fun e => r e.1)).sum = 6*(m : ℤ)+16) :
    False := by
  have f (xs : List (ℕ × ℕ))
      (h : ∀ e ∈ xs, r e.1 ≠ 0 → ∃ k : ℕ, k*k = e.2) :
      (xs.map (fun e => r e.1)).sum =
        ((xs.filter squareEntry).map (fun e => r e.1)).sum := by
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      rw [List.filter_cons, List.map_cons, List.sum_cons, ih (fun a ha => h a (by simp [ha]))]
      split
      · simp
      · rename_i hn
        have he : r e.1 = 0 := by
          by_contra ne
          exact hn (beq_iff_eq.mpr ((Nat.exists_mul_self e.2).mp (h e (by simp) ne)))
        rw [he,zero_add]
  rw [f _ paired] at tr
  rcases size with h|h
  · subst m
    rw [gap5_square_norms.1] at tr
    norm_num at tr
  · subst m
    rw [gap5_square_norms.2] at tr
    norm_num at tr
    have := three rfl
    omega

end Arithmetic
end UniversalCompass.BookGraph

#print axioms UniversalCompass.BookGraph.gap5_regular_data
#print axioms UniversalCompass.BookGraph.gap5_no_positive_offset
#print axioms UniversalCompass.BookGraph.gap5_offset_range
#print axioms UniversalCompass.BookGraph.gap5_blue_equality
#print axioms UniversalCompass.BookGraph.gap5_bottom_saturation
#print axioms UniversalCompass.BookGraph.gap5_square_norms
#print axioms UniversalCompass.BookGraph.gap5_trace_obstruction
