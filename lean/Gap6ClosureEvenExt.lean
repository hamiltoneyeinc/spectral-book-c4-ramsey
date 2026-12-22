import Mathlib.Analysis.Matrix.Spectrum
import BurndownWeapons
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases

open Finset
namespace UniversalCompass.BookGraph

variable {N m n : ℕ}

private theorem even_sym (M : Fin N → Fin N → ℤ)
    (hs : ∀ i j, M i j = M j i) (hd : ∀ i, M i i = 0) :
    Even (∑ i, ∑ j, M i j) := by
  let f := fun i j => if i < j then M i j else 0
  have he (i j) : M i j = f i j + f j i := by
    rcases lt_trichotomy i j with h | h | h
    · simp [f, h, h.not_gt]
    · subst j; simp [f, hd]
    · simp [f, h, h.not_gt, hs j i]
  refine ⟨∑ i, ∑ j, f i j, ?_⟩
  simp_rw [he, sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]

private theorem red_parity (G : BookGraph N m n) (z : Fin N) :
    Even (G.deg z * (m - 1 : ℤ) - ∑ v, G.A z v * G.E z v) := by
  unfold deg
  rw [sum_mul, ← sum_sub_distrib]
  have h (v) : G.A z v * (m - 1 : ℤ) - G.A z v * G.E z v =
      ∑ w, G.A z v * (G.A z w * G.A w v) := by
    rw [← mul_sum]
    rcases G.zero_one z v with hv | hv
    · simp [hv]
    have hn : z ≠ v := by
      rintro rfl
      simp [G.loopless] at hv
    simp [E, hv, hn, A2]
  simp_rw [h]
  apply even_sym
  · intro i j
    rw [G.symm j i]; ring
  · intro i
    simp [G.loopless]

private theorem red_odd (hm : Even m) (G : BookGraph N m n) (z : Fin N)
    (hd : Odd (G.deg z)) : Odd (∑ v, G.A z v * G.E z v) := by
  have hm' := Int.even_iff.mp ((Int.even_coe_nat m).mpr hm)
  have ho := Int.odd_iff.mp (hd.mul (show Odd ((m : ℤ) - 1) from Int.odd_iff.mpr (by omega)))
  have he := Int.even_iff.mp (red_parity G z)
  exact Int.odd_iff.mpr (by omega)

private lemma two_terms {α : Type} [DecidableEq α] {s : Finset α} {f : α → ℤ}
    (h : ∀ i ∈ s, 0 ≤ f i) {i j : α} (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
    f i + f j ≤ ∑ k ∈ s, f k := by
  rw [← add_sum_erase _ _ hi]
  exact add_le_add_right (single_le_sum (f := f) (fun k hk => h k (mem_of_mem_erase hk))
    (mem_erase.mpr ⟨ne.symm, hj⟩)) _

private lemma eqrow {α : Type} {s : Finset α} {f g : α → ℤ}
    (h : ∀ i ∈ s, f i ≤ g i) (hs : ∑ i ∈ s, g i ≤ ∑ i ∈ s, f i)
    {i : α} (hi : i ∈ s) : f i = g i := by
  have b := single_le_sum (s := s) (f := fun j => g j - f j)
    (fun j hj => sub_nonneg.mpr (h j hj)) hi
  rw [sum_sub_distrib] at b
  have := h i hi
  omega

private lemma row0 {α : Type} {s : Finset α} {f : α → ℤ}
    (h : ∀ i ∈ s, 0 ≤ f i) (hs : ∑ i ∈ s, f i = 0)
    {i : α} (hi : i ∈ s) : f i = 0 :=
  le_antisymm ((single_le_sum h hi).trans hs.le) (h i hi)

private abbrev Orders (m : ℕ) := m = 18 ∨ m = 20 ∨ m = 22 ∨ m = 24 ∨ m = 26 ∨ m = 28 ∨ m = 30

variable (G : BookGraph (4*m + 13) m (m + 6))
local notation "V" => Fin (4*m + 13)
local notation "p" => (2*(m : ℤ) + 5)
local notation "vN" => (4*(m : ℤ) + 13)

private lemma a0 (i j : V) : 0 ≤ G.A i j := by rcases G.zero_one i j with h|h <;> omega
private lemma ed (i : V) : G.E i i = 0 := by simp [E]
private lemma dx (i : V) : G.deg i = p + G.x p i := by unfold x; ring

private lemma params :
    G.bC p = m + 4 ∧ G.aC p = 5 ∧ G.hC p = m + 1 ∧ G.cC p = 3 ∧ G.LC p = -3 := by
  dsimp [cC, LC, aC, hC, bC]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

private lemma totalW : G.W = 3*(vN - G.Q p) := by
  rw [G.compass_global p, (G.params).2.2.2.1, (G.params).2.2.2.2]
  push_cast
  ring

private lemma rowW (i : V) :
    G.w i = 3 + G.T p - 3*G.x p i - G.x p i ^ 2 - 2*G.S p i := by
  rw [G.compass_row p, (G.params).2.2.2.1, (G.params).2.2.2.2]
  ring

private lemma aw (i : V) : 2 * (∑ j, G.A i j * G.w j) =
    3*vN + 12 - vN * G.x p i - 9 * G.x p i ^ 2 - 2 * G.x p i ^ 3 +
    G.T p - 4 * G.Q p + 2 * G.U p i - (7 + 2 * G.x p i) * G.w i + 4 * G.R p i := by
  obtain ⟨hb, ha, hh, hc, hl⟩ := G.params
  rw [G.two_Aw_identity p, hb, ha, hh, hc, hl]
  ring

private lemma oddT : G.T p % 2 = 1 := by
  have he := Int.even_iff.mp (even_sym G.A G.symm G.loopless)
  change (∑ i, G.deg i) % 2 = 0 at he
  have ho := Int.odd_iff.mp ((show Odd (↑(4*m + 13) : ℤ) from Int.odd_iff.mpr (by omega)).mul
    (show Odd p from Int.odd_iff.mpr (by omega)))
  simp only [T, x, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  omega

private lemma evenW (i : V) : G.w i % 2 = 0 := by
  have he := Int.even_iff.mp (Int.even_mul_succ_self (G.x p i))
  have hs : G.x p i * (G.x p i + 1) = G.x p i ^ 2 + G.x p i := by ring
  rw [G.rowW]
  have := G.oddT
  omega

private lemma redBound (i j : V) (a : G.A i j = 1) (le : G.x p j ≤ G.x p i) :
    (G.x p i - G.x p j)*(5 + G.x p i + G.x p j) ≤ G.w i + G.w j := by
  have ne : i ≠ j := by rintro rfl; rw [G.loopless] at a; omega
  have c := G.commutator_eq p i j
  rw [G.A2_eq p, if_neg ne, a, (G.params).1, (G.params).2.1, (G.params).2.2.1] at c
  have b : -(G.w i) ≤ ∑ k, (G.A i k * G.E k j - G.E i k * G.A k j) := by
    rw [w, ← sum_neg_distrib]
    apply sum_le_sum
    intro k _
    rcases G.zero_one i k with h|h <;> rcases G.zero_one k j with e|e <;>
      rw [h,e] <;> linarith [G.E_nonneg i k, G.E_nonneg k j]
  nlinarith only [c, b, G.rowW i, G.rowW j, mul_nonneg (sub_nonneg.mpr le) (G.E_nonneg i j)]

private lemma floorZ (hm : Even m) (i : V) (hi : G.x p i = 0) : 2 ≤ G.w i :=
  by
    have h := Int.odd_iff.mp (red_odd hm G i (Int.odd_iff.mpr (by rw [G.dx,hi]; omega)))
    have l := sum_nonneg (s := univ) (fun j _ => mul_nonneg (G.a0 i j) (G.E_nonneg i j))
    have u : ∑ j, G.A i j * G.E i j ≤ G.w i :=
      sum_le_sum fun j _ => mul_le_of_le_one_left (G.E_nonneg i j) (by have := G.zero_one i j; omega)
    have := G.evenW i
    omega

private lemma cost (hm : Even m) (i : V) : 0 ≤ 3 * G.x p i ^ 2 + G.w i - 2 := by
  by_cases h : G.x p i = 0
  · have := G.floorZ hm i h
    rw [h]; omega
  have := G.w_nonneg i
  rcases show G.x p i ≤ -1 ∨ G.x p i ≥ 1 by omega with h|h <;> nlinarith

private lemma budget : ∑ i, (3 * G.x p i ^ 2 + G.w i - 2) = vN := by
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  change 3 * G.Q p + G.W - ↑(4*m+13) * 2 = _
  rw [G.totalW]; push_cast; ring

private lemma rough (hm : Even m) (ub : m ≤ 30) (i : V) :
    -6 ≤ G.x p i ∧ G.x p i ≤ 6 ∧ 3*G.x p i ^ 2 + G.w i - 2 ≤ vN := by
  have b := (single_le_sum (f := fun j => 3 * G.x p j ^ 2 + G.w j - 2)
    (fun j _ => G.cost hm j) (mem_univ i)).trans G.budget.le
  have := G.w_nonneg i
  exact ⟨by by_contra! h; nlinarith [show G.x p i ≤ -7 by omega],
    by by_contra! h; nlinarith [show G.x p i ≥ 7 by omega], b⟩

private lemma convex (a : ℤ) : 0 ≤ a^2 + a := by
  rcases show a ≤ -1 ∨ 0 ≤ a by omega with e|e <;> nlinarith

private lemma off (i : V) : G.x p i ^ 2 + G.x p i ≤ G.Q p + G.T p := by
  unfold Q T
  rw [← sum_add_distrib]
  exact single_le_sum (f := fun j => G.x p j ^ 2 + G.x p j) (fun k _ => convex _) (mem_univ i)

private lemma highSum (i : V) (mx : ∀ j, G.x p j ≤ G.x p i) :
    2 * (∑ j, G.A i j * G.w j) ≤ 3*vN + 15 - (vN+3)*G.x p i -
      10*G.x p i ^ 2 - 2*G.x p i ^ 3 + -2*G.Q p + (2*G.x p i-8)*G.w i := by
  have hr : G.R p i ≤ G.x p i * G.w i := by
    rw [w, mul_sum]
    exact sum_le_sum fun j _ => by rw [mul_comm (G.x p i)]; exact mul_le_mul_of_nonneg_left (mx j) (G.E_nonneg i j)
  have hu : G.U p i - G.S p i ≤ G.Q p - G.T p := by
    unfold U S Q T
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    rcases G.zero_one i j with a|a
    · rw [a]; linarith [convex (-G.x p j)]
    · simp [a]
  linarith only [G.aw i, G.rowW i, hr, hu]

private lemma max_one (hm : Even m) (ub : m ≤ 30) (v : V) : G.x p v ≤ 1 := by
  obtain ⟨i, _, mx⟩ := exists_max_image univ (G.x p) ⟨v, mem_univ _⟩
  have h := G.highSum i (fun j => mx j (mem_univ _))
  have nn := sum_nonneg (s := univ) (fun j _ => mul_nonneg (G.a0 i j) (G.w_nonneg j))
  have l : G.x p i ^ 2 ≤ G.Q p := single_le_sum (f := fun j => G.x p j ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  apply (mx v (mem_univ _)).trans
  obtain ⟨_,u,b⟩ := G.rough hm ub i
  -- Each neighbor of offset zero costs at least two. The sum of squares
  -- bounds the number of exceptions even without removing the diagonal.
  have floor : 2*G.deg i - 2*G.Q p ≤ ∑ j, G.A i j * G.w j := by
    rw [deg,Q,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    have := G.w_nonneg j
    have := G.floorZ hm j
    have hsq : G.x p j ^ 2 = 0 → G.x p j = 0 := by simp
    have := sq_nonneg (G.x p j)
    rcases G.zero_one i j with a|a <;> rw [a] <;> omega
  rw [G.dx] at floor
  have w := G.w_nonneg i
  by_contra! e
  interval_cases G.x p i <;> linarith

private lemma highRegular (hm : Even m) (ub : m ≤ 30) (v : V) (hv : G.x p v = 1) :
    ∀ j, G.x p j = 1 := by
  have mx := G.max_one hm ub
  obtain ⟨i, hi, wi⟩ : ∃ i, G.x p i = 1 ∧ G.w i ≤ 3 := by
    by_contra! h
    have hl : 2*G.deg v + 2*G.S p v ≤ ∑ j, G.A v j * G.w j := by
      rw [deg, S, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_le_sum
      intro j _
      have := G.w_nonneg j
      have := mx j
      have := G.floorZ hm j
      have := h j
      rcases G.zero_one v j with a|a <;> rw [a] <;> omega
    have hs := G.highSum v (by rw [hv]; exact mx)
    have hc := G.rowW v
    have ho := G.off v
    rw [G.dx, hv] at hl
    rw [hv] at hs hc ho
    linarith [h v hv]
  have hr : G.R p i ≤ G.w i := sum_le_sum fun j _ =>
    mul_le_of_le_one_right (G.E_nonneg i j) (mx j)
  have hu : G.U p i - G.S p i ≤ G.Q p - G.T p := by
    unfold U S Q T
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro j _
    rcases G.zero_one i j with a|a
    · rw [a]; linarith [convex (-G.x p j)]
    · simp [a]
  let f := fun j => G.A i j * G.w j + G.A i j * G.x p j ^ 2 + G.A i j * G.x p j
  have hf : ∑ j, f j ≤ ∑ j, 2 * G.A i j := by
    have hw := G.aw i
    have hc := G.rowW i
    rw [hi] at hw hc
    simp only [f, sum_add_distrib, ← mul_sum]
    change _ + G.U p i + G.S p i ≤ 2 * G.deg i
    rw [G.dx, hi]
    linarith [G.w_nonneg i]
  have edge (j : V) (a : G.A i j = 1) : 2 ≤ f j ∧ (f j = 2 → G.x p j = 1) := by
    have b := G.redBound i j a (by rw [hi]; exact mx j)
    rw [hi] at b
    have h := mx j
    have l := (G.rough hm ub j).1
    have w := G.w_nonneg j
    simp only [f, a, one_mul]
    interval_cases G.x p j <;> constructor <;> intros <;> linarith
  have lower (j : V) (_ : j ∈ univ) : 2 * G.A i j ≤ f j := by
    rcases G.zero_one i j with a|a
    · simp [f,a]
    · rw [a, mul_one]; exact (edge j a).1
  have si : G.S p i = G.deg i := by
    apply sum_congr rfl
    intro j _
    rcases G.zero_one i j with a|a
    · simp [a]
    · rw [(edge j a).2 (by rw [← eqrow lower hf (mem_univ j), a, mul_one]), mul_one]
  have ht : ∑ _ : V, (1 : ℤ) ≤ G.T p := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hc := G.rowW i
    rw [G.dx] at si
    rw [hi] at hc si
    push_cast
    linarith [G.w_nonneg i]
  exact fun j => eqrow (f := G.x p) (g := fun _ => 1) (fun k _ => mx k) ht (mem_univ j)

private lemma rLower (i : V) (b : ℤ) (hb : ∀ j, i ≠ j → b ≤ G.x p j) : b * G.w i ≤ G.R p i := by
  rw [w, R, mul_sum]
  apply sum_le_sum
  intro j _
  by_cases e : i = j
  · subst j; simp [G.ed]
  rw [mul_comm b]
  exact mul_le_mul_of_nonneg_left (hb j e) (G.E_nonneg i j)

-- A degree below p - 1 would force every row to have deficit at least two.
-- The remaining global deficit cannot support even one such vertex.
private lemma lowRange (hm : Even m) (size : Orders m) (mx : ∀ j, G.x p j ≤ 0) (v : V) :
    -1 ≤ G.x p v := by
  have ub : m ≤ 30 := by unfold Orders at size; omega
  by_contra! hv
  have qt : 2 ≤ G.Q p + G.T p := by
    nlinarith [G.off v, show G.x p v ≤ -2 by omega]
  have nonedge (i : V) (b : ℤ) (floor : ∀ j, 2+b*G.x p j ≤ G.w j) :
      2 * (∑ j, G.A i j * G.w j) ≤ 2 * (3*(vN-G.Q p) - G.w i -
      2*(vN - (p + G.x p i) - 1) - b*(G.T p - G.S p i - G.x p i)) := by
    have pt (j : V) : G.A i j * G.w j ≤ G.w j - 2 - b*G.x p j + 2*G.A i j +
        b*(G.A i j * G.x p j) + (if i = j then 2 + b*G.x p i - G.w i else 0) := by
      by_cases h : i = j
      · subst j; rw [if_pos rfl, G.loopless]; exact le_of_eq (by ring)
      rw [if_neg h]
      rcases G.zero_one i j with a|a <;> rw [a] <;> linarith [floor j]
    have hl := sum_le_sum (s := univ) (fun j _ => pt j)
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, sum_ite_eq, mem_univ, if_true] at hl
    change _ ≤ G.W - ↑(4*m+13) * 2 - b*G.T p + 2*G.deg i + b*G.S p i +
      (2 + b*G.x p i - G.w i) at hl
    rw [G.totalW, G.dx] at hl
    push_cast at hl
    linarith only [hl]
  have weak (j : V) : 2 + 2*G.x p j ≤ G.w j := by
    have := G.floorZ hm j
    have := G.w_nonneg j
    have := mx j
    omega
  have us (i : V) : 0 ≤ G.U p i + G.S p i := by
    rw [U,S,← sum_add_distrib]
    exact sum_nonneg fun j _ => by rw [← mul_add]; exact mul_nonneg (G.a0 i j) (convex _)
  have all2 (i : V) : 2 ≤ G.w i := by
    by_contra! bad
    have wi : G.w i = 0 := by have := G.evenW i; have := G.w_nonneg i; omega
    have lo := (G.rough hm ub i).1
    have hi : G.x p i ≤ -1 := by have := mx i; have := G.floorZ hm i; omega
    have a := nonedge i 2 weak
    have b := G.aw i
    have c := G.rowW i
    have r := G.rLower i (-6) (fun j _ => (G.rough hm ub j).1)
    have d := us i
    rw [wi] at a b c r
    interval_cases G.x p i <;> linarith only [a,b,c,r,d,qt, Nat.cast_nonneg (α := ℤ) m]
  have budget2 : 3*G.Q p + ∑ j, (G.w j - 2) = vN := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    change 3*G.Q p + (G.W - _) = _
    rw [G.totalW]; push_cast; ring
  have nn (j : V) (_ : j ∈ univ) : 0 ≤ G.w j - 2 := sub_nonneg.mpr (all2 j)
  have bound (i : V) : 3*G.Q p + G.w i - 2 ≤ vN := by
    have := single_le_sum (f := fun j => G.w j - 2) nn (mem_univ i)
    omega
  have up (i : V) : G.w i ≤ 3 - G.x p i - G.x p i ^ 2 - G.T p := by
    have hpt (j : V) : G.x p j - (if i = j then G.x p i else 0) ≤ G.A i j * G.x p j := by
      by_cases he : i = j
      · subst j; simp [G.loopless]
      rcases G.zero_one i j with a|a <;> simp [he, a, mx j]
    have hs : G.T p - G.x p i ≤ G.S p i := by
      simpa [sum_sub_distrib, T, S] using sum_le_sum (s := univ) (fun j _ => hpt j)
    linarith [G.rowW i]
  have strong (i : V) := nonedge i 0 (fun j => by simpa using all2 j)
  have min2 (j : V) : -2 ≤ G.x p j := by
    obtain ⟨i,_,mi⟩ := exists_min_image univ (G.x p) ⟨j,mem_univ _⟩
    apply le_trans _ (mi j (mem_univ _))
    by_contra! h
    have hi := G.aw i
    have ht := G.off i
    have hc := G.rowW i
    have he := up i
    have hs := strong i
    have r := G.rLower i (G.x p i) (fun k _ => mi k (mem_univ _))
    have lo := (G.rough hm ub i).1
    have hq := us i
    have hb := bound i
    interval_cases G.x p i <;> linarith only [hi,ht,hc,he,hs,r,hq,hb,ub]
  have ev : G.x p v = -2 := by have := min2 v; omega
  have lb (i : V) (hi : G.x p i = -2) :
      vN - 3 + 2*G.Q p + 2*(G.U p i + G.S p i) ≤ -4*G.R p i := by
    have a := strong i
    have b := G.aw i
    have c := G.rowW i
    rw [hi] at a b c
    linarith only [a,b,c]
  have wu := up v
  rw [ev] at wu
  by_cases h : ∃ j, v ≠ j ∧ G.x p j = -2
  · obtain ⟨j,ne,ej⟩ := h
    have pairq := two_terms (f := fun k => G.x p k ^ 2 + G.x p k) (fun k _ => convex _)
      (mem_univ v) (mem_univ j) ne
    rw [sum_add_distrib,ev,ej] at pairq
    change _ ≤ G.Q p + G.T p at pairq
    have r (i : V) := G.rLower i (-2) (fun k _ => min2 k)
    have b1 := lb v ev
    have b2 := lb j ej
    have h1 := r v
    have h2 := r j
    have u1 := us v
    have u2 := us j
    have ue := up j
    rw [ej] at ue
    have third (k : V) (a : v ≠ k) (b : j ≠ k) : -1 ≤ G.x p k := by
      by_contra! h
      have ek : G.x p k = -2 := by have := min2 k; omega
      have h3 := lb k ek
      have h4 := r k
      have h5 := us k
      have u := up k
      rw [ek] at u
      have de := two_terms (s := univ.erase k) (f := fun t => G.w t - 2)
        (fun t _ => nn t (mem_univ t)) (mem_erase.mpr ⟨a,mem_univ _⟩)
          (mem_erase.mpr ⟨b,mem_univ _⟩) ne
      have se := add_sum_erase univ (fun t => G.w t - 2) (mem_univ k)
      have tq := two_terms (s := univ.erase k) (f := fun t => G.x p t ^ 2 + G.x p t)
        (fun t _ => convex _) (mem_erase.mpr ⟨a,mem_univ _⟩) (mem_erase.mpr ⟨b,mem_univ _⟩) ne
      have st := add_sum_erase univ (fun t => G.x p t ^ 2 + G.x p t) (mem_univ k)
      rw [sum_add_distrib (s := univ),ek] at st
      change _ = G.Q p + G.T p at st
      rw [ev,ej] at tq
      omega
    have other (k : V) (b : j ≠ k) (a : v ≠ k) := third k a b
    have rr : -G.w v - G.E v j ≤ G.R p v := by
      have delta : G.E v j = ∑ k, if j = k then G.E v j else 0 := by simp
      rw [w,R,← sum_neg_distrib,delta,← sum_sub_distrib]
      apply sum_le_sum
      intro k hk
      by_cases a : v = k
      · subst k; simp [G.ed,ne.symm]
      by_cases b : j = k
      · subst k; rw [if_pos rfl,ej]; linarith
      rw [if_neg b]
      linarith only [mul_le_mul_of_nonneg_left (third k a b) (G.E_nonneg v k)]
    have rr' : -G.w j - G.E j v ≤ G.R p j := by
      have delta : G.E j v = ∑ k, if v = k then G.E j v else 0 := by simp
      rw [w,R,← sum_neg_distrib,delta,← sum_sub_distrib]
      apply sum_le_sum
      intro k hk
      by_cases a : j = k
      · subst k; simp [G.ed,ne]
      by_cases b : v = k
      · subst k; rw [if_pos rfl,ev]; linarith
      rw [if_neg b]
      linarith only [mul_le_mul_of_nonneg_left (other k a b) (G.E_nonneg j k)]
    rw [G.E_symm j v] at rr'
    have common : G.T p ≤ G.S p v + G.S p j + 2*G.A2 v j := by
      rw [T,S,S,A2,mul_sum,← sum_add_distrib,← sum_add_distrib]
      apply sum_le_sum
      intro k _
      rw [G.symm k j]
      rcases G.zero_one v k with a|a <;> rcases G.zero_one j k with b|b <;>
        rw [a,b] <;> linarith only [mx k,min2 k]
    have sq := G.A2_eq p v j
    rw [ev,ej,if_neg ne,(G.params).1,(G.params).2.1] at sq
    have row := G.rowW v
    have row' := G.rowW j
    rw [ev] at row
    rw [ej] at row'
    rcases G.zero_one v j with a|a <;> rw [a] at sq <;> norm_num at sq row row' <;> omega
  · push Not at h
    have r := G.rLower v (-1) (by intro j ne; have := h j ne; have := min2 j; omega)
    have := bound v
    have := lb v ev
    have := us v
    omega

-- The multiplicity of the larger restricted eigenvalue is the trace of its projector.
private lemma multiplicity (A : Fin N → Fin N → ℝ) (d a u : ℝ)
    (hn : (0 : ℝ) < N) (hs : 0 < a^2 + 4*(d-u))
    (diag : ∀ i, A i i = 0) (sym : ∀ i j, A i j = A j i)
    (row : ∀ i, ∑ j, A i j = d)
    (sq : ∀ i j, ∑ k, A i k * A k j = u - a*A i j + (if i = j then d-u else 0))
    (rel : d^2 + a*d = N*u + (d-u)) :
    ∃ k : ℕ, (2*(k : ℝ) - (N-1 : ℝ))^2 * (a^2+4*(d-u)) =
      ((N-1 : ℝ)*a-2*d)^2 := by
  let s := Real.sqrt (a^2+4*(d-u))
  have sp : 0 < s := Real.sqrt_pos.2 hs
  have ss : s^2 = a^2+4*(d-u) := Real.sq_sqrt hs.le
  let b := (2*d+a+s) / N
  have bn : b*N = 2*d+a+s := div_mul_cancel₀ _ hn.ne'
  have bb : b*(2*d+a-s) = 4*u := by
    apply mul_right_cancel₀ hn.ne'
    linear_combination (2*d+a-s)*bn + 4*rel - ss
  let C := fun i j => 2*A i j - b + (if i = j then a+s else 0)
  have col (j) : ∑ i, A i j = d := by rw [← row j]; exact sum_congr rfl fun i _ => sym i j
  have prod (i j k) : C i k * C k j =
      4*(A i k * A k j) - 2*b*A i k - 2*b*A k j + b^2 +
      (if i = k then (a+s)*C k j else 0) +
      (if k = j then (a+s)*(2*A i k - b) else 0) := by
    unfold C
    split_ifs <;> ring
  have mulC (i j) : ∑ k, C i k * C k j = (2*s) * C i j := by
    simp only [prod, sum_add_distrib, sum_sub_distrib, ← mul_sum, sq, col, row,
      sum_ite_eq, sum_ite_eq', mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    unfold C
    split
    · linear_combination b*bn - bb - ss
    · linear_combination b*bn - bb
  let P : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => (2*s)⁻¹*C i j
  have idem : IsIdempotentElem P.toLin' := by
    change P.toLin' ∘ₗ P.toLin' = _
    rw [← Matrix.toLin'_mul]
    congr 1
    ext i j
    simp only [Matrix.mul_apply, P, Matrix.of_apply, mul_mul_mul_comm (2*s)⁻¹ _ (2*s)⁻¹,
      ← mul_sum, mulC]
    have nz : 2*s ≠ 0 := by positivity
    rw [mul_assoc, inv_mul_cancel_left₀ nz]
  have tr := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr idem).trace
  rw [Matrix.trace_toLin'_eq] at tr
  let k := Module.finrank ℝ (LinearMap.range P.toLin')
  change P.trace = (k : ℝ) at tr
  simp only [Matrix.trace, Matrix.diag_apply, P, Matrix.of_apply, C, diag, mul_zero,
    if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at tr
  have tk : (2*(k : ℝ) - (N-1 : ℝ))*s = (N-1 : ℝ)*a-2*d := by
    rw [← mul_assoc, mul_comm (N : ℝ), mul_assoc] at tr
    have e := congrArg (fun x : ℝ => 2*s*x) tr
    rw [mul_inv_cancel_left₀ (by positivity : 2*s ≠ 0)] at e
    linear_combination -e - bn
  refine ⟨k, ?_⟩
  rw [← ss, ← mul_pow, tk]

private lemma nonregular (size : Orders m) (r : ℤ) (hr : r = -1 ∨ r = 1)
    (reg : ∀ i, G.x p i = r) : False := by
  have hq : G.Q p = vN := by
    have e (i : V) : G.x p i ^ 2 = 1 := by rw [reg]; rcases hr with h|h <;> rw [h] <;> decide
    simp [Q,e]
  have hw (i) : G.w i = 0 := row0 (s := univ) (f := G.w) (fun j _ => G.w_nonneg j)
    (show G.W = 0 by rw [G.totalW,hq]; ring) (mem_univ i)
  have he (i j) : G.E i j = 0 := row0 (s := univ) (f := G.E i) (fun k _ => G.E_nonneg i k)
    (hw i) (mem_univ j)
  let d := p + r
  let u := (m : ℤ) + 4 + 2*r
  let a := 5 + 2*r
  have sq (i j : V) : ∑ k, (G.A i k : ℝ) * G.A k j =
      (u : ℝ) - a*G.A i j + (if i = j then (d : ℝ)-u else 0) := by
    have h := G.A2_eq p i j
    rw [reg, reg, (G.params).1, (G.params).2.1, (G.params).2.2.1, he] at h
    have h' : G.A2 i j = u - a*G.A i j + (if i = j then d-u else 0) := by
      unfold d u a
      rw [h]; split <;> ring
    unfold A2 at h'
    exact_mod_cast h'
  have row (i : V) : ∑ j, (G.A i j : ℝ) = d := by
    have h : G.deg i = d := by rw [G.dx,reg]
    unfold deg at h
    exact_mod_cast h
  have num : 0 < (a : ℝ)^2 + 4*(d-u : ℝ) ∧ (d : ℝ)^2 + a*d =
      (↑(4*m+13) : ℝ)*u + (d-u : ℝ) := by
    unfold a d u
    rcases size with h|h|h|h|h|h|h <;> rcases hr with e|e <;> norm_num [h,e]
  obtain ⟨k,hk⟩ := multiplicity (fun i j => (G.A i j : ℝ)) d a u (by positivity)
    num.1 (by simp [G.loopless]) (by intros i j; rw [G.symm]) row sq num.2
  have z : (2*(k : ℤ)-(vN-1))^2 * (a^2+4*(d-u)) = ((vN-1)*a-2*d)^2 := by
    push_cast at hk
    exact_mod_cast hk
  unfold d u a at z
  rcases size with h|h|h|h|h|h|h <;> rcases hr with e|e <;> norm_num [h,e] at z <;> omega

-- In the irregular case the degrees on X and Y are p - 1 and p.
-- The weight z is half the deficit on X and half the excess over two on Y.
private def X := univ.filter fun i => G.x p i = -1
private def Y := G.Xᶜ
private def h : ℤ := G.X.card
private def countA (i : V) (s : Finset V) := ∑ j ∈ s, G.A i j
private def D (i : V) (s : Finset V) := ∑ j ∈ s, G.E i j
private def z (i : V) := G.w i / 2 - 1 - G.x p i
private def Z (i : V) := ∑ j, G.A i j * G.z j
private def massZ := ∑ i, G.z i

private lemma splitXY (f : V → ℤ) : (∑ i ∈ G.X, f i) + ∑ i ∈ G.Y, f i = ∑ i, f i :=
  sum_add_sum_compl G.X f

private lemma sizes : (G.Y.card : ℤ) = vN - G.h := by
  have := G.splitXY (fun _ => 1)
  simp [h] at *
  omega

private lemma n0 (i : V) (s : Finset V) : 0 ≤ G.countA i s := sum_nonneg fun j _ => G.a0 i j
private lemma d0 (i : V) (s : Finset V) : 0 ≤ G.D i s := sum_nonneg fun j _ => G.E_nonneg i j
private lemma dLe (i : V) {s : Finset V} {j : V} (hj : j ∈ s) : G.E i j ≤ G.D i s :=
  single_le_sum (f := G.E i) (fun k _ => G.E_nonneg i k) hj
private lemma dW (i : V) (s : Finset V) : G.D i s ≤ G.w i :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => G.E_nonneg i j)
private lemma nLe (i : V) (s : Finset V) : G.countA i s ≤ s.card := by
  have hb (j : V) (_ : j ∈ s) : G.A i j ≤ 1 := by rcases G.zero_one i j with a|a <;> omega
  simpa [countA] using sum_le_sum hb
private lemma nLt (i : V) {s : Finset V} (hi : i ∈ s) : G.countA i s < s.card := by
  have hb (j : V) (_ : j ∈ s) : G.A i j ≤ 1 := by rcases G.zero_one i j with a|a <;> omega
  simpa [countA] using sum_lt_sum hb ⟨i, hi, by rw [G.loopless]; decide⟩
private lemma xX {i : V} (hi : i ∈ G.X) : G.x p i = -1 := (mem_filter.mp hi).2
private lemma degX {i : V} (hi : i ∈ G.X) : G.deg i = p-1 := by
  have := G.xX hi; unfold x at *; omega
private lemma xy (i : V) : i ∈ G.X ∨ i ∈ G.Y := by simp [Y, or_not]
private lemma zw (i : V) : G.w i = 2 * G.z i + 2 + 2 * G.x p i := by
  have := G.evenW i
  unfold z; omega

private lemma xs (f : V → ℤ) (cx : ∀ i, G.x p i = -1 ∨ G.x p i = 0) :
    ∑ j, f j * G.x p j = -(∑ j ∈ G.X, f j) := by
  unfold X
  rw [sum_filter, ← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  rcases cx j with e|e <;> simp [e]

private structure Classes (G : BookGraph (4*m+13) m (m+6)) : Prop where
  even : Even m
  size : Orders m
  range : ∀ i, G.x p i = -1 ∨ G.x p i = 0
  nonreg : ∃ i, G.x p i = 0

namespace Classes
variable {G : BookGraph (4*m+13) m (m+6)} (C : Classes G)
include C

private lemma xY {i : V} (hi : i ∈ G.Y) : G.x p i = 0 :=
  (C.range i).resolve_left fun e => (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _, e⟩)
private lemma degY {i : V} (hi : i ∈ G.Y) : G.deg i = p := by
  have := C.xY hi; unfold x at *; omega
private lemma z0 (i : V) : 0 ≤ G.z i := by
  have := G.zw i
  rcases C.range i with e|e
  · have := G.w_nonneg i; omega
  · have := G.floorZ C.even i e; omega

private lemma TH : G.T p = -G.h := by simpa [T, h] using G.xs (fun _ => 1) C.range
private lemma QH : G.Q p = G.h := by
  have he (i : V) : G.x p i ^ 2 = -G.x p i := by rcases C.range i with e|e <;> rw [e] <;> decide
  unfold Q; simp_rw [he, sum_neg_distrib]; change -G.T p = _; rw [C.TH, neg_neg]

private lemma hRange : 1 ≤ G.h ∧ G.h < vN ∧ G.h % 2 = 1 := by
  obtain ⟨i, hi⟩ := C.nonreg
  have hy : i ∈ G.Y := mem_compl.mpr (fun e => by have := G.xX e; omega)
  have := card_pos.mpr (show G.Y.Nonempty from ⟨_, hy⟩)
  have := G.sizes
  have := G.oddT
  have := C.TH
  have : 0 ≤ G.h := Int.natCast_nonneg _
  omega

private lemma mass : 2 * G.massZ = vN - G.h := by
  have hw : G.W = ∑ i, (2 * G.z i + 2 + 2 * G.x p i) := sum_congr rfl fun i _ => G.zw i
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hw
  change G.W = 2 * G.massZ + ↑(4*m+13) * 2 + 2 * G.T p at hw
  rw [G.totalW, C.TH, C.QH] at hw
  omega

private lemma sX (i : V) : G.S p i = -G.countA i G.X := G.xs (G.A i) C.range

private lemma tx {i : V} (hi : i ∈ G.X) : 2 * G.countA i G.X = 2 * G.z i + G.h - 5 := by
  have hc := G.rowW i
  have hw := G.zw i
  rw [G.xX hi, C.sX, C.TH] at hc
  rw [G.xX hi] at hw
  linarith

private lemma ty {i : V} (hi : i ∈ G.Y) : 2 * G.countA i G.X = 2 * G.z i + G.h - 1 := by
  have hc := G.rowW i
  have hw := G.zw i
  rw [C.xY hi, C.sX, C.TH] at hc
  rw [C.xY hi] at hw
  linarith

private lemma balance (i : V) :
    4 * G.Z i + 4 * G.deg i + 4 * G.S p i =
    3*vN + 12 - vN * G.x p i - 9 * G.x p i ^ 2 - 2 * G.x p i ^ 3 -
    5 * G.h - 2 * G.S p i - (7 + 2 * G.x p i) * G.w i - 4 * G.D i G.X := by
  have hu : G.U p i = -G.S p i := by
    unfold U S; rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    rcases C.range j with e|e <;> rw [e] <;> ring
  have hr : G.R p i = -G.D i G.X := G.xs (G.E i) C.range
  have e (j : V) : G.A i j * G.w j =
      2 * (G.A i j * G.z j) + 2 * G.A i j + 2 * (G.A i j * G.x p j) := by rw [G.zw]; ring
  have hw := G.aw i
  simp only [e, sum_add_distrib, ← mul_sum, C.TH, C.QH, hu, hr] at hw
  change 2 * (2 * G.Z i + 2 * G.deg i + 2 * G.S p i) = _ at hw
  linarith

private lemma zx {i : V} (hi : i ∈ G.X) : G.massZ - G.z i - G.Z i = G.D i G.X := by
  have hb := C.balance i
  rw [G.degX hi, G.zw, G.xX hi, C.sX] at hb
  linarith [C.mass, C.tx hi]

private lemma zy {i : V} (hi : i ∈ G.Y) :
    2 * G.Z i = 2*(m : ℤ) + 7 - G.h - 4 * G.z i - 2 * G.D i G.X := by
  have hb := C.balance i
  rw [C.degY hi, G.zw, C.xY hi, C.sX] at hb
  linarith [C.ty hi]

end Classes

private lemma sumA (i : V) : G.countA i G.X + G.countA i G.Y = G.deg i := G.splitXY (G.A i)
private lemma wx {i : V} (hi : i ∈ G.X) : G.w i = 2 * G.z i := by
  rw [G.zw, G.xX hi]; ring

private lemma const_sum (s : Finset V) (b : ℤ) : ∑ _ ∈ s, b = (s.card : ℤ) * b := by simp

private lemma zlow (i : V) (b : ℤ) (lo : ∀ j ∈ G.X, b ≤ G.z j) :
    b * G.countA i G.X ≤ ∑ j ∈ G.X, G.A i j * G.z j := by
  unfold countA
  rw [mul_sum]
  exact sum_le_sum fun j hj => by rw [mul_comm b]; exact mul_le_mul_of_nonneg_left (lo j hj) (G.a0 i j)

namespace Classes
variable {G : BookGraph (4*m+13) m (m+6)} (C : Classes G)
include C

private lemma wy {i : V} (hi : i ∈ G.Y) : G.w i = 2 * G.z i + 2 := by rw [G.zw, C.xY hi]; ring

private lemma redZ {i j : V} (hi : i ∈ G.X) (hj : j ∈ G.Y) (a : G.A i j = 1) :
    1 ≤ G.z i + G.z j := by
  have b := G.redBound j i (by rw [G.symm, a]) (by rw [C.xY hj, G.xX hi]; decide)
  rw [C.xY hj, G.xX hi, C.wy hj, G.wx hi] at b
  linarith

private lemma xpos (i : V) (hi : i ∈ G.X) : 1 ≤ G.z i := by
  have txi := C.tx hi
  have := G.n0 i G.X
  have := C.z0 i
  by_contra! h
  have hi0 : G.z i = 0 := by omega
  have hi5 : 5 ≤ G.h := by omega
  have lo (j : V) (hj : j ∈ G.Y) : G.A i j ≤ G.z j := by
    have := C.z0 j
    rcases G.zero_one i j with a|a
    · omega
    · have := C.redZ hi hj a; omega
  have hy : G.massZ ≤ ∑ j ∈ G.Y, G.z j := by
    have hb : G.countA i G.Y ≤ ∑ j ∈ G.Y, G.z j := sum_le_sum lo
    have := G.sumA i
    have := G.degX hi
    have := C.mass
    omega
  have hzx : ∑ j ∈ G.X, G.z j = 0 := by
    have hsplit : (∑ j ∈ G.X, G.z j) + ∑ j ∈ G.Y, G.z j = G.massZ := G.splitXY G.z
    have := sum_nonneg (s := G.X) (fun j _ => C.z0 j)
    omega
  have y1 (j : V) (hj : j ∈ G.Y) : (1 : ℤ) ≤ G.z j := by
    by_contra! he
    have h0 : G.countA j G.X = 0 := by
      apply sum_eq_zero
      intro k hk
      have := row0 (f := G.z) (fun l _ => C.z0 l) hzx hk
      rcases G.zero_one j k with a|a
      · exact a
      · have := C.redZ hk hj (by rw [G.symm, a]); omega
    have := C.ty hj
    have := C.z0 j
    omega
  have hs := sum_le_sum y1
  rw [const_sum, G.sizes] at hs
  have hsplit : (∑ j ∈ G.X, G.z j) + ∑ j ∈ G.Y, G.z j = G.massZ := G.splitXY G.z
  have := C.mass
  have := C.hRange
  omega

private lemma zlower (i : V) (b : ℤ) (lo : ∀ j ∈ G.X, b ≤ G.z j) : b * G.countA i G.X ≤ G.Z i := by
  unfold Z
  rw [← G.splitXY]
  exact (G.zlow i b lo).trans (le_add_of_nonneg_right
    (sum_nonneg fun j _ => mul_nonneg (G.a0 i j) (C.z0 j)))

private lemma miss (i : V) {b : ℤ} (lo : ∀ j ∈ G.X, b ≤ G.z j)
    (hi : i ∈ G.X) :
    b*(G.h - 1 - G.countA i G.X) + (∑ j ∈ G.Y, (1-G.A i j)*G.z j) ≤ G.D i G.X := by
  have pt (j : V) (hj : j ∈ G.X) :
      b - b*G.A i j + (if i = j then G.z i - b else 0) ≤ G.z j - G.A i j * G.z j := by
    by_cases h : i = j
    · subst j; simp [G.loopless]
    rcases G.zero_one i j with a|a <;> simp [h, a, lo j hj]
  have hs := sum_le_sum pt
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq, hi, if_true, const_sum] at hs
  have hz := C.zx hi
  unfold massZ Z at hz
  rw [← G.splitXY, ← G.splitXY (fun j => G.A i j * G.z j)] at hz
  simp only [sub_mul, one_mul, sum_sub_distrib, h, countA]
  linarith only [hs,hz]

private lemma nonnegMiss (i j : V) : 0 ≤ (1-G.A i j)*G.z j :=
  mul_nonneg (by rcases G.zero_one i j with e|e <;> omega) (C.z0 j)

private lemma lowerX (i : V) (hi : i ∈ G.X) : G.h - 1 ≤ 2*G.z i := by
  obtain ⟨j,hj,lo⟩ := exists_min_image G.X G.z ⟨i,hi⟩
  have a := C.miss j lo hj
  have b := sum_nonneg (s := G.Y) (fun k _ => C.nonnegMiss j k)
  have c := G.dW j G.X
  rw [G.wx hj] at c
  have e : G.h - 1 - G.countA j G.X ≤ 2 := by
    by_contra! e
    nlinarith only [a,b,c,mul_pos (show 0 < G.z j from C.xpos j hj) (sub_pos.mpr e)]
  have := C.tx hj
  have := lo i hi
  omega

private lemma upperX (i : V) (hi : i ∈ G.X) : 2*G.z i ≤ G.h + 3 := by
  have h : G.countA i G.X < G.h := G.nLt i hi
  have := C.tx hi
  omega

private lemma upperY {i : V} (hi : i ∈ G.Y) (b : ℤ) (lo : ∀ j ∈ G.X, b ≤ G.z j) :
    b*(2*G.z i + G.h - 1) + 4*G.z i + 2*G.D i G.X ≤ 2*(m : ℤ)+7-G.h := by
  rw [← C.ty hi]
  linarith only [C.zlower i b lo,C.zy hi]

private lemma small : G.h = 3 ∨ G.h = 5 ∨ G.h = 7 ∨ G.h = 9 ∨ G.h = 11 := by
  have hr := C.hRange
  have lb := C.size
  unfold Orders at lb
  by_cases h : G.h = 1
  · exact (even_gap6_a1_impossible C.even (by omega) G C.range
      (show G.X.card = 1 by unfold BookGraph.h at h; omega)).elim
  have hh : G.h^2 ≤ vN := by
    have e := sum_le_sum (s := G.X) (fun i hi => C.lowerX i hi)
    rw [const_sum,← mul_sum] at e
    change G.h*(G.h-1) ≤ _ at e
    have hs : (∑ i ∈ G.X, G.z i) + ∑ j ∈ G.Y, G.z j = G.massZ := G.splitXY G.z
    nlinarith only [e,hs,C.mass,sum_nonneg (s := G.Y) (fun i _ => C.z0 i)]
  have : G.h ≤ 11 := by by_contra! h; nlinarith [show m ≤ 30 by omega]
  omega

omit C in
private lemma pairX {i j : V} (hi : i ∈ G.X) (hj : j ∈ G.X) (ne : i ≠ j) :
    G.A2 i j = (m : ℤ)+2 - 3*G.A i j - G.E i j := by
  rw [G.A2_eq p, G.xX hi, G.xX hj, (G.params).1, (G.params).2.1, if_neg ne]
  ring

private lemma pairY {i j : V} (hi : i ∈ G.X) (hj : j ∈ G.Y) :
    G.A2 i j = (m : ℤ)+3 - 4*G.A i j - G.E i j := by
  have ne : i ≠ j := fun e => (mem_compl.mp hj) (e ▸ hi)
  rw [G.A2_eq p, G.xX hi, C.xY hj, (G.params).1, (G.params).2.1, if_neg ne]
  ring

private lemma comm {i j : V} (hi : i ∈ G.X) (hj : j ∈ G.Y) :
    ∑ k, G.A i k * G.E j k = (∑ k, G.E i k * G.A j k) +
      G.z j - G.z i + 3*G.A i j + G.E i j := by
  have h := G.commutator_eq p i j
  rw [sum_sub_distrib, G.xX hi, C.xY hj, C.sX, C.sX, C.pairY hi hj, (G.params).2.2.1] at h
  simp_rw [fun k => G.E_symm k j, fun k => G.symm k j] at h
  rw [G.symm j i, G.E_symm j i] at h
  linarith only [h, C.tx hi, C.ty hj]

omit C in
private lemma sumZ :
    (∑ i ∈ G.X, G.z i) + ∑ i ∈ G.Y, G.z i = G.massZ := G.splitXY G.z

end Classes

private lemma a1 (i j : V) : G.A i j ≤ 1 := by rcases G.zero_one i j with h|h <;> omega

private lemma tightX {i : V} (hi : i ∈ G.X) (h : G.countA i G.X + 1 = G.h)
    {j : V} (hj : j ∈ G.X) (ne : i ≠ j) : G.A i j = 1 := by
  have a (k : V) (_ : k ∈ G.X) : G.A i k + (if i = k then 1 else 0) ≤ 1 := by
    by_cases e : i = k
    · subst k; simp [G.loopless]
    simpa [e] using G.a1 i k
  have hs : ∑ _ ∈ G.X, (1 : ℤ) ≤ ∑ k ∈ G.X, (G.A i k + if i = k then 1 else 0) := by
    rw [sum_add_distrib, sum_ite_eq, if_pos hi, const_sum,mul_one]
    exact h.ge
  simpa [ne] using eqrow a hs hj

private lemma A2split (i j : V) :
    (∑ k ∈ G.X, G.A i k * G.A j k) + (∑ k ∈ G.Y, G.A i k * G.A j k) = G.A2 i j := by
  rw [G.splitXY]
  exact sum_congr rfl fun k _ => by rw [G.symm j k]

private lemma commonUpper (i j : V) (s : Finset V) :
    (∑ k ∈ s, G.A i k * G.A j k) ≤ G.countA i s - (if j ∈ s then G.A i j else 0) := by
  have pt (k : V) (_ : k ∈ s) :
      G.A i k * G.A j k ≤ G.A i k - (if j = k then G.A i j else 0) := by
    by_cases e : j = k
    · subst k; simp [G.loopless]
    rw [if_neg e,sub_zero]
    exact mul_le_of_le_one_right (G.a0 i k) (G.a1 j k)
  simpa only [countA,sum_sub_distrib,sum_ite_eq] using sum_le_sum pt

-- Bordering the signed adjacency matrix removes the constant term in its square.
private def B : Option V → Option V → ℤ
  | none, none => -2
  | none, some _ | some _, none => 1
  | some i, some j => 2*G.A i j - 1 + if i = j then 5+2*G.x p i else 0

private def K : Option V → Option V → ℤ
  | none, none => 3
  | none, some i | some i, none => -G.x p i
  | some i, some j => G.E i j - if i = j then 3*G.x p i else 0

private lemma symB (i j) : G.B i j = G.B j i := by
  cases i <;> cases j <;> simp only [B]
  rw [G.symm]; split_ifs <;> simp_all
private lemma symK (i j) : G.K i j = G.K j i := by
  cases i <;> cases j <;> simp only [K]
  rw [G.E_symm]; split_ifs <;> simp_all

private lemma border (i : V) :
    ∑ k, G.B (some i) k * G.B k none = -4*G.K (some i) none := by
  rw [Fintype.sum_option]
  simp only [B,K,mul_one,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq,mem_univ,
    if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  change _ + (2*G.deg i - _ + _) = _
  rw [G.dx]
  push_cast; ring

namespace Classes
variable {G : BookGraph (4*m+13) m (m+6)} (C : Classes G)
include C

private lemma squareB (i j) :
    ∑ k, G.B i k * G.B k j = (if i = j then vN+16 else 0) - 4*G.K i j := by
  cases i with
  | none =>
    cases j with
    | none => simp [Fintype.sum_option,B,K]; ring
    | some j =>
      simp only [reduceCtorEq,if_false,zero_sub,← neg_mul]
      rw [G.symK,← G.border]
      exact sum_congr rfl fun k _ => by rw [G.symB none k,G.symB k (some j),mul_comm]
  | some i =>
    cases j with
    | none => simpa using G.border i
    | some j =>
      let a := fun k => 5+2*G.x p k
      have prod (k : V) : G.B (some i) (some k) * G.B (some k) (some j) =
          4*(G.A i k*G.A k j)-2*G.A i k-2*G.A k j+1 +
          (if i = k then a i * G.B (some k) (some j) else 0) +
          (if k = j then (2*G.A i k-1)*a j else 0) := by
        simp only [B,a]
        split_ifs <;> subst_vars <;> ring
      have col : ∑ k, G.A k j = G.deg j := sum_congr rfl fun k _ => G.symm k j
      rw [Fintype.sum_option]
      simp only [prod,sum_add_distrib,sum_sub_distrib,← mul_sum,col,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul,sum_ite_eq,sum_ite_eq',mem_univ,if_true,Option.some.injEq]
      change _ + (4*G.A2 i j - 2*G.deg i - _ + _ + _ + _) = _
      rw [G.A2_eq p,(G.params).1,(G.params).2.1,(G.params).2.2.1,G.dx,G.dx]
      simp only [B,K,a]
      push_cast
      by_cases e : i = j
      · subst j
        rcases C.range i with u|u <;> simp [G.loopless,u] <;> ring
      simp only [if_neg e]; ring

private lemma nonnegK (i j) : 0 ≤ G.K i j := by
  cases i <;> cases j <;> simp only [K]
  · decide
  · rename_i i; have := C.range i; omega
  · rename_i i; have := C.range i; omega
  rename_i i j
  have := G.E_nonneg i j
  have := C.range i
  split <;> omega


omit C in
private lemma krow (i : V) : ∑ j, G.K (some i) j = G.w i - 4*G.x p i := by
  simp [Fintype.sum_option,K,sum_sub_distrib,w]; ring

private lemma kbase : ∑ j, G.K none j = 3+G.h := by
  rw [Fintype.sum_option]
  simp only [K,sum_neg_distrib]
  change 3 + -G.T p = _
  rw [C.TH]; ring

private lemma traceB : ∑ i, G.B i i = 4*vN - 2*G.h - 2 := by
  rw [Fintype.sum_option]
  simp only [B,G.loopless,if_true,sum_add_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have t := C.TH
  unfold T at t
  omega

end Classes

private def red (i : V) := ∑ j, G.A i j * G.E i j
private def sqE (i : V) := ∑ j, G.E i j ^ 2
private def xMass := ∑ i ∈ G.X, G.z i
private def yMass := ∑ i ∈ G.Y, G.z i
private def xRed := ∑ i ∈ G.X, G.red i
private def xSquare := ∑ i ∈ G.X, G.sqE i
private def ySquare := ∑ i ∈ G.Y, G.sqE i
private def moment := ∑ i, ∑ j, G.B i j*G.K i j
private def energy := ∑ i, (5*(∑ j, G.K i j^2) - ∑ j, ∑ k, G.K i j*G.B j k*G.K i k)

private lemma erange (i : V) : 0 ≤ G.red i ∧ G.red i ≤ G.w i := by
  exact ⟨sum_nonneg fun j _ => mul_nonneg (G.a0 i j) (G.E_nonneg i j),
    sum_le_sum fun j _ => mul_le_of_le_one_left (G.E_nonneg i j) (G.a1 i j)⟩

private lemma splitE (i j : V) :
    G.A i j * G.E i j ≤ G.red i ∧ (1-G.A i j)*G.E i j ≤ G.w i-G.red i := by
  have b := single_le_sum (s := univ) (f := fun k => (1-G.A i k)*G.E i k)
    (fun k _ => mul_nonneg (sub_nonneg.mpr (G.a1 i k)) (G.E_nonneg i k)) (mem_univ j)
  simp only [sub_mul,one_mul,sum_sub_distrib] at b
  exact ⟨single_le_sum (f := fun k => G.A i k*G.E i k)
    (fun k _ => mul_nonneg (G.a0 i k) (G.E_nonneg i k)) (mem_univ j), by
      simpa only [w,red,sub_mul,one_mul] using b⟩

private lemma squareE (i : V) : G.sqE i ≤ G.red i ^ 2 + (G.w i-G.red i)^2 := by
  have pt (j : V) (_ : j ∈ univ) : G.E i j ^ 2 ≤ G.red i * (G.A i j * G.E i j) +
      (G.w i-G.red i)*(G.E i j - G.A i j*G.E i j) := by
    obtain ⟨a,b⟩ := G.splitE i j
    rcases G.zero_one i j with u|u <;> rw [u] at a b ⊢ <;>
      linarith only [mul_le_mul_of_nonneg_right a (G.E_nonneg i j),
        mul_le_mul_of_nonneg_right b (G.E_nonneg i j)]
  have r := sum_le_sum pt
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib] at r
  simpa only [sqE,red,w,pow_two] using r

namespace Classes
variable {G : BookGraph (4*m+13) m (m+6)} (C : Classes G)
include C

private lemma yRed {i : V} (hi : i ∈ G.Y) : 1 ≤ G.red i ∧ G.red i ≤ G.w i-1 := by
  have h : G.red i % 2 = 1 :=
    Int.odd_iff.mp (red_odd C.even G i (Int.odd_iff.mpr (by rw [C.degY hi]; omega)))
  have := G.erange i
  have := G.evenW i
  omega

private lemma redBounds :
    0 ≤ G.xRed ∧ 8*G.h-6+2*G.xRed-(vN-G.h) ≤ G.moment ∧
    G.moment ≤ 8*G.h-6+(vN-G.h) := by
  have rr : G.moment = 8*G.h-6 + 2*(∑ i, G.red i) - G.W := by
    have pt (i j : V) : G.B (some i) (some j)*G.K (some i) (some j) =
        2*(G.A i j*G.E i j) - G.E i j - if i = j then 6*G.x p i else 0 := by
      by_cases e : i = j
      · subst j; rcases C.range i with u|u <;> simp [B,K,G.loopless,G.ed,u]
      simp only [B,K,if_neg e]; ring
    unfold moment
    rw [Fintype.sum_option]
    simp only [Fintype.sum_option,pt,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_ite_eq,
      mem_univ,if_true]
    simp only [B,K,one_mul,sum_neg_distrib]
    change -2*3 + -G.T p + (-G.T p + (2*(∑ i, G.red i)-G.W - 6*G.T p)) = _
    rw [C.TH]; ring
  have low := sum_le_sum (s := G.Y) (fun i hi => (C.yRed hi).1)
  have up := sum_le_sum (s := G.Y) (fun i hi => (C.yRed hi).2)
  rw [const_sum,G.sizes] at low
  rw [sum_sub_distrib,const_sum,G.sizes] at up
  have ex := sum_le_sum (s := G.X) (fun i _ => (G.erange i).2)
  have w : (∑ i ∈ G.X, G.w i) + ∑ i ∈ G.Y, G.w i = G.W := G.splitXY G.w
  rw [← G.splitXY, G.totalW,C.QH] at rr
  rw [G.totalW,C.QH] at w
  unfold xRed
  exact ⟨sum_nonneg fun i _ => (G.erange i).1,by omega,by omega⟩

private lemma normK : ∑ i, ∑ j, G.K i j ^ 2 = 9+11*G.h+G.xSquare+G.ySquare := by
  have pt (i j : V) : G.K (some i) (some j)^2 =
      G.E i j ^ 2 + if i = j then 9*G.x p i ^ 2 else 0 := by
    by_cases e : i = j
    · subst j; simp [K,G.ed]; ring
    simp [K,e]
  rw [Fintype.sum_option]
  simp only [Fintype.sum_option,pt,sum_add_distrib,sum_ite_eq,mem_univ,if_true,← mul_sum]
  simp only [K,neg_sq]
  change 3^2 + G.Q p + (G.Q p + ((∑ i, G.sqE i)+9*G.Q p)) = _
  rw [C.QH,← G.splitXY]
  unfold xSquare ySquare
  ring

private lemma sqBounds (a b : ℤ) (ha : G.h+3 ≤ 2*a) (hb : ∀ i ∈ G.Y, G.z i ≤ b) :
    G.xSquare ≤ (4*a)*G.xMass ∧ G.ySquare ≤ 2*(vN-G.h)+(4*b+4)*G.yMass := by
  have xa (i : V) (hi : i ∈ G.X) : G.sqE i ≤ (4*a)*G.z i := by
    have h := G.squareE i
    have r := G.erange i
    rw [G.wx hi] at h r
    have := C.upperX i hi
    nlinarith only [h,mul_nonneg r.1 (sub_nonneg.mpr r.2),
      mul_le_mul_of_nonneg_right (show G.z i ≤ a by omega) (C.z0 i)]
  have ya (i : V) (hi : i ∈ G.Y) : G.sqE i ≤ 2+(4*b+4)*G.z i := by
    have h := G.squareE i
    have r := C.yRed hi
    rw [C.wy hi] at h r
    nlinarith only [h,mul_nonneg (sub_nonneg.mpr r.1) (sub_nonneg.mpr r.2),
      mul_le_mul_of_nonneg_right (hb i hi) (C.z0 i)]
  have x := sum_le_sum xa
  have y := sum_le_sum ya
  rw [← mul_sum] at x
  rw [sum_add_distrib,const_sum,G.sizes,← mul_sum,mul_comm _ (2 : ℤ)] at y
  exact ⟨x,y⟩

end Classes


-- A cubic approximation to the sign on two intervals away from zero.
private lemma signError (s x k : ℝ) (sl : 251/25 ≤ s) (su : s ≤ 11)
    (xl : 45 ≤ x^2) (xu : x^2 ≤ 150) (hk : 4*k = s^2 - x^2) :
    let e := s^3 * (if 0 ≤ x then 1 else -1) - s^2*x - 2*x*k;
    18*k^2-67*(5*k^2-x*k^2) ≤ 1000*e ∧ 1000*e ≤ 765*k^2 := by
  have approx (y : ℝ) (yl : 67/10 ≤ y) (yu : y ≤ 49/4) (eq : 4*k = s^2 - y^2) :
      505*k^2 ≤ 1000*(s^3-s^2*y-2*y*k) ∧ 1000*(s^3-s^2*y-2*y*k) ≤ 765*k^2 := by
    have d : 1000*(s^3-s^2*y-2*y*k) = 500*(s-y)^2*(y+2*s) := by
      linear_combination -500*y*eq
    have q : 16*k^2 = (s-y)^2*(s+y)^2 := by
      linear_combination (4*k+s^2-y^2)*eq
    have a : 505*(s+y)^2 ≤ 8000*(y+2*s) := by
      nlinarith only [yu,su,yl,sl,mul_nonneg (show 0 ≤ 11+49/4-(s+y) by linarith)
        (show 0 ≤ (s+y)-(251/25+67/10) by linarith)]
    have b : 8000*(y+2*s) ≤ 765*(s+y)^2 := by
      nlinarith only [yl,sl,sq_nonneg (s+y-(251/25+67/10))]
    rw [d]
    constructor <;> linarith only [q,mul_le_mul_of_nonneg_left a (sq_nonneg (s-y)),
      mul_le_mul_of_nonneg_left b (sq_nonneg (s-y))]
  dsimp only
  split
  · have l : 67/10 ≤ x := by nlinarith
    have u : x ≤ 49/4 := by nlinarith
    obtain ⟨a,b⟩ := approx x l u hk
    constructor <;> nlinarith only [a,b,mul_le_mul_of_nonneg_right u (sq_nonneg k),sq_nonneg k]
  · have l : 67/10 ≤ -x := by nlinarith
    have u : -x ≤ 49/4 := by nlinarith
    obtain ⟨a,b⟩ := approx (-x) l u (by nlinarith)
    constructor <;> nlinarith only [a,b,mul_le_mul_of_nonneg_right l (sq_nonneg k),sq_nonneg k]

-- A cubic approximation to the sign on two intervals away from zero.
private lemma wideError (s x k : ℝ) (sl : 59/5 ≤ s) (su : s ≤ 12)
    (xl : 77 ≤ x^2) (xu : x^2 ≤ 181) (hk : 4*k = s^2 - x^2) :
    let e := s^3 * (if 0 ≤ x then 1 else -1) - s^2*x - 2*x*k;
    (-120)*k^2-67*(5*k^2-x*k^2) ≤ 1000*e ∧ 1000*e ≤ 630*k^2 := by
  have approx (y : ℝ) (yl : 35/4 ≤ y) (yu : y ≤ 27/2) (eq : 4*k = s^2 - y^2) :
      460*k^2 ≤ 1000*(s^3-s^2*y-2*y*k) ∧ 1000*(s^3-s^2*y-2*y*k) ≤ 630*k^2 := by
    have d : 1000*(s^3-s^2*y-2*y*k) = 500*(s-y)^2*(y+2*s) := by
      linear_combination -500*y*eq
    have q : 16*k^2 = (s-y)^2*(s+y)^2 := by
      linear_combination (4*k+s^2-y^2)*eq
    have a : 460*(s+y)^2 ≤ 8000*(y+2*s) := by
      nlinarith only [yu,su,yl,sl,mul_nonneg (show 0 ≤ 12+27/2-(s+y) by linarith)
        (show 0 ≤ (s+y)-(59/5+35/4) by linarith)]
    have b : 8000*(y+2*s) ≤ 630*(s+y)^2 := by
      nlinarith only [yl,sl,sq_nonneg (s+y-(59/5+35/4))]
    rw [d]
    constructor <;> linarith only [q,mul_le_mul_of_nonneg_left a (sq_nonneg (s-y)),
      mul_le_mul_of_nonneg_left b (sq_nonneg (s-y))]
  dsimp only
  split
  · have l : 35/4 ≤ x := by nlinarith
    have u : x ≤ 27/2 := by nlinarith
    obtain ⟨a,b⟩ := approx x l u hk
    constructor <;> nlinarith only [a,b,mul_le_mul_of_nonneg_right u (sq_nonneg k),sq_nonneg k]
  · have l : 35/4 ≤ -x := by nlinarith
    have u : -x ≤ 27/2 := by nlinarith
    obtain ⟨a,b⟩ := approx (-x) l u (by nlinarith)
    constructor <;> nlinarith only [a,b,mul_le_mul_of_nonneg_right l (sq_nonneg k),sq_nonneg k]

private lemma outerError (s x k : ℝ) (sl : 11 ≤ s) (su : s ≤ 49/4)
    (xl : 61 ≤ x^2) (xu : x^2 ≤ 189) (hk : 4*k = s^2 - x^2) :
    let e := s^3 * (if 0 ≤ x then 1 else -1) - s^2*x - 2*x*k;
    (-35)*k^2-51*(5*k^2-x*k^2) ≤ 1000*e ∧ 1000*e ≤ 680*k^2 := by
  have approx (y : ℝ) (yl : 39/5 ≤ y) (yu : y ≤ 14) (eq : 4*k = s^2 - y^2) :
      440*k^2 ≤ 1000*(s^3-s^2*y-2*y*k) ∧ 1000*(s^3-s^2*y-2*y*k) ≤ 680*k^2 := by
    have d : 1000*(s^3-s^2*y-2*y*k) = 500*(s-y)^2*(y+2*s) := by
      linear_combination -500*y*eq
    have q : 16*k^2 = (s-y)^2*(s+y)^2 := by
      linear_combination (4*k+s^2-y^2)*eq
    have a : 440*(s+y)^2 ≤ 8000*(y+2*s) := by
      nlinarith only [yu,su,yl,sl,mul_nonneg (show 0 ≤ 49/4+14-(s+y) by linarith)
        (show 0 ≤ (s+y)-(11+39/5) by linarith)]
    have b : 8000*(y+2*s) ≤ 680*(s+y)^2 := by
      nlinarith only [yl,sl,sq_nonneg (s+y-(11+39/5))]
    rw [d]
    constructor <;> linarith only [q,mul_le_mul_of_nonneg_left a (sq_nonneg (s-y)),
      mul_le_mul_of_nonneg_left b (sq_nonneg (s-y))]
  dsimp only
  split
  · have l : 39/5 ≤ x := by nlinarith
    have u : x ≤ 14 := by nlinarith
    obtain ⟨a,b⟩ := approx x l u hk
    constructor <;> nlinarith only [a,b,mul_le_mul_of_nonneg_right u (sq_nonneg k),sq_nonneg k]
  · have l : 39/5 ≤ -x := by nlinarith
    have u : -x ≤ 14 := by nlinarith
    obtain ⟨a,b⟩ := approx (-x) l u (by nlinarith)
    constructor <;> nlinarith only [a,b,mul_le_mul_of_nonneg_right l (sq_nonneg k),sq_nonneg k]

-- When B² = s²I - 4K, a B-eigenvalue x has K-eigenvalue (s²-x²)/4.
-- Summing the approximation over an even number of eigenvalues gives
-- an even signed multiplicity, with errors bounded by traces of K² and BK².
open Matrix in
private lemma spectralBound {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B K : Matrix ι ι ℝ) (s loSq hiSq gain cap slope : ℝ)
    (approx : ∀ x k : ℝ, loSq ≤ x^2 → x^2 ≤ hiSq → 4*k = s^2 - x^2 →
      let e := s^3 * (if 0 ≤ x then 1 else -1) - s^2*x - 2*x*k
      gain*k^2-slope*(5*k^2-x*k^2) ≤ 1000*e ∧ 1000*e ≤ cap*k^2)
    (sym : B.IsHermitian) (sq : ∀ i j, (B*B) i j = (if i = j then s^2 else 0) - 4*K i j)
    (off : ∀ i j, i ≠ j → 0 ≤ K i j)
    (lo : ∀ i, loSq ≤ s^2 - 4*(∑ j, K i j))
    (hi : ∀ i, s^2 + 4*((∑ j, K i j)-2*K i i) ≤ hiSq)
    (even : Even (Fintype.card ι)) :
    ∃ n : ℤ, let e := s^3*(2*(n : ℝ)) - s^2*B.trace - 2*(B*K).trace;
             gain*(K*K).trace-slope*(5*(K*K).trace-(B*(K*K)).trace) ≤ 1000*e ∧ 1000*e ≤ cap*(K*K).trace := by
  let l := sym.eigenvalues
  let k := fun i => (s^2-l i^2)/4
  let U := (sym.eigenvectorUnitary : Matrix ι ι ℝ)
  have bu (i j) : (B*U) i j = U i j * l j := by
    have e := congrFun (sym.mulVec_eigenvectorBasis j) i
    simpa [U,l,Matrix.mul_apply,Matrix.mulVec,dotProduct,mul_comm] using e
  have ku (i j) : (K*U) i j = U i j * k j := by
    have e : ((B*B)*U) i j = U i j * l j ^ 2 := by
      rw [Matrix.mul_assoc,Matrix.mul_apply]
      simp_rw [bu,← mul_assoc,← sum_mul]
      change (B*U) i j * l j = _
      rw [bu]; ring
    rw [Matrix.mul_apply] at e
    simp only [sq,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,
      mul_assoc,← mul_sum] at e
    rw [Matrix.mul_apply]
    dsimp [k]
    linarith only [e]
  have range (j) : loSq ≤ l j ^ 2 ∧ l j ^ 2 ≤ hiSq := by
    obtain ⟨i,_,mx⟩ := exists_max_image univ (fun i => |U i j|) univ_nonempty
    have pos : 0 < |U i j| := by
      by_contra! h
      have nz := (WithLp.ofLp_eq_zero 2).ne.mpr (sym.eigenvectorBasis.orthonormal.ne_zero j)
      apply nz
      funext a
      change U a j = 0
      exact abs_nonpos_iff.mp ((mx a (mem_univ _)).trans h)
    have pt (a) (_ : a ∈ univ) :
        |K i a * U a j - (if i = a then K i i * U i j else 0)| ≤
        (K i a - (if i = a then K i i else 0)) * |U i j| := by
      by_cases e : i = a
      · subst a; simp
      simp only [if_neg e,sub_zero,abs_mul,abs_of_nonneg (off i a e)]
      exact mul_le_mul_of_nonneg_left (mx a (mem_univ _)) (off i a e)
    have b := (abs_sum_le_sum_abs _ _).trans (sum_le_sum pt)
    rw [sum_sub_distrib,sum_ite_eq,if_pos (mem_univ i),← sum_mul,sum_sub_distrib,
      sum_ite_eq,if_pos (mem_univ i)] at b
    change |(K*U) i j - _| ≤ _ at b
    rw [ku,mul_comm (K i i),← mul_sub,abs_mul,mul_comm |U i j|] at b
    have r := abs_le.mp (le_of_mul_le_mul_right b pos)
    dsimp [k] at r
    constructor <;> linarith only [r.1,r.2,lo i,hi i]
  have tr (M : Matrix ι ι ℝ) (f : ι → ℝ) (e : ∀ i j, (M*U) i j = U i j*f j) :
      M.trace = ∑ j, f j := by
    have u : star U * U = 1 := Unitary.coe_star_mul_self _
    have v : U * star U = 1 := Unitary.coe_mul_star_self _
    have a : M*U = U*diagonal f := by ext i j; rw [e,mul_diagonal]
    calc
      M.trace = (star U * (M*U)).trace := by rw [trace_mul_cycle',← Matrix.mul_assoc,v,Matrix.one_mul]
      _ = _ := by rw [a,← Matrix.mul_assoc,u,Matrix.one_mul,trace_diagonal]
  have prod (M L : Matrix ι ι ℝ) (f g : ι → ℝ)
      (e : ∀ i j, (M*U) i j = U i j*f j) (d : ∀ i j, (L*U) i j = U i j*g j) (i j) :
      (M*L*U) i j = U i j*(f j*g j) := by
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp_rw [d,← mul_assoc,← sum_mul]
    change (M*U) i j * g j = _
    rw [e]
  have kk (i j) : (K*K*U) i j = U i j*k j^2 := by rw [prod K K k k ku ku, pow_two]
  let f := fun j => if 0 ≤ l j then (1 : ℝ) else -1
  obtain ⟨r,rr⟩ := even
  let a := fun j => if 0 ≤ l j then (1 : ℤ) else 0
  have cnt : 2*((((∑ j, a j) - (r : ℤ)) : ℤ) : ℝ) = ∑ j, f j := by
    have e (j) : f j = 2*(a j : ℝ)-1 := by unfold f a; split <;> norm_num
    simp only [e,sum_sub_distrib,← mul_sum,sum_const,card_univ,rr,nsmul_eq_mul]
    push_cast; ring
  refine ⟨(∑ j, a j) - r, ?_⟩
  dsimp only
  rw [cnt,tr B l bu,tr (B*K) (fun j => l j*k j) (prod B K l k bu ku), tr (K*K) (fun j => k j^2) kk,
    tr (B*(K*K)) (fun j => l j*k j^2) (prod B (K*K) l (fun j => k j^2) bu kk)]
  have err (j) := approx (l j) (k j) (range j).1 (range j).2 (by unfold k; ring)
  have lower := sum_le_sum (s := univ) (fun j _ => (err j).1)
  have q := sum_le_sum (s := univ) (fun j _ => (err j).2)
  simp only [sum_sub_distrib,mul_assoc (2 : ℝ),← mul_sum] at lower q
  exact ⟨lower,q⟩

private lemma intSpectrum {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B K : ι → ι → ℤ) (S loSq hiSq gain cap slope : ℤ)
    (regime : (101 ≤ S ∧ S ≤ 117 ∧ loSq = 45 ∧ hiSq = 150 ∧ gain = 18 ∧ cap = 765 ∧ slope = 67) ∨
      (S = 141 ∧ loSq = 77 ∧ hiSq = 181 ∧ gain = -120 ∧ cap = 630 ∧ slope = 67) ∨
      (125 ≤ S ∧ S ≤ 149 ∧ loSq = 61 ∧ hiSq = 189 ∧ gain = -35 ∧ cap = 680 ∧ slope = 51))
    (sym : ∀ i j, B i j = B j i) (ks : ∀ i j, K i j = K j i)
    (sq : ∀ i j, ∑ k, B i k * B k j = (if i = j then S else 0) - 4*K i j)
    (nn : ∀ i j, 0 ≤ K i j)
    (bounds : ∀ i, loSq ≤ S - 4*(∑ j, K i j) ∧ S + 4*((∑ j, K i j)-2*K i i) ≤ hiSq)
    (even : Even (Fintype.card ι)) (T R Q L : ℤ)
    (t : ∑ i, B i i = T) (r : ∑ i, ∑ j, B i j*K i j = R)
    (q : ∑ i, ∑ j, K i j ^ 2 = Q)
    (l : ∑ i, (5*(∑ j, K i j^2) - ∑ j, ∑ k, K i j * B j k * K i k) ≤ L) :
    ∃ n : ℤ, let e := Real.sqrt S*(2*(n : ℝ))*S - (S*T+2*R : ℤ);
      (gain : ℝ)*(Q : ℝ)-slope*(L : ℝ) ≤ 1000*e ∧ 1000*e ≤ (cap : ℝ)*(Q : ℝ) := by
  let s := Real.sqrt S
  have sp : 0 ≤ s := Real.sqrt_nonneg _
  have ss : s^2 = (S : ℝ) := Real.sq_sqrt (by exact_mod_cast (show 0 ≤ S by omega))
  let A : Matrix ι ι ℝ := Matrix.of fun i j => B i j
  let D : Matrix ι ι ℝ := Matrix.of fun i j => K i j
  have h : A.IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply,A,sym j i]
  have eq (i j) : (A*A) i j = (if i = j then s^2 else 0) - 4*D i j := by
    simp only [Matrix.mul_apply,A,D,Matrix.of_apply,ss]
    by_cases a : i = j <;> have v := sq i j <;> simp only [a,↓reduceIte] at v ⊢ <;> exact_mod_cast v
  have lo (i) : (loSq : ℝ) ≤ s^2 - 4*(∑ j, D i j) := by
    simp only [D,Matrix.of_apply,ss]
    exact_mod_cast (bounds i).1
  have hi (i) : s^2 + 4*((∑ j, D i j)-2*D i i) ≤ hiSq := by
    simp only [D,Matrix.of_apply,ss]
    exact_mod_cast (bounds i).2
  have approx (x k : ℝ) (xl : (loSq : ℝ) ≤ x^2) (xu : x^2 ≤ (hiSq : ℝ))
      (eq : 4*k = s^2-x^2) :
      let err := s^3 * (if 0 ≤ x then 1 else -1) - s^2*x - 2*x*k
      (gain : ℝ)*k^2-slope*(5*k^2-x*k^2) ≤ 1000*err ∧ 1000*err ≤ (cap : ℝ)*k^2 := by
    rcases regime with ⟨a,b,rfl,rfl,rfl,rfl,rfl⟩|⟨a,rfl,rfl,rfl,rfl,rfl⟩|⟨a,b,rfl,rfl,rfl,rfl,rfl⟩
    · have lb : 101 ≤ (S : ℝ) := by exact_mod_cast a
      have ub : (S : ℝ) ≤ 117 := by exact_mod_cast b
      norm_num at xl xu
      push_cast
      exact signError s x k (by nlinarith) (by nlinarith) xl xu eq
    · rw [a] at ss
      norm_num at ss xl xu
      push_cast
      exact wideError s x k (by nlinarith) (by nlinarith) xl xu eq
    · have lb : 125 ≤ (S : ℝ) := by exact_mod_cast a
      have ub : (S : ℝ) ≤ 149 := by exact_mod_cast b
      norm_num at xl xu
      push_cast
      exact outerError s x k (by nlinarith) (by nlinarith) xl xu eq
  obtain ⟨n,e⟩ := spectralBound A D s loSq hiSq gain cap slope approx h eq
    (fun i j _ => by simp [D,nn]) lo hi even
  have tt : A.trace = (T : ℝ) := by
    simp only [Matrix.trace,Matrix.diag_apply,A,Matrix.of_apply]
    exact_mod_cast t
  have rr : (A*D).trace = (R : ℝ) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,A,D,Matrix.of_apply]
    rw [← r]
    push_cast
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [ks j i]
  have qq : (D*D).trace = (Q : ℝ) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,D,Matrix.of_apply]
    rw [← q]
    push_cast
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [ks j i,pow_two]
  have ll : 5*(D*D).trace - (A*(D*D)).trace ≤ (L : ℝ) := by
    rw [Matrix.trace_mul_cycle',qq,← q]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,A,D,Matrix.of_apply,mul_sum]
    rw [sum_sub_distrib,← mul_sum] at l
    push_cast
    simp_rw [show ∀ i j k, (K i j : ℝ) * ((B j k : ℝ)*K k i) = K i j * (B j k : ℝ)*K i k
      from fun i j k => by rw [ks k i,mul_assoc]]
    exact_mod_cast l
  refine ⟨n,?_⟩
  dsimp only at e ⊢
  rw [tt,rr,qq] at e
  rw [qq] at ll
  change (gain : ℝ)*(Q : ℝ)-slope*(L : ℝ) ≤ 1000*(s*(2*(n : ℝ))*S - _) ∧ _
  rw [show s^3 = S*s by rw [← ss]; ring] at e
  rw [ss] at e
  push_cast
  have pos : (0 : ℝ) ≤ slope := by exact_mod_cast (show 0 ≤ slope by omega)
  constructor <;> linarith only [e.1,e.2,mul_le_mul_of_nonneg_left ll pos]


namespace Classes
variable {G : BookGraph (4*m+13) m (m+6)} (C : Classes G)
include C

omit C in
private lemma totalMass : G.xMass + G.yMass = G.massZ := G.splitXY G.z

private lemma capX (b : ℤ) (hb : G.h+3 ≤ 2*b) : G.xMass ≤ G.h*b := by
  have e := sum_le_sum (s := G.X) (f := G.z) (g := fun _ => b)
    (fun i hi => by have := C.upperX i hi; omega)
  rw [const_sum] at e
  exact e

private lemma weightBound (i : V) (b : ℤ) (hb : G.h+3 ≤ 2*b) :
    G.xMass - b*(G.h-G.countA i G.X) ≤ G.Z i := by
  have e (j : V) (hj : j ∈ G.X) :
      G.z j - (b - b*G.A i j) ≤ G.A i j*G.z j := by
    have := C.upperX j hj
    rcases G.zero_one i j with u|u <;> rw [u] <;> omega
  have a := sum_le_sum e
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,const_sum] at a
  unfold Z
  rw [← G.splitXY]
  unfold xMass BookGraph.h countA
  linarith only [a,sum_nonneg (s := G.Y) (fun j _ => mul_nonneg (G.a0 i j) (C.z0 j))]

private lemma crossBound (r b : ℤ) (hr : 2*r = G.h-1) (yb : ∀ i ∈ G.Y, G.z i ≤ b) :
    r*(G.h*(r+2)-G.xMass) + (r+1-b)*G.yMass ≤ 2*G.xMass := by
  have row (i : V) (hi : i ∈ G.X) :
      r*(r+2-G.z i) + (∑ j ∈ G.Y, (1-G.A i j)*G.z j) ≤ 2*G.z i := by
    have e := C.miss i (b := r) (fun j hj => by have := C.lowerX j hj; omega) hi
    rw [show G.h-1-G.countA i G.X = r+2-G.z i by have := C.tx hi; omega] at e
    exact e.trans ((G.dW i G.X).trans (G.wx hi).le)
  have col (j : V) (hj : j ∈ G.Y) :
      (r+1-b)*G.z j ≤ ∑ i ∈ G.X, (1-G.A i j)*G.z j := by
    simp_rw [fun i => G.symm i j]
    rw [← sum_mul,sum_sub_distrib,const_sum]
    change _ ≤ (G.h*1 - G.countA j G.X)*G.z j
    apply mul_le_mul_of_nonneg_right _ (C.z0 j)
    have := C.ty hj
    have := yb j hj
    omega
  have e := sum_le_sum row
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,const_sum,sum_comm,← mul_sum] at e
  have d := sum_le_sum col
  rw [← mul_sum] at d
  exact (add_le_add le_rfl d).trans e

private lemma sevenWeights (h : G.h = 7) (hm : 18 ≤ m ∧ m ≤ 20) :
    (∀ i ∈ G.Y, G.z i ≤ 1) ∧ G.xMass ≤ 33 := by
  have yb (i : V) (hi : i ∈ G.Y) : G.z i ≤ 2 := by
    have := C.upperY hi 3 (fun j hj => by have := C.lowerX j hj; omega)
    have := G.d0 i G.X
    omega
  have a := C.crossBound 3 2 (by omega) yb
  have b := C.mass
  have c := totalMass (G := G)
  have d := C.capX 5 (by omega)
  have z (i : V) (hi : i ∈ G.Y) : G.xMass + 7*G.z i ≤ m+20 := by
    have := C.weightBound i 5 (by omega)
    have := C.ty hi
    have := G.d0 i G.X
    have := C.zy hi
    omega
  have pos : 0 < ∑ i ∈ G.Y, G.z i := show 0 < G.yMass by omega
  obtain ⟨i,hi,e⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
  have := z i hi
  have := C.z0 i
  exact ⟨fun j hj => by have := z j hj; omega, by omega⟩

private lemma kBounds (m0 : (m = 18 ∨ m = 20) ∧ G.h ≤ 7 ∨ m = 22 ∧ G.h ≤ 5) (i) :
    45 ≤ vN+16 - 4*(∑ j, G.K i j) ∧ vN+16+4*((∑ j, G.K i j)-2*G.K i i) ≤ 150 := by
  cases i with
  | none => rw [C.kbase]; simp only [K]; omega
  | some i =>
    rw [krow i]
    simp only [K,G.ed,if_true]
    rcases G.xy i with a|a
    · have := C.upperX i a
      rw [G.wx a,G.xX a]; omega
    · have u : G.countA i G.X ≤ G.h := G.nLe i _
      have := C.ty a
      have := C.z0 i
      rw [C.wy a,C.xY a]
      by_cases h : G.h = 7
      · have := (C.sevenWeights h (by omega)).1 i a
        omega
      have := C.hRange
      omega

-- Dropping the nonnegative adjacency contribution in the quadratic form
-- bounds the trace of (5I - B)K² by row sums and the mass on X.
private lemma formBound (f : Option V → ℤ) (nn : ∀ i, 0 ≤ f i) :
    5*(∑ j, f j^2) - ∑ j, ∑ k, f j*G.B j k*f k ≤
      ((∑ j, f j)-2*f none)^2 + 6*f none^2 + 2*∑ j ∈ G.X, f (some j)^2 := by
  let g := fun j => f (some j)
  have pt (j k : V) :
      -g j*g k + (if j = k then 5*g j^2+2*(g j^2*G.x p j) else 0) ≤
      g j * G.B (some j) (some k) * g k := by
    by_cases h : j = k
    · subst k; simp only [B,if_true,G.loopless]; exact le_of_eq (by ring)
    simp only [B,if_neg h]
    have := mul_nonneg (mul_nonneg (nn (some j)) (G.a0 j k)) (nn (some k))
    unfold g
    linarith
  have b := sum_le_sum (s := univ) (fun j _ => sum_le_sum (s := univ) (fun k _ => pt j k))
  simp only [sum_add_distrib,← mul_sum,← sum_mul,sum_ite_eq,mem_univ,if_true,
    sum_neg_distrib] at b
  have c := G.xs (fun j => g j^2) C.range
  rw [Fintype.sum_option, Fintype.sum_option (fun j => ∑ k, f j*G.B j k*f k),
    Fintype.sum_option (fun j => f j)]
  simp only [Fintype.sum_option,sum_add_distrib,← sum_mul]
  have e : ∀ j, G.B none (some j) = 1 := fun _ => rfl
  have d : ∀ j, G.B (some j) none = 1 := fun _ => rfl
  simp only [e,d,show G.B none none = -2 by rfl,mul_one,← mul_sum]
  unfold g at b c
  linarith only [b,c]

private lemma energyBound (a b : ℤ)
    (xa : ∀ i ∈ G.X, (G.w i+2)^2 + 6 ≤ a*G.z i+b)
    (c : ℤ) (yb : ∀ i ∈ G.Y, G.z i ≤ c) :
    G.energy ≤ (G.h-3)^2 + 54 + a*G.xMass + G.h*b +
      4*(vN-G.h) + (4*c+8)*G.yMass + 2*(10*G.h + G.xSquare) := by
  have t : ∑ i, ∑ j ∈ G.X, G.K i (some j)^2 = 10*G.h + G.xSquare := by
    have row (j : V) (hj : j ∈ G.X) :
        ∑ i, G.K i (some j)^2 = 10+G.sqE j := by
      have pt (i : V) : G.K (some i) (some j)^2 =
          G.E j i^2 + if j = i then 9 else 0 := by
        rw [G.symK]
        by_cases e : j = i
        · subst i; simp [K,G.xX hj,G.ed]
        simp [K,e]
      rw [Fintype.sum_option]
      simp only [pt,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
      simp [K,G.xX hj,sqE]; ring
    rw [sum_comm,sum_congr rfl row,sum_add_distrib,const_sum]
    change G.h*10+G.xSquare = _
    ring
  let f := fun i => ((∑ j, G.K i j)-2*G.K i none)^2+6*G.K i none^2
  have fx (i : V) (hi : i ∈ G.X) : f (some i) ≤ a*G.z i+b := by
    have w := xa i hi
    unfold f
    rw [krow i]
    simp only [K,G.xX hi]
    linarith
  have fy (i : V) (hi : i ∈ G.Y) : f (some i) ≤ 4+(4*c+8)*G.z i := by
    unfold f
    rw [krow i]
    simp only [K,C.xY hi,C.wy hi]
    nlinarith only [mul_le_mul_of_nonneg_right (yb i hi) (C.z0 i)]
  have base : f none = (G.h-3)^2 + 54 := by unfold f; rw [C.kbase]; simp only [K]; ring
  have x := sum_le_sum fx
  have y := sum_le_sum fy
  conv_rhs at x => rw [sum_add_distrib,← mul_sum,const_sum]
  conv_rhs at y => rw [sum_add_distrib,← mul_sum,const_sum,G.sizes]
  have h := sum_le_sum (s := univ) (fun i _ => C.formBound (G.K i) (C.nonnegK i))
  conv_rhs at h => rw [sum_add_distrib,← mul_sum (a := 2),t]
  change G.energy ≤ (∑ i, f i) + _ at h
  rw [Fintype.sum_option,base,← G.splitXY] at h
  change _ ≤ a*G.xMass + G.h*b at x
  change _ ≤ (vN-G.h)*4 + (4*c+8)*G.yMass at y
  linarith only [h,x,y]

private lemma errors (a b : ℤ) (ha : G.h+3 ≤ 2*a) (hb : ∀ i ∈ G.Y, G.z i ≤ b) :
    9+11*G.h+G.xSquare+G.ySquare ≤ 9+11*G.h+(4*a)*G.xMass+2*(vN-G.h)+(4*b+4)*G.yMass ∧
    G.energy ≤ (G.h-3)^2+54+(4*a+8)*G.xMass+G.h*10+
      4*(vN-G.h)+(4*b+8)*G.yMass+2*(10*G.h+(4*a)*G.xMass) := by
  obtain ⟨x,y⟩ := C.sqBounds a b ha hb
  have xa (i : V) (hi : i ∈ G.X) : (G.w i+2)^2 + 6 ≤ (4*a+8)*G.z i+10 := by
    have := C.upperX i hi
    rw [G.wx hi]
    nlinarith only [mul_le_mul_of_nonneg_right (show G.z i ≤ a by omega) (C.z0 i)]
  have e := C.energyBound _ _ xa b hb
  constructor <;> linarith only [x,y,e]

-- The two endpoints separate consecutive possible values of the signed multiplicity.
omit C in
private lemma betweenSigns (S k a b : ℤ)
    (hs : 0 < S) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (lo : (1000*(2*k)*S)^2*S ≤ a^2) (hi : b^2 ≤ (1000*(2*(k+1))*S)^2*S)
    (n : ℤ) (l : (a : ℝ) < 1000*(Real.sqrt S*(2*(n : ℝ))*S))
    (u : 1000*(Real.sqrt S*(2*(n : ℝ))*S) < (b : ℝ)) : False := by
  have sp : 0 < (S : ℝ) := by exact_mod_cast hs
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have ap : 0 < (a : ℝ) := by exact_mod_cast ha
  have bp : 0 < (b : ℝ) := by exact_mod_cast hb
  have ss := Real.sq_sqrt sp.le
  rcases le_or_gt n k with e|e
  · have le : (n : ℝ) ≤ k := by exact_mod_cast e
    have r : 1000*(Real.sqrt S*(2*(k : ℝ))*S) ≤ a := by
      have z : ((1000*(2*(k : ℝ))*S)*Real.sqrt S)^2 ≤ (a : ℝ)^2 := by
        rw [mul_pow,ss]; exact_mod_cast lo
      nlinarith only [z,ap]
    linarith only [l,r,mul_le_mul_of_nonneg_left le
      (show 0 ≤ Real.sqrt S*(S : ℝ) by positivity)]
  have le : (k : ℝ)+1 ≤ n := by exact_mod_cast (show k+1 ≤ n by omega)
  have r : (b : ℝ) ≤ 1000*(Real.sqrt S*(2*((k : ℝ)+1))*S) := by
    have z : (b : ℝ)^2 ≤ ((1000*(2*((k : ℝ)+1))*S)*Real.sqrt S)^2 := by
      rw [mul_pow,ss]; exact_mod_cast hi
    have t : 0 ≤ (1000*(2*((k : ℝ)+1))*S)*Real.sqrt S := by positivity
    nlinarith only [z,t]
  linarith only [u,r,mul_le_mul_of_nonneg_left le
    (show 0 ≤ Real.sqrt S*(S : ℝ) by positivity)]

private lemma exclude (loSq hiSq gain cap slope : ℤ)
    (regime : (101 ≤ vN+16 ∧ vN+16 ≤ 117 ∧ loSq = 45 ∧ hiSq = 150 ∧ gain = 18 ∧ cap = 765 ∧ slope = 67) ∨
      (vN+16 = 141 ∧ loSq = 77 ∧ hiSq = 181 ∧ gain = -120 ∧ cap = 630 ∧ slope = 67) ∨
      (125 ≤ vN+16 ∧ vN+16 ≤ 149 ∧ loSq = 61 ∧ hiSq = 189 ∧ gain = -35 ∧ cap = 680 ∧ slope = 51))
    (bounds : ∀ i, loSq ≤ vN+16 - 4*(∑ j, G.K i j) ∧ vN+16+4*((∑ j, G.K i j)-2*G.K i i) ≤ hiSq)
    (k a b : ℤ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (lo : (1000*(2*k)*(vN+16))^2*(vN+16) ≤ a^2)
    (hi : b^2 ≤ (1000*(2*(k+1))*(vN+16))^2*(vN+16))
    (left : a < 1000*((vN+16)*(4*vN-2*G.h-2)+2*G.moment)+gain*(9+11*G.h+G.xSquare+G.ySquare)-slope*G.energy)
    (right : 1000*((vN+16)*(4*vN-2*G.h-2)+2*G.moment)+cap*(9+11*G.h+G.xSquare+G.ySquare) < b) :
    False := by
  have := C.size
  obtain ⟨n,e⟩ := intSpectrum G.B G.K (vN+16) loSq hiSq gain cap slope regime
    G.symB G.symK C.squareB C.nonnegK bounds
    (by simp only [Fintype.card_option,Fintype.card_fin]; exact ⟨2*m+7,by omega⟩)
    _ G.moment _ G.energy C.traceB rfl C.normK le_rfl
  dsimp only at e
  apply betweenSigns (vN+16) k a b (by omega) hk ha hb lo hi n
  · have l := Int.cast_lt (R := ℝ) |>.mpr left
    push_cast at l e ⊢
    linarith only [e.1,l]
  · have r := Int.cast_lt (R := ℝ) |>.mpr right
    push_cast at r e ⊢
    linarith only [e.2,r]


private lemma sevenNonedge (h : G.h = 7) (hm : 18 ≤ m ∧ m ≤ 20)
    {i j : V} (hi : i ∈ G.X) (hj : j ∈ G.X) (ne : i ≠ j) (a : G.A i j = 0) :
    G.z i ≤ 4 ∧ G.E i j ≤ G.z i := by
  have b : G.countA i G.X ≤ 5 := by
    by_contra! e
    have l : G.countA i G.X < G.h := G.nLt i hi
    have := G.tightX hi (by omega) hj ne
    omega
  have u : G.z i ≤ 4 := by have := C.tx hi; omega
  have pair : 3 ≤ ∑ y ∈ G.Y, G.A i y * G.A j y := by
    have t := G.A2split i j
    rw [pairX hi hj ne,a] at t
    have v := G.commonUpper i j G.X
    rw [if_pos hj,a] at v
    have := G.dLe i hj; have := G.dW i G.X; have := G.wx hi
    omega
  have bound (y : V) (hy : y ∈ G.Y) (ia : G.A i y = 1) (ja : G.A j y = 1) :
      G.E i j ≤ G.z i - 1 + G.z y := by
    have c := C.comm hi hy
    have w : ∑ k, G.A i k * G.E y k ≤ G.w y :=
      sum_le_sum fun k _ => mul_le_of_le_one_left (G.E_nonneg y k) (G.a1 i k)
    have t := single_le_sum (s := univ) (f := fun k => G.E i k*G.A y k)
      (fun k _ => mul_nonneg (G.E_nonneg i k) (G.a0 y k)) (mem_univ j)
    rw [G.symm y j,ja] at t
    rw [ia] at c
    have := C.wy hy; have := G.E_nonneg i y
    omega
  refine ⟨u,?_⟩
  · obtain ⟨y,hy,n⟩ := exists_ne_zero_of_sum_ne_zero
      (show ∑ y ∈ G.Y, G.A i y*G.A j y ≠ 0 by omega)
    have := bound y hy ((G.zero_one i y).resolve_left (left_ne_zero_of_mul n))
      ((G.zero_one j y).resolve_left (right_ne_zero_of_mul n))
    have := (C.sevenWeights h hm).1 y hy
    omega

-- Missing normal vertices of positive weight forces red deficit on X.
private lemma sevenRed (h : G.h = 7) (hm : 18 ≤ m ∧ m ≤ 20) :
    3*G.yMass ≤ G.xRed := by
  have row (i : V) (hi : i ∈ G.X) :
      (∑ j ∈ G.Y, (1-G.A i j)*G.z j) ≤ G.red i := by
    have pt (j : V) (hj : j ∈ G.X) :
        G.E i j - G.A i j*G.E i j + (if i = j then G.z i else 0)
          ≤ (1-G.A i j)*G.z j := by
      by_cases e : i = j
      · subst j; rw [if_pos rfl,G.loopless,G.ed]; linarith
      rw [if_neg e]
      rcases G.zero_one i j with u|u
      · have d := C.sevenNonedge h hm hj hi (Ne.symm e) (by rw [G.symm,u])
        rw [G.E_symm j i] at d
        rw [u]; omega
      rw [u]; simp
    have f := sum_le_sum pt
    simp only [sum_add_distrib,sum_sub_distrib,sum_ite_eq,hi,if_true] at f
    have q : ∑ j ∈ G.X, G.A i j * G.E i j ≤ G.red i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => mul_nonneg (G.a0 i j) (G.E_nonneg i j))
    have z := C.zx hi
    rw [massZ,Z,← G.splitXY,← G.splitXY (fun j => G.A i j*G.z j)] at z
    unfold D at z
    simp only [sub_mul,one_mul,sum_sub_distrib] at f ⊢
    linarith only [f,q,z]
  have col (j : V) (hj : j ∈ G.Y) : ∑ i ∈ G.X, (1-G.A i j)*G.z j = 3*G.z j := by
    simp_rw [fun i => G.symm i j]
    rw [← sum_mul,sum_sub_distrib,const_sum]
    change (G.h*1 - G.countA j G.X)*G.z j = _
    have := C.ty hj
    have := (C.sevenWeights h hm).1 j hj
    have := C.z0 j
    rcases show G.z j = 0 ∨ G.z j = 1 by omega with r|r <;> rw [r] <;> omega
  have t := sum_le_sum row
  rw [sum_comm,sum_congr rfl col,← mul_sum] at t
  exact t

private lemma sevenSquare (h : G.h = 7) (hm : 18 ≤ m ∧ m ≤ 20) :
    G.xSquare ≤ 8*G.xMass+6*G.xRed := by
  have row (i : V) (hi : i ∈ G.X) : G.sqE i ≤ 8*G.z i+6*G.red i := by
    have pt (j : V) (_ : j ∈ univ) :
        G.E i j^2 ≤ 4*G.E i j+6*(G.A i j*G.E i j) := by
      have := G.E_nonneg i j
      rcases G.zero_one i j with u|u
      · have v : G.E i j ≤ 4 := by
          rcases G.xy j with hj|hj
          · by_cases e : i = j
            · subst j; simp [G.ed]
            have := C.sevenNonedge h hm hi hj e u
            omega
          rw [G.E_symm]
          have := G.dLe j hi
          have := G.dW j G.X
          have := C.wy hj
          have := (C.sevenWeights h hm).1 j hj
          omega
        rw [u]; nlinarith
      have v : G.E i j ≤ G.w i := single_le_sum (f := G.E i) (fun k _ => G.E_nonneg i k) (mem_univ j)
      have := G.wx hi
      have := C.upperX i hi
      rw [u]; nlinarith [show G.E i j ≤ 10 by omega]
    have t := sum_le_sum pt
    rw [sum_add_distrib,← mul_sum,← mul_sum] at t
    change G.sqE i ≤ 4*G.w i+6*G.red i at t
    rw [G.wx hi] at t
    linarith
  have t := sum_le_sum row
  rw [sum_add_distrib,← mul_sum,← mul_sum] at t
  exact t


private lemma spectralCases (m0 : m = 18 ∨ m = 20) (small : G.h ≤ 7) : False := by
  have hm : 18 ≤ m ∧ m ≤ 20 := by omega
  have c := C.mass
  have d := totalMass (G := G)
  have nn : 0 ≤ G.ySquare := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have nx : 0 ≤ G.xSquare := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨r,l,u⟩ := C.redBounds
  have alt : (G.h = 3 ∧ 9+11*G.h+G.xSquare+G.ySquare ≤ 762 ∧ G.energy ≤ 1476) ∨
      (G.h = 5 ∧ 9+11*G.h+G.xSquare+G.ySquare ≤ 944 ∧ G.energy ≤ 2160) ∨
      (G.h = 7 ∧ G.xMass ≤ 33 ∧ 3*G.yMass ≤ G.xRed ∧ G.xSquare ≤ 8*G.xMass+6*G.xRed ∧
        9+11*G.h+G.xSquare+G.ySquare ≤ 1054 ∧
        G.energy ≤ 70+40*G.xMass-350+4*(vN-7)+12*G.yMass+2*(70+G.xSquare)) := by
    have := C.small
    rcases show G.h = 3 ∨ G.h = 5 ∨ G.h = 7 by omega with h|h|h
    · have := C.capX 3 (by omega)
      obtain ⟨x,y⟩ := C.errors 3 2 (by omega) (fun i hi => by
        have v : G.countA i G.X ≤ G.h := G.nLe i _
        have := C.ty hi; omega)
      rw [h] at y
      norm_num at x y
      omega
    · have := C.capX 4 (by omega)
      obtain ⟨x,y⟩ := C.errors 4 3 (by omega) (fun i hi => by
        have v : G.countA i G.X ≤ G.h := G.nLe i _
        have := C.ty hi; omega)
      rw [h] at y
      norm_num at x y
      omega
    · obtain ⟨yb,w⟩ := C.sevenWeights h hm
      have xa (i : V) (hi : i ∈ G.X) : (G.w i+2)^2 + 6 ≤ 40*G.z i-50 := by
        have := C.lowerX i hi
        have := C.upperX i hi
        rw [G.wx hi]
        nlinarith only [mul_nonneg (show 0 ≤ G.z i-3 by omega) (show 0 ≤ 5-G.z i by omega)]
      have e := C.energyBound 40 (-50) (fun i hi => by rw [← sub_eq_add_neg]; exact xa i hi) 1 yb
      rw [h] at e
      norm_num at e
      obtain ⟨p₁,p₂⟩ := C.sqBounds 5 1 (by omega) yb
      have := C.sevenRed h hm
      have := C.sevenSquare h hm
      omega
  rcases show m = 18 ∨ m = 20 from m0 with s|s
  · apply C.exclude 45 150 18 765 67 (by omega) (C.kBounds (.inl ⟨m0,small⟩)) 16 32481199 34511272 (by decide) (by decide) (by decide)
      (by rw [s]; decide) (by rw [s]; decide) <;> subst m <;> norm_num <;> omega
  · apply C.exclude 45 150 18 765 67 (by omega) (C.kBounds (.inl ⟨m0,small⟩)) 17 38691776 40967762 (by decide) (by decide) (by decide)
      (by rw [s]; decide) (by rw [s]; decide) <;> subst m <;> norm_num <;> omega

private lemma larger (m0 : m = 28) (small : G.h ≤ 9) : False := by
  have yr (i : V) (hi : i ∈ G.Y) : G.z i ≤ 4 := by
    have u : G.countA i G.X ≤ G.h := G.nLe i _
    have := C.ty hi
    by_cases h : G.h = 9
    · have := C.upperY hi 4 (fun j hj => by have := C.lowerX j hj; omega)
      have := G.d0 i G.X
      omega
    have := C.hRange
    omega
  have bounds (i) :
      77 ≤ vN+16 - 4*(∑ j, G.K i j) ∧ vN+16+4*((∑ j, G.K i j)-2*G.K i i) ≤ 181 := by
    cases i with
    | none => rw [C.kbase]; simp only [K]; omega
    | some i =>
      rw [krow i]
      simp only [K,G.ed,if_true]
      rcases G.xy i with a|a
      · have := C.upperX i a
        rw [G.wx a,G.xX a]; omega
      · have := yr i a
        rw [C.wy a,C.xY a]; omega
  have c := C.mass
  have d := totalMass (G := G)
  obtain ⟨r,l,u⟩ := C.redBounds
  have alt : (G.h = 3 ∧ 9+11*G.h+G.xSquare+G.ySquare ≤ 1018 ∧ G.energy ≤ 1860) ∨
      (G.h = 5 ∧ 9+11*G.h+G.xSquare+G.ySquare ≤ 1264 ∧ G.energy ≤ 2608) ∨
      (G.h = 7 ∧ 9+11*G.h+G.xSquare+G.ySquare ≤ 1600 ∧ G.energy ≤ 3900) ∨
      (G.h = 9 ∧ 9+11*G.h+G.xSquare+G.ySquare ≤ 1668 ∧ G.energy ≤ 5192) := by
    have := C.small
    rcases show G.h = 3 ∨ G.h = 5 ∨ G.h = 7 ∨ G.h = 9 by omega with h|h|h|h
    · have := C.capX 3 (by omega)
      obtain ⟨x,y⟩ := C.errors 3 2 (by omega) (fun i hi => by
        have v : G.countA i G.X ≤ G.h := G.nLe i _
        have := C.ty hi; omega)
      rw [h] at y
      norm_num at x y
      omega
    · have := C.capX 4 (by omega)
      obtain ⟨x,y⟩ := C.errors 4 3 (by omega) (fun i hi => by
        have v : G.countA i G.X ≤ G.h := G.nLe i _
        have := C.ty hi; omega)
      rw [h] at y
      norm_num at x y
      omega
    · have := C.capX 5 (by omega)
      obtain ⟨x,y⟩ := C.errors 5 4 (by omega) yr
      rw [h] at y
      norm_num at x y
      omega
    · have := C.capX 6 (by omega)
      obtain ⟨x,y⟩ := C.errors 6 1 (by omega) (fun i hi => by
        have := C.upperY hi 4 (fun j hj => by have := C.lowerX j hj; omega)
        have := G.d0 i G.X
        omega)
      rw [h] at y
      norm_num at x y
      omega
  apply C.exclude 77 181 (-120) 630 67 (by omega) bounds 20 66971290 70319853
    (by decide) (by decide) (by decide) (by rw [m0]; decide) (by rw [m0]; decide) <;>
      subst m <;> norm_num <;> omega


-- Summing the commutator over the smaller degree class determines how
-- much of the deficit into that class is seen from each of its vertices.
private lemma projection {i : V} (hi : i ∈ G.X) :
    (∑ k, G.A i k * G.D k G.X) =
    (∑ k, G.E i k * G.countA k G.X) + G.xMass - G.h*G.z i := by
  have row (j : V) (hj : j ∈ G.X) :
      ∑ k, G.A i k * G.E k j = (∑ k, G.E i k * G.A k j) + G.z j - G.z i := by
    have e := G.commutator_eq p i j
    rw [sum_sub_distrib,G.xX hi,G.xX hj,C.sX,C.sX] at e
    linarith only [e,C.tx hi,C.tx hj]
  have e := sum_congr rfl row
  rw [sum_sub_distrib,sum_add_distrib,sum_comm,
    sum_comm (f := fun j k => G.E i k * G.A k j),const_sum] at e
  simp only [← mul_sum] at e
  exact e

omit C in
private lemma splitD (i : V) : G.D i G.X + G.D i G.Y = G.w i := G.splitXY (G.E i)

-- When six units remain and the larger class has constant deficit,
-- the missing edges determine the weights in the smaller class.
private lemma flatRows (r : ℤ) (h : G.h = 2*r+1) (m0 : (r = 4 ∧ m = 20) ∨ (r = 5 ∧ m = 30)) :
    G.xMass = r*G.h+6 ∧
    (∀ y ∈ G.Y, G.z y = 0 ∧ G.countA y G.X = r ∧ G.w y = 2 ∧
      (∑ i ∈ G.X, G.A y i * ((r+1)-G.z i)) = r-3+G.D y G.X) ∧
    (∀ i ∈ G.X, (G.z i = r ∨ G.z i = (r+1)) ∧ G.D i G.X = r*(r+1)-(r-1)*G.z i ∧
      (G.z i = r → ∀ j ∈ G.X, G.z j = (r+1) → G.A i j = 1)) := by
  have lo (i : V) (hi : i ∈ G.X) : r ≤ G.z i := by have := C.lowerX i hi; omega
  have flat (i : V) (hi : i ∈ G.Y) : G.z i = 0 := by
    have := C.upperY hi r lo
    have := G.d0 i G.X
    have := C.z0 i
    rcases m0 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have sm : G.xMass = G.massZ := by
    have e : ∑ i ∈ G.Y, G.z i = 0 := sum_eq_zero flat
    have t := G.splitXY G.z
    rw [e,add_zero] at t
    exact t
  have mass := C.mass
  have yrow (y : V) (hy : y ∈ G.Y) : G.countA y G.X = r := by
    have := C.ty hy; have := flat y hy; omega
  have split (i : V) : (∑ j ∈ G.X, G.A i j*G.z j) = G.Z i := by
    have e : ∑ j ∈ G.Y, G.A i j*G.z j = 0 :=
      sum_eq_zero fun j hj => by rw [flat j hj,mul_zero]
    have t := G.splitXY (fun j => G.A i j*G.z j)
    rw [e,add_zero] at t
    exact t
  have missing {i : V} (hi : i ∈ G.X) :
      (∑ j ∈ G.X, (1-G.A i j)*(G.z j-r)) =
        G.D i G.X + G.z i - r*(G.h-G.countA i G.X) := by
    simp only [sub_mul,one_mul,mul_sub,sum_sub_distrib,split,← sum_mul,const_sum]
    unfold countA BookGraph.h
    unfold xMass at sm
    linarith only [C.zx hi,sm]
  have nn (i j : V) (hj : j ∈ G.X) : 0 ≤ (1-G.A i j)*(G.z j-r) :=
    mul_nonneg (sub_nonneg.mpr (G.a1 i j)) (sub_nonneg.mpr (lo j hj))
  have dl (i : V) (hi : i ∈ G.X) : r*((r+2)-G.z i) ≤ G.D i G.X := by
    have b := C.miss i lo hi
    have := C.tx hi
    have := sum_nonneg (s := G.Y) (fun j _ => C.nonnegMiss i j)
    rcases m0 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have dense (i : V) (hi : i ∈ G.X) (zi : G.z i = r) :
      ∀ j ∈ G.X, G.z j = (r+1) → G.A i j = 1 := by
    intro j hj zj
    have := G.dW i G.X
    have := G.wx hi
    have := C.tx hi
    have e := missing hi
    have b := single_le_sum (f := fun j => (1-G.A i j)*(G.z j-r)) (nn i) hj
    rw [zj] at b
    have := G.a1 i j
    rcases m0 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have upper (i : V) (hi : i ∈ G.X) : G.z i ≤ (r+1) := by
    by_contra! e
    have zi : G.z i = (r+2) := by have := C.upperX i hi; omega
    have full : G.countA i G.X + 1 = G.h := by have := C.tx hi; omega
    have di : G.D i G.X = 0 := by
      have z := missing hi
      rw [sum_eq_single_of_mem i hi (fun j hj ne => by
        rw [G.tightX hi full hj (Ne.symm ne),sub_self,zero_mul]),G.loopless] at z
      rcases m0 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
    have left : ∑ j ∈ G.X, G.D j G.X ≤ ∑ j, G.A i j*G.D j G.X := by
      rw [← G.splitXY]
      have a : ∑ j ∈ G.X, G.A i j*G.D j G.X = ∑ j ∈ G.X, G.D j G.X := by
        apply sum_congr rfl
        intro j hj
        by_cases ne : i = j
        · subst j; rw [di,mul_zero]
        rw [G.tightX hi full hj ne,one_mul]
      rw [a]
      exact le_add_of_nonneg_right (sum_nonneg fun j _ => mul_nonneg (G.a0 i j) (G.d0 j G.X))
    have t := sum_le_sum dl
    rw [← mul_sum,sum_sub_distrib,const_sum] at t
    change r*(G.h*(r+2)-G.xMass) ≤ _ at t
    have right : ∑ k, G.E i k*G.countA k G.X = r*G.w i := by
      rw [w,mul_sum]
      apply sum_congr rfl
      intro j _
      rcases G.xy j with hj|hj
      · have : G.E i j = 0 := by have := G.dLe i hj; have := G.E_nonneg i j; omega
        rw [this,zero_mul,mul_zero]
      rw [yrow j hj,mul_comm]
    have b := C.projection hi
    rw [right,h,zi] at b
    have := G.wx hi
    rcases m0 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  refine ⟨by rcases m0 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega,?_,?_⟩
  · intro y hy
    have := flat y hy
    have := C.wy hy
    refine ⟨flat y hy,yrow y hy,by omega,?_⟩
    rw [show (∑ i ∈ G.X, G.A y i * ((r+1)-G.z i)) = G.countA y G.X*(r+1)-G.Z y by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,split,countA]]
    have := yrow y hy
    have := C.zy hy
    rcases m0 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  intro i hi
  have cases : G.z i = r ∨ G.z i = (r+1) := by have := lo i hi; have := upper i hi; omega
  refine ⟨cases,?_,dense i hi⟩
  have := G.wx hi
  have := G.dW i G.X
  have := dl i hi
  rcases cases with a|a
  · rcases m0 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have e := missing hi
  have pt (j : V) (hj : j ∈ G.X) : (1-G.A i j)*(G.z j-r) = 1-G.A i j := by
    have := upper j hj; have := lo j hj
    rcases show G.z j = r ∨ G.z j = (r+1) by omega with b|b
    · rw [G.symm,dense j hj b i hi a]; ring
    rw [b]; ring
  rw [sum_congr rfl pt,sum_sub_distrib,const_sum] at e
  change G.h*1 - G.countA i G.X = _ at e
  have := C.tx hi
  rcases m0 with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega


-- When the order is four more than the square of the smaller class size,
-- exactly two units remain above the minimum weight in that class.
private lemma twoExtra (r : ℤ)
    (data : (m = 18 ∧ G.h = 9 ∧ r = 4) ∨ (m = 28 ∧ G.h = 11 ∧ r = 5)) : False := by
  have lo (i : V) (hi : i ∈ G.X) : r ≤ G.z i := by have := C.lowerX i hi; omega
  have flat (i : V) (hi : i ∈ G.Y) : G.z i = 0 := by
    have e := C.upperY hi r lo
    have := G.d0 i G.X
    have := C.z0 i
    rcases data with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> omega
  have excess : ∑ i ∈ G.X, (G.z i-r) = 2 := by
    have e : ∑ i ∈ G.Y, G.z i = 0 := sum_eq_zero flat
    have t : (∑ i ∈ G.X, G.z i) + ∑ j ∈ G.Y, G.z j = G.massZ := G.splitXY G.z
    have := C.mass
    rw [sum_sub_distrib,const_sum]
    change (∑ i ∈ G.X, G.z i)-G.h*r = _
    rcases data with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> omega
  have seen (y : V) (hy : y ∈ G.Y) : (∑ i ∈ G.X, G.A y i*(G.z i-r)) ≤ 1 := by
    have a : ∑ i ∈ G.X, G.A y i*G.z i ≤ G.Z y :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => mul_nonneg (G.a0 y j) (C.z0 j))
    have := C.zy hy
    have := flat y hy
    have := G.d0 y G.X
    have := C.ty hy
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    change (∑ i ∈ G.X, G.A y i*G.z i) - G.countA y G.X*r ≤ 1
    rcases data with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> omega
  have pt (y i : V) (hi : i ∈ G.X) : 0 ≤ G.A y i*(G.z i-r) :=
    mul_nonneg (G.a0 y i) (sub_nonneg.mpr (lo i hi))
  have one (i : V) (hi : i ∈ G.X) : G.z i-r ≤ 1 := by
    have e : 0 < ∑ y ∈ G.Y, G.A i y := by
      have := G.degX hi; have := G.sumA i; have a : G.countA i G.X ≤ G.h := G.nLe i _
      change 0 < G.countA i G.Y
      omega
    obtain ⟨y,hy,a⟩ := exists_ne_zero_of_sum_ne_zero e.ne'
    have v := (single_le_sum (f := fun j => G.A y j*(G.z j-r)) (pt y) hi).trans (seen y hy)
    rwa [G.symm,(G.zero_one i y).resolve_left a,one_mul] at v
  obtain ⟨i,hi,zi⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i ∈ G.X, (G.z i-r) ≠ 0 by omega)
  obtain ⟨j,hj,zj⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ j ∈ G.X.erase i, (G.z j-r) ≠ 0 by
      have := add_sum_erase G.X (fun k => G.z k-r) hi; have := one i hi; omega)
  obtain ⟨ne,hj⟩ := mem_erase.mp hj
  have common : 0 < ∑ y ∈ G.Y, G.A i y * G.A j y := by
    have e := G.A2split i j
    rw [pairX hi hj ne.symm] at e
    have t := G.commonUpper i j G.X
    rw [if_pos hj] at t
    have := G.dLe i hj; have := G.dW i G.X; have := G.wx hi
    have := one i hi; have := C.tx hi; have := G.a1 i j
    omega
  obtain ⟨y,hy,a⟩ := exists_ne_zero_of_sum_ne_zero common.ne'
  have yi : G.A y i = 1 := by rw [G.symm]; exact (G.zero_one i y).resolve_left (left_ne_zero_of_mul a)
  have yj : G.A y j = 1 := by rw [G.symm]; exact (G.zero_one j y).resolve_left (right_ne_zero_of_mul a)
  have t := (two_terms (f := fun k => G.A y k*(G.z k-r)) (pt y) hi hj ne.symm).trans (seen y hy)
  rw [yi,yj] at t
  have := lo i hi; have := lo j hj
  omega

private lemma lowProjection (h : G.h = 9) (m0 : m = 20)
    {i : V} (hi : i ∈ G.X) (zi : G.z i = 4) :
    (∀ k ∈ G.X, G.A i k = G.z k - 4) ∧ (∀ y ∈ G.Y, G.E i y = 0) ∧
    (∑ y ∈ G.Y, G.A i y * G.D y G.X) = 24 + G.red i ∧ G.red i % 2 = 0 := by
  obtain ⟨sm,_,xr⟩ := C.flatRows 4 h (.inl ⟨rfl,m0⟩)
  have ai (k : V) (hk : k ∈ G.X) : G.A i k = G.z k-4 := by
    have pt (j : V) (hj : j ∈ G.X) : G.z j - 4 ≤ G.A i j := by
      have := (xr j hj).1
      have := (xr i hi).2.2 zi j hj
      have := G.a0 i j
      omega
    symm
    apply eqrow pt _ hk
    rw [sum_sub_distrib,const_sum]
    change G.countA i G.X ≤ G.xMass-G.h*4
    have := C.tx hi
    omega
  have ey (y : V) (hy : y ∈ G.Y) : G.E i y = 0 := by
    have := (xr i hi).2.1
    have := G.dLe i hy
    have := splitD (G := G) i
    have := G.wx hi
    have := G.E_nonneg i y
    omega
  have par := Int.even_iff.mp (red_parity G i)
  rw [G.degX hi] at par
  have even : G.red i % 2 = 0 := by
    change ((p-1)*((m : ℤ)-1) - G.red i) % 2 = 0 at par
    rw [show (m : ℤ) = 20 by omega] at par
    norm_num at par
    omega
  refine ⟨ai,ey,?_,even⟩
  have t := C.projection hi
  have e : (∑ k, G.E i k*G.countA k G.X) = 6*G.w i + G.red i := by
    rw [w,red,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    rcases G.xy k with hk|hk
    · have a : G.countA k G.X = 6+G.A i k := by have := C.tx hk; have := ai k hk; omega
      rw [a]; ring
    rw [ey k hk]; ring
  have d : (∑ k ∈ G.X, G.A i k*G.D k G.X) = 5*G.countA i G.X := by
    rw [countA,mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [ai k hk,(xr k hk).2.1]
    rcases (xr k hk).1 with a|a <;> rw [a] <;> decide
  rw [← G.splitXY,d,e,h,zi] at t
  have := C.tx hi
  have := G.wx hi
  omega

private lemma nineTwenty (h : G.h = 9) (m0 : m = 20) : False := by
  obtain ⟨sm,yr,xr⟩ := C.flatRows 4 h (.inl ⟨rfl,m0⟩)
  have total : ∑ y ∈ G.Y, G.D y G.X = 30 := by
    have e (i : V) (hi : i ∈ G.X) : G.D i G.Y = 5*(G.z i-4) := by
      have := splitD (G := G) i; have := (xr i hi).2.1; have := G.wx hi
      omega
    have t : ∑ y ∈ G.Y, G.D y G.X = ∑ i ∈ G.X, G.D i G.Y := by
      unfold D
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => G.E_symm y i
    rw [t,sum_congr rfl e,← mul_sum,sum_sub_distrib,const_sum]
    change 5*(G.xMass-G.h*4) = _
    omega
  have dy (y : V) (hy : y ∈ G.Y) : 0 ≤ G.D y G.X ∧ G.D y G.X ≤ 2 :=
    ⟨G.d0 y _,(G.dW y G.X).trans (yr y hy).2.2.1.le⟩
  have counts (y : V) (hy : y ∈ G.Y) :
      ∑ i ∈ G.X, (1-G.A y i)*(5-G.z i) = 2-G.D y G.X := by
    simp only [sub_mul,one_mul,sum_sub_distrib]
    have t := (yr y hy).2.2.2
    norm_num at t
    rw [const_sum]
    unfold BookGraph.h at h sm
    unfold xMass at sm
    omega
  have all (r : ℤ) (bound : ∀ i ∈ G.X, G.z i = 4 → r ≤ G.red i) :
      ∑ y ∈ G.Y, (2-G.D y G.X)*G.D y G.X ≤ (6-r)*3 := by
    have row (i : V) (hi : i ∈ G.X) :
        ∑ y ∈ G.Y, ((1-G.A y i)*(5-G.z i))*G.D y G.X ≤ (6-r)*(5-G.z i) := by
      rcases (xr i hi).1 with zi|zi
      · have a := (C.lowProjection h m0 hi zi).2.2.1
        simp_rw [zi,fun y => G.symm y i]
        norm_num
        simp only [sub_mul,one_mul,sum_sub_distrib,total,a]
        linarith only [bound i hi zi]
      simp [zi]
    have e := sum_le_sum row
    rw [sum_comm,← mul_sum,sum_sub_distrib,const_sum] at e
    have n : (G.X.card : ℤ)*5 - ∑ i ∈ G.X, G.z i = 3 := by
      change G.h*5-G.xMass = _
      omega
    rw [n] at e
    refine le_trans (le_of_eq ?_) e
    exact sum_congr rfl fun y hy => by rw [← sum_mul,counts y hy]
  obtain ⟨y,hy,full⟩ : ∃ y ∈ G.Y, G.D y G.X = 2 := by
    by_contra! e
    have b := all 0 (fun i _ _ => (G.erange i).1)
    have t (y : V) (hy : y ∈ G.Y) : G.D y G.X ≤ (2-G.D y G.X)*G.D y G.X := by
      have := dy y hy; have := e y hy
      nlinarith [show G.D y G.X ≤ 1 by omega]
    have := (sum_le_sum t).trans b
    omega
  have high (i : V) (hi : i ∈ G.X) (zi : G.z i = 4) : 6 ≤ G.red i := by
    obtain ⟨ai,ey,_,par⟩ := C.lowProjection h m0 hi zi
    have adj : G.A i y = 1 := by
      have t := single_le_sum (s := G.X) (f := fun j => (1-G.A y j)*(5-G.z j))
        (fun j hj => mul_nonneg (sub_nonneg.mpr (G.a1 y j)) (by have := (xr j hj).1; omega)) hi
      rw [counts y hy,zi,G.symm y i] at t
      have := G.a1 i y
      omega
    have lower : G.w i-G.red i ≤ ∑ k, G.E i k * G.A y k := by
      rw [w,red,← sum_sub_distrib]
      apply sum_le_sum
      intro k _
      rcases G.xy k with hk|hk
      · have t := single_le_sum (s := G.X) (f := fun j => (1-G.A y j)*(5-G.z j))
          (fun j hj => mul_nonneg (sub_nonneg.mpr (G.a1 y j)) (by have := (xr j hj).1; omega)) hk
        rw [counts y hy] at t
        rw [ai k hk]
        rcases (xr k hk).1 with zk|zk
        · rw [zk] at t ⊢
          rw [show G.A y k = 1 by have := G.a1 y k; omega]
          simp
        rw [zk]; linarith only [mul_nonneg (G.E_nonneg i k) (G.a0 y k)]
      rw [ey k hk]; simp
    have u : ∑ k, G.A i k * G.E y k ≤ G.w y :=
      sum_le_sum fun k _ => mul_le_of_le_one_left (G.E_nonneg y k) (G.a1 i k)
    have e := C.comm hi hy
    have := yr y hy
    have := G.wx hi
    have := G.E_nonneg i y
    omega
  have binary (j : V) (hj : j ∈ G.Y) : G.D j G.X = 0 ∨ G.D j G.X = 2 := by
    have e := single_le_sum (s := G.Y) (f := fun y => (2-G.D y G.X)*G.D y G.X)
      (fun y hy => mul_nonneg (sub_nonneg.mpr (dy y hy).2) (dy y hy).1) hj
    have t := e.trans (all 6 high)
    have := dy j hj
    by_contra! bad
    rw [show G.D j G.X = 1 by omega] at t
    omega
  have row (j : V) (hj : j ∈ G.Y) : 2*(∑ k ∈ G.Y, G.A j k * G.E j k) = 2-G.D j G.X := by
    have r := C.yRed hj
    have := (yr j hj).2.2.1
    unfold red at r
    rw [← G.splitXY] at r
    have b (s : Finset V) : 0 ≤ ∑ k ∈ s, G.A j k * G.E j k ∧
        ∑ k ∈ s, G.A j k * G.E j k ≤ G.D j s :=
      ⟨sum_nonneg fun k _ => mul_nonneg (G.a0 j k) (G.E_nonneg j k),
       sum_le_sum fun k _ => mul_le_of_le_one_left (G.E_nonneg j k) (G.a1 j k)⟩
    have := b G.X; have := b G.Y; have := splitD (G := G) j; have := binary j hj
    omega
  have even := Int.even_iff.mp (even_sym
    (fun j k => if j ∈ G.Y ∧ k ∈ G.Y then G.A j k*G.E j k else 0)
    (fun i j => by simp only [G.symm j i,G.E_symm j i,and_comm]) (fun i => by simp [G.loopless]))
  have shift (j : V) :
      (∑ k, if j ∈ G.Y ∧ k ∈ G.Y then G.A j k*G.E j k else 0) =
        if j ∈ G.Y then ∑ k ∈ G.Y, G.A j k*G.E j k else 0 := by
    by_cases hj : j ∈ G.Y
    · simp [hj]
    simp [hj]
  simp only [shift,← sum_filter,filter_mem_eq_inter,univ_inter] at even
  have e := sum_congr rfl row
  rw [← mul_sum,sum_sub_distrib,const_sum,total,G.sizes] at e
  omega

private lemma elevenThirty (h : G.h = 11) (m0 : m = 30) : False := by
  obtain ⟨sm,yr,xr⟩ := C.flatRows 5 h (.inr ⟨rfl,m0⟩)
  have total : ∑ y ∈ G.Y, G.D y G.X = 36 := by
    have e (i : V) (hi : i ∈ G.X) : G.D i G.Y = 6*(G.z i-5) := by
      have := splitD (G := G) i; have := (xr i hi).2.1; have := G.wx hi
      omega
    have t : ∑ y ∈ G.Y, G.D y G.X = ∑ i ∈ G.X, G.D i G.Y := by
      unfold D
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun y _ => G.E_symm y i
    rw [t,sum_congr rfl e,← mul_sum,sum_sub_distrib,const_sum]
    change 6*(G.xMass-G.h*5) = _
    omega
  have row (i : V) (hi : i ∈ G.X) :
      30*(6-G.z i) ≤ ∑ y ∈ G.Y, G.A y i*(6-G.z i)*G.D y G.X := by
    rcases (xr i hi).1 with zi|zi
    · have a : ∑ k ∈ G.X, G.A i k*G.D k G.X ≤ 56 := by
        have v (k : V) (hk : k ∈ G.X) : G.A i k*G.D k G.X =
            10*G.A i k - 4*(G.z k-5) := by
          rw [(xr k hk).2.1]
          rcases (xr k hk).1 with z|z
          · rw [z]; ring
          rw [(xr i hi).2.2 zi k hk z,z]; decide
        rw [sum_congr rfl v,sum_sub_distrib,← mul_sum,← mul_sum,sum_sub_distrib,const_sum]
        change 10*G.countA i G.X - 4*(G.xMass-G.h*5) ≤ _
        have := C.tx hi; omega
      have b : 8*G.w i ≤ ∑ k, G.E i k*G.countA k G.X := by
        rw [w,mul_sum]
        apply sum_le_sum
        intro k _
        rcases G.xy k with hk|hk
        · rw [mul_comm (8:ℤ)]
          have := C.tx hk; have := (xr k hk).1
          exact mul_le_mul_of_nonneg_left (by omega) (G.E_nonneg i k)
        have := splitD (G := G) i; have := (xr i hi).2.1; have := G.wx hi
        have := G.dLe i hk; have := G.E_nonneg i k
        rw [show G.E i k = 0 by omega]; simp
      have v := C.projection hi
      rw [← G.splitXY,h,zi] at v
      simp only [zi,show (6:ℤ)-5 = 1 by decide,mul_one,fun y => G.symm y i]
      have := G.wx hi
      omega
    rw [zi]; norm_num
  have col (y : V) (hy : y ∈ G.Y) :
      (∑ i ∈ G.X, G.A y i*(6-G.z i)*G.D y G.X) ≤ 4*G.D y G.X := by
    rw [← sum_mul]
    have b := (yr y hy).2.2.2
    norm_num at b
    have := G.dW y G.X; have := (yr y hy).2.2.1
    exact mul_le_mul_of_nonneg_right (by omega) (G.d0 y _)
  have t := sum_le_sum row
  have b := sum_le_sum col
  rw [← mul_sum,total] at b
  rw [← mul_sum,sum_sub_distrib,const_sum,sum_comm] at t
  change 30*(G.h*6-G.xMass) ≤ _ at t
  omega


private lemma nineSquare (hm : m = 24) (h : G.h = 9) :
    G.xSquare ≤ 12*G.xMass := by
  have yb (y : V) (hy : y ∈ G.Y) : G.z y ≤ 1 := by
    have := C.upperY hy 4 (fun j hj => by have := C.lowerX j hj; omega)
    have := G.d0 y G.X
    omega
  have point (i : V) (hi : i ∈ G.X) (j : V) : G.E i j ≤ 6 := by
    rcases G.xy j with hj|hj
    · by_cases ne : i = j
      · subst j; rw [G.ed]; decide
      have common : 0 < ∑ y ∈ G.Y, G.A i y*G.A j y := by
        have e := G.A2split i j
        rw [pairX hi hj ne] at e
        have t := G.commonUpper i j G.X
        rw [if_pos hj] at t
        have := G.dLe i hj; have := G.dW i G.X; have := G.wx hi; have := G.a1 i j
        have := C.tx hi; have := C.upperX i hi
        omega
      obtain ⟨y,hy,a⟩ := exists_ne_zero_of_sum_ne_zero common.ne'
      have iy := (G.zero_one i y).resolve_left (left_ne_zero_of_mul a)
      have jy := (G.zero_one j y).resolve_left (right_ne_zero_of_mul a)
      have c := C.comm hi hy
      have w : ∑ u, G.A i u * G.E y u ≤ G.w y :=
        sum_le_sum fun u _ => mul_le_of_le_one_left (G.E_nonneg y u) (G.a1 i u)
      have t := single_le_sum (s := univ) (f := fun u => G.E i u*G.A y u)
        (fun u _ => mul_nonneg (G.E_nonneg i u) (G.a0 y u)) (mem_univ j)
      rw [G.symm y j,jy] at t
      rw [iy] at c
      have := C.wy hy; have := G.E_nonneg i y; have := yb y hy; have := C.upperX i hi
      omega
    rw [G.E_symm]
    have := G.dLe j hi; have := G.dW j G.X; have := C.wy hj; have := yb j hj
    omega
  have row (i : V) (hi : i ∈ G.X) : G.sqE i ≤ 12*G.z i := by
    have b : G.sqE i ≤ 6*G.w i := by
      rw [w,mul_sum]
      exact sum_le_sum fun j _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (point i hi j) (G.E_nonneg i j)
    linarith only [b,G.wx hi]
  have t := sum_le_sum row
  rw [← mul_sum] at t
  exact t

private lemma outerCases
    (data : m = 24 ∧ (G.h = 3 ∨ G.h = 9) ∨ m = 26 ∧ (G.h = 7 ∨ G.h = 9) ∨
      m = 30 ∧ (G.h = 3 ∨ G.h = 5 ∨ G.h = 7)) : False := by
  have bounds (i) :
      61 ≤ vN+16 - 4*(∑ j, G.K i j) ∧ vN+16+4*((∑ j, G.K i j)-2*G.K i i) ≤ 189 := by
    cases i with
    | none => rw [C.kbase]; simp only [K]; omega
    | some i =>
      rw [krow i]
      simp only [K,G.ed,if_true]
      rcases G.xy i with a|a
      · have := C.upperX i a
        rw [G.wx a,G.xX a]; omega
      · have l : G.countA i G.X ≤ G.h := G.nLe i _
        have := C.ty a
        rw [C.wy a,C.xY a]; omega
  have c := C.mass
  have d := totalMass (G := G)
  have nn : 0 ≤ G.yMass := sum_nonneg fun i _ => C.z0 i
  obtain ⟨r,l,u⟩ := C.redBounds
  rcases data with ⟨hm,h|h⟩|⟨hm,h|h⟩|⟨hm,h|h|h⟩
  · have := C.capX 3 (by omega)
    have yb (i : V) (hi : i ∈ G.Y) : G.z i ≤ 2 := by
      have v : G.countA i G.X ≤ G.h := G.nLe i _
      have := C.ty hi
      omega
    obtain ⟨x,y⟩ := C.errors 3 2 (by omega) yb
    rw [h] at y
    apply C.exclude 61 189 (-35) 680 51 (by omega) bounds 19 53106615 55901699
      (by decide) (by decide) (by decide) (by rw [hm]; decide) (by rw [hm]; decide) <;>
      subst m <;> norm_num at x y ⊢ <;> omega
  · have := C.capX 6 (by omega)
    have yb (i : V) (hi : i ∈ G.Y) : G.z i ≤ 1 := by
      have := C.upperY hi 4 (fun j hj => by have := C.lowerX j hj; omega)
      have := G.d0 i G.X
      omega
    obtain ⟨x,y⟩ := C.errors 6 1 (by omega) yb
    have := C.nineSquare hm h
    have := (C.sqBounds 6 1 (by omega) yb).2
    rw [h] at y
    apply C.exclude 61 189 (-35) 680 51 (by omega) bounds 18 50311530 53106614
      (by decide) (by decide) (by decide) (by rw [hm]; decide) (by rw [hm]; decide) <;>
      subst m <;> norm_num at x y ⊢ <;> omega
  · have := C.capX 5 (by omega)
    have yb (i : V) (hi : i ∈ G.Y) : G.z i ≤ 3 := by
      have := C.upperY hi 3 (fun j hj => by have := C.lowerX j hj; omega)
      have := G.d0 i G.X
      omega
    obtain ⟨x,y⟩ := C.errors 5 3 (by omega) yb
    rw [h] at y
    apply C.exclude 61 189 (-35) 680 51 (by omega) bounds 19 58285572 61353233
      (by decide) (by decide) (by decide) (by rw [hm]; decide) (by rw [hm]; decide) <;>
      subst m <;> norm_num at x y ⊢ <;> omega
  · have := C.capX 6 (by omega)
    have yb (i : V) (hi : i ∈ G.Y) : G.z i ≤ 1 := by
      have := C.upperY hi 4 (fun j hj => by have := C.lowerX j hj; omega)
      have := G.d0 i G.X
      omega
    obtain ⟨x,y⟩ := C.errors 6 1 (by omega) yb
    rw [h] at y
    apply C.exclude 61 189 (-35) 680 51 (by omega) bounds 19 58285572 61353233
      (by decide) (by decide) (by decide) (by rw [hm]; decide) (by rw [hm]; decide) <;>
      subst m <;> norm_num at x y ⊢ <;> omega
  · have := C.capX 3 (by omega)
    have yb (i : V) (hi : i ∈ G.Y) : G.z i ≤ 2 := by
      have v : G.countA i G.X ≤ G.h := G.nLe i _
      have := C.ty hi
      omega
    obtain ⟨x,y⟩ := C.errors 3 2 (by omega) yb
    rw [h] at y
    apply C.exclude 61 189 (-35) 680 51 (by omega) bounds 21 76388626 80026178
      (by decide) (by decide) (by decide) (by rw [hm]; decide) (by rw [hm]; decide) <;>
      subst m <;> norm_num at x y ⊢ <;> omega
  · have := C.capX 4 (by omega)
    have yb (i : V) (hi : i ∈ G.Y) : G.z i ≤ 3 := by
      have v : G.countA i G.X ≤ G.h := G.nLe i _
      have := C.ty hi
      omega
    obtain ⟨x,y⟩ := C.errors 4 3 (by omega) yb
    rw [h] at y
    apply C.exclude 61 189 (-35) 680 51 (by omega) bounds 21 76388626 80026178
      (by decide) (by decide) (by decide) (by rw [hm]; decide) (by rw [hm]; decide) <;>
      subst m <;> norm_num at x y ⊢ <;> omega
  · have := C.capX 5 (by omega)
    have yb (i : V) (hi : i ∈ G.Y) : G.z i ≤ 4 := by
      have v : G.countA i G.X ≤ G.h := G.nLe i _
      have := C.ty hi
      omega
    obtain ⟨x,y⟩ := C.errors 5 4 (by omega) yb
    rw [h] at y
    apply C.exclude 61 189 (-35) 680 51 (by omega) bounds 21 76388626 80026178
      (by decide) (by decide) (by decide) (by rw [hm]; decide) (by rw [hm]; decide) <;>
      subst m <;> norm_num at x y ⊢ <;> omega


private lemma short22 (hm : m = 22) (small : G.h ≤ 5) : False := by
  have c := C.mass
  have d := totalMass (G := G)
  have nn : 0 ≤ G.ySquare := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have nx : 0 ≤ G.xSquare := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨r,l,u⟩ := C.redBounds
  obtain ⟨x,y⟩ := C.errors 4 3 (by omega) (fun i hi => by
    have v : G.countA i G.X ≤ G.h := G.nLe i _
    have := C.ty hi; omega)
  have a := C.capX 4 (by omega)
  have b := C.small
  have alt : G.h = 3 ∨ G.h = 5 := by omega
  apply C.exclude 45 150 18 765 67 (by omega) (C.kBounds (.inr ⟨hm,small⟩)) 18
    45559746 48090842 (by decide) (by decide) (by decide) (by rw [hm]; decide) (by rw [hm]; decide) <;>
      subst m <;> rcases alt with e|e <;> rw [e] at y <;> norm_num at x y ⊢ <;> omega

end Classes

private def between (i j : V) := ∑ k, G.A j k * G.E i k
private def entry (i j : V) := 6*G.A i j-2-G.w i+(if i = j then 9 else 0)+
  2*G.between i j + (5+2*G.x p j)*G.E i j
private def cube (i : V) := ∑ j, ∑ k, G.E i j * G.E j k * G.E i k
private def squares (i : V) (s : Finset V) := ∑ j ∈ s, G.E i j ^ 2

namespace Classes
variable {G : BookGraph (4*m+13) m (m+6)} (C : Classes G)
include C

-- Apply the square identity to a single column of the deficit matrix.
private lemma colNorm (f : Option V → ℤ) :
    (∑ j, (∑ k, G.B j k * f k)^2) + 4*(∑ j, ∑ k, f j * G.K j k * f k) =
    (vN+16)*∑ k, f k^2 := by
  have row (j) :
      (∑ k, G.B j k * f k)^2 = ∑ i, ∑ k, G.B i j*G.B j k*(f i*f k) := by
    rw [sq,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [G.symB i j]; ring
  have col (i) :
      (∑ j, ∑ k, G.B i j*G.B j k*(f i*f k)) =
        (vN+16)*f i^2 - 4*∑ k, f i*G.K i k*f k := by
    rw [sum_comm]
    simp only [← sum_mul,C.squareB,sub_mul,ite_mul,zero_mul,sum_sub_distrib,
      sum_ite_eq,mem_univ,if_true]
    rw [sq,mul_sum]
    congr 1
    exact sum_congr rfl fun k _ => by ring
  simp_rw [row]
  rw [sum_comm]
  simp only [col,sum_sub_distrib,← mul_sum,sub_add_cancel]

private lemma column {i : V} (hi : i ∈ G.X) :
    (G.w i+1)^2 + (∑ j ∈ G.X, G.entry i j^2) + (∑ j ∈ G.Y, G.entry i j^2) +
      4*(36+2*G.D i G.X+9*G.squares i G.X+6*G.squares i G.Y+G.cube i) =
      (vN+16)*(10+G.squares i G.X+G.squares i G.Y) := by
  let f := G.K (some i)
  have fs (j : V) : f (some j) = G.E i j + if i = j then 3 else 0 := by
    simp only [f,K,G.xX hi]; split <;> ring
  have fn : f none = 1 := by simp [f,K,G.xX hi]
  have dot (j : V) : (∑ k, G.B (some j) k * f k) = G.entry i j := by
    rw [Fintype.sum_option]
    simp only [fs,fn,B,entry,between,mul_add,add_mul,sub_mul,ite_mul,mul_ite,
      zero_mul,mul_zero,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq,mem_univ,if_true]
    simp only [mul_assoc,← mul_sum,G.symm j i]
    unfold w
    by_cases e : i = j
    · subst j; simp [G.xX hi]; ring
    simp [e,Ne.symm e]; ring
  have base : (∑ k, G.B none k * f k) = G.w i+1 := by
    rw [Fintype.sum_option]
    simp [fs,fn,B,sum_add_distrib,w]; ring
  have q (j : V) : f (some j)^2 = G.E i j^2 + if i = j then 9 else 0 := by
    by_cases e : i = j
    · subst j; simp [fs,G.ed]
    simp [fs,e]
  have xx : (∑ j, G.E i j^2) = G.squares i G.X + G.squares i G.Y := (G.splitXY _).symm
  have norm : (∑ j, f j^2) = 10+G.squares i G.X+G.squares i G.Y := by
    rw [Fintype.sum_option,fn]
    simp [q,sum_add_distrib,xx]; ring
  have xf : (∑ j, f (some j)*G.x p j) = -(G.D i G.X+3) := by
    rw [G.xs _ C.range]
    simp [fs,sum_add_distrib,hi,D]
  have xq : (∑ j, f (some j)^2*G.x p j) = -(G.squares i G.X+9) := by
    rw [G.xs _ C.range]
    simp [q,sum_add_distrib,hi,squares]
  have inner (j : V) : (∑ k, f (some j)*G.K (some j) k*f k) =
      -(f (some j)*G.x p j) - 3*(f (some j)^2*G.x p j) +
      ∑ k, f (some j)*G.E j k*f (some k) := by
    rw [Fintype.sum_option]
    simp only [fn,K,mul_sub,mul_ite,sub_mul,ite_mul,mul_zero,zero_mul,
      sum_sub_distrib,sum_ite_eq,mem_univ,if_true]
    ring
  have prod (j k : V) :
      f (some j)*G.E j k*f (some k) = G.E i j*G.E j k*G.E i k +
        (if i = j then 3*G.E i k^2 else 0) + (if i = k then 3*G.E i j^2 else 0) := by
    by_cases a : i = j
    · subst j; by_cases b : i = k <;> simp [fs,G.ed,b]; ring
    by_cases b : i = k
    · subst k; simp [fs,G.ed,a,G.E_symm j i]; ring
    simp [fs,a,b]
  have form : (∑ j, ∑ k, f j*G.K j k*f k) =
      36+2*G.D i G.X+9*G.squares i G.X+6*G.squares i G.Y+G.cube i := by
    have z : (∑ k, f none*G.K none k*f k) = 3-(∑ j, f (some j)*G.x p j) := by
      rw [Fintype.sum_option]
      simp only [fn,K,one_mul,mul_one,neg_mul,sum_neg_distrib,sub_eq_add_neg]
      simp_rw [mul_comm (G.x p _)]
    rw [Fintype.sum_option,z]
    simp only [inner,prod,sum_add_distrib,sum_sub_distrib,sum_neg_distrib,← mul_sum,
      sum_ite_eq,mem_univ,if_true,xf,xq,xx]
    rw [sum_comm (f := fun j k => if i = j then 3*G.E i k^2 else 0)]
    simp only [sum_ite_eq,mem_univ,if_true,← mul_sum,xx]
    unfold cube
    ring
  have t := C.colNorm f
  rw [form,norm,Fintype.sum_option,base] at t
  simp_rw [dot] at t
  rw [← G.splitXY] at t
  linarith only [t]

private lemma colY {i y : V} (hi : i ∈ G.X) (hy : y ∈ G.Y) :
    G.entry i y^2 ≤ G.w y^2 + 2*G.w y*G.E i y + G.E i y^2 := by
  have e := C.comm hi hy
  have ne : i ≠ y := fun e => (mem_compl.mp hy) (e ▸ hi)
  simp_rw [mul_comm (G.E i _) (G.A y _)] at e
  have b : G.entry i y = 2*G.between y i-G.w y+3*G.E i y := by
    unfold entry between
    rw [if_neg ne,C.xY hy]
    linarith only [e,G.wx hi,C.wy hy]
  have lo : 0 ≤ G.between y i := sum_nonneg fun k _ => mul_nonneg (G.a0 i k) (G.E_nonneg y k)
  have up : G.between y i ≤ G.w y-G.E i y := by
    have t := single_le_sum (s := univ) (f := fun k => G.E y k - G.A i k*G.E y k)
      (fun k _ => sub_nonneg.mpr (mul_le_of_le_one_left (G.E_nonneg y k) (G.a1 i k))) (mem_univ i)
    rw [sum_sub_distrib,G.loopless,G.E_symm y i] at t
    unfold between w
    linarith
  nlinarith only [mul_nonneg (show 0 ≤ G.w y+G.E i y-G.entry i y by omega)
    (show 0 ≤ G.w y+G.E i y+G.entry i y by have := G.E_nonneg i y; omega)]

omit C in
private lemma cubeBound (i : V) :
    G.cube i ≤ ∑ j, G.E i j^2*(G.w j-G.E i j) := by
  let f := fun j k => G.E i j^2*(G.E j k - if i = k then G.E i j else 0)
  have e (j k : V) : 2*(G.E i j*G.E j k*G.E i k) ≤ f j k + f k j := by
    by_cases a : i = j
    · subst j; simp [f,G.ed,G.E_symm k i]
    by_cases b : i = k
    · subst k; simp [f,G.ed,G.E_symm j i]
    simp only [f,if_neg a,if_neg b,sub_zero,G.E_symm k j]
    nlinarith only [mul_nonneg (sq_nonneg (G.E i j-G.E i k)) (G.E_nonneg j k)]
  have t := sum_le_sum (s := univ) (fun j _ => sum_le_sum (s := univ) (fun k _ => e j k))
  simp only [sum_add_distrib,← mul_sum] at t
  rw [sum_comm (f := fun j k => f k j)] at t
  simp only [f,← mul_sum,sum_sub_distrib,sum_ite_eq,mem_univ,if_true] at t
  unfold cube w
  linarith only [t]

omit C in
private lemma sqMin (i : V) (s : Finset V) : G.D i s ≤ G.squares i s :=
  sum_le_sum fun j _ => by linarith [convex (-G.E i j)]

private lemma flatNine (h : G.h = 9) (m0 : m = 22) : False := by
  have flat (i : V) (hi : i ∈ G.Y) : G.z i = 0 := by
    have := C.upperY hi 4 (fun j hj => by have := C.lowerX j hj; omega)
    have := G.d0 i G.X; have := C.z0 i; omega
  have wy (y : V) (hy : y ∈ G.Y) : G.w y = 2 := by rw [C.wy hy,flat y hy]; decide
  obtain ⟨i,hi,zi⟩ : ∃ i ∈ G.X, G.z i = 6 := by
    by_contra! e
    have b := sum_le_sum (s := G.X) (f := G.z) (g := fun _ => (5 : ℤ))
      (fun i hi => by have := C.upperX i hi; have := e i hi; omega)
    rw [const_sum] at b
    change _ ≤ G.h*5 at b
    have t : (∑ i ∈ G.X, G.z i) + ∑ j ∈ G.Y, G.z j = G.massZ := G.splitXY G.z
    rw [sum_eq_zero flat] at t
    have := C.mass
    omega
  have full : G.countA i G.X+1 = G.h := by have := C.tx hi; omega
  have di : G.D i G.X = 0 := by
    have t := C.zx hi
    have v (j : V) (hj : j ∈ G.X) :
        G.A i j*G.z j = G.z j - if i = j then G.z i else 0 := by
      by_cases ne : i = j
      · subst j; simp [G.loopless]
      simp [ne,G.tightX hi full hj ne]
    unfold massZ Z at t
    rw [← G.splitXY,← G.splitXY (fun j => G.A i j*G.z j),sum_eq_zero flat,
      sum_eq_zero (s := G.Y) (fun j hj => by rw [flat j hj,mul_zero]),sum_congr rfl v,
      sum_sub_distrib,sum_ite_eq,if_pos hi] at t
    omega
  have ex (j : V) (hj : j ∈ G.X) : G.E i j = 0 := by
    have := G.dLe i hj; have := G.E_nonneg i j; omega
  have qx : G.squares i G.X = 0 := sum_eq_zero fun j hj => by rw [ex j hj]; decide
  have wi : G.w i = 12 := by rw [G.wx hi,zi]; decide
  have qy := sqMin (G := G) i G.Y
  have dy : G.D i G.Y = 12 := by
    have e : G.D i G.X + G.D i G.Y = G.w i := G.splitXY (G.E i)
    omega
  have cube : G.cube i ≤ G.squares i G.Y := by
    have t := cubeBound (G := G) i
    rw [← G.splitXY,sum_eq_zero (s := G.X) (fun j hj => by rw [ex j hj]; ring),zero_add] at t
    refine t.trans (sum_le_sum fun j hj => ?_)
    rw [wy j hj]
    rcases eq_or_ne (G.E i j) 0 with a|a
    · rw [a]; decide
    exact mul_le_of_le_one_right (sq_nonneg _) (by have := G.E_nonneg i j; omega)
  have ys : (∑ j ∈ G.Y, G.entry i j^2) ≤ 416 + G.squares i G.Y := by
    have t := sum_le_sum (s := G.Y) (fun j hj => (C.colY hi hj).trans
      (show _ ≤ 2^2 + 2*2*G.E i j + G.E i j^2 by rw [wy j hj]))
    rw [sum_add_distrib,sum_add_distrib,const_sum,G.sizes,← mul_sum] at t
    change _ ≤ _ + 2*2*G.D i G.Y + G.squares i G.Y at t
    omega
  have st : ∑ j ∈ G.X, G.between i j = 48 := by
    unfold between
    rw [sum_comm]
    have pt (k : V) (_ : k ∈ univ) : (∑ j ∈ G.X, G.A j k * G.E i k) = 4*G.E i k := by
      simp_rw [fun j => G.symm j k]
      rw [← sum_mul]
      change G.countA k G.X * _ = _
      rcases G.xy k with hk|hk
      · rw [ex k hk]; ring
      rw [show G.countA k G.X = 4 by have := C.ty hk; have := flat k hk; omega]
    rw [sum_congr rfl pt,← mul_sum]
    change 4*G.w i = _
    omega
  have point (j : V) (hj : j ∈ G.X) :
      G.entry i j^2 ≤ 64+16*G.between i j + if i = j then 105 else 0 := by
    have u : G.between i j ≤ 12 := by
      rw [← wi]
      exact sum_le_sum fun k _ => mul_le_of_le_one_left (G.E_nonneg i k) (G.a1 j k)
    have l : 0 ≤ G.between i j := sum_nonneg fun k _ => mul_nonneg (G.a0 j k) (G.E_nonneg i k)
    rw [entry,wi,ex j hj]
    by_cases e : i = j
    · subst j; rw [if_pos rfl,if_pos rfl,G.loopless]; nlinarith [mul_nonneg l (sub_nonneg.mpr u)]
    rw [if_neg e,if_neg e,G.tightX hi full hj e]; nlinarith [mul_nonneg l (sub_nonneg.mpr u)]
  have x := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,const_sum,← mul_sum,st,sum_ite_eq,if_pos hi] at x
  have e := C.column hi
  rw [show (m : ℤ) = 22 by omega,wi] at e
  norm_num at e
  unfold BookGraph.h at h
  omega


end Classes

private def portion (i j : V) := ∑ y ∈ G.Y, G.A j y*G.E i y
private def spill (i : V) := ∑ y ∈ G.Y, G.z y * G.E i y

namespace Classes
variable {G : BookGraph (4*m+13) m (m+6)} (C : Classes G)
include C

private lemma totals (h : G.h = 7) (hm : m = 22) :
    (∀ y ∈ G.Y, G.z y = 0 ∨ G.z y = 1) ∧
    (∀ i ∈ G.X, G.z i = 4 ∨ G.z i = 5) ∧
    32 ≤ G.xMass ∧ G.xMass ≤ 35 ∧
    (∑ i ∈ G.X, G.D i G.X) = 4*(35-G.xMass) + 3*G.yMass := by
  have two (i : V) (hi : i ∈ G.Y) : G.z i ≤ 2 := by
    have := C.upperY hi 3 (fun j hj => by have := C.lowerX j hj; omega)
    have := G.d0 i G.X
    omega
  have a := C.crossBound 3 2 (by omega) two
  have b := C.mass
  have mass47 : G.massZ = 47 := by omega
  have c := totalMass (G := G)
  have d := C.capX 5 (by omega)
  have ys (i : V) (hi : i ∈ G.Y) : G.z i = 0 ∨ G.z i = 1 := by
    have := C.weightBound i 5 (by omega)
    have := C.ty hi; have := G.d0 i G.X; have := C.zy hi; have := C.z0 i
    omega
  have exactD : ∑ i ∈ G.X, G.D i G.X = (∑ i ∈ G.X, G.z i*(5-G.z i)) + 3*G.yMass := by
    have swap : (∑ i ∈ G.X, G.Z i) = ∑ j, G.z j*G.countA j G.X := by
      unfold Z countA
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [G.symm j i,mul_comm]
    have x (i : V) (hi : i ∈ G.X) :
        G.z i*G.countA i G.X = 6*G.z i-G.z i*(5-G.z i) := by
      rw [show G.countA i G.X = G.z i+1 by have := C.tx hi; omega]; ring
    have y (i : V) (hi : i ∈ G.Y) : G.z i*G.countA i G.X = 4*G.z i := by
      have := C.ty hi
      rcases ys i hi with e|e <;> rw [e] <;> omega
    rw [← G.splitXY,sum_congr rfl x,sum_congr rfl y,sum_sub_distrib,← mul_sum,← mul_sum] at swap
    have t := sum_congr (s₁ := G.X) rfl fun i hi => (C.zx hi).symm
    rw [sum_sub_distrib,sum_sub_distrib,const_sum,swap] at t
    change _ = G.h*G.massZ - G.xMass - (6*G.xMass - _ + 4*G.yMass) at t
    rw [h] at t
    linarith only [t,c]
  have u := sum_le_sum (s := G.X) (fun i hi => (G.dW i G.X).trans (G.wx hi).le)
  rw [← mul_sum] at u
  change _ ≤ 2*G.xMass at u
  have r (j : V) (hj : j ∈ G.X) : 3 ≤ G.z j ∧ G.z j ≤ 5 := by
    have := C.lowerX j hj; have := C.upperX j hj; omega
  have t := sum_le_sum (s := G.X) (f := fun j => 3*(5-G.z j)) (g := fun j => G.z j*(5-G.z j))
    (fun j hj => mul_le_mul_of_nonneg_right (r j hj).1 (sub_nonneg.mpr (r j hj).2))
  rw [← mul_sum,sum_sub_distrib,const_sum] at t
  change 3*(G.h*5-G.xMass) ≤ _ at t
  have xs (i : V) (hi : i ∈ G.X) : G.z i = 4 ∨ G.z i = 5 := by
    by_contra! no
    have zi : G.z i = 3 := by have := r i hi; omega
    have cnt : G.countA i G.X = 4 := by have := C.tx hi; omega
    have e : (∑ j ∈ G.X, G.A i j*G.z j) ≤ 5*G.countA i G.X := by
      rw [countA,mul_sum]
      exact sum_le_sum fun j hj => by rw [mul_comm (5:ℤ)]; exact mul_le_mul_of_nonneg_left (r j hj).2 (G.a0 i j)
    have w : (∑ j ∈ G.Y, G.A i j*G.z j) ≤ G.yMass :=
      sum_le_sum fun j _ => mul_le_of_le_one_left (C.z0 j) (G.a1 i j)
    have k := C.zx hi
    have := G.dW i G.X
    have := G.wx hi
    unfold Z at k
    rw [← G.splitXY] at k
    have mx : G.xMass ≤ 31 := by omega
    have adj (j : V) (hj : j ∈ G.X) (aij : G.A i j = 0) : G.z j = 3 := by
      have pt (k : V) (hk : k ∈ G.X) : 0 ≤ (1-G.A i k)*(G.z k-3) :=
        mul_nonneg (sub_nonneg.mpr (G.a1 i k)) (sub_nonneg.mpr (r k hk).1)
      have t' := single_le_sum (f := fun k => (1-G.A i k)*(G.z k-3)) pt hj
      rw [aij] at t'
      simp only [sub_mul,one_mul,mul_sub,sum_sub_distrib,← sum_mul,const_sum] at t'
      unfold countA at cnt
      unfold xMass at c d mx
      unfold BookGraph.h at h
      have := r j hj
      omega
    have v (j : V) (hj : j ∈ G.X) : G.z j-3 ≤ 2*G.A i j := by
      rcases G.zero_one i j with l|l
      · rw [l,adj j hj l]; decide
      have := r j hj; omega
    have v' := sum_le_sum v
    rw [sum_sub_distrib,const_sum,← mul_sum] at v'
    change G.xMass-G.h*3 ≤ 2*G.countA i G.X at v'
    omega
  have e : (∑ i ∈ G.X, G.z i*(5-G.z i)) = 4*(35-G.xMass) := by
    have f (i : V) (hi : i ∈ G.X) : G.z i*(5-G.z i) = 4*(5-G.z i) := by
      rcases xs i hi with z|z <;> rw [z]; decide
    rw [sum_congr rfl f,← mul_sum,sum_sub_distrib,const_sum]
    change 4*(G.h*5-G.xMass) = _
    rw [h]; ring
  rw [e] at exactD
  exact ⟨ys,xs,by omega,by omega,exactD⟩

omit C in
private lemma spillSum (i : V) (ys : ∀ y ∈ G.Y, G.z y = 0 ∨ G.z y = 1) :
    0 ≤ G.spill i ∧ G.spill i ≤ G.D i G.Y := by
  constructor
  · exact sum_nonneg fun y hy => mul_nonneg (by have := ys y hy; omega) (G.E_nonneg i y)
  exact sum_le_sum fun y hy => mul_le_of_le_one_left (G.E_nonneg i y) (by have := ys y hy; omega)

private lemma portionSum (h : G.h = 7) (i : V) :
    (∑ j ∈ G.X, G.portion i j) = 3*G.D i G.Y + G.spill i := by
  unfold portion D spill
  rw [sum_comm,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  simp_rw [fun j => G.symm j y]
  rw [← sum_mul]
  change G.countA y G.X * _ = _
  rw [show G.countA y G.X = 3+G.z y by have := C.ty hy; omega]; ring

omit C in
private lemma portionBounds (i j : V) : 0 ≤ G.portion i j ∧ G.portion i j ≤ G.D i G.Y :=
  ⟨sum_nonneg fun y _ => mul_nonneg (G.a0 j y) (G.E_nonneg i y),
   sum_le_sum fun y _ => mul_le_of_le_one_left (G.E_nonneg i y) (G.a1 j y)⟩

private lemma ordinary {i j : V} (hi : i ∈ G.X) (hj : j ∈ G.X) (h : G.h = 7)
    (zj : G.z j = 5) :
    G.entry i j = 4-G.w i + 2*G.D i G.X + G.E i j + 2*G.portion i j +
      if i = j then 3 else 0 := by
  have full : G.countA j G.X + 1 = G.h := by have := C.tx hj; omega
  have t : G.between i j = G.D i G.X-G.E i j+G.portion i j := by
    have pt (k : V) (hk : k ∈ G.X) :
        G.A j k * G.E i k = G.E i k - if j = k then G.E i j else 0 := by
      by_cases a : j = k
      · subst k; simp [G.loopless]
      simp [a,G.tightX hj full hk a]
    unfold between D portion
    rw [← G.splitXY,sum_congr rfl pt,sum_sub_distrib,sum_ite_eq,if_pos hj]
  rw [entry,t,G.xX hj,G.symm i j]
  by_cases e : i = j
  · subst j; simp [G.loopless]; ring
  rw [G.tightX hj full hi (Ne.symm e)]
  simp [e]; ring

private lemma normY (h : G.h = 7) (hm : m = 22) (i : V) (hi : i ∈ G.X) :
    (∑ y ∈ G.Y, G.entry i y^2) ≤ 376 + 12*G.yMass + 4*G.D i G.Y +
      4*G.spill i + G.squares i G.Y := by
  have ys := (C.totals h hm).1
  have pt (y : V) (hy : y ∈ G.Y) : G.entry i y^2 ≤
      4+12*G.z y+4*G.E i y+4*(G.z y*G.E i y)+G.E i y^2 := by
    have e := C.colY hi hy
    rw [C.wy hy] at e
    rcases ys y hy with z|z <;> rw [z] at e ⊢ <;> linarith
  have b := sum_le_sum pt
  simp only [sum_add_distrib,← mul_sum,const_sum,G.sizes] at b
  unfold yMass D spill squares
  linarith only [b,h,show (m : ℤ) = 22 by omega]


private lemma clique (h : G.h = 7) (hm : m = 22) (full : ∀ i ∈ G.X, G.z i = 5) : False := by
  obtain ⟨ys,_,_,_,dt⟩ := C.totals h hm
  have sm : G.xMass = 35 := by
    unfold xMass
    rw [sum_congr rfl full,const_sum]
    change G.h*5 = _
    omega
  have sy : G.yMass = 12 := by have := totalMass (G := G); have := C.mass; omega
  obtain ⟨i,hi,di⟩ : ∃ i ∈ G.X, G.D i G.X ≤ 5 := by
    by_contra! e
    have t := sum_le_sum (s := G.X) (f := fun _ => (6 : ℤ)) (g := fun j => G.D j G.X)
      fun j hj => by have := e j hj; omega
    rw [const_sum] at t
    change G.h*6 ≤ _ at t
    omega
  have wi : G.w i = 10 := by rw [G.wx hi,full i hi]; decide
  have de : G.D i G.X + G.D i G.Y = 10 := (G.splitXY (G.E i)).trans wi
  have no (y : V) (hy : y ∈ G.Y) (zy : G.z y = 1) : G.E i y = 0 := by
    have := C.zlower y 5 (fun j hj => (full j hj).ge)
    have := C.zy hy
    have := C.ty hy
    have := G.dLe y hi
    have := G.E_nonneg y i
    rw [G.E_symm]
    omega
  have sp : G.spill i = 0 := by
    apply sum_eq_zero
    intro y hy
    rcases ys y hy with z|z
    · rw [z,zero_mul]
    rw [no y hy z,mul_zero]
  have cb : G.cube i ≤ 9*G.squares i G.X + G.squares i G.Y := by
    have c := cubeBound (G := G) i
    rw [← G.splitXY] at c
    refine c.trans (add_le_add ?_ ?_)
    · rw [squares,mul_sum]
      apply sum_le_sum
      intro j hj
      rw [G.wx hj,full j hj,mul_comm (9:ℤ)]
      rcases eq_or_ne (G.E i j) 0 with a|a
      · rw [a]; decide
      exact mul_le_mul_of_nonneg_left (by have := G.E_nonneg i j; omega) (sq_nonneg _)
    · apply sum_le_sum
      intro y hy
      rcases eq_or_ne (G.E i y) 0 with a|a
      · simp [a]
      rw [C.wy hy,(ys y hy).resolve_right (fun z => a (no y hy z))]
      exact mul_le_of_le_one_right (sq_nonneg _) (by have := G.E_nonneg i y; omega)
  let d := G.D i G.X
  let e := G.D i G.Y
  let c := 2*d-6
  have px (j : V) (hj : j ∈ G.X) :
      G.entry i j^2 ≤ c^2 + 2*c*G.E i j + G.E i j^2 + 4*(c+e)*G.portion i j +
        4*e*G.E i j + if i = j then 9+6*c+12*e else 0 := by
    have z := C.ordinary hi hj h (full j hj)
    rw [wi,show 4-10+2*G.D i G.X = c by unfold c d; ring] at z
    have t := portionBounds (G := G) i j
    have l : 0 ≤ G.portion i j := t.1
    have u : G.portion i j ≤ e := t.2
    have q := mul_le_mul_of_nonneg_left u (G.E_nonneg i j)
    by_cases ne : i = j
    · subst j
      rw [if_pos rfl,G.ed] at z ⊢
      rw [z]
      nlinarith only [u,mul_le_mul_of_nonneg_left u l]
    rw [if_neg ne] at z ⊢
    rw [z]
    nlinarith only [q,mul_le_mul_of_nonneg_left u l]
  have ux := sum_le_sum px
  simp only [sum_add_distrib,← mul_sum,const_sum,sum_ite_eq,hi,if_true,C.portionSum h,sp] at ux
  change _ ≤ G.h*c^2+2*c*d+G.squares i G.X+4*(c+e)*(3*e+0)+4*e*d+(9+6*c+12*e) at ux
  have eq := C.column hi
  rw [show (m : ℤ) = 22 by omega,wi] at eq
  have uy := C.normY h hm i hi
  have qx := sqMin (G := G) i G.X
  have qy := sqMin (G := G) i G.Y
  have nn := G.d0 i G.X
  unfold c d e at ux
  rw [h,show G.D i G.Y = 10-G.D i G.X by omega] at ux
  interval_cases G.D i G.X <;> norm_num at eq ux <;> omega


end Classes

-- The missing pair has two incidence counts, one at each endpoint.
-- All quantities below are integral. The first bound on the cubic form
-- restricts the two row variances, and the second eliminates equality.
set_option maxHeartbeats 6000000 in
private lemma pairArithmetic (e f t r b l g v q w : ℤ)
    (er : 0 ≤ e ∧ e ≤ 4) (fr : 0 ≤ f ∧ f ≤ e) (tr : 0 ≤ t ∧ t ≤ 8-e)
    (zero : e = 0 → 3 ≤ t)
    (rr : 0 ≤ r ∧ r ≤ e ∧ (8-e-t+r)%2 = 0)
    (br : 0 ≤ b ∧ b ≤ e) (lr : 0 ≤ l ∧ l ≤ e ∧ l ≤ r+b)
    (gg : 0 ≤ g ∧ 3-e-t ≤ g) (vv : 0 ≤ v)
    (cb : q ≤ 9*(8-e-t+2*g)+(8-t)*t^2+e+2*l+6*v)
    (energy :
      let d := 8-e
      let c := 2*d-4
      let n := d-t
      let x := t^2+n+2*g
      let y := e+2*v
      117*(10+x+y) ≤ 81+544+4*e+4*l+y+4*(36+2*d+9*x+6*y+q) +
        ((c+3-2*t)^2 + 4*(c+3-2*t+e)*r +
         (c-6+t)^2 + 4*(c-6+t+e)*b +
         5*c^2+2*c*n+(n+2*g)+4*(c+e+1)*(3*e+l-r-b)+4*e*g))
    (sharp : v = 0 → (t ≤ 1 ∨ g = 0) → t ≤ 2 → g ≤ 3 →
      q ≤ 18+2*e+2*f+2*t+2*t*(8-f-t)+16*g+5*g*(g-1)+6*(r+b-l+e-l)+w ∧
        w ≤ 3*e*(e-1) ∧ w ≤ e+2*l) : False := by
  dsimp only at energy
  have hh : (e = 3 ∧ t = 0 ∧ g = 0 ∧ v = 0) ∨
      (e = 2 ∧ t = 0 ∧ g = 1 ∧ v = 0) ∨ (e = 2 ∧ t = 1 ∧ g = 0 ∧ v = 0) ∨
      (e = 1 ∧ t = 0 ∧ (g = 2 ∨ g = 3) ∧ v = 0) ∨
      (e = 1 ∧ t = 1 ∧ (g = 1 ∨ g = 2) ∧ v = 0) ∨
      (e = 1 ∧ t = 2 ∧ g = 0 ∧ v = 0) := by
    clear sharp
    obtain ⟨le,ue⟩ := er
    have lt := tr.1
    have ut : t ≤ 8 := by omega
    interval_cases e <;> interval_cases t <;> norm_num at energy cb <;> omega
  have sh := sharp (by omega) (by omega) (by omega) (by omega)
  clear cb sharp
  rcases hh with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl|rfl,rfl⟩|⟨rfl,rfl,rfl|rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
      norm_num at energy sh <;> omega


private def chooseTwo (a : ℤ) := a*(a-1)/2
private lemma chooseEq (a : ℤ) : 2*chooseTwo a = a^2-a ∧ 0 ≤ chooseTwo a ∧ a ≤ 1+chooseTwo a := by
  have t := Int.even_iff.mp (Int.even_mul_succ_self (a-1))
  rw [sub_add_cancel,mul_comm] at t
  have z : a*(a-1) = a^2-a := by ring
  have u := convex (-a)
  have v := convex (1-a)
  unfold chooseTwo
  constructor
  · omega
  constructor <;> nlinarith [show 2*(a*(a-1)/2) = a^2-a by omega]

private def pairs (i : V) (s : Finset V) := ∑ k ∈ s, chooseTwo (G.E i k)
private lemma pairSum (i : V) (s : Finset V) :
    G.squares i s = G.D i s + 2*G.pairs i s ∧ 0 ≤ G.pairs i s ∧
    G.D i s ≤ s.card + G.pairs i s := by
  have t := sum_congr (s₁ := s) rfl fun k _ => (chooseEq (G.E i k)).1
  rw [← mul_sum,sum_sub_distrib] at t
  have u := sum_le_sum (s := s) fun k _ => (chooseEq (G.E i k)).2.2
  rw [sum_add_distrib,const_sum,mul_one] at u
  unfold squares D pairs
  exact ⟨by omega, sum_nonneg fun k _ => (chooseEq _).2.1, u⟩

private def form (i : V) (s t : Finset V) :=
  ∑ k ∈ s, ∑ l ∈ t, G.E i k*G.E k l*G.E i l
private lemma formSym (i : V) (s t : Finset V) : G.form i s t = G.form i t s := by
  unfold form
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [G.E_symm l k]; ring

private lemma formSplit (i : V) :
    G.cube i = G.form i G.X G.X + 2*G.form i G.Y G.X + G.form i G.Y G.Y := by
  have t : G.cube i = G.form i G.X G.X + G.form i G.X G.Y +
      (G.form i G.Y G.X + G.form i G.Y G.Y) := by
    unfold cube form
    rw [← sum_add_distrib,← sum_add_distrib,G.splitXY]
    exact sum_congr rfl fun k _ => (G.splitXY _).symm
  rw [t,G.formSym i G.X G.Y]; ring

private structure MissingPair (G : BookGraph (4*m+13) m (m+6)) (i j : V) (s : Finset V) : Prop where
  rows : Classes G
  order : m = 22
  seven : G.h = 7
  left : i ∈ G.X
  right : j ∈ G.X
  zi : G.z i = 4
  zj : G.z j = 4
  gap : G.A i j = 0
  minimal : G.D j G.Y ≤ G.D i G.Y
  rest : ∀ k ∈ s, k ∈ G.X ∧ G.z k = 5
  part : ∀ f : V → ℤ, (∑ k ∈ G.X, f k) = f i+f j+∑ k ∈ s, f k

namespace MissingPair
variable {G : BookGraph (4*m+13) m (m+6)} {i j : Fin (4*m+13)} {s : Finset (Fin (4*m+13))} (P : MissingPair G i j s)
include P

private lemma wi : G.w i = 8 := by rw [G.wx P.left,P.zi]; decide
private lemma wj : G.w j = 8 := by rw [G.wx P.right,P.zj]; decide
private lemma sx : (s.card : ℤ) = 5 := by
  have t := P.part (fun _ => 1)
  simp only [const_sum,mul_one] at t
  have a := P.seven
  unfold h at a
  omega
private lemma sm : G.xMass = 33 ∧ G.yMass = 14 := by
  have a := P.part G.z
  rw [P.zi,P.zj,sum_congr rfl (fun k hk => (P.rest k hk).2),const_sum,P.sx] at a
  have b := P.rows.mass
  have := P.order
  have := P.seven
  have c := Classes.totalMass (G := G)
  change G.xMass = _ at a
  omega
private lemma ys (y : V) (hy : y ∈ G.Y) : G.z y = 0 ∨ G.z y = 1 :=
  (P.rows.totals P.seven P.order).1 y hy

private lemma ai (k : V) (hk : k ∈ s) : G.A i k = 1 := by
  have a := (P.rest k hk).2
  have b := P.rows.tx (P.rest k hk).1
  have := P.seven
  rw [G.symm]
  exact G.tightX (P.rest k hk).1 (by omega) P.left (by rintro rfl; have := P.zi; omega)

private lemma di : G.D i G.X = 8-G.D i G.Y := by
  have e : G.D i G.X + G.D i G.Y = G.w i := G.splitXY (G.E i)
  have := P.wi; omega
private lemma dj : G.D j G.X = 8-G.D j G.Y := by
  have e : G.D j G.X + G.D j G.Y = G.w j := G.splitXY (G.E j)
  have := P.wj; omega
private lemma ds : G.D i s = 8-G.D i G.Y-G.E i j := by
  have t := P.part (G.E i)
  rw [G.ed,zero_add] at t
  change G.D i G.X = G.E i j + G.D i s at t
  have := P.di; omega
private lemma dt : G.D j s = 8-G.D j G.Y-G.E i j := by
  have t := P.part (G.E j)
  rw [G.ed,add_zero,G.E_symm j i] at t
  change G.D j G.X = G.E i j + G.D j s at t
  have := P.dj; omega
private lemma pq : G.squares i G.X = G.E i j ^ 2 + G.squares i s := by
  have t := P.part (fun k => G.E i k^2)
  rw [G.ed,zero_pow (by decide : 2 ≠ 0),zero_add] at t
  exact t

private lemma ycount (y : V) (hy : y ∈ G.Y) :
    G.D y G.X ≤ G.A i y + G.A j y ∨ G.z y = 0 := by
  rcases P.ys y hy with z|z
  · exact .inr z
  left
  have e := P.rows.zy hy
  have c := P.rows.ty hy
  have t : ∑ k ∈ G.X, G.A y k*G.z k ≤ G.Z y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => mul_nonneg (G.a0 y k) (P.rows.z0 k))
  have a := P.part (G.A y)
  change G.countA y G.X = _ at a
  have pt (k : V) (hk : k ∈ s) : G.A y k*G.z k = G.A y k*5 := by rw [(P.rest k hk).2]
  rw [P.part,P.zi,P.zj,sum_congr rfl pt,← sum_mul] at t
  rw [G.symm i y,G.symm j y]
  have := P.seven; have := P.order
  omega

private lemma eRange : 0 ≤ G.D i G.Y ∧ G.D i G.Y ≤ 4 := by
  have t := P.rows.miss i (b := 4) (fun k hk => by
    have := (P.rows.totals P.seven P.order).2.1 k hk; omega) P.left
  have := P.rows.tx P.left
  have := P.zi; have := P.seven; have := P.di
  have := sum_nonneg (s := G.Y) (fun k _ => P.rows.nonnegMiss i k)
  exact ⟨G.d0 i _,by omega⟩

private lemma spRange : G.spill i ≤ G.portion i i + G.portion i j := by
  unfold spill portion
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  rw [← add_mul]
  by_cases e : G.E i y = 0
  · rw [e]; simp
  have := P.ycount y hy; have := G.dLe y P.left; rw [G.E_symm y i] at this
  have := G.a0 i y; have := G.a0 j y; have := G.E_nonneg i y; have := P.ys y hy
  exact mul_le_mul_of_nonneg_right (by omega) (G.E_nonneg i y)

private lemma redParity : (8-G.D i G.Y-G.E i j+G.portion i i)%2 = 0 := by
  have t := Int.even_iff.mp (red_parity G i)
  rw [G.degX P.left,← G.splitXY,P.part,G.loopless,P.gap,zero_mul,zero_mul,zero_add,zero_add] at t
  have e (k : V) (hk : k ∈ s) : G.A i k*G.E i k = G.E i k := by rw [P.ai k hk,one_mul]
  rw [sum_congr rfl e,show (m : ℤ) = 22 by have := P.order; omega] at t
  change ((2*22+5-1)*(22-1)-(G.D i s+G.portion i i))%2 = 0 at t
  rw [P.ds] at t
  omega


private lemma totalX : (∑ k ∈ s, G.D k G.X) = 34+G.D i G.Y+G.D j G.Y := by
  have t := (P.rows.totals P.seven P.order).2.2.2.2
  rw [P.part,P.di,P.dj,P.sm.1,P.sm.2] at t
  omega

private lemma empty (e : G.D i G.Y = 0) : 3 ≤ G.E i j := by
  have f : G.D j G.Y = 0 := by have := P.minimal; have := G.d0 j G.Y; omega
  have full : ∑ k, G.D k G.X = 66 := by
    unfold D
    rw [sum_comm]
    have a (k : V) (hk : k ∈ G.X) : ∑ l, G.E l k = 2*G.z k := by
      simp_rw [fun l => G.E_symm l k]
      exact G.wx hk
    rw [sum_congr rfl a,← mul_sum]
    change 2*G.xMass = _
    rw [P.sm.1]; decide
  have left : ∑ k, G.A i k*G.D k G.X ≤ 50 := by
    have t : ∑ k ∈ G.Y, G.A i k*G.D k G.X ≤ ∑ k ∈ G.Y, G.D k G.X :=
      sum_le_sum fun k _ => mul_le_of_le_one_left (G.d0 k G.X) (G.a1 i k)
    rw [← G.splitXY,P.part,P.di,P.dj,e,f] at full
    rw [← G.splitXY,P.part,G.loopless,P.gap]
    have a := sum_le_sum (s := s) (f := fun k => G.A i k*G.D k G.X) (g := fun k => G.D k G.X)
      fun k _ => mul_le_of_le_one_left (G.d0 k G.X) (G.a1 i k)
    omega
  have b := P.rows.projection P.left
  have sy : ∑ k ∈ G.Y, G.E i k*G.countA k G.X = 0 := by
    apply sum_eq_zero
    intro k hk
    have := G.dLe i hk; have := G.E_nonneg i k
    rw [show G.E i k = 0 by omega,zero_mul]
  have x (k : V) (hk : k ∈ s) : G.E i k*G.countA k G.X = G.E i k*6 := by
    have := P.rows.tx (P.rest k hk).1; have := (P.rest k hk).2; have := P.seven
    rw [show G.countA k G.X = 6 by omega]
  have cj : G.countA j G.X = 5 := by
    have := P.rows.tx P.right; have := P.zj; have := P.seven; omega
  rw [P.sm.1,P.zi,P.seven,← G.splitXY (fun k => G.E i k*G.countA k G.X),sy,P.part,
    G.ed,cj,sum_congr rfl x,← sum_mul] at b
  have := P.ds; unfold D at this e
  omega

private lemma normX :
    let e := G.D i G.Y
    let d := 8-e
    let t := G.E i j
    let n := d-t
    let c := 2*d-4
    let r := G.portion i i
    let b := G.portion i j
    (∑ k ∈ G.X, G.entry i k^2) ≤
      (c+3-2*t)^2 + 4*(c+3-2*t+e)*r + (c-6+t)^2 + 4*(c-6+t+e)*b +
      5*c^2+2*c*n+(n+2*G.pairs i s)+4*(c+e+1)*(3*e+G.spill i-r-b)+4*e*G.pairs i s := by
  intro e d t n c r b
  have ds : G.D i s = n := P.ds
  have ab (k : V) (hk : k = i ∨ k = j) :
      G.between i k = n + G.portion i k := by
    have pt (l : V) (hl : l ∈ s) : G.A k l*G.E i l = G.E i l := by
      rw [G.symm k l]
      have a := (P.rest l hl).1
      have u := (P.rest l hl).2
      have := P.rows.tx a; have := P.seven
      have z : G.z k = 4 := by rcases hk with rfl|rfl; exact P.zi; exact P.zj
      rw [G.tightX a (by omega) (show k ∈ G.X by rcases hk with rfl|rfl; exact P.left; exact P.right)
        (by rintro rfl; omega),one_mul]
    unfold between
    rw [← G.splitXY,P.part,sum_congr rfl pt,G.ed,mul_zero]
    have z : G.A k j = 0 := by rcases hk with rfl|rfl; exact P.gap; exact G.loopless _
    rw [z,zero_mul,zero_add,zero_add,← ds]
    rfl
  have ei : G.entry i i = c+3-2*t+2*r := by
    rw [entry,G.loopless,P.wi,if_pos rfl,ab i (.inl rfl),G.ed]
    unfold r n c; ring
  have ej : G.entry i j = c-6+t+2*b := by
    have ne : i ≠ j := by
      by_contra v
      have a := P.part (fun k => if i = k then (1:ℤ) else 0)
      rw [sum_ite_eq,if_pos P.left,if_pos rfl,if_pos v,sum_ite_eq] at a
      split at a <;> omega
    rw [entry,P.gap,P.wi,if_neg ne,ab j (.inr rfl),G.xX P.right]
    unfold b n c t; ring
  have pt (k : V) (hk : k ∈ s) :
      G.entry i k^2 ≤ c^2+2*c*G.E i k+G.E i k^2+
        4*(c+e+1)*G.portion i k+4*e*chooseTwo (G.E i k) := by
    obtain ⟨xk,zk⟩ := P.rest k hk
    have l := P.rows.ordinary P.left xk P.seven zk
    rw [if_neg (show i ≠ k by rintro rfl; have := P.zi; omega),P.wi,P.di] at l
    have z : G.entry i k = c + G.E i k + 2*G.portion i k := by unfold c d e; linarith
    have a : 0 ≤ G.portion i k ∧ G.portion i k ≤ e := Classes.portionBounds i k
    have q := chooseEq (G.E i k)
    rw [z]
    nlinarith only [mul_le_mul_of_nonneg_left a.2 a.1,
      mul_le_mul_of_nonneg_right q.2.2 a.1,mul_le_mul_of_nonneg_right a.2 q.2.1]
  have u := sum_le_sum pt
  simp only [sum_add_distrib,← mul_sum,const_sum,P.sx] at u
  change _ ≤ 5*c^2+2*c*G.D i s+G.squares i s+_+4*e*G.pairs i s at u
  have ps := P.rows.portionSum P.seven i
  rw [P.part] at ps
  have a : ∑ k ∈ s, G.portion i k = 3*e+G.spill i-r-b := by unfold e r b; omega
  rw [a,(G.pairSum i s).1,ds] at u
  have v : 0 ≤ r ∧ r ≤ e := Classes.portionBounds i i
  have w : 0 ≤ b ∧ b ≤ e := Classes.portionBounds i j
  rw [P.part,ei,ej]
  linarith only [u,mul_le_mul_of_nonneg_left v.2 v.1,mul_le_mul_of_nonneg_left w.2 w.1]


private lemma cubeCoarse :
    G.cube i ≤ 9*(8-G.D i G.Y-G.E i j+2*G.pairs i s)+(8-G.E i j)*G.E i j^2+
      G.D i G.Y+2*G.spill i+6*G.pairs i G.Y := by
  have t := Classes.cubeBound (G := G) i
  rw [← G.splitXY,P.part,G.ed,P.wj] at t
  have upper (k : V) (hk : k ∈ s) :
      G.E i k^2*(G.w k-G.E i k) ≤ 9*G.E i k^2 := by
    rw [G.wx (P.rest k hk).1,(P.rest k hk).2,mul_comm (9:ℤ)]
    rcases eq_or_ne (G.E i k) 0 with a|a
    · simp [a]
    exact mul_le_mul_of_nonneg_left (by have := G.E_nonneg i k; omega) (sq_nonneg _)
  have low (y : V) (hy : y ∈ G.Y) :
      G.E i y^2*(G.w y-G.E i y) ≤
        G.E i y+2*(G.z y*G.E i y)+6*chooseTwo (G.E i y) := by
    have e := chooseEq (G.E i y)
    have l := G.E_nonneg i y
    have u := G.dLe y P.left
    rw [G.E_symm y i] at u
    have := G.dW y G.X
    have b : G.E i y ≤ 4 := by have := P.rows.wy hy; have := P.ys y hy; omega
    rw [P.rows.wy hy]
    rcases P.ys y hy with z|z <;> rw [z] <;> interval_cases G.E i y <;> norm_num [chooseTwo]
  have x := sum_le_sum upper
  have y := sum_le_sum low
  rw [← mul_sum] at x
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at y
  have q := (G.pairSum i s).1
  rw [P.ds] at q
  unfold squares at q
  unfold D spill pairs at *
  linarith only [x,y,t,q]

private lemma cross (tv : G.E i j ≤ 2) (gg : G.pairs i s ≤ 3) :
    G.form i G.Y G.X ≤ 3*(G.portion i i + G.portion i j-G.spill i+G.D i G.Y-G.spill i) := by
  have eu (l : V) (hl : l ∈ s) : G.E i l ≤ 3 := by
    have a : chooseTwo (G.E i l) ≤ G.pairs i s :=
      single_le_sum (f := fun k => chooseTwo (G.E i k)) (fun k _ => (chooseEq _).2.1) hl
    by_contra! e
    nlinarith only [a,gg,(chooseEq (G.E i l)).1,show 4 ≤ G.E i l by omega]
  have pt (y : V) (hy : y ∈ G.Y) :
      (∑ l ∈ G.X, G.E i y*G.E y l*G.E i l) ≤
        3*(G.A i y*G.E i y+G.A j y*G.E i y-G.z y*G.E i y+G.E i y-G.z y*G.E i y) := by
    rw [P.part,G.ed,mul_zero,zero_add]
    have a : (∑ k ∈ s, G.E i y*G.E y k*G.E i k) ≤ 3*(G.E i y*G.D y s) := by
      rw [D,mul_sum,mul_sum]
      apply sum_le_sum
      intro k hk
      rw [mul_comm (3:ℤ)]
      exact mul_le_mul_of_nonneg_left (eu k hk) (mul_nonneg (G.E_nonneg i y) (G.E_nonneg y k))
    have b := P.part (G.E y)
    change G.D y G.X = G.E y i+G.E y j+G.D y s at b
    rw [G.E_symm y i] at b
    have u : G.D y G.X - G.E i y ≤ G.A i y+G.A j y+1-2*G.z y ∨ G.E i y = 0 := by
      have := P.ycount y hy; have := P.ys y hy; have := G.E_nonneg i y
      have := G.dW y G.X; have := P.rows.wy hy; have := G.a0 i y; have := G.a0 j y
      omega
    rcases u with u|u
    · have h := mul_le_mul_of_nonneg_left (show G.E y j + G.D y s ≤ G.A i y+G.A j y+1-2*G.z y by omega)
        (G.E_nonneg i y)
      linarith only [a,h,mul_le_mul_of_nonneg_left (show G.E i j ≤ 3 by omega)
        (mul_nonneg (G.E_nonneg i y) (G.E_nonneg y j))]
    simp [u]
  have t := sum_le_sum pt
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib] at t
  exact t

private lemma formY (v : G.pairs i G.Y = 0) :
    G.form i G.Y G.Y ≤ 3*G.D i G.Y*(G.D i G.Y-1) ∧
    G.form i G.Y G.Y ≤ G.D i G.Y+2*G.spill i := by
  have bin (y : V) (hy : y ∈ G.Y) : G.E i y = 0 ∨ G.E i y = 1 := by
    have z := row0 (s := G.Y) (f := fun k => chooseTwo (G.E i k))
      (fun k _ => (chooseEq _).2.1) v hy
    have := chooseEq (G.E i y)
    have := G.E_nonneg i y
    omega
  have row (y : V) (hy : y ∈ G.Y) :
      (∑ k ∈ G.Y, G.E i y*G.E y k*G.E i k) ≤ 3*G.E i y*(G.D i G.Y-1) ∧
      (∑ k ∈ G.Y, G.E i y*G.E y k*G.E i k) ≤ G.E i y+2*(G.z y*G.E i y) := by
    rcases bin y hy with z|z
    · simp [z]
    simp only [z,one_mul,mul_one]
    have a (k : V) (hk : k ∈ G.Y) :
        G.E y k * G.E i k ≤ 3*(G.E i k - if y = k then 1 else 0) := by
      by_cases e : y = k
      · subst k; simp [G.ed,z]
      rw [if_neg e]
      have := P.rows.yRed hy; have := P.rows.wy hy; have := P.ys y hy
      have t := G.splitE y k
      have b : G.E y k ≤ 3 := by rcases G.zero_one y k with q|q <;> rw [q] at t <;> omega
      rcases bin k hk with r|r <;> rw [r] <;> omega
    constructor
    · have t := sum_le_sum a
      rw [← mul_sum,sum_sub_distrib,sum_ite_eq,if_pos hy] at t
      exact t
    · have t : ∑ k ∈ G.Y, G.E y k*G.E i k ≤ G.D y G.Y :=
        sum_le_sum fun k hk => mul_le_of_le_one_right (G.E_nonneg y k) (by have := bin k hk; omega)
      have := G.dLe y P.left; rw [G.E_symm y i] at this
      have e : G.D y G.X + G.D y G.Y = G.w y := G.splitXY (G.E y)
      have := P.rows.wy hy
      omega
  have a := sum_le_sum (s := G.Y) (fun y hy => (row y hy).1)
  have b := sum_le_sum (s := G.Y) (fun y hy => (row y hy).2)
  rw [← sum_mul,← mul_sum] at a
  rw [sum_add_distrib,← mul_sum] at b
  exact ⟨a,b⟩

private lemma commonBound (k l : V) (hk : k ∈ s) (hl : l ∈ s) : G.E k l ≤ 5 := by
  by_cases ne : k = l
  · subst l; rw [G.ed]; decide
  obtain ⟨xk,zk⟩ := P.rest k hk
  obtain ⟨xl,_⟩ := P.rest l hl
  have common : 0 < ∑ y ∈ G.Y, G.A k y*G.A l y := by
    have e := G.A2split k l
    rw [Classes.pairX xk xl ne] at e
    have t := G.commonUpper k l G.X
    rw [if_pos xl] at t
    have := G.dLe k xl; have := G.dW k G.X; have := G.wx xk; have := G.a1 k l
    have := P.rows.tx xk; have := P.order; have := P.seven
    omega
  obtain ⟨y,hy,a⟩ := exists_ne_zero_of_sum_ne_zero common.ne'
  have ky := (G.zero_one k y).resolve_left (left_ne_zero_of_mul a)
  have ly := (G.zero_one l y).resolve_left (right_ne_zero_of_mul a)
  have c := P.rows.comm xk hy
  have w : ∑ u, G.A k u * G.E y u ≤ G.w y :=
    sum_le_sum fun u _ => mul_le_of_le_one_left (G.E_nonneg y u) (G.a1 k u)
  have t := single_le_sum (s := univ) (f := fun u => G.E k u*G.A y u)
    (fun u _ => mul_nonneg (G.E_nonneg k u) (G.a0 y u)) (mem_univ l)
  rw [G.symm y l,ly] at t
  rw [ky] at c
  have := P.rows.wy hy; have := G.E_nonneg k y; have := P.ys y hy
  omega

private lemma formX (small : G.E i j ≤ 1 ∨ G.pairs i s = 0) :
    G.form i G.X G.X ≤
      18+2*G.D i G.Y+2*G.D j G.Y+2*G.E i j+2*G.E i j*(8-G.D j G.Y-G.E i j)+
      16*G.pairs i s+5*G.pairs i s*(G.pairs i s-1) := by
  let f := fun k => chooseTwo (G.E i k)
  have fn (k : V) : 0 ≤ f k := (chooseEq _).2.1
  have row (k : V) (hk : k ∈ s) :
      f k*(G.D k s+G.E i j*G.E k j) ≤ 8*f k := by
    by_cases z : f k = 0
    · simp [z]
    have a : 2 ≤ G.E i k := by
      have := G.E_nonneg i k
      by_contra! h
      unfold f at z
      rcases show G.E i k = 0 ∨ G.E i k = 1 by omega with b|b <;> rw [b] at z <;> contradiction
    have t : G.E i j ≤ 1 := small.resolve_right fun g =>
      z (row0 (f := f) (s := s) (fun l _ => fn l) g hk)
    have b : G.D k G.X = G.E k i+G.E k j+G.D k s := P.part (G.E k)
    rw [G.E_symm k i] at b
    have := G.dW k G.X
    have := G.wx (P.rest k hk).1
    have := (P.rest k hk).2
    have u := mul_le_of_le_one_left (G.E_nonneg k j) t
    rw [mul_comm (8:ℤ)]
    exact mul_le_mul_of_nonneg_left (by omega) (fn k)
  have rem (k : V) (hk : k ∈ s) :
      (∑ l ∈ s, f k*G.E k l*f l) ≤ 5*f k*(G.pairs i s-1) := by
    have pt (l : V) (hl : l ∈ s) :
        f k*G.E k l*f l ≤ 5*f k*(f l-if k = l then f k else 0) := by
      by_cases a : k = l
      · subst l; simp [G.ed]
      rw [if_neg a,sub_zero,mul_comm (5:ℤ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (P.commonBound k l hk hl)
        (fn k)) (fn l)
    have t := sum_le_sum pt
    rw [← mul_sum,sum_sub_distrib,sum_ite_eq,if_pos hk] at t
    change _ ≤ 5*f k*(G.pairs i s-f k) at t
    exact t.trans (by linarith only [convex (-f k)])
  have major (k l : V) :
      G.E i k*G.E k l*G.E i l ≤
      G.E k l+f k*G.E k l+f l*G.E l k+f k*G.E k l*f l := by
    have t := mul_le_mul_of_nonneg_left
      (mul_le_mul (chooseEq (G.E i k)).2.2 (chooseEq (G.E i l)).2.2
        (G.E_nonneg i l) (by linarith only [(chooseEq (G.E i k)).2.1])) (G.E_nonneg k l)
    rw [G.E_symm l k]
    unfold f
    linarith only [t]
  have uu := sum_le_sum (s := s) fun k _ => sum_le_sum (s := s) fun l _ => major k l
  simp only [sum_add_distrib] at uu
  rw [sum_comm (f := fun k l => f l*G.E l k)] at uu
  have side (k : V) (_ : k ∈ s) :
      G.E i k*G.E k j*G.E i j ≤ G.E i j*G.E j k + f k*(G.E i j*G.E k j) := by
    rw [G.E_symm j k]
    have t := mul_le_mul_of_nonneg_right (chooseEq (G.E i k)).2.2
      (mul_nonneg (G.E_nonneg k j) (G.E_nonneg i j))
    unfold f
    linarith only [t]
  have edge := sum_le_sum side
  have cost := sum_le_sum row
  have rest := sum_le_sum rem
  have mass := P.totalX
  have ds (k : V) : G.D k G.X = G.E i k+G.E j k+G.D k s := by
    rw [G.E_symm i k,G.E_symm j k]; exact P.part (G.E k)
  simp only [ds,sum_add_distrib] at mass
  have split : G.form i G.X G.X = G.form i s s+2*∑ k ∈ s, G.E i k*G.E k j*G.E i j := by
    unfold form
    rw [P.part,P.part (fun l => G.E i j*G.E j l*G.E i l)]
    have pt (k : V) : (∑ l ∈ G.X, G.E i k*G.E k l*G.E i l) =
        G.E i k*G.E k j*G.E i j + ∑ l ∈ s, G.E i k*G.E k l*G.E i l := by
      rw [P.part,G.ed,mul_zero,zero_add]
    have comm (k : V) : G.E i j*G.E j k*G.E i k = G.E i k*G.E k j*G.E i j := by
      rw [G.E_symm j k]; ring
    simp only [pt,comm,G.ed,zero_mul,mul_zero,sum_const_zero,sum_add_distrib]
    ring
  rw [split]
  simp only [mul_add,sum_add_distrib,← mul_sum] at cost
  rw [← sum_mul,← mul_sum] at rest
  rw [sum_add_distrib,← mul_sum] at edge
  have a := P.ds; have b := P.dt
  unfold D at mass cost a b
  simp only [← mul_sum] at uu
  unfold form pairs D
  unfold pairs at rest
  unfold f at cost edge rest uu
  linarith only [a,b,mass,uu,edge,cost,rest,congrArg (G.E i j * ·) b]


private lemma impossible : False := by
  obtain ⟨yr,yv,_⟩ := G.pairSum i G.Y
  obtain ⟨xr,xv,xm⟩ := G.pairSum i s
  rw [P.ds] at xr
  rw [P.ds,P.sx] at xm
  have tr := G.dLe i P.right
  rw [P.di] at tr
  obtain ⟨r₁,r₂⟩ := Classes.portionBounds (G := G) i i
  obtain ⟨l₁,l₂⟩ := Classes.spillSum (G := G) i P.ys
  apply pairArithmetic (G.D i G.Y) (G.D j G.Y) (G.E i j) (G.portion i i)
    (G.portion i j) (G.spill i) (G.pairs i s) (G.pairs i G.Y) (G.cube i) (G.form i G.Y G.Y)
    P.eRange ⟨G.d0 j _,P.minimal⟩ ⟨G.E_nonneg i j,tr⟩ P.empty ⟨r₁,r₂,P.redParity⟩
    (Classes.portionBounds i j) ⟨l₁,l₂,P.spRange⟩ ⟨xv,by omega⟩ yv P.cubeCoarse
  · have eq := P.rows.column P.left
    have ub := P.rows.normY P.seven P.order i P.left
    rw [P.wi,P.di,P.pq,xr,yr,show (m : ℤ) = 22 by have := P.order; omega] at eq
    rw [P.sm.2,yr] at ub
    dsimp only
    have x := P.normX
    dsimp only at x
    linarith only [eq,x,ub]
  intro v small tv gg
  refine ⟨?_,P.formY v⟩
  rw [G.formSplit]
  linarith only [P.formX small,P.cross tv gg]


end MissingPair

namespace Classes
variable {G : BookGraph (4*m+13) m (m+6)} (C : Classes G)
include C

private lemma sevenAt22 (hm : m = 22) (h : G.h = 7) : False := by
  obtain ⟨_,xs,lo,_,_⟩ := C.totals h hm
  by_cases full : ∀ i ∈ G.X, G.z i = 5
  · exact C.clique h hm full
  push Not at full
  obtain ⟨k,hk,zk⟩ := full
  let L := G.X.filter fun i => G.z i = 4
  have ne : L.Nonempty := ⟨k,mem_filter.mpr ⟨hk,(xs k hk).resolve_right zk⟩⟩
  obtain ⟨i,hi,mi⟩ := exists_max_image L (fun k => G.D k G.Y) ne
  obtain ⟨xi,zi⟩ := mem_filter.mp hi
  obtain ⟨j,xj,nij,a⟩ : ∃ j ∈ G.X, i ≠ j ∧ G.A i j = 0 := by
    by_contra! e
    have pt (j : V) (hj : j ∈ G.X) : G.A i j = 1 - if i = j then 1 else 0 := by
      by_cases n : i = j
      · subst j; simp [G.loopless]
      rw [if_neg n,(G.zero_one i j).resolve_left (e j hj n)]; ring
    have t : G.countA i G.X = G.h*1 - 1 := by
      rw [countA,sum_congr rfl pt,sum_sub_distrib,const_sum,sum_ite_eq,if_pos xi]; rfl
    have := C.tx xi
    omega
  have zj : G.z j = 4 := (xs j xj).resolve_right fun z => by
    have b := G.tightX xj (by have := C.tx xj; omega) xi (Ne.symm nij)
    rw [G.symm j i,a] at b
    contradiction
  let s := (G.X.erase i).erase j
  have part (f : V → ℤ) : (∑ k ∈ G.X, f k) = f i+f j+∑ k ∈ s, f k := by
    rw [add_assoc,add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm nij,xj⟩),add_sum_erase _ _ xi]
  have adj (k : V) (hk : k ∈ s) : G.A i k = 1 ∧ G.A j k = 1 := by
    have c := part (G.A i)
    rw [G.loopless,a] at c
    have d := part (G.A j)
    rw [G.loopless,G.symm j i,a] at d
    have u := part (fun _ => 1)
    rw [const_sum,const_sum] at u
    have ci := C.tx xi; have cj := C.tx xj
    unfold countA at ci cj
    unfold BookGraph.h at h ci cj
    exact ⟨eqrow (f := G.A i) (g := fun _ => 1) (fun l _ => G.a1 i l)
        (by rw [const_sum]; omega) hk,
      eqrow (f := G.A j) (g := fun _ => 1) (fun l _ => G.a1 j l)
        (by rw [const_sum]; omega) hk⟩
  have rest (k : V) (hk : k ∈ s) : k ∈ G.X ∧ G.z k = 5 := by
    have xk := (mem_erase.mp (mem_erase.mp hk).2).2
    refine ⟨xk,(xs k xk).resolve_left ?_⟩
    intro z
    have u (l : V) (hl : l ∈ s) : G.z l ≤ 4+G.A k l := by
      have xl := (mem_erase.mp (mem_erase.mp hl).2).2
      by_cases e : k = l
      · subst l; simp [z,G.loopless]
      rcases xs l xl with v|v
      · have := G.a0 k l; omega
      have b := G.tightX xl (by have := C.tx xl; omega) xk (Ne.symm e)
      rw [G.symm k l,b,v]; decide
    have t := sum_le_sum u
    rw [sum_add_distrib,const_sum] at t
    have e := part G.z
    have l := part (G.A k)
    rw [G.symm k i,G.symm k j,(adj k hk).1,(adj k hk).2] at l
    have card := part (fun _ => 1)
    rw [const_sum,const_sum] at card
    have := C.tx xk
    unfold countA at this
    unfold xMass at lo
    unfold BookGraph.h at h this
    omega
  exact MissingPair.impossible (G := G) (i := i) (j := j) (s := s)
    ⟨C,hm,h,xi,xj,zi,zj,a,mi j (mem_filter.mpr ⟨xj,zj⟩),rest,part⟩

end Classes

include G in
theorem even_degree_reduction (hm : Even m) (lower : 18 ≤ m) (ub : m ≤ 30) :
    (m = 24 ∧ (-G.T p = 5 ∨ -G.T p = 7)) ∨
    (m = 26 ∧ (-G.T p = 3 ∨ -G.T p = 5)) ∨ (m = 30 ∧ -G.T p = 9) := by
  by_contra excludeRest
  have size : Orders m := by have := Nat.even_iff.mp hm; unfold Orders; omega
  have m0 := size
  unfold Orders at m0
  by_cases top : ∃ i, G.x p i = 1
  · obtain ⟨i,hi⟩ := top
    exact G.nonregular size 1 (Or.inr rfl) (G.highRegular hm ub i hi)
  push Not at top
  have mx (i : V) : G.x p i ≤ 0 := by have := G.max_one hm ub i; have := top i; omega
  have two (i : V) : G.x p i = -1 ∨ G.x p i = 0 := by
    have := G.lowRange hm size mx i; have := mx i; omega
  by_cases reg : ∃ i, G.x p i = 0
  · have C : Classes G := ⟨hm,size,two,reg⟩
    have th := C.TH
    have choices := C.small
    by_cases eleven : G.h = 11
    · by_cases s : m = 30
      · exact C.elevenThirty eleven s
      by_cases s : m = 28
      · exact C.twoExtra 5 (.inr ⟨s,eleven,rfl⟩)
      have b := C.mass
      have e := sum_le_sum (s := G.X) (fun i hi => C.lowerX i hi)
      rw [const_sum,← mul_sum] at e
      change G.h*(G.h-1) ≤ 2*G.xMass at e
      have z : 0 ≤ G.yMass := sum_nonneg fun j _ => C.z0 j
      have := Classes.totalMass (G := G)
      rw [eleven] at e
      omega
    by_cases rest : m = 24 ∨ m = 26 ∨ m = 30
    · exact C.outerCases (by omega)
    have small : G.h ≤ 9 := by omega
    by_cases large : m = 28
    · exact C.larger large small
    by_cases mid : m = 22
    · have := C.small
      by_cases sev : G.h = 7
      · exact C.sevenAt22 mid sev
      by_cases n : G.h = 9
      · exact C.flatNine n mid
      exact C.short22 mid (by omega)
    have m0 : m = 18 ∨ m = 20 := by omega
    by_cases h : G.h ≤ 7
    · exact C.spectralCases m0 h
    have h : G.h = 9 := by have := C.small; omega
    rcases m0 with u|u
    · exact C.twoExtra 4 (.inl ⟨u,h,rfl⟩)
    exact C.nineTwenty h u
  exact G.nonregular size (-1) (Or.inl rfl) fun i => (two i).resolve_right (fun e => reg ⟨i,e⟩)

end UniversalCompass.BookGraph

theorem r_b18_b24_le_85 (G : UniversalCompass.BookGraph 85 18 24) : False := by
  have h := UniversalCompass.BookGraph.even_degree_reduction (m := 18) G (by decide) (by decide) (by decide)
  omega

theorem r_b20_b26_le_93 (G : UniversalCompass.BookGraph 93 20 26) : False := by
  have h := UniversalCompass.BookGraph.even_degree_reduction (m := 20) G (by decide) (by decide) (by decide)
  omega

theorem r_b22_b28_le_101 (G : UniversalCompass.BookGraph 101 22 28) : False := by
  have h := UniversalCompass.BookGraph.even_degree_reduction (m := 22) G (by decide) (by decide) (by decide)
  omega

theorem r_b28_b34_le_125 (G : UniversalCompass.BookGraph 125 28 34) : False := by
  have h := UniversalCompass.BookGraph.even_degree_reduction (m := 28) G (by decide) (by decide) (by decide)
  omega

#print axioms r_b18_b24_le_85
#print axioms r_b20_b26_le_93
#print axioms r_b22_b28_le_101
#print axioms r_b28_b34_le_125
#print axioms UniversalCompass.BookGraph.even_degree_reduction
