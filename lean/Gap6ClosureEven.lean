import Mathlib.Analysis.Matrix.Spectrum
import BurndownWeapons
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases

open Finset
namespace UniversalCompass.BookGraph

-- A cubic approximation to the sign on two intervals away from zero.
private lemma signError (s x k : ℝ) (sl : 35/4 ≤ s) (su : s ≤ 193/20)
    (xl : 29 ≤ x^2) (xu : x^2 ≤ 125) (hk : 4*k = s^2 - x^2) :
    let e := s^3 * (if 0 ≤ x then 1 else -1) - s^2*x - 2*x*k;
    -9*(5*k^2-x*k^2) ≤ 100*e ∧ 100*e ≤ 93*k^2 := by
  have approx (y : ℝ) (yl : 16/3 ≤ y) (yu : y ≤ 56/5) (eq : 4*k = s^2 - y^2) :
      56*k^2 ≤ 100*(s^3-s^2*y-2*y*k) ∧ 100*(s^3-s^2*y-2*y*k) ≤ 93*k^2 := by
    have d : 100*(s^3-s^2*y-2*y*k) = 50*(s-y)^2*(y+2*s) := by
      linear_combination -50*y*eq
    have q : 16*k^2 = (s-y)^2*(s+y)^2 := by
      linear_combination (4*k+s^2-y^2)*eq
    have a : 56*(s+y)^2 ≤ 800*(y+2*s) := by
      nlinarith only [yu,su,yl,sl,mul_nonneg (show 0 ≤ 193/20+56/5-(s+y) by linarith)
        (show 0 ≤ (s+y)-(35/4+16/3) by linarith)]
    have b : 800*(y+2*s) ≤ 93*(s+y)^2 := by
      nlinarith only [yl,sl,sq_nonneg (s+y-(35/4+16/3))]
    rw [d]
    constructor <;> linarith only [q,mul_le_mul_of_nonneg_left a (sq_nonneg (s-y)),
      mul_le_mul_of_nonneg_left b (sq_nonneg (s-y))]
  dsimp only
  split
  · have l : 16/3 ≤ x := by nlinarith
    have u : x ≤ 56/5 := by nlinarith
    obtain ⟨a,b⟩ := approx x l u hk
    constructor <;> nlinarith only [a,b,mul_le_mul_of_nonneg_right u (sq_nonneg k),sq_nonneg k]
  · have l : 16/3 ≤ -x := by nlinarith
    have u : -x ≤ 56/5 := by nlinarith
    obtain ⟨a,b⟩ := approx (-x) l u (by nlinarith)
    constructor <;> nlinarith only [a,b,mul_le_mul_of_nonneg_right l (sq_nonneg k),sq_nonneg k]

-- When B² = s²I - 4K, a B-eigenvalue x has K-eigenvalue (s²-x²)/4.
-- Summing the approximation over an even number of eigenvalues gives
-- an even signed multiplicity, with errors bounded by traces of K² and BK².
open Matrix in
private lemma spectralBound {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B K : Matrix ι ι ℝ) (s : ℝ) (sl : 35/4 ≤ s) (su : s ≤ 193/20)
    (sym : B.IsHermitian) (sq : ∀ i j, (B*B) i j = (if i = j then s^2 else 0) - 4*K i j)
    (off : ∀ i j, i ≠ j → 0 ≤ K i j)
    (lo : ∀ i, 29 ≤ s^2 - 4*(∑ j, K i j))
    (hi : ∀ i, s^2 + 4*((∑ j, K i j)-2*K i i) ≤ 125)
    (even : Even (Fintype.card ι)) :
    ∃ n : ℤ, let e := s^3*(2*(n : ℝ)) - s^2*B.trace - 2*(B*K).trace;
             -9*(5*(K*K).trace-(B*(K*K)).trace) ≤ 100*e ∧ 100*e ≤ 93*(K*K).trace := by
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
  have range (j) : 29 ≤ l j ^ 2 ∧ l j ^ 2 ≤ 125 := by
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
  have err (j) := signError s (l j) (k j) sl su (range j).1 (range j).2 (by unfold k; ring)
  have p := sum_le_sum (s := univ) (fun j _ => (err j).1)
  have q := sum_le_sum (s := univ) (fun j _ => (err j).2)
  simp only [sum_sub_distrib,mul_assoc (2 : ℝ),← mul_sum] at p q
  exact ⟨p,q⟩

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
  even_gap6_red_deficit_parity_w_ge_2 hm G i (sub_eq_zero.mp hi)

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

private lemma rough (hm : Even m) (ub : m ≤ 16) (i : V) :
    -5 ≤ G.x p i ∧ G.x p i ≤ 5 ∧ 3*G.x p i ^ 2 + G.w i - 2 ≤ vN := by
  have b := (single_le_sum (f := fun j => 3 * G.x p j ^ 2 + G.w j - 2)
    (fun j _ => G.cost hm j) (mem_univ i)).trans G.budget.le
  have := G.w_nonneg i
  exact ⟨by by_contra! h; nlinarith [show G.x p i ≤ -6 by omega],
    by by_contra! h; nlinarith [show G.x p i ≥ 6 by omega], b⟩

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

private lemma max_one (hm : Even m) (ub : m ≤ 16) (v : V) : G.x p v ≤ 1 := by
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

private lemma highRegular (hm : Even m) (ub : m ≤ 16) (v : V) (hv : G.x p v = 1) :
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
private lemma lowRange (hm : Even m) (size : m = 12 ∨ m = 14 ∨ m = 16) (mx : ∀ j, G.x p j ≤ 0) (v : V) :
    -1 ≤ G.x p v := by
  have ub : m ≤ 16 := by omega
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
    have r := G.rLower i (-5) (fun j _ => (G.rough hm ub j).1)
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
    have pair := two_terms nn (mem_univ v) (mem_univ j) ne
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
    have w1 := G.evenW v
    have w2 := G.evenW j
    have l := G.oddT
    have ue := up j
    rw [ej] at ue
    have tight : G.Q p + G.T p = 4 := by omega
    have pt (k : V) (_ : k ∈ univ) :
        (if v = k then (2 : ℤ) else 0) + (if j = k then 2 else 0) ≤ G.x p k ^ 2 + G.x p k := by
      by_cases a : v = k
      · subst k; simp [ne.symm,ev]
      by_cases b : j = k
      · subst k; simp [ne,ej]
      simpa [a,b] using convex (G.x p k)
    have rr : -G.w v - G.E v j ≤ G.R p v := by
      have delta : G.E v j = ∑ k, if j = k then G.E v j else 0 := by simp
      rw [w,R,← sum_neg_distrib,delta,← sum_sub_distrib]
      apply sum_le_sum
      intro k hk
      have e := eqrow pt (by simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true]
                             exact tight.le) hk
      by_cases a : v = k
      · subst k; simp [G.ed,ne.symm]
      by_cases b : j = k
      · subst k; rw [if_pos rfl,ej]; linarith
      rw [if_neg a,if_neg b] at e
      rw [if_neg b]
      have : -1 ≤ G.x p k := by nlinarith
      linarith [mul_le_mul_of_nonneg_left this (G.E_nonneg v k)]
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

private lemma nonregular (size : m = 12 ∨ m = 14 ∨ m = 16) (r : ℤ) (hr : r = -1 ∨ r = 1)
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
    rcases size with h|h|h <;> rcases hr with e|e <;> norm_num [h,e]
  obtain ⟨k,hk⟩ := multiplicity (fun i j => (G.A i j : ℝ)) d a u (by positivity)
    num.1 (by simp [G.loopless]) (by intros i j; rw [G.symm]) row sq num.2
  have z : (2*(k : ℤ)-(vN-1))^2 * (a^2+4*(d-u)) = ((vN-1)*a-2*d)^2 := by
    push_cast at hk
    exact_mod_cast hk
  unfold d u a at z
  rcases size with h|h|h <;> rcases hr with e|e <;> norm_num [h,e] at z <;> omega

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
  size : m = 12 ∨ m = 14 ∨ m = 16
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

private lemma small : G.h = 3 ∨ G.h = 5 ∨ G.h = 7 := by
  have hr := C.hRange
  have lb := C.size
  by_cases h : G.h = 1
  · exact (even_gap6_a1_impossible C.even (by omega) G C.range
      (show G.X.card = 1 by unfold BookGraph.h at h; omega)).elim
  by_cases e : 9 ≤ G.h
  · have a := sum_le_sum (s := G.X) (f := fun _ => (4 : ℤ)) (g := G.z)
      (fun i hi => by have := C.lowerX i hi; omega)
    rw [const_sum] at a
    change G.h * 4 ≤ _ at a
    have := sum_nonneg (s := G.Y) (fun i _ => C.z0 i)
    have hs : (∑ i ∈ G.X, G.z i) + ∑ j ∈ G.Y, G.z j = G.massZ := G.splitXY G.z
    have := C.mass
    omega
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

private lemma yBound {i : V} (hi : i ∈ G.Y) :
    G.z i ≤ 3 ∧ (G.h = 3 → G.z i ≤ 2) ∧ (G.h = 7 → G.z i ≤ 1) := by
  have l := C.small
  have ub : G.countA i G.X ≤ G.h := G.nLe i _
  have := C.ty hi
  have := C.size
  have := G.d0 i G.X
  rcases l with h|h|h
  · omega
  · have := C.upperY hi 2 (fun j hj => by have := C.lowerX j hj; omega)
    omega
  · have := C.upperY hi 3 (fun j hj => by have := C.lowerX j hj; omega)
    omega

omit C in
private lemma krow (i : V) : ∑ j, G.K (some i) j = G.w i - 4*G.x p i := by
  simp [Fintype.sum_option,K,sum_sub_distrib,w]; ring

private lemma kbase : ∑ j, G.K none j = 3+G.h := by
  rw [Fintype.sum_option]
  simp only [K,sum_neg_distrib]
  change 3 + -G.T p = _
  rw [C.TH]; ring

private lemma kBounds (i) :
    29 ≤ vN+16 - 4*(∑ j, G.K i j) ∧ vN+16+4*((∑ j, G.K i j)-2*G.K i i) ≤ 125 ∨
    m = 12 ∧ G.h = 7 := by
  have := C.small
  have := C.size
  cases i with
  | none => rw [C.kbase]; simp only [K]; omega
  | some i =>
    rw [krow i]
    simp only [K,G.ed,if_true]
    rcases G.xy i with a|a
    · have := C.upperX i a
      rw [G.wx a,G.xX a]; omega
    · have := C.yBound a
      rw [C.wy a,C.xY a]; omega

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

private lemma massBound :
    G.xMass+G.yMass = G.massZ ∧ 0 ≤ G.yMass ∧
    (G.h = 3 → G.xMass ≤ 9) ∧ (G.h = 5 → G.xMass ≤ 20) ∧ G.xMass ≤ 35 := by
  have b (c : ℤ) (hc : G.h+3 ≤ 2*c) : G.xMass ≤ G.h*c := by
    have e := sum_le_sum (s := G.X) (f := G.z) (g := fun _ => c)
      (fun i hi => by have := C.upperX i hi; omega)
    rw [const_sum] at e
    exact e
  have := C.small
  refine ⟨sumZ (G := G),sum_nonneg fun i _ => C.z0 i,?_,?_,?_⟩
  · intro h; have := b 3 (by omega); omega
  · intro h; have := b 4 (by omega); omega
  · have := b 5 (by omega); omega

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

private lemma intSpectrum {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B K : ι → ι → ℤ) (S : ℤ) (sl : 77 ≤ S) (su : S ≤ 93)
    (sym : ∀ i j, B i j = B j i) (ks : ∀ i j, K i j = K j i)
    (sq : ∀ i j, ∑ k, B i k * B k j = (if i = j then S else 0) - 4*K i j)
    (nn : ∀ i j, 0 ≤ K i j)
    (bounds : ∀ i, 29 ≤ S - 4*(∑ j, K i j) ∧ S + 4*((∑ j, K i j)-2*K i i) ≤ 125)
    (even : Even (Fintype.card ι)) (T R Q L : ℤ)
    (t : ∑ i, B i i = T) (r : ∑ i, ∑ j, B i j*K i j = R)
    (q : ∑ i, ∑ j, K i j ^ 2 = Q)
    (l : ∑ i, (5*(∑ j, K i j^2) - ∑ j, ∑ k, K i j * B j k * K i k) ≤ L) :
    ∃ n : ℤ, let e := Real.sqrt S*(2*(n : ℝ))*S - (S*T+2*R : ℤ);
      -9*(L : ℝ) ≤ 100*e ∧ 100*e ≤ 93*(Q : ℝ) := by
  let s := Real.sqrt S
  have sp : 0 ≤ s := Real.sqrt_nonneg _
  have ss : s^2 = (S : ℝ) := Real.sq_sqrt (by exact_mod_cast (show 0 ≤ S by omega))
  have lb : 77 ≤ (S : ℝ) := by exact_mod_cast sl
  have ub : (S : ℝ) ≤ 93 := by exact_mod_cast su
  let A : Matrix ι ι ℝ := Matrix.of fun i j => B i j
  let D : Matrix ι ι ℝ := Matrix.of fun i j => K i j
  have h : A.IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply,A,sym j i]
  have eq (i j) : (A*A) i j = (if i = j then s^2 else 0) - 4*D i j := by
    simp only [Matrix.mul_apply,A,D,Matrix.of_apply,ss]
    by_cases a : i = j <;> have v := sq i j <;> simp only [a,↓reduceIte] at v ⊢ <;> exact_mod_cast v
  have lo (i) : 29 ≤ s^2 - 4*(∑ j, D i j) := by
    simp only [D,Matrix.of_apply,ss]
    exact_mod_cast (bounds i).1
  have hi (i) : s^2 + 4*((∑ j, D i j)-2*D i i) ≤ 125 := by
    simp only [D,Matrix.of_apply,ss]
    exact_mod_cast (bounds i).2
  obtain ⟨n,e⟩ := spectralBound A D s (by nlinarith) (by nlinarith) h eq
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
  change -9*(L : ℝ) ≤ 100*(s*(2*(n : ℝ))*S - _) ∧ _
  rw [show s^3 = S*s by rw [← ss]; ring] at e
  rw [ss] at e
  push_cast
  constructor <;> linarith only [e.1,e.2,ll]

namespace Classes
variable {G : BookGraph (4*m+13) m (m+6)} (C : Classes G)
include C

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
    (lo : (100*(2*k)*S)^2*S ≤ a^2) (hi : b^2 ≤ (100*(2*(k+1))*S)^2*S)
    (n : ℤ) (l : (a : ℝ) < 100*(Real.sqrt S*(2*(n : ℝ))*S))
    (u : 100*(Real.sqrt S*(2*(n : ℝ))*S) < (b : ℝ)) : False := by
  have sp : 0 < (S : ℝ) := by exact_mod_cast hs
  have kp : 0 < (k : ℝ) := by exact_mod_cast hk
  have ap : 0 < (a : ℝ) := by exact_mod_cast ha
  have bp : 0 < (b : ℝ) := by exact_mod_cast hb
  have ss := Real.sq_sqrt sp.le
  rcases le_or_gt n k with e|e
  · have le : (n : ℝ) ≤ k := by exact_mod_cast e
    have r : 100*(Real.sqrt S*(2*(k : ℝ))*S) ≤ a := by
      have z : ((100*(2*(k : ℝ))*S)*Real.sqrt S)^2 ≤ (a : ℝ)^2 := by
        rw [mul_pow,ss]; exact_mod_cast lo
      nlinarith only [z,ap]
    linarith only [l,r,mul_le_mul_of_nonneg_left le
      (show 0 ≤ Real.sqrt S*(S : ℝ) by positivity)]
  have le : (k : ℝ)+1 ≤ n := by exact_mod_cast (show k+1 ≤ n by omega)
  have r : (b : ℝ) ≤ 100*(Real.sqrt S*(2*((k : ℝ)+1))*S) := by
    have z : (b : ℝ)^2 ≤ ((100*(2*((k : ℝ)+1))*S)*Real.sqrt S)^2 := by
      rw [mul_pow,ss]; exact_mod_cast hi
    have t : 0 ≤ (100*(2*((k : ℝ)+1))*S)*Real.sqrt S := by positivity
    nlinarith only [z,t]
  linarith only [u,r,mul_le_mul_of_nonneg_left le
    (show 0 ≤ Real.sqrt S*(S : ℝ) by positivity)]

private lemma exclude (not7 : ¬ (m = 12 ∧ G.h = 7))
    (k a b : ℤ) (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (lo : (100*(2*k)*(vN+16))^2*(vN+16) ≤ a^2)
    (hi : b^2 ≤ (100*(2*(k+1))*(vN+16))^2*(vN+16))
    (left : a < 100*((vN+16)*(4*vN-2*G.h-2)+2*G.moment)-9*G.energy)
    (right : 100*((vN+16)*(4*vN-2*G.h-2)+2*G.moment)+93*(9+11*G.h+G.xSquare+G.ySquare) < b) :
    False := by
  have := C.size
  obtain ⟨n,e⟩ := intSpectrum G.B G.K (vN+16) (by omega) (by omega)
    G.symB G.symK C.squareB C.nonnegK (fun i => (C.kBounds i).resolve_right not7)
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

-- For h = 3 or 5 the trace estimates alone separate the possible signs.
private lemma shortCases (h : G.h = 3 ∨ G.h = 5) : False := by
  have c := C.mass
  obtain ⟨d,v,f,g,_⟩ := C.massBound
  obtain ⟨r,l,u⟩ := C.redBounds
  have z : ¬(m = 12 ∧ G.h = 7) := by omega
  have e : (G.h = 3 ∧ 9+11*G.h+G.xSquare+G.ySquare ≤ 9+11*G.h+12*G.xMass+2*(vN-G.h)+12*G.yMass ∧
        G.energy ≤ 1400) ∨ (G.h = 5 ∧ 9+11*G.h+G.xSquare+G.ySquare ≤ 840 ∧ G.energy ≤ 2000) := by
    have := C.size
    rcases h with h|h
    · obtain ⟨x,y⟩ := C.errors 3 2 (by omega) (fun _ hi => (C.yBound hi).2.1 h)
      rw [h] at y
      norm_num at x y
      omega
    · obtain ⟨x,y⟩ := C.errors 4 3 (by omega) (fun _ hi => (C.yBound hi).1)
      rw [h] at y
      norm_num at x y
      omega
  rcases C.size with s|s|s
  · apply C.exclude z 13 1756748 1891882 (by decide) (by decide) (by decide)
      (by rw [s]; decide) (by rw [s]; decide) <;> subst m <;> norm_num <;> omega
  · apply C.exclude z 14 2194252 2350983 (by decide) (by decide) (by decide)
      (by rw [s]; decide) (by rw [s]; decide) <;> subst m <;> norm_num <;> omega
  · apply C.exclude z 15 2690579 2869950 (by decide) (by decide) (by decide)
      (by rw [s]; decide) (by rw [s]; decide) <;> subst m <;> norm_num <;> omega

-- All weight lies in X. A vertex of weight three has four neighbors in X
-- of total weight at least eighteen, so two of them have weight five.
private lemma sevenTwelve (hm : m = 12) (h : G.h = 7) : False := by
  have lo (i : V) (hi : i ∈ G.X) : 3 ≤ G.z i := by have := C.lowerX i hi; omega
  have up (i : V) (hi : i ∈ G.X) : G.z i ≤ 5 := by have := C.upperX i hi; omega
  have yz (j : V) (hj : j ∈ G.Y) : G.z j = 0 := by
    have := C.upperY hj 3 lo
    have := G.d0 j G.X
    have := C.z0 j
    omega
  have total : (∑ i ∈ G.X, G.z i) = 27 := by
    have t := sumZ (G := G)
    rw [sum_eq_zero yz] at t
    have := C.mass
    omega
  obtain ⟨i,hi,zi⟩ : ∃ i ∈ G.X, G.z i = 3 := by
    by_contra! e
    have a := sum_le_sum (s := G.X) (f := fun _ => (4 : ℤ)) (g := G.z)
      (fun i hi => by have := lo i hi; have := e i hi; omega)
    rw [const_sum,total] at a
    change G.h*4 ≤ _ at a
    omega
  have ni : G.countA i G.X = 4 := by have := C.tx hi; omega
  have high : 18 ≤ ∑ k ∈ G.X, G.A i k * G.z k := by
    have d := C.zx hi
    rw [Z,← G.splitXY,sum_eq_zero (s := G.Y) (fun k hk => by rw [yz k hk,mul_zero])] at d
    have := G.dW i G.X
    have := G.wx hi
    have := C.mass
    omega
  have another (j : V) (hj : j ∈ G.X) : ∃ l ∈ G.X, G.z l = 5 ∧ j ≠ l := by
    by_contra! e
    have pt (k : V) (hk : k ∈ G.X) :
        G.A i k * G.z k ≤ 4*G.A i k + (if j = k then 1 else 0) := by
      have := up k hk; have := e k hk
      rcases G.zero_one i k with a|a <;> rw [a] <;> split <;> omega
    have b := sum_le_sum pt
    rw [sum_add_distrib,← mul_sum,sum_ite_eq,if_pos hj] at b
    unfold countA at ni
    omega
  obtain ⟨j,hj,zj,_⟩ := another i hi
  obtain ⟨l,hl,zl,ne⟩ := another j hj
  have nj : G.countA j G.X = 6 := by have := C.tx hj; omega
  have dj : G.D j G.X = 0 := by
    have pt (k : V) (hk : k ∈ G.X) :
        G.A j k * G.z k = G.z k - (if j = k then G.z j else 0) := by
      by_cases a : j = k
      · subst k; simp [G.loopless]
      rw [G.tightX hj (by omega) hk a,if_neg a]; ring
    have b := C.zx hj
    rw [Z,← G.splitXY,sum_congr rfl pt,sum_sub_distrib,total,sum_ite_eq,if_pos hj,
      sum_eq_zero (s := G.Y) (fun k hk => by rw [yz k hk,mul_zero])] at b
    have := C.mass
    omega
  have zero (y : V) (hy : y ∈ G.Y) : G.A j y * G.A l y = 0 := by
    have s := two_terms (s := G.X) (f := fun k => G.A y k*(G.z k-3))
      (fun k hk => mul_nonneg (G.a0 y k) (sub_nonneg.mpr (lo k hk))) hj hl ne
    rw [zj,zl,G.symm y j,G.symm y l] at s
    simp only [mul_sub,sum_sub_distrib,← sum_mul] at s
    have d := C.zy hy
    rw [Z,← G.splitXY,sum_eq_zero (s := G.Y) (fun k hk => by rw [yz k hk,mul_zero])] at d
    have t := C.ty hy
    unfold countA at t
    have := G.d0 y G.X
    have := yz y hy
    rcases G.zero_one j y with a|a <;> rcases G.zero_one l y with u|u <;>
      rw [a,u] at s ⊢ <;> norm_num at s ⊢
    omega
  have b := G.A2split j l
  rw [sum_eq_zero zero,pairX hj hl ne] at b
  have u := G.commonUpper j l G.X
  rw [if_pos hl] at u
  have := G.dLe j hl
  have := G.a1 j l
  omega

-- Two nonadjacent low vertices have several common neighbors in the other class.
private lemma sevenNonedge (h : G.h = 7) (hm : 14 ≤ m)
    {i j : V} (hi : i ∈ G.X) (hj : j ∈ G.X) (ne : i ≠ j) (a : G.A i j = 0) :
    G.z i ≤ 4 ∧ G.E i j ≤ G.z i ∧ (G.yMass ≤ 1 → G.E i j < G.z i) := by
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
  refine ⟨u,?_,?_⟩
  · obtain ⟨y,hy,n⟩ := exists_ne_zero_of_sum_ne_zero
      (show ∑ y ∈ G.Y, G.A i y*G.A j y ≠ 0 by omega)
    have := bound y hy ((G.zero_one i y).resolve_left (left_ne_zero_of_mul n))
      ((G.zero_one j y).resolve_left (right_ne_zero_of_mul n))
    have := (C.yBound hy).2.2 h
    omega
  · intro l
    by_contra! e
    have pt (y : V) (hy : y ∈ G.Y) : G.A i y*G.A j y ≤ G.z y := by
      have := C.z0 y
      have := bound y hy
      rcases G.zero_one i y with s|s <;> rcases G.zero_one j y with t|t <;>
        rw [s,t] <;> omega
    have x := sum_le_sum pt
    unfold yMass at l
    omega

-- Missing normal vertices of positive weight forces red deficit on X.
private lemma sevenRed (h : G.h = 7) (hm : 14 ≤ m) (b : ℤ)
    (hb : b = 0 ∨ (b = 1 ∧ G.yMass ≤ 1)) :
    3*G.yMass + b*(35-G.xMass) ≤ G.xRed := by
  have row (i : V) (hi : i ∈ G.X) :
      (∑ j ∈ G.Y, (1-G.A i j)*G.z j) + b*(5-G.z i) ≤ G.red i := by
    have pt (j : V) (hj : j ∈ G.X) :
        G.E i j - G.A i j*G.E i j + b*(1-G.A i j) + (if i = j then G.z i-b else 0)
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
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_ite_eq,hi,if_true,
      const_sum] at f
    have q : ∑ j ∈ G.X, G.A i j * G.E i j ≤ G.red i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => mul_nonneg (G.a0 i j) (G.E_nonneg i j))
    have z := C.zx hi
    have g : (G.X.card : ℤ) - ∑ j ∈ G.X, G.A i j = 6-G.z i := by
      change G.h-G.countA i G.X = _
      have := C.tx hi; omega
    rw [massZ,Z,← G.splitXY,← G.splitXY (fun j => G.A i j*G.z j)] at z
    unfold D at z
    simp only [sub_mul,one_mul,sum_sub_distrib] at f ⊢
    linarith only [f,q,z,congrArg (fun x : ℤ => b*x) g]
  have col (j : V) (hj : j ∈ G.Y) : ∑ i ∈ G.X, (1-G.A i j)*G.z j = 3*G.z j := by
    simp_rw [fun i => G.symm i j]
    rw [← sum_mul,sum_sub_distrib,const_sum]
    change (G.h*1 - G.countA j G.X)*G.z j = _
    have := C.ty hj
    have := (C.yBound hj).2.2 h
    have := C.z0 j
    rcases show G.z j = 0 ∨ G.z j = 1 by omega with r|r <;> rw [r] <;> omega
  have t := sum_le_sum row
  rw [sum_add_distrib,sum_comm,sum_congr rfl col,← mul_sum,← mul_sum,sum_sub_distrib,const_sum] at t
  change 3*G.yMass + b*(G.h*5-G.xMass) ≤ G.xRed at t
  rw [h] at t
  exact t

private lemma sevenSquare (h : G.h = 7) (hm : 14 ≤ m) :
    G.xSquare ≤ 2*G.xMass+12*(35-G.xMass)+9*G.xRed+8*G.yMass := by
  have xy : ∑ i ∈ G.X, ∑ j ∈ G.Y, 2*(G.z j*G.E i j) ≤ 8*G.yMass := by
    have pt (j : V) (hj : j ∈ G.Y) : ∑ i ∈ G.X, 2*(G.z j*G.E i j) ≤ 8*G.z j := by
      simp_rw [fun i => G.E_symm i j]
      rw [← mul_sum,← mul_sum]
      change 2*(G.z j*G.D j G.X) ≤ _
      have := G.dW j G.X; have := C.wy hj; have := (C.yBound hj).2.2 h
      nlinarith only [mul_le_mul_of_nonneg_left (show G.D j G.X ≤ 4 by omega) (C.z0 j)]
    rw [sum_comm,yMass,mul_sum]
    exact sum_le_sum pt
  have row (i : V) (hi : i ∈ G.X) :
      G.sqE i ≤ 2*G.z i+12*(5-G.z i)+9*G.red i+∑ j ∈ G.Y, 2*(G.z j*G.E i j) := by
    have xx (j : V) (hj : j ∈ G.X) :
        G.E i j ^ 2 ≤ G.E i j+12*(1-G.A i j-(if i = j then 1 else 0)) +
          9*(G.A i j * G.E i j) := by
      by_cases e : i = j
      · subst j; simp [G.ed,G.loopless]
      rw [if_neg e]
      have := G.E_nonneg i j
      rcases G.zero_one i j with u|u
      · obtain ⟨l,r,_⟩ := C.sevenNonedge h hm hi hj e u
        rw [u]
        nlinarith
      have := G.dLe i hj; have := G.dW i G.X; have := G.wx hi; have := C.upperX i hi
      rw [u]
      nlinarith [show G.E i j ≤ 10 by omega]
    have yy (j : V) (hj : j ∈ G.Y) : G.E i j ^ 2 ≤ G.E i j+2*(G.z j*G.E i j) := by
      have := C.yRed hj; have := C.wy hj
      rw [G.E_symm]
      nlinarith only [mul_le_mul_of_nonneg_right (show G.E j i ≤ 1+2*G.z j by
        rcases G.zero_one j i with a|a <;> have x := G.splitE j i <;> rw [a] at x <;> omega)
        (G.E_nonneg j i)]
    have r := sum_le_sum xx
    have s := sum_le_sum yy
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,sum_sub_distrib,
      const_sum,sum_ite_eq,if_pos hi] at r
    rw [sum_add_distrib] at s
    have q : ∑ j ∈ G.X, G.A i j * G.E i j ≤ G.red i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => mul_nonneg (G.a0 i j) (G.E_nonneg i j))
    have t : G.h*1-G.countA i G.X-1 = 5-G.z i := by have := C.tx hi; omega
    unfold BookGraph.h countA at t
    have d := G.splitXY (G.E i)
    change _ = G.w i at d
    unfold sqE
    rw [← G.splitXY]
    linarith only [r,s,t,d,q,G.wx hi]
  have a := sum_le_sum row
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,const_sum] at a
  simp only [← mul_sum] at xy
  unfold xSquare xMass xRed
  unfold BookGraph.h at h
  linarith only [a,xy,h]

-- For seven low vertices the red deficit and its second moment tighten
-- the lower endpoint of the trace estimate.
private lemma sevenLarge (h : G.h = 7) (hm : 14 ≤ m) : False := by
  have xa (i : V) (hi : i ∈ G.X) : (G.w i+2)^2 + 6 ≤ 40*G.z i-50 := by
    have := C.lowerX i hi
    have := C.upperX i hi
    rw [G.wx hi]
    nlinarith only [mul_nonneg (show 0 ≤ G.z i-3 by omega) (show 0 ≤ 5-G.z i by omega)]
  have yb (i : V) (hi : i ∈ G.Y) : G.z i ≤ 1 := (C.yBound hi).2.2 h
  have e := C.energyBound 40 (-50) (fun i hi => by rw [← sub_eq_add_neg]; exact xa i hi) 1 yb
  rw [h] at e
  norm_num at e
  have r := C.sevenRed h hm 0 (.inl rfl)
  have f : G.yMass ≤ 1 → 3*G.yMass+(35-G.xMass) ≤ G.xRed := by
    intro l
    simpa using C.sevenRed h hm 1 (.inr ⟨rfl,l⟩)
  have x := C.sevenSquare h hm
  obtain ⟨p₁,p₂⟩ := C.sqBounds 5 1 (by omega) yb
  have c := C.mass
  obtain ⟨d,v,_,_,w⟩ := C.massBound
  obtain ⟨_,l,u⟩ := C.redBounds
  have z : ¬(m = 12 ∧ G.h = 7) := by omega
  rcases C.size with s|s|s
  · omega
  · apply C.exclude z 14 2194252 2350983 (by decide) (by decide) (by decide)
      (by rw [s]; decide) (by rw [s]; decide) <;> subst m <;> norm_num <;> omega
  · apply C.exclude z 15 2690579 2869950 (by decide) (by decide) (by decide)
      (by rw [s]; decide) (by rw [s]; decide) <;> subst m <;> norm_num <;> omega

end Classes

include G in
private theorem impossibleOrders (size : m = 12 ∨ m = 14 ∨ m = 16) : False := by
  have hm : Even m := by rcases size with h|h|h <;> rw [h] <;> decide
  have ub : m ≤ 16 := by omega
  by_cases top : ∃ i, G.x p i = 1
  · obtain ⟨i,hi⟩ := top
    exact G.nonregular size 1 (Or.inr rfl) (G.highRegular hm ub i hi)
  push Not at top
  have mx (i : V) : G.x p i ≤ 0 := by have := G.max_one hm ub i; have := top i; omega
  have two (i : V) : G.x p i = -1 ∨ G.x p i = 0 := by
    have := G.lowRange hm size mx i; have := mx i; omega
  by_cases reg : ∃ i, G.x p i = 0
  · have C : Classes G := ⟨hm,size,two,reg⟩
    rcases C.small with h|h|h
    · exact C.shortCases (.inl h)
    · exact C.shortCases (.inr h)
    · by_cases s : m = 12
      · exact C.sevenTwelve s h
      exact C.sevenLarge h (by omega)
  exact G.nonregular size (-1) (Or.inl rfl) fun i => (two i).resolve_right (fun e => reg ⟨i,e⟩)

end UniversalCompass.BookGraph

theorem r_b12_b18_le_61 (G : UniversalCompass.BookGraph 61 12 18) : False :=
  UniversalCompass.BookGraph.impossibleOrders (m := 12) G (.inl rfl)

theorem r_b14_b20_le_69 (G : UniversalCompass.BookGraph 69 14 20) : False :=
  UniversalCompass.BookGraph.impossibleOrders (m := 14) G (.inr (.inl rfl))

theorem r_b16_b22_le_77 (G : UniversalCompass.BookGraph 77 16 22) : False :=
  UniversalCompass.BookGraph.impossibleOrders (m := 16) G (.inr (.inr rfl))

#print axioms r_b12_b18_le_61
#print axioms r_b14_b20_le_69
#print axioms r_b16_b22_le_77
