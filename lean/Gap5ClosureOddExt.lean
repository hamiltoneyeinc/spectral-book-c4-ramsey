import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import UniversalRamsey
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.IntervalCases

/-!
# Book Ramsey bounds from a bordered sign matrix

Write p = 2m + 4 and S = 4m + 20. The bordered matrix satisfies B² = SI − 4K.
Compressing the two eigenspaces of square S with a shift of five bounds
the number of zero rows of K. Rows with two unit entries contribute
either through the difference of two identical rows or through their
endpoint sums on the complementary subspace. The other cases use
cyclotomic norms, neighbourhood parity and mixed traces through BK³.
-/

open Finset
open UniversalCompass
namespace UniversalCompass.BookGraph.SignedSpectrum

set_option maxHeartbeats 800000

-- Bound the remainder after division by the square of the K-eigenvalue.
-- The two polynomials use a squared distance to an interior point and
-- the product of the distances to the endpoints, respectively.
private lemma interval (s y a b M k l u : ℝ)
    (yp : 0 ≤ y) (sl : 0 ≤ l) (lo : l ≤ s) (hi : s ≤ u)
    (pos : 0 ≤ y*(a+b*k)-M) (nn : 0 ≤ M)
    (low : (y*(a+b*k)-M)*(u+y)^2 ≤ 80000*(y+2*l))
    (high : 80000*(y+2*u) ≤ (y*(a+b*k)+M)*(l+y)^2) :
    (y*(a+b*k)-M)*(s+y)^2 ≤ 80000*(y+2*s) ∧
    80000*(y+2*s) ≤ (y*(a+b*k)+M)*(s+y)^2 := by
  constructor
  · linarith only [low,lo,mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith : 0 ≤ s+y) (by linarith : s+y ≤ u+y) 2) pos]
  linarith only [high,hi,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0 ≤ l+y) (by linarith : l+y ≤ s+y) 2)
    (show 0 ≤ y*(a+b*k)+M by linarith)]

set_option maxHeartbeats 6000000 in
private lemma estimate (s y k l₀ u₀ a₀ b₀ M : ℝ) (sp : 0 ≤ s) (yp : 0 ≤ y)
    (data : s^2 = 104 ∧ l₀ = 56 ∧ u₀ = 144 ∧ a₀ = 620 ∧ b₀ = 22 ∧ M = 540 ∨
      s^2 = 120 ∧ l₀ = 88 ∧ u₀ = 144 ∧ a₀ = 510 ∧ b₀ = 15 ∧ M = 150 ∨
      s^2 = 120 ∧ l₀ = 64 ∧ u₀ = 168 ∧ a₀ = 540 ∧ b₀ = 17 ∧ M = 600 ∨
      s^2 = 96 ∧ l₀ = 80 ∧ u₀ = 104 ∧ a₀ = 620 ∧ b₀ = 22 ∧ M = 400 ∨
      s^2 = 112 ∧ l₀ = 80 ∧ u₀ = 136 ∧ a₀ = 540 ∧ b₀ = 17 ∧ M = 300 ∨
      s^2 = 92 ∧ l₀ = 60 ∧ u₀ = 116 ∧ a₀ = 670 ∧ b₀ = 27 ∧ M = 340)
    (xl : l₀ ≤ y^2) (xu : y^2 ≤ u₀) (hk : 4*k = s^2-y^2) :
    (y*(a₀+b₀*k)-M)*(s+y)^2 ≤ 80000*(y+2*s) ∧
    80000*(y+2*s) ≤ (y*(a₀+b₀*k)+M)*(s+y)^2 := by
  rcases data with ⟨ss,rfl,rfl,rfl,rfl,rfl⟩|⟨ss,rfl,rfl,rfl,rfl,rfl⟩|⟨ss,rfl,rfl,rfl,rfl,rfl⟩|⟨ss,rfl,rfl,rfl,rfl,rfl⟩|⟨ss,rfl,rfl,rfl,rfl,rfl⟩|⟨ss,rfl,rfl,rfl,rfl,rfl⟩
  · have yl : 0 ≤ y-748/100 := by nlinarith only [yp,xl]
    have yu : 0 ≤ 1200/100-y := by nlinarith only [yp,xu]
    have eq : k = (104-y^2)/4 := by linarith only [hk,ss]
    refine interval s y 620 22 540 k (10198/1000) (10199/1000) yp (by norm_num)
      (by nlinarith only [sp,ss]) (by nlinarith only [sp,ss]) ?_ (by norm_num) ?_ ?_
    · have h : -10 ≤ k := by linarith only [hk,ss,xu]
      nlinarith only [yl,h,mul_nonneg yl (sub_nonneg.mpr h)]
    · rw [eq]
      have h := sq_nonneg (y-981/100)
      linarith only [yl,yu,h,mul_nonneg h yl,mul_nonneg h (pow_nonneg yl 2),
        mul_nonneg h (pow_nonneg yl 3)]
    · rw [eq]
      have h := mul_nonneg yl yu
      linarith only [yl,yu,h,mul_nonneg h yl,mul_nonneg h (pow_nonneg yl 2),
        mul_nonneg h (pow_nonneg yl 3)]
  · have yl : 0 ≤ y-938/100 := by nlinarith only [yp,xl]
    have yu : 0 ≤ 1200/100-y := by nlinarith only [yp,xu]
    have eq : k = (120-y^2)/4 := by linarith only [hk,ss]
    refine interval s y 510 15 150 k (10954/1000) (10955/1000) yp (by norm_num)
      (by nlinarith only [sp,ss]) (by nlinarith only [sp,ss]) ?_ (by norm_num) ?_ ?_
    · have h : -6 ≤ k := by linarith only [hk,ss,xu]
      nlinarith only [yl,h,mul_nonneg yl (sub_nonneg.mpr h)]
    · rw [eq]
      have h := sq_nonneg (y-1074/100)
      linarith only [yl,yu,h,mul_nonneg h yl,mul_nonneg h (pow_nonneg yl 2),
        mul_nonneg h (pow_nonneg yl 3)]
    · rw [eq]
      have h := mul_nonneg yl yu
      linarith only [yl,yu,h,mul_nonneg h yl,mul_nonneg h (pow_nonneg yl 2),
        mul_nonneg h (pow_nonneg yl 3)]
  · have yl : 0 ≤ y-800/100 := by nlinarith only [yp,xl]
    have yu : 0 ≤ 1300/100-y := by nlinarith only [yp,xu]
    have eq : k = (120-y^2)/4 := by linarith only [hk,ss]
    refine interval s y 540 17 600 k (10954/1000) (10955/1000) yp (by norm_num)
      (by nlinarith only [sp,ss]) (by nlinarith only [sp,ss]) ?_ (by norm_num) ?_ ?_
    · have h : -12 ≤ k := by linarith only [hk,ss,xu]
      nlinarith only [yl,h,mul_nonneg yl (sub_nonneg.mpr h)]
    · rw [eq]
      have h := sq_nonneg (y-1045/100)
      linarith only [yl,yu,h,mul_nonneg h yl,mul_nonneg h (pow_nonneg yl 2),
        mul_nonneg h (pow_nonneg yl 3)]
    · rw [eq]
      have h := mul_nonneg yl yu
      linarith only [yl,yu,h,mul_nonneg h yl,mul_nonneg h (pow_nonneg yl 2),
        mul_nonneg h (pow_nonneg yl 3)]
  · have yl : 0 ≤ y-894/100 := by nlinarith only [yp,xl]
    have yu : 0 ≤ 1020/100-y := by nlinarith only [yp,xu]
    have eq : k = (96-y^2)/4 := by linarith only [hk,ss]
    refine interval s y 620 22 400 k (9797/1000) (9798/1000) yp (by norm_num)
      (by nlinarith only [sp,ss]) (by nlinarith only [sp,ss]) ?_ (by norm_num) ?_ ?_
    · have h : -2 ≤ k := by linarith only [hk,ss,xu]
      nlinarith only [yl,h,mul_nonneg yl (sub_nonneg.mpr h)]
    · rw [eq]
      have h := sq_nonneg (y-975/100)
      linarith only [yl,yu,h,mul_nonneg h yl,mul_nonneg h (pow_nonneg yl 2),
        mul_nonneg h (pow_nonneg yl 3)]
    · rw [eq]
      have h := mul_nonneg yl yu
      linarith only [yl,yu,h,mul_nonneg h yl,mul_nonneg h (pow_nonneg yl 2),
        mul_nonneg h (pow_nonneg yl 3)]
  · have yl : 0 ≤ y-894/100 := by nlinarith only [yp,xl]
    have yu : 0 ≤ 1167/100-y := by nlinarith only [yp,xu]
    have eq : k = (112-y^2)/4 := by linarith only [hk,ss]
    refine interval s y 540 17 300 k (10583/1000) (10584/1000) yp (by norm_num)
      (by nlinarith only [sp,ss]) (by nlinarith only [sp,ss]) ?_ (by norm_num) ?_ ?_
    · have h : -6 ≤ k := by linarith only [hk,ss,xu]
      nlinarith only [yl,h,mul_nonneg yl (sub_nonneg.mpr h)]
    · rw [eq]
      have h := sq_nonneg (y-1041/100)
      linarith only [yl,yu,h,mul_nonneg h yl,mul_nonneg h (pow_nonneg yl 2),
        mul_nonneg h (pow_nonneg yl 3)]
    · rw [eq]
      have h := mul_nonneg yl yu
      linarith only [yl,yu,h,mul_nonneg h yl,mul_nonneg h (pow_nonneg yl 2),
        mul_nonneg h (pow_nonneg yl 3)]
  · have yl : 0 ≤ y-774/100 := by nlinarith only [yp,xl]
    have yu : 0 ≤ 1078/100-y := by nlinarith only [yp,xu]
    have eq : k = (92-y^2)/4 := by linarith only [hk,ss]
    refine interval s y 670 27 340 k (9591/1000) (9592/1000) yp (by norm_num)
      (by nlinarith only [sp,ss]) (by nlinarith only [sp,ss]) ?_ (by norm_num) ?_ ?_
    · have h : -6 ≤ k := by linarith only [hk,ss,xu]
      nlinarith only [yl,h,mul_nonneg yl (sub_nonneg.mpr h)]
    · rw [eq]
      have h := sq_nonneg (y-928/100)
      linarith only [yl,yu,h,mul_nonneg h yl,mul_nonneg h (pow_nonneg yl 2),
        mul_nonneg h (pow_nonneg yl 3)]
    · rw [eq]
      have h := mul_nonneg yl yu
      linarith only [yl,yu,h,mul_nonneg h yl,mul_nonneg h (pow_nonneg yl 2),
        mul_nonneg h (pow_nonneg yl 3)]

private lemma signError (s x k l₀ u₀ a₀ b₀ M : ℝ) (sp : 0 ≤ s)
    (data : s^2 = 104 ∧ l₀ = 56 ∧ u₀ = 144 ∧ a₀ = 620 ∧ b₀ = 22 ∧ M = 540 ∨
      s^2 = 120 ∧ l₀ = 88 ∧ u₀ = 144 ∧ a₀ = 510 ∧ b₀ = 15 ∧ M = 150 ∨
      s^2 = 120 ∧ l₀ = 64 ∧ u₀ = 168 ∧ a₀ = 540 ∧ b₀ = 17 ∧ M = 600 ∨
      s^2 = 96 ∧ l₀ = 80 ∧ u₀ = 104 ∧ a₀ = 620 ∧ b₀ = 22 ∧ M = 400 ∨
      s^2 = 112 ∧ l₀ = 80 ∧ u₀ = 136 ∧ a₀ = 540 ∧ b₀ = 17 ∧ M = 300 ∨
      s^2 = 92 ∧ l₀ = 60 ∧ u₀ = 116 ∧ a₀ = 670 ∧ b₀ = 27 ∧ M = 340)
    (xl : l₀ ≤ x^2) (xu : x^2 ≤ u₀) (hk : 4*k = s^2 - x^2) :
    let e := s^3 * (if 0 ≤ x then 1 else -1) - s^2*x - 2*x*k;
    -M*k^2 ≤ 10000*e - a₀*(x*k^2) - b₀*(x*k^2*k) ∧
    10000*e - a₀*(x*k^2) - b₀*(x*k^2*k) ≤ M*k^2 := by
  have approx (y : ℝ) (yp : 0 ≤ y) (eq : 4*k = s^2 - y^2) :
      (y*(a₀+b₀*k)-M)*k^2 ≤ 10000*(s^3-s^2*y-2*y*k) ∧
      10000*(s^3-s^2*y-2*y*k) ≤ (y*(a₀+b₀*k)+M)*k^2 := by
    obtain ⟨a,b⟩ := estimate s y k l₀ u₀ a₀ b₀ M sp yp data (by linarith) (by linarith) eq
    have d : 10000*(s^3-s^2*y-2*y*k) = 5000*(s-y)^2*(y+2*s) := by
      linear_combination -5000*y*eq
    have q : 16*k^2 = (s-y)^2*(s+y)^2 := by
      linear_combination (4*k+s^2-y^2)*eq
    rw [d]
    constructor
    · linear_combination ((y*(a₀+b₀*k)-M)*q + mul_le_mul_of_nonneg_left a (sq_nonneg (s-y)))/16
    linear_combination (mul_le_mul_of_nonneg_left b (sq_nonneg (s-y)) - (y*(a₀+b₀*k)+M)*q)/16
  dsimp only
  split
  · rename_i h
    obtain ⟨a,b⟩ := approx x h hk
    constructor <;> linarith only [a,b]
  · rename_i h
    obtain ⟨a,b⟩ := approx (-x) (by linarith) (by linarith)
    constructor <;> linarith only [a,b]

-- When B² = s²I - 4K, a B-eigenvalue x has K-eigenvalue (s²-x²)/4.
-- Summing the approximation over an even number of eigenvalues gives
-- an even signed multiplicity, with errors bounded by traces of K², BK² and BK³.
open Matrix in
private lemma spectralBound {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B K : Matrix ι ι ℝ) (s l₀ u₀ a₀ b₀ M : ℝ) (sp : 0 ≤ s)
    (data : s^2 = 104 ∧ l₀ = 56 ∧ u₀ = 144 ∧ a₀ = 620 ∧ b₀ = 22 ∧ M = 540 ∨
      s^2 = 120 ∧ l₀ = 88 ∧ u₀ = 144 ∧ a₀ = 510 ∧ b₀ = 15 ∧ M = 150 ∨
      s^2 = 120 ∧ l₀ = 64 ∧ u₀ = 168 ∧ a₀ = 540 ∧ b₀ = 17 ∧ M = 600 ∨
      s^2 = 96 ∧ l₀ = 80 ∧ u₀ = 104 ∧ a₀ = 620 ∧ b₀ = 22 ∧ M = 400 ∨
      s^2 = 112 ∧ l₀ = 80 ∧ u₀ = 136 ∧ a₀ = 540 ∧ b₀ = 17 ∧ M = 300 ∨
      s^2 = 92 ∧ l₀ = 60 ∧ u₀ = 116 ∧ a₀ = 670 ∧ b₀ = 27 ∧ M = 340)
    (sym : B.IsHermitian) (sq : ∀ i j, (B*B) i j = (if i = j then s^2 else 0) - 4*K i j)
    (off : ∀ i j, i ≠ j → 0 ≤ K i j)
    (lo : ∀ i, l₀ ≤ s^2 - 4*(∑ j, K i j))
    (hi : ∀ i, s^2 + 4*((∑ j, K i j)-2*K i i) ≤ u₀)
    (even : Even (Fintype.card ι)) :
    ∃ n : ℤ, let e := s^3*(2*(n : ℝ)) - s^2*B.trace - 2*(B*K).trace;
             -M*(K*K).trace ≤ 10000*e - a₀*(B*(K*K)).trace - b₀*(K*K*B*K).trace ∧
             10000*e - a₀*(B*(K*K)).trace - b₀*(K*K*B*K).trace ≤ M*(K*K).trace := by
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
  have range (j) : l₀ ≤ l j ^ 2 ∧ l j ^ 2 ≤ u₀ := by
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
  have bk (i j) : (K*K*B*K*U) i j = U i j*(l j*k j^2*k j) := by
    have mid := prod (K*K) B (fun j => k j^2) l kk bu
    rw [prod (K*K*B) K (fun j => k j^2*l j) k mid ku]
    ring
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
    tr (B*(K*K)) (fun j => l j*k j^2) (prod B (K*K) l (fun j => k j^2) bu kk),
    tr (K*K*B*K) (fun j => l j*k j^2*k j) bk]
  have err (j) := signError s (l j) (k j) l₀ u₀ a₀ b₀ M sp data (range j).1 (range j).2 (by unfold k; ring)
  have p := sum_le_sum (s := univ) (fun j _ => (err j).1)
  have q := sum_le_sum (s := univ) (fun j _ => (err j).2)
  simp only [sum_sub_distrib,mul_assoc (2 : ℝ),← mul_sum] at p q
  exact ⟨p,q⟩

private lemma intSpectrum {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B K : ι → ι → ℤ) (S l₀ u₀ a₀ b₀ M : ℤ) (data : S = 104 ∧ l₀ = 56 ∧ u₀ = 144 ∧ a₀ = 620 ∧ b₀ = 22 ∧ M = 540 ∨
      S = 120 ∧ l₀ = 88 ∧ u₀ = 144 ∧ a₀ = 510 ∧ b₀ = 15 ∧ M = 150 ∨
      S = 120 ∧ l₀ = 64 ∧ u₀ = 168 ∧ a₀ = 540 ∧ b₀ = 17 ∧ M = 600 ∨
      S = 96 ∧ l₀ = 80 ∧ u₀ = 104 ∧ a₀ = 620 ∧ b₀ = 22 ∧ M = 400 ∨
      S = 112 ∧ l₀ = 80 ∧ u₀ = 136 ∧ a₀ = 540 ∧ b₀ = 17 ∧ M = 300 ∨
      S = 92 ∧ l₀ = 60 ∧ u₀ = 116 ∧ a₀ = 670 ∧ b₀ = 27 ∧ M = 340)
    (sym : ∀ i j, B i j = B j i) (ks : ∀ i j, K i j = K j i)
    (sq : ∀ i j, ∑ k, B i k * B k j = (if i = j then S else 0) - 4*K i j)
    (nn : ∀ i j, 0 ≤ K i j)
    (bounds : ∀ i, l₀ ≤ S - 4*(∑ j, K i j) ∧ S + 4*((∑ j, K i j)-2*K i i) ≤ u₀)
    (even : Even (Fintype.card ι)) (T R Q L H : ℤ)
    (t : ∑ i, B i i = T) (r : ∑ i, ∑ j, B i j*K i j = R)
    (q : ∑ i, ∑ j, K i j ^ 2 = Q)
    (l : ∑ i, (∑ j, ∑ k, K i j * B j k * K i k) = L)
    (high : ∑ i, ∑ j, ∑ r, ∑ t, K i j * K j r * B r t * K i t = H) :
    ∃ n : ℤ, let e := Real.sqrt S*(2*(n : ℝ))*S - (S*T+2*R : ℤ);
      -(M : ℝ)*(Q : ℝ) ≤ 10000*e - a₀*(L : ℝ) - b₀*(H : ℝ) ∧ 10000*e - a₀*(L : ℝ) - b₀*(H : ℝ) ≤ (M : ℝ)*(Q : ℝ) := by
  let s := Real.sqrt S
  have sp : 0 ≤ s := Real.sqrt_nonneg _
  have ss : s^2 = (S : ℝ) := Real.sq_sqrt (by exact_mod_cast (show 0 ≤ S by omega))
  have data' : s^2 = 104 ∧ (l₀ : ℝ) = 56 ∧ (u₀ : ℝ) = 144 ∧ (a₀ : ℝ) = 620 ∧ (b₀ : ℝ) = 22 ∧ (M : ℝ) = 540 ∨
      s^2 = 120 ∧ (l₀ : ℝ) = 88 ∧ (u₀ : ℝ) = 144 ∧ (a₀ : ℝ) = 510 ∧ (b₀ : ℝ) = 15 ∧ (M : ℝ) = 150 ∨
      s^2 = 120 ∧ (l₀ : ℝ) = 64 ∧ (u₀ : ℝ) = 168 ∧ (a₀ : ℝ) = 540 ∧ (b₀ : ℝ) = 17 ∧ (M : ℝ) = 600 ∨
      s^2 = 96 ∧ (l₀ : ℝ) = 80 ∧ (u₀ : ℝ) = 104 ∧ (a₀ : ℝ) = 620 ∧ (b₀ : ℝ) = 22 ∧ (M : ℝ) = 400 ∨
      s^2 = 112 ∧ (l₀ : ℝ) = 80 ∧ (u₀ : ℝ) = 136 ∧ (a₀ : ℝ) = 540 ∧ (b₀ : ℝ) = 17 ∧ (M : ℝ) = 300 ∨
      s^2 = 92 ∧ (l₀ : ℝ) = 60 ∧ (u₀ : ℝ) = 116 ∧ (a₀ : ℝ) = 670 ∧ (b₀ : ℝ) = 27 ∧ (M : ℝ) = 340 := by
    rw [ss]; exact_mod_cast data
  let A : Matrix ι ι ℝ := Matrix.of fun i j => B i j
  let D : Matrix ι ι ℝ := Matrix.of fun i j => K i j
  have h : A.IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply,A,sym j i]
  have eq (i j) : (A*A) i j = (if i = j then s^2 else 0) - 4*D i j := by
    simp only [Matrix.mul_apply,A,D,Matrix.of_apply,ss]
    by_cases a : i = j <;> have v := sq i j <;> simp only [a,↓reduceIte] at v ⊢ <;> exact_mod_cast v
  have lo (i) : l₀ ≤ s^2 - 4*(∑ j, D i j) := by
    simp only [D,Matrix.of_apply,ss]
    exact_mod_cast (bounds i).1
  have hi (i) : s^2 + 4*((∑ j, D i j)-2*D i i) ≤ u₀ := by
    simp only [D,Matrix.of_apply,ss]
    exact_mod_cast (bounds i).2
  obtain ⟨n,e⟩ := spectralBound A D s l₀ u₀ a₀ b₀ M sp data' h eq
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
  have ll : (A*(D*D)).trace = (L : ℝ) := by
    rw [Matrix.trace_mul_cycle']
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,A,D,Matrix.of_apply,mul_sum]
    simp_rw [show ∀ i j k, (K i j : ℝ) * ((B j k : ℝ)*K k i) = K i j * (B j k : ℝ)*K i k
      from fun i j k => by rw [ks k i,mul_assoc]]
    exact_mod_cast l
  have hh : (D*D*A*D).trace = (H : ℝ) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,A,D,Matrix.of_apply,sum_mul]
    rw [← high]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp_rw [ks _ i]
    conv_lhs =>
      arg 2
      ext r
      rw [sum_comm]
    rw [sum_comm]
  refine ⟨n,?_⟩
  dsimp only at e ⊢
  rw [tt,rr,qq] at e
  rw [ll,hh] at e
  rw [show s^3 = S*s by rw [← ss]; ring] at e
  rw [ss] at e
  push_cast
  dsimp only [s] at e
  constructor <;> linarith only [e.1,e.2]

section Multiplicity
open Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- Evaluation at the two square roots agrees on vanishing polynomials.
private lemma pairedRoot (F : Subfield ℝ) (x : ℝ) (hx : x^2 ∈ F) (hn : x ∉ F)
    (p : ℤ[X]) : (p.map (Int.castRingHom ℝ)).IsRoot x ↔
      (p.map (Int.castRingHom ℝ)).IsRoot (-x) := by
  have e : ∃ a ∈ F, ∃ b ∈ F, (p.map (Int.castRingHom ℝ)).eval x = a+b*x ∧
      (p.map (Int.castRingHom ℝ)).eval (-x) = a-b*x := by
    induction p using Polynomial.induction_on with
    | C a => exact ⟨a,F.intCast_mem a,0,F.zero_mem,by simp⟩
    | add p q hp hq =>
      obtain ⟨a,ha,b,hb,u,v⟩ := hp
      obtain ⟨c,hc,d,hd,w,z⟩ := hq
      refine ⟨_,F.add_mem ha hc,_,F.add_mem hb hd,?_⟩
      simp only [Polynomial.map_add,eval_add,u,v,w,z]
      constructor <;> ring
    | monomial n c ih =>
      obtain ⟨a,ha,b,hb,u,v⟩ := ih
      refine ⟨_,F.mul_mem hb hx,a,ha,?_⟩
      rw [pow_succ,← mul_assoc,Polynomial.map_mul,Polynomial.map_X,eval_mul,eval_mul,u,v,eval_X,eval_X]
      constructor <;> ring
  obtain ⟨a,ha,b,hb,u,v⟩ := e
  rw [IsRoot.def,IsRoot.def,u,v]
  by_cases z : b = 0
  · simp [z]
  constructor
  · intro h
    exact (hn (show x ∈ F by rw [show x = -a/b from (eq_div_iff z).2 (by linarith)]
                             exact F.div_mem (F.neg_mem ha) hb)).elim
  · intro h
    exact (hn (show x ∈ F by rw [show x = a/b from (eq_div_iff z).2 (by linarith)]
                             exact F.div_mem ha hb)).elim

private lemma pairedMult (F : Subfield ℝ) (x : ℝ) (hx : x^2 ∈ F) (hn : x ∉ F)
    (p : ℤ[X]) : rootMultiplicity x (p.map (Int.castRingHom ℝ)) =
      rootMultiplicity (-x) (p.map (Int.castRingHom ℝ)) := by
  by_cases z : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero z,Polynomial.map_C,rootMultiplicity_C,rootMultiplicity_C]
  by_cases r : (p.map (Int.castRingHom ℝ)).IsRoot x
  · have s := (pairedRoot F x hx hn p).mp r
    have d := pairedMult F x hx hn p.derivative
    rw [← derivative_map,derivative_rootMultiplicity_of_root r,
      derivative_rootMultiplicity_of_root s] at d
    by_cases q : p.map (Int.castRingHom ℝ) = 0
    · simp [q]
    have := (rootMultiplicity_pos q).mpr r
    have := (rootMultiplicity_pos q).mpr s
    omega
  rw [rootMultiplicity_eq_zero r,rootMultiplicity_eq_zero (mt (pairedRoot F x hx hn p).mpr r)]
termination_by p.natDegree
decreasing_by exact natDegree_derivative_lt z

private lemma pairedCount (A : Matrix ι ι ℤ)
    (h : (A.map (Int.castRingHom ℝ)).IsHermitian) (F : Subfield ℝ) (x : ℝ)
    (hx : x^2 ∈ F) (hn : x ∉ F) :
    #{i | x = h.eigenvalues i} = #{i | -x = h.eigenvalues i} := by
  have e := pairedMult F x hx hn A.charpoly
  rw [← Matrix.charpoly_map,← count_roots,← count_roots,h.roots_charpoly_eq_eigenvalues,
    Multiset.count_map,Multiset.count_map] at e
  simp only [Function.comp_apply,RCLike.ofReal_real_eq_id,id_eq] at e
  simpa [Finset.card,Finset.filter] using e

end Multiplicity

section Compression
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma frobenius (U : Matrix ι ι ℝ)
    (col : ∀ i j, ∑ k, U k i * U k j = if i = j then 1 else 0)
    (f : ι → ℝ) :
    ∑ i, ∑ j, (∑ k, U i k * f k * U j k)^2 = ∑ k, f k^2 := by
  have parseval (v : ι → ℝ) : ∑ j, (∑ k, v k * U j k)^2 = ∑ k, v k^2 := by
    simp only [pow_two,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [sum_comm]
    simp only [mul_mul_mul_comm (v k) (U _ k),← mul_sum,col]
    simp
  simp_rw [parseval (fun k => U _ k * f k)]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [pow_two,mul_mul_mul_comm (U _ k) (f k),← sum_mul,col,if_true,one_mul]

-- Squared row norms on the two orthogonal spectral subspaces.
private structure Costs (A : Matrix ι ι ℤ) (K : ι → ι → ℤ) (C : Finset ι)
    (S : ℤ) (D R : ι → ℝ) : Prop where
  dn : ∀ i, 0 ≤ D i
  rn : ∀ i, 0 ≤ R i
  pair : ∀ i j t, i ≠ j →
    (∀ v, K t v = (if i = v then 1 else 0) + (if j = v then 1 else 0)) →
    (↑(S+100-2*(K i i+K j j+2*K i j)-10*(A i i+A j j+2*A i j) : ℤ) : ℝ) ≤ D i + D j
  equal : ∀ i j, i ≠ j → i ∉ C → K i = K j → K i i = 0 → K j j = 0 →
    A i i = 3 → A j j = 3 → A i j ≤ 1 →
    (↑(S+45-2*(C.card : ℤ) : ℤ) : ℝ) ≤ 2*R i

-- The subspace with square S has trace zero. Restrict its shifted
-- operator to the rows and columns outside the clean set.
private lemma compress (A : Matrix ι ι ℤ) (C : Finset ι) (S : ℤ)
    (size : S = (Fintype.card ι : ℤ)+8) (hs : 0 < S) (irr : Irrational (Real.sqrt S))
    (h : (A.map (Int.castRingHom ℝ)).IsHermitian)
    (sq : ∀ i ∈ C, ∀ j, (A*A) i j = if i = j then S else 0)
    (row : ∀ i ∈ C, ∀ j, A i j ^ 2 = if i = j then 9 else 1)
    (diag : ∀ i ∈ C, A i i = 3) (K : ι → ι → ℤ)
    (aa : ∀ i j, (A*A) i j = (if i = j then S else 0)-4*K i j) :
    ∃ d : ℤ, Even d ∧ ∃ D R : ι → ℝ,
      (∑ i, D i) = ((A*A).trace : ℝ) + 100*(Fintype.card ι : ℝ) -
        20*(A.trace : ℝ) - ((S : ℝ)+100)*d ∧
      (∑ i, R i) = ((S : ℝ)+25)*d + (C.card : ℝ)^2 - (2*S+47 : ℝ)*C.card ∧
      Costs A K C S D R := by
  let B := A.map (Int.castRingHom ℝ)
  let l := h.eigenvalues
  let U := (h.eigenvectorUnitary : Matrix ι ι ℝ)
  let s := Real.sqrt S
  have ss : s^2 = (S : ℝ) := Real.sq_sqrt (by exact_mod_cast hs.le)
  have sp : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hs)
  let P := univ.filter fun i => s = l i
  let N := univ.filter fun i => -s = l i
  have cnt : P.card = N.card := by
    apply pairedCount A h (Rat.castHom ℝ).fieldRange
    · exact ⟨S,by simp [ss]⟩
    · rintro ⟨q,hq⟩
      exact irr.ne_rat q hq.symm
  let d : ℤ := 2*P.card
  have col (i j) : ∑ k, U k i*U k j = if i = j then 1 else 0 := by
    have e : star U * U = 1 := Unitary.coe_star_mul_self _
    simpa [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply] using congrArg (· i j) e
  have ort (i j) : ∑ k, U i k*U j k = if i = j then 1 else 0 := by
    have e : U * star U = 1 := Unitary.coe_mul_star_self _
    simpa [Matrix.mul_apply,Matrix.star_apply,Matrix.one_apply] using congrArg (· i j) e
  have bu (i j) : (B*U) i j = U i j * l j := by
    have e := congrFun (h.mulVec_eigenvectorBasis j) i
    rw [mul_comm (U i j)]
    simpa [B,U,l,Matrix.mul_apply,Matrix.mulVec,dotProduct] using e
  have rep (i j) : ∑ k, U i k * l k * U j k = B i j := by
    simp_rw [← bu]
    have e : U * star U = 1 := Unitary.coe_mul_star_self _
    have a : B*U*star U = B := by rw [Matrix.mul_assoc,e,Matrix.mul_one]
    simpa only [Matrix.mul_apply,Matrix.star_apply,star_trivial] using congrArg (· i j) a
  have sumSq : ∑ k, l k^2 = ((A*A).trace : ℝ) := by
    rw [← frobenius U col l]
    simp only [rep,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Int.cast_sum,Int.cast_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have a : B j i = B i j := by simpa [B,Matrix.conjTranspose_apply] using congrArg (· i j) h.eq
    change B i j ^ 2 = B i j * B j i
    rw [a,pow_two]
  have sumL : ∑ k, l k = (A.trace : ℝ) := by
    simpa [Matrix.trace,l] using h.trace_eq_sum_eigenvalues.symm
  let f := fun k => if l k ^ 2 = (S : ℝ) then l k + 5 else 0
  have moments (g : ℝ → ℝ) :
      ∑ k, (if l k^2 = (S : ℝ) then g (l k) else 0) = (P.card : ℝ)*(g s+g (-s)) := by
    have e (k) : (if l k^2 = (S : ℝ) then g (l k) else 0) =
        (if s = l k then g s else 0) + (if -s = l k then g (-s) else 0) := by
      by_cases a : s = l k
      · rw [← a]; simp [ss,show -s ≠ s by linarith]
      by_cases b : -s = l k
      · rw [← b]; simp [ss,show s ≠ -s by linarith]
      have c : l k^2 ≠ (S : ℝ) := by
        intro z
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ss.trans z.symm) with t|t
        · exact a t
        exact b (by linarith)
      simp [a,b,c]
    simp only [e,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
    change (P.card : ℝ)*_ + (N.card : ℝ)*_ = _
    rw [← cnt,mul_add]
  have fl : ∑ k, f k^2 = ((S : ℝ)+25)*d := by
    simp only [f,ite_pow,show (0 : ℝ)^2 = 0 by norm_num]
    rw [moments (fun x => (x+5)^2)]
    dsimp [d]; push_cast; linear_combination 2*(P.card : ℝ)*ss
  refine ⟨d,⟨P.card,by simp [d,two_mul]⟩,?_⟩
  let F := fun i j => ∑ k, U i k*f k*U j k
  have sym (i j) : F i j = F j i := sum_congr rfl fun k _ => by ring
  have value (i) (hi : i ∈ C) (j) :
      F i j ^ 2 = (1 : ℝ) + (if i = j then 63 else 0) := by
    have e (k) : U i k * f k = U i k * l k + 5*U i k := by
      have a : ((B*B)*U) i k = U i k * l k ^ 2 := by
        rw [Matrix.mul_assoc,Matrix.mul_apply]
        simp_rw [bu,← mul_assoc,← sum_mul]
        change (B*U) i k * l k = _
        rw [bu]; ring
      have b (j) : (B*B) i j = if i = j then (S : ℝ) else 0 := by
        rw [show B*B = (A*A).map (Int.castRingHom ℝ) from Matrix.map_mul.symm]
        simp [sq i hi]
      rw [Matrix.mul_apply] at a
      simp only [b,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true] at a
      unfold f
      split
      · ring
      · rename_i ne
        have z : U i k = 0 := (mul_eq_zero.mp (show U i k * (l k^2-S) = 0 by linarith)).resolve_right
          (sub_ne_zero.mpr ne)
        rw [z]; ring
    simp only [F,e,add_mul,mul_assoc (5 : ℝ),sum_add_distrib,rep,← mul_sum,ort]
    by_cases z : i = j
    · subst j; norm_num [B,diag i hi]
    simp [B,z,← Int.cast_pow,row i hi]
  have rc : ∑ i ∈ C, ∑ j, F i j^2 = (C.card : ℝ)*(Fintype.card ι + 63 : ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi
    simp [value i hi,sum_add_distrib]
  have cc : ∑ i ∈ C, ∑ j ∈ C, F i j^2 = (C.card : ℝ)*(C.card + 63 : ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi
    simp [value i hi,sum_add_distrib,hi]
  have full : ∑ i, ∑ j, F i j^2 = ((S : ℝ)+25)*d := (frobenius U col f).trans fl
  have u := sum_add_sum_compl C (fun i => ∑ j, F i j^2)
  have v := sum_congr (s₁ := C) rfl (fun i _ => sum_add_sum_compl C (fun j => F i j^2))
  rw [sum_add_distrib] at v
  let g := fun k => if l k ^ 2 = (S : ℝ) then 0 else (l k - 10)^2
  let D := fun i => ∑ k, U i k ^ 2 * g k
  let R := fun i => if i ∈ C then 0 else ∑ j ∈ Cᶜ, F i j ^ 2
  have gn (k) : 0 ≤ g k := by unfold g; split <;> positivity
  have dt : ∑ i, D i = ((A*A).trace : ℝ) + 100*(Fintype.card ι : ℝ) -
      20*(A.trace : ℝ) - ((S : ℝ)+100)*d := by
    have gg (k) : g k = l k^2-20*l k+100-(if l k^2 = (S : ℝ) then (l k-10)^2 else 0) := by
      unfold g; split <;> ring
    have a : ∑ i, D i = ∑ k, g k := by
      unfold D
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [← sum_mul,show ∑ i, U i k^2 = 1 by simp only [pow_two,col,if_true],one_mul]
    rw [a]
    simp only [gg,sum_sub_distrib,sum_add_distrib,← mul_sum,sumSq,sumL,sum_const,card_univ,nsmul_eq_mul]
    rw [moments (fun x => (x-10)^2)]
    dsimp [d]; push_cast; linear_combination -2*(P.card : ℝ)*ss
  have rt : ∑ i, R i = ((S : ℝ)+25)*d + (C.card : ℝ)^2 -
      (2*(Fintype.card ι : ℝ)+63)*C.card := by
    have z : ∑ i ∈ C, ∑ j ∈ Cᶜ, F i j^2 = ∑ j ∈ Cᶜ, ∑ i ∈ C, F j i^2 := by
      rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [sym i j]
    have w := sum_congr (s₁ := Cᶜ) rfl (fun i _ => sum_add_sum_compl C (fun j => F i j^2))
    rw [sum_add_distrib] at w
    have e : ∑ i, R i = ∑ i ∈ Cᶜ, ∑ j ∈ Cᶜ, F i j^2 := by
      conv_rhs =>
        enter [1]
        rw [← univ_inter Cᶜ, ← filter_mem_eq_inter]
      rw [sum_filter]
      simp [R]
    linarith only [e,w,z,full,rc,cc,u,v]
  have ku (i k) : ∑ j, (K i j : ℝ)*U j k = (S-l k^2)*U i k/4 := by
    have a : ((B*B)*U) i k = U i k * l k ^ 2 := by
      rw [Matrix.mul_assoc,Matrix.mul_apply]
      simp_rw [bu,← mul_assoc,← sum_mul]
      change (B*U) i k * l k = _
      rw [bu]; ring
    rw [show B*B = (A*A).map (Int.castRingHom ℝ) from Matrix.map_mul.symm,Matrix.mul_apply] at a
    simp only [Matrix.map_apply,aa,Int.coe_castRingHom,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_ite,Int.cast_zero,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,
      mul_assoc,← mul_sum] at a
    linarith only [a]
  have moment (i j) (b : ℝ) : ∑ k, U i k*U j k*(l k+b)^2 =
      (if i = j then (S : ℝ)+b^2 else 0)-4*(K i j : ℝ)+2*b*(A i j : ℝ) := by
    have a : ∑ k, U i k*U j k*l k^2 = (if i = j then (S : ℝ) else 0)-4*(K i j : ℝ) := by
      have e := sum_congr (s₁ := univ) rfl (fun k _ => congrArg (· * U j k) (ku i k))
      simp only [sum_mul,mul_assoc (Int.cast _ : ℝ)] at e
      rw [sum_comm] at e
      simp only [← mul_sum,ort,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true] at e
      simp only [show ∀ k, ((S : ℝ)-l k^2)*U i k/4*U j k =
          ((S : ℝ)*(U i k*U j k)-U i k*U j k*l k^2)/4 from fun k => by ring,
        ← sum_div,sum_sub_distrib,← mul_sum,ort] at e
      split_ifs at * <;> linarith only [e]
    simp only [show ∀ k, U i k*U j k*(l k+b)^2 =
        U i k*U j k*l k^2 + 2*b*(U i k*l k*U j k)+b^2*(U i k*U j k) from fun k => by ring,
        sum_add_distrib,← mul_sum,rep,ort,a]
    change _ + 2*b*(A i j : ℝ)+_ = _
    split <;> ring
  refine ⟨D,R,dt,?_,fun i => sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (gn k),
    fun i => by unfold R; split <;> positivity,?_,?_⟩
  · rw [size] at rt ⊢
    push_cast at rt ⊢
    linarith only [rt]
  · intro i j t ne hr
    have e := sum_le_sum (s := univ) (fun k _ =>
      show U i k*U i k*(l k+ -10)^2+U j k*U j k*(l k+ -10)^2+
        2*(U i k*U j k*(l k+ -10)^2) ≤ 2*(U i k^2*g k + U j k^2*g k) by
        unfold g
        split
        · rename_i h
          have a := ku t k
          simp [hr,add_mul,ite_mul,h,sum_add_distrib] at a
          rw [eq_neg_of_add_eq_zero_left a]
          exact le_of_eq (by ring)
        linarith only [mul_nonneg (sq_nonneg (U i k-U j k)) (sq_nonneg (l k+ -10))])
    simp only [sum_add_distrib,← mul_sum,moment,if_true,if_neg ne] at e
    unfold D
    push_cast
    linarith only [e]
  intro i j ne ni same ki kj ai aj ij
  have ein (k) (hk : l k^2 ≠ (S : ℝ)) : U i k = U j k := by
    have a := ku i k
    simp_rw [same] at a
    rw [ku] at a
    exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hk)) (by linarith only [a])
  have e := sum_le_sum (s := univ) (fun k _ =>
    show 3*(U i k*U i k*(l k+5)^2) - U j k*U j k*(l k+5)^2 -
      2*(U i k*U j k*(l k+5)^2) ≤ 4*((U i k*f k)^2) by
      unfold f
      split
      · linarith only [mul_nonneg (sq_nonneg (U i k+U j k)) (sq_nonneg (l k+5))]
      rename_i h
      rw [ein k h]; exact le_of_eq (by ring))
  have ij0 : K i j = 0 := by rw [same,kj]
  simp only [sum_sub_distrib,← mul_sum,moment,if_true,if_neg ne,ki,kj,ij0,ai,aj] at e
  have parseval (v : ι → ℝ) : ∑ j, (∑ k, v k * U j k)^2 = ∑ k, v k^2 := by
    simp only [pow_two,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [sum_comm]
    simp only [mul_mul_mul_comm (v k) (U _ k),← mul_sum,col]
    simp
  have parse : ∑ j, F i j ^ 2 = ∑ k, (U i k*f k)^2 := parseval (fun k => U i k*f k)
  have clean : ∑ j ∈ C, F i j ^ 2 = (C.card : ℝ) := by
    rw [sum_congr rfl (fun r hr => show F i r^2 = 1 by
      rw [sym i r,value r hr,if_neg (show r ≠ i by rintro rfl; contradiction),add_zero])]
    simp
  rw [← sum_add_sum_compl C,clean] at parse
  rw [show R i = _ from if_neg ni]
  push_cast at e ⊢
  linarith only [e,parse,show (A i j : ℝ) ≤ 1 by exact_mod_cast ij]

end Compression

end UniversalCompass.BookGraph.SignedSpectrum
namespace UniversalCompass.BookGraph
open SignedSpectrum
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

private lemma params :
    G.bC p = m + 3 ∧ G.aC p = 4 ∧ G.hC p = m + 1 ∧ G.cC p = 2 ∧ G.LC p = -2 := by
  dsimp [cC, LC, aC, hC, bC]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

private lemma rowW (i : V) :
    G.w i = 2 + G.T p - 2*G.x p i - G.x p i^2 - 2*G.S p i := by
  rw [G.compass_row p, G.params.2.2.2.1, G.params.2.2.2.2]
  ring

private lemma degreeBudget : G.T p < vN ∧ G.Q p ≤ vN := by
  have ht : G.T p ≤ G.Q p := sum_le_sum fun i _ => convexInt _
  have hw : 0 ≤ G.W := sum_nonneg fun i _ => G.w_nonneg i
  rw [G.compass_global p, G.params.2.2.2.1, G.params.2.2.2.2] at hw
  push_cast at hw
  have bound : 0 ≤ 2*vN + G.T p - 3*G.Q p := by linarith only [hw]
  obtain ⟨d,hd⟩ := even_sym G.A G.symm G.loopless
  have he : (∑ i, G.deg i) = 2*d := by rw [two_mul]; exact hd
  have e : G.T p = (∑ i, G.deg i) - vN*p := by
    simp [T, x, sum_sub_distrib]
  rw [he] at e
  have evenT : G.T p = 2*(d - vN*((m : ℤ)+2)) := by rw [e]; ring
  omega

private lemma redSum (i : V) (hi : 1 ≤ G.x p i) :
    let t := G.x p i
    2*G.defectSq p i ≤ 3*(G.T p - G.w i) + 2*G.U p i -
      (2*m+9+2*t)*(t^2+2*t-2) - (6*m+10)*t := by
  intro t
  have hr : 0 ≤ G.incident i := by
    apply sum_nonneg
    intro j _
    rcases G.zero_one i j with e|e <;> simp [e, G.E_nonneg]
  have e := G.neighbourhood p i
  obtain ⟨b,a,h,_⟩ := G.params
  dsimp only at e
  rw [a,b,h] at e
  unfold t
  have nn := add_nonneg (G.inside_nn i) (mul_nonneg (by omega : 0 ≤ 4 + 2*G.x p i) hr)
  linear_combination 2*e + (2*m+9+2*G.x p i)*(G.rowW i) + 2*nn

private lemma offsetNonpositive (v : V) : G.x p v ≤ 0 := by
  obtain ⟨ht,hq⟩ := G.degreeBudget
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
    have e := G.redSum i (by omega)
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
  have e := G.redSum v h
  dsimp only at e
  have r := G.rowW v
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

private def blueTerm (i j : V) :=
  (H.E i j - H.x q j)^2 + (2*H.x q i - 2)*(H.A i j * H.E i j) +
    H.A i j * H.x q j - H.A i j * H.x q j^2

private lemma blueBalance (i : V) :
    let t := H.x q i
    H.inside i + ∑ j, H.blueTerm i j = t^2 - (t-2)*(t+1)*(t+m+2) := by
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
  unfold t blueTerm
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  unfold defectSq incident S U at e
  unfold S at r
  linear_combination e + ((m : ℤ)+2+H.x q i)*r

private lemma blueCost (i j : V) (nn : 0 ≤ H.x q j) (le : H.x q j ≤ H.x q i)
    (hi : 2 ≤ H.x q i) : 0 ≤ H.blueTerm i j := by
  unfold blueTerm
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
  have lo := single_le_sum (f := H.blueTerm i) (fun j hj => H.blueCost i j (nn j)
    (mx j hj) (by omega)) (mem_univ i)
  have d : H.blueTerm i i = H.x q i^2 := by simp [blueTerm, H.loopless, E]
  rw [d] at lo
  have e := H.blueBalance i
  dsimp only at e
  have hp : 0 < (H.x q i - 2)*(H.x q i + 1)*(H.x q i + m + 2) :=
    mul_pos (mul_pos (by omega) (by omega)) (by omega)
  linarith only [lo, e, hp, H.inside_nn i]

variable (G : BookGraph (4*m + 11) m (m + 5))

private lemma reverseOffset (i : V) : G.other.x q i = -G.x (2*m+4) i := by
  have pt (j) : G.other.A i j = 1 - G.A i j - (if i = j then 1 else 0) := by
    by_cases e : i = j
    · subst j; simp [other, G.loopless]
    simp [other,e]
  simp only [x, deg, pt, sum_sub_distrib, sum_ite_eq, mem_univ, if_true, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private lemma offsetRange (i : V) :
    -2 ≤ G.x (2*m+4) i ∧ G.x (2*m+4) i ≤ 0 := by
  have up := G.offsetNonpositive
  have lo := G.other.blueMax (fun j => by rw [G.reverseOffset]; exact neg_nonneg.mpr (up j)) i
  rw [G.reverseOffset] at lo
  exact ⟨by omega,up i⟩

-- Equality in the blue bound forces the entire blue neighbourhood to have zero deficit.
private lemma blueEquality (nn : ∀ j, 0 ≤ H.x q j) (i : V) (hi : H.x q i = 2) :
    (∀ j, i ≠ j → H.E i j = H.x q j) ∧
    (∀ j, H.A i j = 1 → H.x q j = 0 ∧ H.w j = 0) := by
  have zero (j : V) (ne : i ≠ j) : H.blueTerm i j = 0 := by
    have nonneg (k : V) (_ : k ∈ univ) : 0 ≤ H.blueTerm i k :=
      H.blueCost i k (nn k) (hi.symm ▸ H.blueMax nn k) hi.ge
    have lo := single_le_sum (f := H.blueTerm i) (s := univ.erase i)
      (fun k _ => nonneg k (mem_univ _)) (mem_erase.mpr ⟨ne.symm,mem_univ j⟩)
    have e := H.blueBalance i
    have d : H.blueTerm i i = H.x q i^2 := by simp [blueTerm, H.loopless, E]
    dsimp only at e
    rw [← add_sum_erase _ _ (mem_univ i), d, hi] at e
    linarith only [lo, e, H.inside_nn i, nonneg j (mem_univ j)]
  have z (j : V) (a : H.A i j = 1) : H.x q j = 0 ∧ H.E i j = 0 := by
    have ne : i ≠ j := by rintro rfl; rw [H.loopless] at a; omega
    have e := zero j ne
    unfold blueTerm at e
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
      simp [blueTerm,a] at e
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
    have e := G.reverseOffset k
    unfold x at e
    linarith
  have b : G.other.A i j = 1 - G.A i j := if_neg ne
  unfold E
  rw [if_neg ne,if_neg ne,b,pair,d,d]
  rcases G.zero_one i j with a|a <;> norm_num [a] <;> ring

private lemma bottomSaturation (i : V) (hi : G.x (2*m+4) i = -2) :
    (∀ j, i ≠ j → G.E i j = -G.x (2*m+4) j) ∧
    (∀ j, i ≠ j → G.A i j = 0 → G.x (2*m+4) j = 0 ∧ G.w j = 0) := by
  have nn (j) : 0 ≤ G.other.x q j := by
    rw [G.reverseOffset]
    exact neg_nonneg.mpr (G.offsetNonpositive j)
  obtain ⟨e,z⟩ := G.other.blueEquality nn i (by rw [G.reverseOffset,hi]; decide)
  refine ⟨fun j ne => by rw [← G.otherDeficit, e j ne, G.reverseOffset], ?_⟩
  intro j ne a
  have b : G.other.A i j = 1 := by simp [other,ne,a]
  simpa only [G.reverseOffset,neg_eq_zero,w,G.otherDeficit] using z j b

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

private def primitiveNorms (t : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k+1 => let xs := primitiveNorms t k; (k+1, primitiveStep t (k+1) xs) :: xs

end Arithmetic

variable (G : BookGraph (4*m + 11) m (m + 5))
local notation "V" => Fin (4*m + 11)
local notation "p" => (2*(m : ℤ) + 4)
local notation "vN" => (4*(m : ℤ) + 11)

private lemma a0 (i j : V) : 0 ≤ G.A i j := by rcases G.zero_one i j with h|h <;> omega
private lemma ed (i : V) : G.E i i = 0 := by simp [E]
private lemma dx (i : V) : G.deg i = p + G.x p i := by unfold x; ring

private lemma totalW : G.W = 2*vN + G.T p - 3*G.Q p := by
  rw [G.compass_global p, (G.params).2.2.2.1, (G.params).2.2.2.2]
  push_cast
  ring

private def B : Option V → Option V → ℤ
  | none, none => -1
  | none, some _ | some _, none => 1
  | some i, some j => 2*G.A i j - 1 + if i = j then 4+2*G.x p i else 0

private def K : Option V → Option V → ℤ
  | none, none => 2
  | none, some i | some i, none => -G.x p i
  | some i, some j => G.E i j - if i = j then G.x p i ^ 2 + 3*G.x p i else 0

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

private lemma squareB (i j) :
    ∑ k, G.B i k * G.B k j = (if i = j then vN+9 else 0) - 4*G.K i j := by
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
      let a := fun k => 4+2*G.x p k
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
        simp [G.loopless]; ring
      simp only [if_neg e]; ring

private def clean := univ.filter fun i => G.x p i = 0 ∧ G.w i = 0
private def sc : ℤ := G.clean.card

private lemma scMax : G.sc ≤ vN := by
  have a := card_le_univ G.clean
  simp only [Fintype.card_fin] at a
  unfold sc
  omega

private lemma zeroK {i : V} (hi : i ∈ G.clean) (j) : G.K (some i) j = 0 := by
  obtain ⟨x0,w0⟩ := (mem_filter.mp hi).2
  cases j with
  | none => simp [K,x0]
  | some j =>
    have u : G.E i j ≤ G.w i := single_le_sum (f := G.E i) (fun k _ => G.E_nonneg i k) (mem_univ j)
    have e : G.E i j = 0 := le_antisymm (u.trans w0.le) (G.E_nonneg i j)
    simp [K,e,x0]

private lemma traceB : ∑ i, G.B i i = 3*vN + 2*G.T p - 1 := by
  rw [Fintype.sum_option]
  simp [B,G.loopless,sum_add_distrib,← mul_sum,T]
  ring

private lemma traceK : ∑ i, G.K i i = 2 - G.Q p - 3*G.T p := by
  rw [Fintype.sum_option]
  simp [K,G.ed,sum_add_distrib,← mul_sum,T,Q]
  ring

private lemma allocation (size : m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 21 ∨ m = 23 ∨ m = 25) :
    ∃ d : ℤ, Even d ∧ ∃ D R : Option V → ℝ,
      (∑ i, D i) = (↑((vN+1)*(vN+109)-4*(2-G.Q p-3*G.T p)-
        20*(3*vN+2*G.T p-1)-(vN+109)*d : ℤ) : ℝ) ∧
      (∑ i, R i) = (↑((vN+34)*d+G.sc^2-(2*vN+65)*G.sc : ℤ) : ℝ) ∧
      Costs (Matrix.of G.B) G.K (G.clean.image some) (vN+9) D R := by
  let A := Matrix.of G.B
  let C := G.clean.image (some : V → Option V)
  have sizeA : vN+9 = (Fintype.card (Option V) : ℤ)+8 := by simp; ring
  have irr : Irrational (Real.sqrt (↑(vN+9) : ℝ)) := by
    rw [irrational_sqrt_intCast_iff_of_nonneg (by omega)]
    rintro ⟨a,ha⟩
    by_cases q : vN+9 < 100
    · have h : 81 < vN+9 := by omega
      rcases le_or_gt a (-10) with l|l <;> rcases le_or_gt a 9 with b|b <;>
        nlinarith [show -9 ≤ a ∨ a ≤ -10 by omega,show a ≤ 9 ∨ 10 ≤ a by omega]
    have q' : 100 < vN+9 ∧ vN+9 < 121 := by omega
    rcases le_or_gt a (-11) with h|h <;> rcases le_or_gt a 10 with b|b <;>
      nlinarith [show -10 ≤ a ∨ a ≤ -11 by omega,show a ≤ 10 ∨ 11 ≤ a by omega]
  have sym : (A.map (Int.castRingHom ℝ)).IsHermitian := by
    ext i j; simp [A,Matrix.conjTranspose_apply,G.symB j i]
  have aa (i j) : (A*A) i j = (if i = j then vN+9 else 0) - 4*G.K i j := G.squareB i j
  have sq (i) (hi : i ∈ C) (j) : (A*A) i j = if i = j then vN+9 else 0 := by
    obtain ⟨i,hc,rfl⟩ := mem_image.mp hi
    rw [aa,G.zeroK hc]; ring
  have diag (i) (hi : i ∈ C) : A i i = 3 := by
    obtain ⟨i,hc,rfl⟩ := mem_image.mp hi
    simp [A,B,G.loopless,(mem_filter.mp hc).2.1]
  have row (i) (hi : i ∈ C) (j) : A i j ^ 2 = if i = j then 9 else 1 := by
    by_cases ne : i = j
    · subst j; rw [diag i hi]; norm_num
    obtain ⟨i,hc,rfl⟩ := mem_image.mp hi
    cases j with
    | none => simp [A,B]
    | some j =>
      have u : i ≠ j := by simpa using ne
      rcases G.zero_one i j with a|a <;> norm_num [A,B,u,a]
  have t : A.trace = 3*vN+2*G.T p-1 := G.traceB
  have t2 : (A*A).trace = (vN+1)*(vN+9) - 4*(2-G.Q p-3*G.T p) := by
    simp only [Matrix.trace,Matrix.diag_apply,aa,if_true,sum_sub_distrib,sum_const,
      card_univ,nsmul_eq_mul,← mul_sum,G.traceK]
    linear_combination -(vN+9)*sizeA
  obtain ⟨d,ev,D,R,u,v,cost⟩ := compress A C (vN+9) sizeA (by omega) irr sym sq row diag G.K aa
  have c : (C.card : ℤ) = G.sc := by
    simp [C,sc,card_image_of_injective _ (Option.some_injective _)]
  rw [t,t2] at u
  have cr : (C.card : ℝ) = G.sc := by exact_mod_cast c
  rw [cr] at v
  refine ⟨d,ev,D,R,?_,?_,cost⟩
  · rw [u,Fintype.card_option,Fintype.card_fin]; push_cast; ring
  rw [v]; push_cast; ring

private lemma compression (size : m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 21 ∨ m = 23 ∨ m = 25) :
    ∃ d : ℤ, Even d ∧ 20*(3*vN+2*G.T p-1)+(vN+109)*d ≤
      (vN+1)*(vN+109)-4*(2-G.Q p-3*G.T p) ∧
      0 ≤ (vN+34)*d+G.sc^2-(2*vN+65)*G.sc := by
  obtain ⟨d,ev,D,R,u,v,cost⟩ := G.allocation size
  have a := sum_nonneg (s := univ) (fun i _ => cost.dn i)
  have b := sum_nonneg (s := univ) (fun i _ => cost.rn i)
  rw [u,← Int.cast_zero (R := ℝ),Int.cast_le] at a
  rw [v,← Int.cast_zero (R := ℝ),Int.cast_le] at b
  exact ⟨d,ev,by linarith only [a],b⟩

private lemma twoDegrees (size : m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 21 ∨ m = 23 ∨ m = 25) (i : V) :
    G.x p i = -1 ∨ G.x p i = 0 := by
  by_contra bad
  have xi : G.x p i = -2 := by have := G.offsetRange i; omega
  have sat := (G.bottomSaturation i xi).2
  have lb : 2*m+8 ≤ G.sc := by
    have e := sum_le_sum (s := univ) (fun j _ =>
      show 1 - G.A i j - (if i = j then 1 else 0) ≤ (if j ∈ G.clean then 1 else 0 : ℤ) by
        by_cases h : i = j
        · subst j; simp [G.loopless]; split <;> omega
        rcases G.zero_one i j with u|u
        · simp [h,u,show j ∈ G.clean from mem_filter.mpr ⟨mem_univ _,sat j h u⟩]
        simp [h,u]; split <;> omega)
    simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,
      sum_ite_eq,mem_univ,if_true,← sum_filter,filter_mem_eq_inter,univ_inter,mul_one] at e
    change _ - G.deg i - _ ≤ _ at e
    rw [G.dx,xi] at e
    unfold sc
    omega
  have w : 0 ≤ G.W := sum_nonneg fun j _ => G.w_nonneg j
  rw [G.totalW] at w
  have t : G.T p + G.Q p ≥ 0 := by
    rw [T,Q,← sum_add_distrib]
    apply sum_nonneg
    intro j _
    have := G.offsetRange j
    nlinarith [show G.x p j = 0 ∨ G.x p j ≤ -1 by omega]
  have r : 2*G.T p + G.Q p ≤ 0 := by
    rw [T,Q,mul_sum,← sum_add_distrib]
    exact sum_nonpos fun j _ => by have := G.offsetRange j; nlinarith
  obtain ⟨d,_,a,b⟩ := G.compression size
  have c := G.scMax
  rcases size with h|h|h|h|h|h <;> have hm : (m : ℤ) = _ := congrArg (Nat.cast : ℕ → ℤ) h <;>
    norm_num at hm <;> rw [hm] at lb w t r a b c <;>
    nlinarith only [w,t,r,a,b,c,lb,mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr lb)]

private def y (i : V) : ℤ := -G.x p i
private def z (i : V) := G.w i / 2
private def ell := ∑ i, G.y i * G.z i
private def ee := ∑ i, G.y i * (-G.R p i)
private def Z (i : V) := ∑ j, G.A i j * G.z j
private def zz := ∑ i, G.z i ^ 2

private structure Profile (G : BookGraph (4*m+11) m (m+5)) (k : ℤ) : Prop where
  size : m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 21 ∨ m = 23 ∨ m = 25
  total : G.T p = -2*k

private lemma hasProfile (size : m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 21 ∨ m = 23 ∨ m = 25) : ∃ k, Profile G k := by
  obtain ⟨d,hd⟩ := even_sym G.A G.symm G.loopless
  refine ⟨vN*(m+2) - d,size,?_⟩
  simp only [T,x,deg,sum_sub_distrib,hd,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast; ring

namespace Profile
variable {G : BookGraph (4*m+11) m (m+5)} {k : ℤ} (C : Profile G k)
include C

private lemma yr (i : V) : G.y i = 0 ∨ G.y i = 1 := by
  have := G.twoDegrees C.size i
  unfold y; omega

private lemma sy : ∑ i, G.y i = 2*k := by
  simp only [y,sum_neg_distrib]
  change -G.T p = _
  rw [C.total]; ring

private lemma q : G.Q p = 2*k := by
  rw [← C.sy]
  exact sum_congr rfl fun i _ => by
    rcases G.twoDegrees C.size i with h|h <;> simp [y,h]

private lemma w : G.W = 2*vN-8*k := by rw [G.totalW,C.total,C.q]; ring

private lemma wz (i : V) : G.w i = 2*G.z i + G.y i := by
  have e := G.rowW i
  rw [C.total] at e
  unfold y z
  rcases G.twoDegrees C.size i with h|h <;> rw [h] at e ⊢ <;> omega

private lemma sz : ∑ i, G.z i = vN-5*k := by
  have e := C.w
  simp only [W,C.wz,sum_add_distrib,← mul_sum,C.sy] at e
  omega

private lemma ay (i : V) : ∑ j, G.A i j*G.y j = G.z i + k - 1 := by
  have e := G.rowW i
  rw [C.total,C.wz] at e
  simp only [y,mul_neg,sum_neg_distrib]
  unfold y S at e
  rcases G.twoDegrees C.size i with h|h <;> rw [h] at e <;> omega

private lemma s (i : V) : G.S p i = 1-k-G.z i := by
  have e := C.ay i
  simp only [y,mul_neg,sum_neg_distrib] at e
  unfold S; omega

private lemma zr (i : V) : 0 ≤ G.z i ∧ G.z i ≤ k+1-G.y i := by
  have e := sum_le_sum (s := univ) (fun j _ =>
    show G.A i j * G.y j + (if i = j then G.y i else 0) ≤ G.y j by
      by_cases h : i = j
      · subst j; simp [G.loopless]
      have := C.yr j
      rcases G.zero_one i j with a|a <;> simp [h,a]; omega)
  rw [sum_add_distrib,C.ay,sum_ite_eq,if_pos (mem_univ _),C.sy] at e
  have := G.w_nonneg i
  unfold z at *
  omega

private lemma kr : 0 ≤ k ∧ 5*k ≤ vN := by
  have a : 0 ≤ ∑ i, G.y i := sum_nonneg fun i _ => by have := C.yr i; omega
  have b : 0 ≤ ∑ i, G.z i := sum_nonneg fun i _ => (C.zr _).1
  rw [C.sy] at a
  rw [C.sz] at b
  omega

private lemma mass : 0 ≤ G.ell ∧ G.ell ≤ G.sc - 3*k := by
  have a := sum_le_sum (s := univ) (fun i _ =>
    show 1 - G.y i + G.y i * G.z i ≤ G.z i + (if i ∈ G.clean then 1 else 0) by
      have := C.zr i
      rcases C.yr i with h|h
      · rw [h]
        by_cases z : G.z i = 0
        · have u : i ∈ G.clean := mem_filter.mpr ⟨mem_univ _,neg_eq_zero.mp h,by rw [C.wz,h,z]; ring⟩
          rw [if_pos u]; omega
        split <;> omega
      rw [h]; split <;> omega)
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    ← sum_filter,filter_mem_eq_inter,univ_inter,mul_one,C.sy,C.sz] at a
  unfold ell sc
  exact ⟨sum_nonneg fun i _ => mul_nonneg (by have := C.yr i; omega) (C.zr _).1,by omega⟩

private lemma er : 0 ≤ G.ee ∧ G.ee ≤ 2*G.ell + 2*k := by
  have r (i) : 0 ≤ -G.R p i ∧ -G.R p i ≤ G.w i := by
    unfold R BookGraph.w
    rw [← sum_neg_distrib]
    constructor
    · exact sum_nonneg fun j _ => by
        rcases G.twoDegrees C.size j with h|h <;> simp [h,G.E_nonneg]
    exact sum_le_sum fun j _ => by
      rcases G.twoDegrees C.size j with h|h <;> simp [h,G.E_nonneg]
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (by have := C.yr i; omega) (r i).1
  rw [← C.sy,ell,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    have := (r i).2
    rw [C.wz] at this
    rcases C.yr i with h|h <;> rw [h] at this ⊢ <;> linarith

private lemma lowZ (i : V) (hi : G.y i = 1) :
    G.Z i = 3*m+7-3*k-2*G.z i + G.R p i := by
  have u : G.U p i = G.z i + k - 1 := by
    rw [← C.ay i]
    exact sum_congr rfl fun j _ => by
      rcases G.twoDegrees C.size j with h|h <;> simp [y,h]
  have e := G.A2x_identity p i
  have xi : G.x p i = -1 := by unfold y at hi; omega
  rw [C.total,C.q,u,xi,(G.params).1,(G.params).2.1,(G.params).2.2.1] at e
  simp only [C.s,mul_sub,sum_sub_distrib,mul_one,← sum_mul] at e
  have d := G.dx i
  rw [xi] at d
  unfold Z
  unfold deg at d
  linear_combination -e + (1-k)*d

private lemma second :
    G.zz + (k-1)*(vN-5*k) = 2*k*(3*m+7-3*k)-2*G.ell-G.ee := by
  have a : ∑ i, G.y i * G.Z i = ∑ j, (G.z j + k - 1)*G.z j := by
    simp only [Z,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← C.ay j,sum_mul]
    exact sum_congr rfl fun i _ => by rw [G.symm]; ring
  have b := sum_congr (s₁ := univ) rfl (fun i _ =>
    show G.y i * G.Z i = G.y i * (3*m+7-3*k)-2*(G.y i*G.z i)-G.y i*(-G.R p i) by
      rcases C.yr i with h|h
      · simp [h]
      rw [C.lowZ i h]; ring)
  rw [a] at b
  simp only [show ∀ z : ℤ, (z+k-1)*z = z^2+(k-1)*z from fun z => by ring,
    sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,C.sy,C.sz] at b
  exact b

private lemma tight :
    k*(2*m+3-k) + (∑ i, G.y i * (G.z i * (k-G.z i))) ≤ G.ee + (k+1)*(G.sc-3*k) := by
  have pt (i) : G.z i ^ 2 + G.y i * (G.z i * (k-G.z i)) ≤ G.z i - 2*(G.y i * G.z i) +
      (k+1)*(G.z i + G.y i + (if i ∈ G.clean then 1 else 0) - 1) := by
    obtain ⟨a,b⟩ := C.zr i
    rcases C.yr i with h|h
    · rw [h] at b ⊢
      by_cases z : G.z i = 0
      · have u : i ∈ G.clean := mem_filter.mpr ⟨mem_univ _,neg_eq_zero.mp h,by rw [C.wz,h,z]; ring⟩
        rw [if_pos u,z]; ring_nf; exact le_rfl
      have l : 1 ≤ G.z i := by omega
      split <;> nlinarith [C.kr.1]
    have u : i ∉ G.clean := fun hc => by
      have : G.y i = 0 := by simp [y,(mem_filter.mp hc).2.1]
      omega
    rw [h] at b ⊢
    rw [if_neg u]; nlinarith
  have a := sum_le_sum (s := univ) (fun i _ => pt i)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_fin,← sum_filter,filter_mem_eq_inter,univ_inter,mul_one,C.sy,C.sz] at a
  push_cast at a
  have b := C.second
  unfold sc
  unfold zz ell at b
  linarith only [a,b]

private lemma nonneg (i) : 0 ≤ G.y i * (G.z i * (k-G.z i)) := by
  have := C.zr i
  rcases C.yr i with h|h
  · simp [h]
  rw [h,one_mul]; exact mul_nonneg (by omega) (by omega)

private lemma lowerClean :
    k*(2*m+1-k) ≤ 2*G.ell + (k+1)*(G.sc-3*k) := by
  have nn := sum_nonneg (s := univ) (fun i _ => C.nonneg i)
  linarith only [nn,C.er.2,C.tight]

private lemma cap (c : ℤ)
    (test : ∀ d : ℤ, Even d → 20*(3*vN-4*k-1)+(vN+109)*d ≤
      (vN+1)*(vN+109)-4*(2+4*k) → (vN+34)*d+c^2-(2*vN+65)*c < 0) : G.sc < c := by
  obtain ⟨d,ev,a,b⟩ := G.compression C.size
  rw [C.total,C.q] at a
  have t := test d ev (by linarith only [a])
  by_contra! h
  have u := G.scMax
  nlinarith only [b,t,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr u),
    mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ vN+65-c by omega)]

private lemma entries (i j : V) :
    G.K (some i) (some j) = G.E i j + (if i = j then 2*G.y i else 0) := by
  simp only [K,y]
  rcases G.twoDegrees C.size i with h|h <;> rw [h] <;> split <;> ring

private lemma kn (i j) : 0 ≤ G.K i j := by
  cases i with
  | none =>
    cases j with
    | none => exact show (0 : ℤ) ≤ 2 by decide
    | some j => change 0 ≤ G.y j; have := C.yr j; omega
  | some i =>
    cases j with
    | none => change 0 ≤ G.y i; have := C.yr i; omega
    | some j => rw [C.entries]; have := C.yr i; have := G.E_nonneg i j; split <;> omega

private lemma rowK (i : V) : ∑ j, G.K (some i) j = G.w i + 3*G.y i := by
  rw [Fintype.sum_option]
  simp only [C.entries,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
  change G.y i + (G.w i + _) = _
  ring

private lemma base : ∑ j, G.K none j = 2+2*k := by
  rw [Fintype.sum_option]; exact congrArg (2+·) C.sy

end Profile

private lemma commuteK (i j) :
    ∑ r, G.K i r*G.B r j = ∑ r, G.B i r*G.K r j := by
  let A := Matrix.of G.B
  have a : ((A*A)*A) i j = (A*(A*A)) i j := by rw [Matrix.mul_assoc]
  have e (i j) : (A*A) i j = (if i = j then vN+9 else 0) - 4*G.K i j := G.squareB i j
  rw [Matrix.mul_apply,Matrix.mul_apply] at a
  simp only [e,sub_mul,mul_sub,ite_mul,mul_ite,zero_mul,mul_zero,
    sum_sub_distrib,sum_ite_eq,sum_ite_eq',mem_univ,if_true,Matrix.of_apply,A] at a
  simp only [mul_assoc,← mul_sum,mul_left_comm _ (4 : ℤ)] at a
  linarith only [a]

end UniversalCompass.BookGraph

namespace UniversalCompass.BookGraph.SignedSpectrum
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma rowTwo (f : ι → ℤ) (nn : ∀ i, 0 ≤ f i) (tot : ∑ i, f i = 2) :
    ∃ a b, ∀ j, f j = (if a = j then 1 else 0) + (if b = j then 1 else 0) := by
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, f i ≠ 0 by omega)
  let g := fun j => f j - (if a = j then 1 else 0)
  have gn (j) : 0 ≤ g j := by
    unfold g
    have := nn j
    split <;> subst_vars <;> omega
  have gt : ∑ j, g j = 1 := by simp [g,sum_sub_distrib,tot]
  obtain ⟨b,_,hb⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j, g j ≠ 0 by omega)
  have r (j) : 0 ≤ g j - (if b = j then 1 else 0) := by
    have := gn j
    split <;> subst_vars <;> omega
  have h := (sum_eq_zero_iff_of_nonneg (s := univ) (fun j _ => r j)).mp
    (by simp [sum_sub_distrib,gt])
  exact ⟨a,b,fun j => by have e := h j (mem_univ j); unfold g at e; omega⟩

end UniversalCompass.BookGraph.SignedSpectrum

namespace UniversalCompass.BookGraph
variable {m : ℕ} (G : BookGraph (4*m+11) m (m+5))
local notation "V" => Fin (4*m+11)
local notation "p" => (2*(m : ℤ)+4)

private def lows := univ.filter fun i => G.y i = 1
private def r (i : V) := ∑ j ∈ G.lows, G.E i j
private def links (i j : V) := ∑ t, G.E i t * G.A t j
private def red (i : V) := ∑ j, G.E i j * G.A i j

private lemma low {i} : i ∈ G.lows ↔ G.y i = 1 := by simp [lows]

private lemma e0 {c} (hc : c ∈ G.clean) (j) : G.E j c = 0 := by
  rw [G.E_symm]
  have u := single_le_sum (f := G.E c) (fun k _ => G.E_nonneg c k) (mem_univ j)
  exact le_antisymm (u.trans (mem_filter.mp hc).2.2.le) (G.E_nonneg c j)

private lemma cz {c} (hc : c ∈ G.clean) : G.z c = 0 ∧ G.y c = 0 :=
  by simp [z,y,(mem_filter.mp hc).2]

private lemma link0 (i j) : 0 ≤ G.links i j :=
  sum_nonneg fun _ _ => mul_nonneg (G.E_nonneg _ _) (G.a0 _ _)

private lemma linkLe (i j) : G.links i j ≤ G.w i :=
  sum_le_sum fun t _ => by rcases G.zero_one t j with h|h <;> simp [h,G.E_nonneg]

private lemma fullLink {i j} (h : G.links i j = G.w i) {t} (ht : 0 < G.E i t) :
    G.A t j = 1 := by
  have a := single_le_sum (f := fun u => G.E i u-G.E i u*G.A u j)
    (fun u _ => by rcases G.zero_one u j with e|e <;> simp [e,G.E_nonneg]) (mem_univ t)
  rw [sum_sub_distrib] at a
  change _ ≤ G.w i - G.links i j at a
  rcases G.zero_one t j with e|e
  · rw [e] at a; omega
  exact e

private lemma common {u v} (ne : u ≠ v) : G.A2 u v + G.E u v ≤ (m : ℤ)+3 := by
  have e := G.A2_eq p u v
  rw [(G.params).1,(G.params).2.1,if_neg ne] at e
  have := G.offsetRange u
  have := G.offsetRange v
  rcases G.zero_one u v with a|a <;> rw [a] at e <;> omega

private lemma seenCommon {u v} (hu : ∀ c ∈ G.clean, G.A u c = 1)
    (hv : ∀ c ∈ G.clean, G.A v c = 1) : G.sc ≤ G.A2 u v := by
  have a := sum_le_sum_of_subset_of_nonneg (f := fun c => G.A u c * G.A c v)
    (subset_univ G.clean) (fun c _ _ => mul_nonneg (G.a0 _ _) (G.a0 _ _))
  rw [sum_congr rfl (fun c hc => show G.A u c * G.A c v = 1 by rw [hu c hc,G.symm c v,hv c hc,mul_one])] at a
  simpa [sc,A2] using a

namespace Profile
variable {G : BookGraph (4*m+11) m (m+5)} {k : ℤ} (C : Profile G k)
include C

private lemma onLow (f : V → ℤ) : ∑ i ∈ G.lows, f i = ∑ i, f i*G.y i := by
  rw [lows,sum_filter]
  exact sum_congr rfl fun i _ => by rcases C.yr i with h|h <;> simp [h]

private lemma cardL : (G.lows.card : ℤ) = 2*k := by simpa [C.sy] using C.onLow (fun _ => 1)
private lemma degL (i) : ∑ j ∈ G.lows, G.A i j = G.z i + k - 1 :=
  (C.onLow _).trans (C.ay i)
private lemma sumZ : ∑ i ∈ G.lows, G.z i = G.ell := by
  rw [C.onLow]; exact sum_congr rfl fun i _ => mul_comm _ _
private lemma rEq (i) : G.r i = -G.R p i := by simp [r,C.onLow,y,R]
private lemma sumR : ∑ i ∈ G.lows, G.r i = G.ee := by
  rw [C.onLow]; exact sum_congr rfl fun i _ => by rw [C.rEq,mul_comm]
private lemma normal {i} (h : i ∉ G.lows) : G.y i = 0 :=
  (C.yr i).resolve_right (mt G.low.mpr h)

private lemma redEven (odd : m ≠ 18) (i) : Even (G.red i) := by
  obtain ⟨n,hn⟩ := even_sym (fun j t => G.A i j * (G.A i t * G.A t j))
    (fun j t => by rw [G.symm j t]; ring) (fun j => by simp [G.loopless])
  simp only [← mul_sum] at hn
  have a := sum_congr (s₁ := univ) rfl (fun j _ => show G.E i j*G.A i j =
      ((m : ℤ)-1)*G.A i j - G.A i j*G.A2 i j by
    by_cases h : i = j
    · subst j; simp [G.loopless]
    rcases G.zero_one i j with u|u <;> simp [E,h,u])
  rw [sum_sub_distrib,← mul_sum] at a
  change ∑ j, G.A i j * G.A2 i j = n+n at hn
  rw [hn] at a
  change G.red i = ((m : ℤ)-1)*G.deg i - (n+n) at a
  rw [a]
  obtain ⟨d,hd⟩ : Even ((m : ℤ)-1) := by
    refine ⟨((m : ℤ)-1)/2,?_⟩
    have := C.size; omega
  exact ⟨d*G.deg i-n,by rw [hd]; ring⟩

private lemma relation {i j} (hi : i ∈ G.lows) (hj : G.y j = 0) :
    G.links j i - G.links i j = G.z j - G.z i - 1 + 2*G.A i j + G.E i j := by
  have a := G.commutator_eq p i j
  have ne : i ≠ j := by have := G.low.mp hi; rintro rfl; omega
  have xi : G.x p i = -1 := by have := G.low.mp hi; unfold y at this; omega
  have xj := neg_eq_zero.mp hj
  rw [sum_sub_distrib,C.s,C.s,xi,xj,G.A2_eq p,(G.params).1,(G.params).2.1,
    (G.params).2.2.1,xi,xj,if_neg ne] at a
  have e : ∑ t, G.A i t * G.E t j = G.links j i :=
    sum_congr rfl fun t _ => by rw [G.symm i t,G.E_symm t j,mul_comm]
  rw [e] at a
  unfold links at *
  linarith only [a]

private lemma bound {i j} (hi : i ∈ G.lows) (hj : G.y j = 0) :
    G.links i j + 2*G.E i j + 2*G.A i j ≤ G.z j + G.z i + 1 := by
  have a := single_le_sum (f := fun u => G.E j u-G.E j u*G.A u i)
    (fun u _ => by rcases G.zero_one u i with e|e <;> simp [e,G.E_nonneg]) (mem_univ i)
  rw [sum_sub_distrib,G.loopless,G.E_symm j i] at a
  change _ ≤ G.w j - G.links j i at a
  rw [C.wz,hj] at a
  linarith only [a,C.relation hi hj]

private lemma cleanLink {i c} (hi : i ∈ G.lows) (hc : c ∈ G.clean) :
    G.links i c = G.z i + 1 - 2*G.A i c := by
  have e := C.relation hi (G.cz hc).2
  rw [(G.cz hc).1,G.e0 hc] at e
  have u := G.linkLe c i
  rw [(mem_filter.mp hc).2.2] at u
  linarith only [G.link0 c i,u,e]

private lemma cleanNormal {i c} (hi : G.y i = 0) (hc : c ∈ G.clean) :
    G.links i c = G.z i := by
  have a := G.commutator_eq p i c
  rw [sum_sub_distrib,C.s,C.s,neg_eq_zero.mp hi,neg_eq_zero.mp (G.cz hc).2,(G.cz hc).1] at a
  simp only [G.e0 hc,mul_zero,sum_const_zero] at a
  unfold links
  linarith only [a]

-- A row of mass two pairs two opposite columns on the clean set.
private lemma partner (hk : 1 ≤ k) {i t} (ht : G.y t = 0) (zt : G.z t = 1) (e : 0 < G.E i t) :
    ∃ u, 0 < G.E t u ∧ u ≠ i ∧ (∀ c ∈ G.clean, G.A i c + G.A u c = 1) ∧
      (∀ j, G.links t j = G.A i j + G.A u j) ∧ G.E i t = 1 := by
  have wt : G.w t = 2 := by rw [C.wz,ht,zt]; decide
  obtain ⟨a,b,h⟩ := SignedSpectrum.rowTwo (G.E t) (G.E_nonneg t) wt
  have l (j) : G.links t j = G.A a j + G.A b j := by simp [links,h,add_mul,ite_mul,sum_add_distrib]
  have opp (c) (hc : c ∈ G.clean) : G.A a c + G.A b c = 1 := by
    rw [← l,C.cleanNormal ht hc,zt]
  have pos : 0 < G.clean.card := by
    have := C.mass
    unfold sc at this
    omega
  obtain ⟨c,hc⟩ := card_pos.mp pos
  have ne : a ≠ b := by intro ab; have := opp c hc; rw [ab] at this; omega
  rw [G.E_symm,h] at e
  by_cases ha : a = i
  · subst i
    exact ⟨b,by simp [h,ne],ne.symm,opp,l,by rw [G.E_symm]; simp [h,ne.symm]⟩
  have hb : b = i := by by_contra hb; simp [ha,hb] at e
  subst i
  exact ⟨a,by simp [h,ne.symm],ne,fun j hj => by rw [add_comm]; exact opp j hj,
    fun j => by rw [l,add_comm],by rw [G.E_symm]; simp [h,ne]⟩

private lemma blue (odd : m ≠ 18) {i} (hi : i ∈ G.lows) : ∃ t, 0 < G.E i t ∧ G.A i t = 0 := by
  by_contra! h
  have eq : G.red i = G.w i := by
    exact sum_congr rfl fun j _ => by
      have := G.E_nonneg i j
      rcases G.zero_one i j with u|u
      · have : G.E i j = 0 := by by_contra e; exact h j (by omega) u
        rw [this,zero_mul]
      rw [u,mul_one]
  obtain ⟨n,hn⟩ := C.redEven odd i
  rw [eq,C.wz,G.low.mp hi] at hn
  omega

end Profile
namespace Profile
variable {G : BookGraph (4*m+11) m (m+5)} (C : Profile G 1)
include C

private lemma pairData {i} (hi : i ∈ G.lows) :
    ∃ j, j ∈ G.lows ∧ i ≠ j ∧ ∀ t, G.z t = G.A i t + G.A j t := by
  have a := C.cardL
  obtain ⟨u,v,ne,e⟩ := card_eq_two.mp (show G.lows.card = 2 by omega)
  have f (t) : G.z t = G.A u t + G.A v t := by
    have h := C.degL t
    rw [e,sum_pair ne,G.symm t u,G.symm t v] at h
    omega
  rw [e] at hi
  rcases mem_insert.mp hi with rfl|h
  · exact ⟨v,by simp [e],ne,f⟩
  rw [mem_singleton] at h
  subst i
  exact ⟨u,by simp [e],ne.symm,fun t => by rw [f,add_comm]⟩

private lemma cleanCount {i} (hi : i ∈ G.lows) :
    (m : ℤ)+3 ≤ G.sc ∧ ((∀ j ∈ G.lows, G.E i j = 0) → (m : ℤ)+4 ≤ G.sc) := by
  obtain ⟨j,hj,ne,f⟩ := C.pairData hi
  have yi := G.low.mp hi
  have yj := G.low.mp hj
  have z : G.z i = G.A i j := by rw [f,G.loopless,G.symm j i,zero_add]
  have z' : G.z j = G.A i j := by rw [f,G.loopless,add_zero]
  have xi : G.x p i = -1 := by unfold y at yi; omega
  have xj : G.x p j = -1 := by unfold y at yj; omega
  have eq (t) : (if t ∈ G.clean then (1 : ℤ) else 0) =
      1 - G.A i t - G.A j t + G.A i t*G.A t j - G.y t*(1-G.z t) := by
    by_cases h : t ∈ G.clean
    · obtain ⟨a,b⟩ := G.cz h
      rw [if_pos h,b,G.symm t j]
      rw [f] at a
      rcases G.zero_one i t with u|u <;> rcases G.zero_one j t with v|v <;>
        rw [u,v] at a ⊢ <;> omega
    rw [if_neg h,G.symm t j]
    have w := C.zr t
    have q : G.y t = 0 → G.z t ≠ 0 := by
      intro y0 z0
      exact h (mem_filter.mpr ⟨mem_univ _,neg_eq_zero.mp y0,by rw [C.wz,y0,z0]; ring⟩)
    rw [f] at w q ⊢
    rcases C.yr t with d|d <;> rcases G.zero_one i t with u|u <;>
      rcases G.zero_one j t with v|v <;> rw [d,u,v] at w q ⊢ <;> omega
  have a := sum_congr (s₁ := univ) rfl (fun t _ => eq t)
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_fin,mul_one,sum_sub_distrib,sum_add_distrib,mul_sub,C.sy] at a
  change G.sc = (↑(4*m+11) - G.deg i - G.deg j + G.A2 i j - (2*1-G.ell)) at a
  have el : G.ell = 2*G.A i j := by
    rw [← C.sumZ]
    have e : G.lows = {i,j} := eq_of_subset_of_card_le
      (by intro t ht; simp at ht; rcases ht with rfl|rfl <;> assumption)
      (by rw [card_pair ne]; have := C.cardL; omega) |>.symm
    rw [e,sum_pair ne,z,z',two_mul]
  rw [G.dx,G.dx,G.A2_eq p,(G.params).1,(G.params).2.1,xi,xj,if_neg ne,el] at a
  have pos : 0 < G.clean.card := by have := C.mass; unfold sc at this; omega
  obtain ⟨c,hc⟩ := card_pos.mp pos
  have ai : G.A i c = 0 := by have := (G.cz hc).1; rw [f] at this; have := G.a0 i c; have := G.a0 j c; omega
  have aj : G.A j c = 0 := by have := (G.cz hc).1; rw [f] at this; have := G.a0 i c; have := G.a0 j c; omega
  have b := single_le_sum (f := fun u => G.E i u-G.E i u*G.A u c)
    (fun u _ => by rcases G.zero_one u c with e|e <;> simp [e,G.E_nonneg]) (mem_univ j)
  rw [sum_sub_distrib,aj] at b
  change _ ≤ G.w i - G.links i c at b
  rw [C.wz,yi,C.cleanLink hi hc,ai,z] at b
  have := G.zero_one i j
  exact ⟨by omega,fun he => by have := he j hj; omega⟩

private lemma noLowEdge {i c} (hi : i ∈ G.lows) (hc : c ∈ G.clean) : G.A i c = 0 := by
  obtain ⟨j,_,_,f⟩ := C.pairData hi
  have := (G.cz hc).1
  rw [f] at this
  have := G.a0 i c
  have := G.a0 j c
  omega

private lemma bluePair {i t} (hi : i ∈ G.lows) (e : 0 < G.E i t) (b : G.A i t = 0) :
    G.y t = 0 ∧ G.z t = 1 ∧ ∃ u, 0 < G.E t u ∧ (∀ c ∈ G.clean, G.A u c = 1) ∧
      (∀ j, G.links t j = G.A i j + G.A u j) ∧ G.E i t = 1 := by
  obtain ⟨j,hj,ne,f⟩ := C.pairData hi
  have zt : G.z t ≤ 1 := by rw [f,b]; have := G.zero_one j t; omega
  have nt : G.y t = 0 := by
    rcases C.yr t with nt|nt
    · exact nt
    have z : G.z t = 0 := by
      have ti : t ≠ i := by rintro rfl; rw [G.ed] at e; omega
      have sub : ({i,t} : Finset V) ⊆ G.lows :=
        by intro r hr; simp at hr; rcases hr with rfl|rfl; exact hi; exact G.low.mpr nt
      have eq := eq_of_subset_of_card_le sub (by rw [card_pair ti.symm]; have := C.cardL; omega)
      have a := C.degL t
      rw [← eq,sum_pair ti.symm,G.symm t i,b,G.loopless] at a
      omega
    have pos : 0 < G.clean.card := by have := C.mass; unfold sc at this; omega
    obtain ⟨c,hc⟩ := card_pos.mp pos
    have eq : G.links t c = G.w t := by
      rw [C.cleanLink (G.low.mpr nt) hc,C.wz,z,nt,C.noLowEdge (G.low.mpr nt) hc]
      decide
    rw [G.E_symm] at e
    have := G.fullLink eq e
    rw [C.noLowEdge hi hc] at this
    contradiction
  have z1 : G.z t = 1 := by
    have q := single_le_sum (f := G.E t) (fun u _ => G.E_nonneg t u) (mem_univ i)
    change G.E t i ≤ G.w t at q
    rw [G.E_symm,C.wz,nt] at q
    omega
  obtain ⟨u,eu,_,opp,l,et⟩ := C.partner (by decide) nt z1 e
  exact ⟨nt,z1,u,eu,fun c hc => by have := opp c hc; rw [C.noLowEdge hi hc] at this; omega,l,et⟩

private lemma separation (odd : m ≠ 18) {i} (hi : i ∈ G.lows) :
    G.z i = 1 ∧ ∀ j ∈ G.lows, G.E i j = 0 := by
  obtain ⟨t,e,b⟩ := C.blue odd hi
  obtain ⟨nt,_,u,eu,allU,_⟩ := C.bluePair hi e b
  have ne : t ≠ u := by rintro rfl; rw [G.ed] at eu; omega
  obtain ⟨c,hc,miss⟩ : ∃ c ∈ G.clean, G.A t c ≠ 1 := by
    by_contra! h
    have := G.seenCommon h allU
    have := G.common ne
    have := C.cleanCount hi
    omega
  have b0 : G.A t c = 0 := (G.zero_one t c).resolve_right miss
  let d := fun v => G.E i v-G.E i v*G.A v c
  have nn (v) : 0 ≤ d v := by
    rcases G.zero_one v c with a|a <;> simp [d,a,G.E_nonneg]
  have sum : ∑ v, d v = G.z i := by
    unfold d
    rw [sum_sub_distrib]
    change G.w i - G.links i c = _
    rw [C.wz,G.low.mp hi,C.cleanLink hi hc,C.noLowEdge hi hc]; ring
  have dt : 0 < d t := by simpa [d,b0] using e
  have le := single_le_sum (s := univ) (fun v _ => nn v) (mem_univ t)
  have := C.zr i
  have := G.low.mp hi
  refine ⟨by omega,?_⟩
  intro j hj
  have tj : t ≠ j := by have := G.low.mp hj; rintro rfl; omega
  have a := sum_le_sum_of_subset_of_nonneg (f := d) (subset_univ {t,j}) (fun v _ _ => nn v)
  rw [sum_pair tj,sum,show d j = G.E i j by simp [d,C.noLowEdge hj hc]] at a
  have := G.E_nonneg i j
  omega

private lemma universalUnique (odd : m ≠ 18) {u v} (hu : ∀ c ∈ G.clean, G.A u c = 1)
    (hv : ∀ c ∈ G.clean, G.A v c = 1) : u = v := by
  have pos : 0 < G.lows.card := by have := C.cardL; omega
  obtain ⟨i,hi⟩ := card_pos.mp pos
  have := (C.cleanCount hi).2 (C.separation odd hi).2
  by_contra n
  have := G.seenCommon hu hv
  have := G.common n
  have := G.E_nonneg u v
  omega

-- The two deficit incidences at a regular vertex force a common neighbour
-- of every clean vertex. Its adjacency to a low vertex violates parity.
private lemma one (odd : m ≠ 18) : False := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < G.lows.card by have := C.cardL; omega)
  obtain ⟨t,et,bt⟩ := C.blue odd hj
  obtain ⟨_,_,u,eu,hu,_⟩ := C.bluePair hj et bt
  have zu : 0 < G.z u := by
    have le := single_le_sum (f := G.E u) (fun v _ => G.E_nonneg u v) (mem_univ t)
    change G.E u t ≤ G.w u at le
    rw [G.E_symm,C.wz] at le
    rcases C.yr u with y|y
    · omega
    rw [(C.separation odd (G.low.mpr y)).1]; decide
  obtain ⟨i,hi,ai⟩ : ∃ i ∈ G.lows, G.A u i = 1 := by
    by_contra! h
    have q := C.degL u
    rw [sum_eq_zero (fun v hv => (G.zero_one u v).resolve_right (h v hv))] at q
    omega
  have z := (C.separation odd hi).1
  have f (v) : G.E i v*G.links i v = G.E i v - G.E i v*G.A i v := by
    have := G.E_nonneg i v
    by_cases e : G.E i v = 0
    · simp [e]
    have nv := C.normal (show v ∉ G.lows from fun hv => e ((C.separation odd hi).2 v hv))
    rcases G.zero_one i v with b|b
    · obtain ⟨_,zv,w,_,hw,l,ev⟩ := C.bluePair hi (by omega : 0 < G.E i v) b
      have q := C.relation hi nv
      rw [l,C.universalUnique odd hw hu,G.loopless,ai] at q
      rw [show G.links i v = 1 by omega,b]; ring
    have q := C.bound hi nv
    have := C.zr v
    have := G.link0 i v
    rw [show G.links i v = 0 by omega,b]; ring
  obtain ⟨n,hn⟩ := even_sym (fun v w => G.E i v*(G.E i w*G.A w v))
    (fun v w => by rw [G.symm w v]; ring) (fun v => by simp [G.loopless])
  simp only [← mul_sum] at hn
  change ∑ v, G.E i v*G.links i v = n+n at hn
  simp only [f,sum_sub_distrib] at hn
  change G.w i - G.red i = n+n at hn
  rw [C.wz,G.low.mp hi] at hn
  obtain ⟨r,hr⟩ := C.redEven odd i
  omega

end Profile

namespace Profile
variable {G : BookGraph (4*m+11) m (m+5)} (C : Profile G 2)
include C

private lemma label {c} (hc : c ∈ G.clean) :
    ∃ u ∈ G.lows, G.A u c = 1 ∧ ∀ v ∈ G.lows, G.A v c = if u = v then 1 else 0 := by
  have a : ∑ v ∈ G.lows, G.A v c = 1 := by
    simp_rw [G.symm _ c,C.degL,(G.cz hc).1]; decide
  obtain ⟨u,hu,nu⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ v ∈ G.lows, G.A v c ≠ 0 by omega)
  have au := (G.zero_one u c).resolve_left nu
  have le (v) (_ : v ∈ G.lows) : 0 ≤ G.A v c - (if u = v then 1 else 0) := by
    have := G.a0 v c
    split <;> subst_vars <;> omega
  have h := (sum_eq_zero_iff_of_nonneg le).mp (by rw [sum_sub_distrib,a,sum_ite_eq,if_pos hu]; decide)
  exact ⟨u,hu,au,fun v hv => sub_eq_zero.mp (h v hv)⟩

private lemma missed {i c u} (hi : i ∈ G.lows) (hc : c ∈ G.clean) (hu : u ∈ G.lows)
    (lab : ∀ v ∈ G.lows, G.A v c = if u = v then 1 else 0) :
    G.r i - G.E i u ≤ G.z i + 2*G.A i c ∧
    ∀ t ∉ G.lows, G.E i t - G.E i t*G.A t c + (G.r i - G.E i u) ≤ G.z i + 2*G.A i c := by
  let f := fun v => G.E i v-G.E i v*G.A v c
  have nn (v) : 0 ≤ f v := by
    rcases G.zero_one v c with a|a <;> simp [f,a,G.E_nonneg]
  have lowSum : ∑ v ∈ G.lows, f v = G.r i - G.E i u := by
    unfold f
    rw [sum_sub_distrib,sum_eq_single_of_mem u hu (f := fun v => G.E i v*G.A v c)]
    · rw [lab u hu,if_pos rfl,mul_one]; rfl
    intro v hv ne
    rw [lab v hv,if_neg ne.symm,mul_zero]
  have total : ∑ v, f v = G.z i + 2*G.A i c := by
    unfold f
    rw [sum_sub_distrib]
    change G.w i - G.links i c = _
    rw [C.wz,G.low.mp hi,C.cleanLink hi hc]; ring
  rw [← total,← lowSum]
  refine ⟨sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => nn v),?_⟩
  intro t nt
  have b := sum_le_sum_of_subset_of_nonneg (f := f) (subset_univ (insert t G.lows)) (fun v _ _ => nn v)
  rw [sum_insert nt] at b
  exact b

private lemma limit : G.ee ≤ G.ell + 6 := by
  have pos : 0 < G.clean.card := by have := C.mass; unfold sc at this; omega
  obtain ⟨c,hc⟩ := card_pos.mp pos
  obtain ⟨u,hu,a,lab⟩ := C.label hc
  have b := sum_le_sum (s := G.lows) (fun i hi => (C.missed hi hc hu lab).1)
  have e : ∑ i ∈ G.lows, G.E i u = G.r u := sum_congr rfl fun i _ => G.E_symm _ _
  have f : ∑ i ∈ G.lows, G.A i c = 1 := by
    simp_rw [G.symm _ c,C.degL,(G.cz hc).1]; decide
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,e,f,C.sumR,C.sumZ] at b
  have t := (C.missed hu hc hu lab).1
  rw [G.ed] at t
  have := C.zr u
  have := G.low.mp hu
  omega

end Profile

local notation "vN" => (4*(m : ℤ)+11)

private def thin := univ.filter fun i => G.y i = 0 ∧ G.z i = 1
private def countThin : ℤ := G.thin.card
private def excess (i : V) := G.z i + G.y i + (if i ∈ G.clean then 1 else 0) - 1

namespace Profile
variable {G : BookGraph (4*m+11) m (m+5)} {k : ℤ} (C : Profile G k)
include C

private lemma excess_nn (i) : 0 ≤ G.excess i := by
  have a : G.z i = 0 → G.y i = 0 → i ∈ G.clean := fun z y =>
    mem_filter.mpr ⟨mem_univ _,neg_eq_zero.mp y,by rw [C.wz,y,z]; decide⟩
  have := C.zr i
  have := C.yr i
  unfold excess; split
  · omega
  rename_i h
  have b : G.z i ≠ 0 ∨ G.y i ≠ 0 := by by_contra! e; exact h (a e.1 e.2)
  omega

private lemma excess_total : ∑ i, G.excess i = G.sc-3*k := by
  simp only [excess,sum_sub_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin,C.sy,C.sz,sc]
  push_cast; ring

-- The second degree moment counts rows with two deficit incidences.
private lemma many :
    k*(vN+2*m+9)-(2*k+2)*G.sc+G.ell-G.ee ≤ k*G.countThin := by
  have pt (i : V) : G.z i^2 ≤
      (k+3)*G.z i-(2*k+2)*(1-(if i ∈ G.clean then 1 else 0)) +
      k*(if i ∈ G.thin then 1 else 0)+(2*k+2)*G.y i-3*(G.y i*G.z i) := by
    obtain ⟨l,u⟩ := C.zr i
    by_cases c : i ∈ G.clean
    · obtain ⟨z,y⟩ := G.cz c
      simp [z,y,c,thin]
    rw [if_neg c]
    rcases C.yr i with y|y
    · have h : G.z i ≠ 0 := fun z => c (mem_filter.mpr
        ⟨mem_univ _,neg_eq_zero.mp y,by rw [C.wz,y,z]; decide⟩)
      simp only [thin,mem_filter,mem_univ,true_and,y]
      split
      · rename_i e; rw [e]; linarith
      nlinarith [show 2 ≤ G.z i by omega]
    simp [thin,y]
    nlinarith
  have t := sum_le_sum (s := univ) (fun i _ => pt i)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_fin,C.sy,C.sz] at t
  push_cast at t
  have a := C.second
  unfold ell zz at a
  unfold countThin sc ell
  linarith only [t,a]

-- Three identical restrictions would contribute nine per clean coordinate
-- to the squared norm of an odd vector.
private lemma threeColumns (i j r : V) (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (same : ∀ c ∈ G.clean, G.A i c = G.A j c ∧ G.A i c = G.A r c)
    (ni : i ∉ G.clean) (nj : j ∉ G.clean) (nr : r ∉ G.clean) : G.sc ≤ (m : ℤ)+6 := by
  let f := fun (i : V) t => G.B (some i) t
  have odd (u : V) (t) : ∃ a : ℤ, f u t = 2*a+1 := by
    cases t with
    | none => exact ⟨0,rfl⟩
    | some v =>
      simp only [f,B]
      split
      · exact ⟨G.A u v+1+G.x p u,by ring⟩
      exact ⟨G.A u v-1,by ring⟩
  let X := G.clean.image some
  have lo := sum_le_sum (s := univ) (fun t _ => show
      1+(if t ∈ X then 8 else 0) ≤ (f i t + f j t + f r t)^2 by
    split
    · rename_i ht
      obtain ⟨c,hc,rfl⟩ := mem_image.mp ht
      have ic : i ≠ c := by rintro rfl; contradiction
      have jc : j ≠ c := by rintro rfl; contradiction
      have rc : r ≠ c := by rintro rfl; contradiction
      obtain ⟨e,g⟩ := same c hc
      rcases G.zero_one i c with a|a <;> norm_num [f,B,ic,jc,rc,← e,← g,a]
    obtain ⟨a,ha⟩ := odd i t
    obtain ⟨b,hb⟩ := odd j t
    obtain ⟨d,hd⟩ := odd r t
    rw [ha,hb,hd]
    nlinarith only [convexInt (a+b+d+2)])
  have dot (u v : V) : ∑ t, f u t*f v t ≤ (if u = v then vN+9 else 0) := by
    unfold f
    simp_rw [G.symB (some v)]
    rw [G.squareB]
    simp only [Option.some.injEq]; linarith only [C.kn (some u) (some v)]
  simp only [show ∀ x y z : ℤ, (x+y+z)^2 = x*x+y*y+z*z+2*(x*y)+2*(x*z)+2*(y*z)
    from fun _ _ _ => by ring,sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_option,Fintype.card_fin,
    X,card_image_of_injective _ (Option.some_injective _)] at lo
  have a := dot i j
  have b := dot i r
  have e := dot j r
  have g := dot i i
  have h := dot j j
  have w := dot r r
  simp only [if_neg ij,if_neg ir,if_neg jr,if_true] at a b e g h w
  unfold sc; omega

end Profile
namespace Profile
variable {G : BookGraph (4*m+11) m (m+5)} {k : ℤ} (C : Profile G k)
include C

private lemma balance (hk : 1 ≤ k) (i j : V) : G.E i j ≤ G.z i+2*G.y i := by
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < G.clean.card by have := C.mass; unfold sc at this; omega)
  have a := single_le_sum (s := univ) (f := fun t => G.E i t*G.A t c)
    (fun t _ => mul_nonneg (G.E_nonneg i t) (G.a0 t c)) (mem_univ j)
  have b := single_le_sum (s := univ) (f := fun t => G.E i t-G.E i t*G.A t c)
    (fun t _ => by rcases G.zero_one t c with t0|t0 <;> simp [t0,G.E_nonneg]) (mem_univ j)
  rw [sum_sub_distrib] at b
  change _ ≤ G.links i c at a
  change _ ≤ G.w i-G.links i c at b
  rw [C.wz] at b
  have q := G.zero_one i c
  rcases C.yr i with h|h
  · rw [C.cleanNormal h hc] at a b
    rcases G.zero_one j c with t|t <;> rw [t] at a b <;> omega
  rw [C.cleanLink (G.low.mpr h) hc] at a b
  rcases G.zero_one j c with t|t <;> rw [t] at a b <;> omega

end Profile

namespace Profile
variable {G : BookGraph (4*m+11) m (m+5)} {k : ℤ} (C : Profile G k)
include C

private lemma ends (hk : 2 ≤ k) {t i} (ht : t ∈ G.thin) (e : 0 < G.E t i) :
    ∃ j, i ≠ j ∧ j ∉ G.clean ∧ (∀ c ∈ G.clean, G.A i c + G.A j c = 1) ∧
      (∀ r, G.K (some t) r = (if some i = r then 1 else 0) + (if some j = r then 1 else 0)) ∧
      (∀ r, G.E t r = (if i = r then 1 else 0) + (if j = r then 1 else 0)) := by
  obtain ⟨y,z⟩ := (mem_filter.mp ht).2
  obtain ⟨j,ej,ne,opp,_,ei⟩ := C.partner (by omega) y z (by rwa [G.E_symm])
  have nj : j ∉ G.clean := fun h => by rw [G.e0 h] at ej; omega
  have b (r) : (if i = r then 1 else 0) + (if j = r then 1 else 0) ≤ G.E t r := by
    have := G.E_nonneg t r
    rw [G.E_symm i t] at ei
    split_ifs <;> subst_vars <;> omega
  have a : ∀ r, G.E t r = (if i = r then 1 else 0) + (if j = r then 1 else 0) := by
    have h := (sum_eq_zero_iff_of_nonneg (s := univ) (fun r _ => sub_nonneg.mpr (b r))).mp
    have w : ∑ r, G.E t r = 2 := by change G.w t = 2; rw [C.wz,y,z]; decide
    exact fun r => sub_eq_zero.mp (h (by simp [sum_sub_distrib,sum_add_distrib,w]) r (mem_univ _))
  refine ⟨j,ne.symm,nj,opp,?_,a⟩
  rintro (_|r)
  · change G.y t = 0+0; rw [y,add_zero]
  simp [C.entries,y,a]

-- Among rows that occur just once, an endpoint has at most two partners.
private lemma uses (hk : 2 ≤ k) (big : (m : ℤ)+6 < G.sc) (T : Finset V)
    (sub : T ⊆ G.thin) (inj : ∀ i ∈ T, ∀ j ∈ T, G.K (some i) = G.K (some j) → i = j)
    (i) : #{t ∈ T | 0 < G.E t i} ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp h
  obtain ⟨ta,ea⟩ := mem_filter.mp ha
  obtain ⟨tb,eb⟩ := mem_filter.mp hb
  obtain ⟨tc,ec⟩ := mem_filter.mp hc
  obtain ⟨u,_,nu,ou,ku,_⟩ := C.ends hk (sub ta) ea
  obtain ⟨v,_,nv,ov,kv,_⟩ := C.ends hk (sub tb) eb
  obtain ⟨w,_,nw,ow,kw,_⟩ := C.ends hk (sub tc) ec
  have uv : u ≠ v := by rintro rfl; exact ab (inj _ ta _ tb (funext fun r => (ku r).trans (kv r).symm))
  have uw : u ≠ w := by rintro rfl; exact ac (inj _ ta _ tc (funext fun r => (ku r).trans (kw r).symm))
  have vw : v ≠ w := by rintro rfl; exact bc (inj _ tb _ tc (funext fun r => (kv r).trans (kw r).symm))
  exact big.not_ge (C.threeColumns u v w uv uw vw (fun r hr =>
    by have := ou r hr; have := ov r hr; have := ow r hr; omega) nu nv nw)

private lemma pay (hk : 2 ≤ k) (D R : Option V → ℝ)
    (cost : SignedSpectrum.Costs (Matrix.of G.B) G.K (G.clean.image some) (vN+9) D R)
    {t} (ht : t ∈ G.thin) :
    (↑(vN+25) : ℝ) ≤ ∑ i ∈ univ.filter (fun i => 0 < G.E t i),
      (D (some i) + 2*(G.excess i : ℝ)) := by
  obtain ⟨y,z⟩ := (mem_filter.mp ht).2
  have wt : G.w t = 2 := by rw [C.wz,y,z]; decide
  obtain ⟨i,ei⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, G.E t i ≠ 0 by change G.w t ≠ 0; omega)
  obtain ⟨j,ne,_,_,a,b⟩ := C.ends hk ht (show 0 < G.E t i by have := G.E_nonneg t i; omega)
  have f : univ.filter (fun i => 0 < G.E t i) = {i,j} := by
    ext r
    simp only [mem_filter,mem_univ,true_and,b,mem_insert,mem_singleton]
    split_ifs <;> omega
  rw [f,sum_pair ne]
  have u := cost.pair (some i) (some j) (some t) (by simp [ne]) a
  have p1 (r : V) : G.B (some r) (some r) = 3-2*G.y r := by simp [B,G.loopless,BookGraph.y]; ring
  have p2 : G.B (some i) (some j) ≤ 1 := by
    simp only [B,if_neg ne]; have := G.zero_one i j; omega
  simp only [Matrix.of_apply,p1,C.entries,if_true,if_neg ne,G.ed] at u
  have v : (vN+25 : ℤ) ≤ vN+9+100-2*(0+2*G.y i+(0+2*G.y j)+2*(G.E i j+0))-
      10*(3-2*G.y i+(3-2*G.y j)+2*G.B (some i) (some j))+2*G.excess i+2*G.excess j := by
    have l := C.balance (by omega) i j
    have r := C.balance (by omega) j i
    rw [G.E_symm j i] at r
    have := C.yr i
    have := C.yr j
    unfold excess; split_ifs <;> omega
  have e := Int.cast_le (R := ℝ) |>.mpr v
  push_cast at u e ⊢
  linarith only [u,e]

end Profile

namespace Profile
variable {G : BookGraph (4*m+11) m (m+5)} {k : ℤ} (C : Profile G k)
include C

-- A repeated row is estimated on the subspace of square S. For a row
-- occurring once, use the sum of its two endpoint vectors on the
-- complementary subspace. Each endpoint occurs at most twice.
private lemma charge (hk : 2 ≤ k) (big : (m : ℤ)+6 < G.sc) :
    ∃ d : ℤ, Even d ∧
      0 ≤ (vN+1-d)*(vN+109)-4*(2+4*k)-20*(3*vN-4*k-1) ∧
      0 ≤ (vN+34)*d+G.sc^2-(2*vN+65)*G.sc ∧
      ∀ w : ℤ, 0 ≤ w → 8*(vN+25) ≤ w*(vN+54-2*G.sc) →
        4*(vN+25)*G.countThin ≤
          8*((vN+1-d)*(vN+109)-4*(2+4*k)-20*(3*vN-4*k-1)) +
          w*((vN+34)*d+G.sc^2-(2*vN+65)*G.sc)+16*(G.sc-3*k) := by
  classical
  obtain ⟨d,ev,D,R,ds,rs,cost⟩ := G.allocation C.size
  rw [C.q,C.total] at ds
  have ds' : (∑ i, D i) = (↑((vN+1-d)*(vN+109)-4*(2+4*k)-20*(3*vN-4*k-1) : ℤ) : ℝ) := by
    rw [ds]; congr 1; ring
  have a := sum_nonneg (s := univ) (fun i _ => cost.dn i)
  have b := sum_nonneg (s := univ) (fun i _ => cost.rn i)
  rw [ds',← Int.cast_zero (R := ℝ),Int.cast_le] at a
  rw [rs,← Int.cast_zero (R := ℝ),Int.cast_le] at b
  refine ⟨d,ev,a,b,?_⟩
  intro w wn wh
  let T := G.thin.filter (fun t => ∀ j ∈ G.thin, G.K (some t) = G.K (some j) → t = j)
  have sub : T ⊆ G.thin := filter_subset _ _
  have inj (i) (hi : i ∈ T) (j) (hj : j ∈ T) := (mem_filter.mp hi).2 j (sub hj)
  let f := fun i => D (some i)+2*(G.excess i : ℝ)
  have fn (i) : 0 ≤ f i :=
    add_nonneg (cost.dn _) (mul_nonneg (by norm_num) (Int.cast_nonneg (C.excess_nn i)))
  have cap := sum_le_sum (s := univ) (fun i _ =>
    show (∑ t ∈ T, if 0 < G.E t i then f i else 0) ≤ 2*f i by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast C.uses hk big T sub inj i) (fn i))
  rw [sum_comm] at cap
  have hit := sum_le_sum (s := T) (fun t ht => C.pay hk D R cost (sub ht))
  simp only [sum_filter,sum_const,nsmul_eq_mul] at hit
  have ub : (T.card : ℝ)*↑(vN+25) ≤ 2*((∑ i, D i)+2*↑(G.sc-3*k)) := by
    have e := hit.trans cap
    simp only [f,sum_add_distrib,← mul_sum,← Int.cast_sum,C.excess_total] at e
    rw [Fintype.sum_option]
    linarith only [e,cost.dn none]
  have entry (i) (hi : i ∈ G.thin) : G.K (some i) (some i) = 0 ∧ G.B (some i) (some i) = 3 ∧
      some i ∉ G.clean.image some := by
    obtain ⟨y,z⟩ := (mem_filter.mp hi).2
    have nc : i ∉ G.clean := fun a => by have := G.cz a; omega
    simp [C.entries,G.ed,y,B,G.loopless,neg_eq_zero.mp y,nc]
  have rep := sum_le_sum (s := G.thin \ T) (fun i hi =>
    show (↑(vN+54-2*G.sc) : ℝ) ≤ 2*R (some i) by
      obtain ⟨h,n⟩ := mem_sdiff.mp hi
      simp only [T,mem_filter,h,true_and] at n
      push Not at n
      obtain ⟨j,hj,e,ne⟩ := n
      obtain ⟨ki,bi,ni⟩ := entry i h
      obtain ⟨kj,bj,_⟩ := entry j hj
      have u : G.B (some i) (some j) ≤ 1 := by
        simp only [B,if_neg ne]; have := G.zero_one i j; omega
      have bound := cost.equal (some i) (some j) (by simp [ne]) ni e ki kj bi bj u
      rw [card_image_of_injective _ (Option.some_injective _)] at bound
      unfold sc
      push_cast at bound ⊢
      linarith only [bound])
  have rn := sum_le_sum_of_subset_of_nonneg (f := fun i => R (some i))
    (subset_univ (G.thin \ T)) (fun _ _ _ => cost.rn _)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at rep
  have rb : ((G.thin \ T).card : ℝ)*↑(vN+54-2*G.sc) ≤ 2*∑ i, R i := by
    rw [Fintype.sum_option]; linarith only [rep,rn,cost.rn none]
  have s := mul_le_mul_of_nonneg_left rb (Int.cast_nonneg (R := ℝ) wn)
  have t := mul_le_mul_of_nonneg_left (Int.cast_le (R := ℝ) |>.mpr wh)
    (Nat.cast_nonneg (α := ℝ) (G.thin \ T).card)
  have goal : 4*(↑(vN+25) : ℝ)*(G.thin.card : ℝ) ≤ 8*(∑ i, D i)+w*(∑ i, R i)+16*↑(G.sc-3*k) := by
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)] at s t
    rw [Int.cast_mul,Int.cast_mul,Int.cast_ofNat] at t
    linarith only [ub,s,t]
  rw [ds',rs] at goal
  unfold countThin
  exact_mod_cast goal

end Profile
-- Integer ranges for the clean cardinality and the even multiplicity.
private def casesCheck (m k c : ℤ) : Bool :=
  let n := 4*m+11
  let e := min (2*k*k) (c-3*k)
  let a := if k = 2 then 6 else e+2*k
  let h := k*(n+2*m+9)-(2*k+2)*c-a
  let w := if 8*(n+25) ≤ 12*(n+54-2*c) then (12 : ℤ)
           else if 8*(n+25) ≤ 13*(n+54-2*c) then 13 else 16
  if 2 ≤ k ∧ 5*k ≤ n ∧ ((m ≠ 23 ∧ m ≠ 18) ∨ k ≠ 2) ∧ k*(2*m+3-k) ≤ e+a+(k+1)*(c-3*k)
    then decide (m+6 < c) && (List.range 53).all (fun i =>
      let d : ℤ := 2*i
      let x := (n+1-d)*(n+109)-4*(2+4*k)-20*(3*n-4*k-1)
      let y := (n+34)*d+c^2-(2*n+65)*c
      decide (0 ≤ x → 0 ≤ y →
        0 ≤ w ∧ 8*(n+25) ≤ w*(n+54-2*c) ∧ k*(8*x+w*y+16*(c-3*k)) < 4*(n+25)*h))
    else true

set_option maxHeartbeats 32000000 in
private lemma casesClosed :
    [17,18,19,23].all (fun m : ℤ => (List.range 21).all (fun k =>
      (List.range 51).all (fun c => casesCheck m k c))) := by
  decide +kernel

namespace Profile
variable {G : BookGraph (4*m+11) m (m+5)} {k : ℤ} (C : Profile G k)
include C

private lemma counted (size : m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 23)
    (hk : 2 ≤ k) (except : (m ≠ 23 ∧ m ≠ 18) ∨ k ≠ 2) : False := by
  obtain ⟨_,ku⟩ := C.kr
  have cap : G.sc < 51 := C.cap 51 (by
    rcases size with h|h|h|h <;> rw [h] at ku ⊢ <;> norm_num at ku ⊢ <;>
      rintro d ⟨r,hr⟩ <;> omega)
  have lower : 0 ≤ G.sc := by unfold sc; omega
  have tab := List.all_eq_true.mp casesClosed (m : ℤ) (by simp; omega)
  have t := List.all_eq_true.mp tab k.toNat (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp t G.sc.toNat (List.mem_range.mpr (by omega))
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ k),Int.toNat_of_nonneg lower] at b
  let e := min (2*k*k) (G.sc-3*k)
  let a := if k = 2 then (6 : ℤ) else e+2*k
  have el : G.ell ≤ e := by
    refine le_min ?_ C.mass.2
    rw [← C.sy]
    unfold ell
    rw [sum_mul]
    exact sum_le_sum fun i _ => by
      have := C.zr i
      rcases C.yr i with z|z <;> rw [z] at this ⊢ <;> linarith
  have er : G.ee ≤ G.ell+a := by
    unfold a
    split
    · subst k; exact C.limit
    linarith only [C.er.2,el]
  have pre : k*(2*m+3-k) ≤ e+a+(k+1)*(G.sc-3*k) := by
    linarith only [C.tight,er,el,sum_nonneg (s := univ) (fun i _ => C.nonneg i)]
  have many : k*(vN+2*m+9)-(2*k+2)*G.sc-a ≤ k*G.countThin := by
    linarith only [C.many,er]
  dsimp only [casesCheck] at b
  rw [if_pos (And.intro hk (And.intro ku (And.intro
    (show ((m : ℤ) ≠ 23 ∧ (m : ℤ) ≠ 18) ∨ k ≠ 2 by omega) pre))),Bool.and_eq_true,decide_eq_true_eq] at b
  obtain ⟨d,⟨r,hr⟩,x,y,charge⟩ := C.charge hk b.1
  have rb : 0 ≤ r ∧ r < 53 := by
    have up : k ≤ 20 := by omega
    have sc := G.scMax
    rcases size with h|h|h|h <;> have hm : (m : ℤ) = _ := congrArg (Nat.cast : ℕ → ℤ) h <;>
      norm_num at hm <;> rw [hm] at sc x y <;> norm_num at sc x y <;>
      constructor <;> nlinarith only [sc,x,y,hk,hr,lower,
        mul_nonneg lower (sub_nonneg.mpr sc),up]
  have check := List.all_eq_true.mp b.2 r.toNat (List.mem_range.mpr (by omega))
  simp only [Int.toNat_of_nonneg rb.1,show 2*r = d by omega,decide_eq_true_eq] at check
  obtain ⟨wn,wh,lt⟩ := check x y
  have h := mul_le_mul_of_nonneg_left (charge _ wn wh) (by omega : 0 ≤ k)
  exact lt.not_ge (by
    unfold a e at many
    linarith only [h,mul_le_mul_of_nonneg_left many (by omega : 0 ≤ 4*(vN+25))])

end Profile

namespace Profile
variable {G : BookGraph (4*m+11) m (m+5)} {k : ℤ} (C : Profile G k)
include C

-- A low vertex with z = 0 misses the whole clean set. Its unique deficit
-- neighbour sees that set and also their common neighbours, disjointly.
private lemma positive (odd : m ≠ 18) (big : (m : ℤ)+6 < G.sc) {i} (hi : i ∈ G.lows) : 1 ≤ G.z i := by
  by_contra! h
  have zi : G.z i = 0 := by have := C.zr i; omega
  have yi := G.low.mp hi
  have wi : G.w i = 1 := by rw [C.wz,yi,zi]; decide
  obtain ⟨t,et,bt⟩ := C.blue odd hi
  have ne : i ≠ t := by rintro rfl; rw [G.ed] at et; omega
  have e : G.E i t ≤ 1 := wi ▸ (show G.E i t ≤ G.w i from
    single_le_sum (f := G.E i) (fun u _ => G.E_nonneg i u) (mem_univ t))
  have a := sum_le_sum (s := univ) (fun u _ =>
    show (if u ∈ G.clean then (1 : ℤ) else 0) + G.A i u*G.A u t ≤ G.A t u by
      rw [G.symm u t]
      split
      · rename_i hu
        have l := C.cleanLink hi hu
        rw [zi] at l
        have b : G.A i u = 0 := by have := G.link0 i u; have := G.a0 i u; omega
        rw [b,G.fullLink (show G.links i u = G.w i by omega) et]; decide
      rcases G.zero_one i u with b|b <;> simp [b,G.a0])
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one] at a
  change G.sc + G.A2 i t ≤ G.deg t at a
  rw [G.A2_eq p,(G.params).1,(G.params).2.1,if_neg ne,bt,G.dx] at a
  have := G.offsetRange t
  unfold y at yi
  omega

private lemma strict : k*(2*m+1-k) ≤ (k+3)*(G.sc-3*k) := by
  linarith only [C.lowerClean,C.mass.2]

private lemma stronger (odd : m ≠ 18) (big : (m : ℤ)+6 < G.sc) :
    k*(2*m+1+k) ≤ (k+4)*(G.sc-3*k) := by
  have a := sum_le_sum (s := G.lows) (fun i hi =>
    show k-G.z i ≤ G.z i*(k-G.z i) by
      have := C.zr i
      have := G.low.mp hi
      exact le_mul_of_one_le_left (by omega) (C.positive odd big hi))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,C.cardL,C.sumZ,C.onLow] at a
  simp_rw [mul_comm _ (G.y _)] at a
  linarith only [a,C.tight,C.er.2,C.mass.2]

private lemma small (size : m = 21 ∨ m = 25) : (m = 21 ∧ k ≤ 4) ∨ (m = 25 ∧ k ≤ 5) := by
  have h := C.strict
  obtain ⟨l,u⟩ := C.kr
  rcases size with e|e
  · subst m
    left
    refine ⟨rfl,?_⟩
    norm_num at h u
    by_contra! bad
    have cap := C.cap 46 (by norm_num; rintro d ⟨r,hr⟩; omega)
    have six : k ≤ 6 := by
      by_contra! b
      nlinarith only [h,mul_nonneg (show 0 ≤ k+3 by omega) (show 0 ≤ 45-G.sc by omega),
        mul_nonneg (show 0 ≤ k-7 by omega) (show 0 ≤ 2*k+21 by omega)]
    have cap' := C.cap 43 (by norm_num; rintro d ⟨r,hr⟩; omega)
    have q := C.stronger (by decide) (by norm_num; nlinarith)
    norm_num at q
    have five : k = 5 := by
      by_contra b
      rw [show k = 6 by omega] at q; omega
    subst k
    have cap'' := C.cap 41 (by norm_num; rintro d ⟨r,hr⟩; omega)
    omega
  subst m
  right
  refine ⟨rfl,?_⟩
  norm_num at h u
  by_contra! bad
  have cap := C.cap 56 (by norm_num; rintro d ⟨r,hr⟩; omega)
  have seven : k ≤ 7 := by
    by_contra! b
    nlinarith only [h,mul_nonneg (show 0 ≤ k+3 by omega) (show 0 ≤ 55-G.sc by omega),
      mul_nonneg (show 0 ≤ k-8 by omega) (show 0 ≤ 2*k+21 by omega)]
  have cap' := C.cap 51 (by norm_num; rintro d ⟨r,hr⟩; omega)
  have q := C.stronger (by decide) (by norm_num; nlinarith)
  norm_num at q
  rcases show k = 6 ∨ k = 7 by omega with f|f <;> rw [f] at q <;> omega

end Profile

private def moment := ∑ i, ∑ j, G.B i j*G.K i j
private def normK := ∑ i, ∑ j, G.K i j^2
private def energy := ∑ i, ∑ j, ∑ r, G.K i j*G.B j r*G.K i r
private def higher := ∑ i, ∑ j, ∑ r, ∑ t, G.K i j * G.K j r * G.B r t * G.K i t
private def rows := ∑ i, (∑ j, G.K i j)^2
private def level : Option V → ℤ
  | none => 2
  | some i => G.y i

namespace Profile
variable {G : BookGraph (4*m+11) m (m+5)} {k : ℤ} (C : Profile G k)
include C

private lemma rangeK (i) :
    (∑ j, G.K i j) ≤ 2*k+4 ∧ (∑ j, G.K i j)-2*G.K i i ≤ 2*k+2 := by
  cases i with
  | none => rw [C.base,show G.K none none = 2 by rfl]; omega
  | some i =>
    rw [C.rowK,C.entries,if_pos rfl,G.ed,C.wz]
    have := C.zr i
    have := C.yr i
    omega

private lemma y2 (i) : G.y i ^ 2 = G.y i := by rcases C.yr i with h|h <;> simp [h]

private lemma rowMoment :
    G.moment = -2*vN+16*k-2+2*(∑ i, G.red i) := by
  have pair (i j : V) : G.B (some i) (some j)*G.K (some i) (some j) =
      (2*G.A i j-1)*G.E i j + (if i = j then 2*G.y i else 0) := by
    rw [C.entries]
    by_cases h : i = j
    · subst j
      rcases G.twoDegrees C.size i with h|h <;> simp [B,G.loopless,G.ed,y,h]
    simp [B,h]
  let r := fun i j => (2*G.A i j-1)*G.E i j
  have a : G.moment = -2 + 8*k + ∑ i, ∑ j, r i j := by
    unfold moment
    rw [Fintype.sum_option]
    simp only [Fintype.sum_option,pair,show ∀ i, G.B none (some i) = 1 from fun _ => rfl,
      show ∀ i, G.B (some i) none = 1 from fun _ => rfl,one_mul,
      show ∀ i, G.K none (some i) = G.y i from fun _ => rfl,
      show ∀ i, G.K (some i) none = G.y i from fun _ => rfl,sum_add_distrib,sum_ite_eq,
      mem_univ,if_true,← mul_sum,C.sy,show G.B none none = -1 by rfl,
      show G.K none none = 2 by rfl]
    unfold r; ring
  have b (i) : ∑ j, r i j = 2*G.red i-G.w i := by
    rw [red,BookGraph.w,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by unfold r; ring
  simp only [b,sum_sub_distrib,← mul_sum] at a
  change G.moment = -2+8*k+(2*(∑ i, G.red i)-G.W) at a
  rw [a,C.w]; ring

private lemma momentBounds (odd : m ≠ 18) : -2*vN+16*k-2 ≤ G.moment ∧ G.moment ≤ 2*vN-2-4*k := by
  have a := sum_le_sum (s := univ) (fun i _ =>
    show G.red i + G.y i ≤ G.w i by
      have t : G.red i ≤ G.w i := sum_le_sum fun j _ => by
        rcases G.zero_one i j with u|u <;> simp [u,G.E_nonneg]
      obtain ⟨r,hr⟩ := C.redEven odd i
      rw [C.wz] at t ⊢
      have := C.yr i
      omega)
  rw [sum_add_distrib,C.sy] at a
  have b : 0 ≤ ∑ i, G.red i := sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (G.E_nonneg _ _) (G.a0 _ _)
  have q := C.w
  unfold W at q
  rw [C.rowMoment]; omega

private lemma coarse : -2*vN+16*k-2 ≤ G.moment ∧ G.moment ≤ 2*vN-2 := by
  have a : ∑ i, G.red i ≤ G.W := sum_le_sum fun i _ => sum_le_sum fun j _ => by
    rcases G.zero_one i j with u|u <;> simp [u,G.E_nonneg]
  have b : 0 ≤ ∑ i, G.red i := sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (G.E_nonneg _ _) (G.a0 _ _)
  rw [C.rowMoment]; have := C.w; omega

private lemma rowSquares : G.rows = (2+2*k)^2+4*G.zz+16*G.ell+32*k := by
  have pt (i : V) : (∑ j, G.K (some i) j)^2 =
      4*G.z i ^ 2+16*(G.y i*G.z i)+16*G.y i := by
    rw [C.rowK,C.wz]; linear_combination 16*C.y2 i
  rw [rows,Fintype.sum_option,C.base]
  simp only [pt,sum_add_distrib,← mul_sum,C.sy,zz,ell]
  ring

private lemma sqBase : ∑ j, G.K none j^2 = 4+2*k := by
  rw [Fintype.sum_option]
  change (2 : ℤ)^2 + (∑ i, G.y i^2) = _
  simp only [C.y2,C.sy]; ring

private lemma sqRow (i : V) :
    ∑ j, G.K (some i) j^2 = 5*G.y i + ∑ j, G.E i j ^ 2 := by
  have pt (j) : G.K (some i) (some j)^2 =
      G.E i j^2 + if i = j then 4*G.y i else 0 := by
    rw [C.entries]
    split
    · subst j; rw [G.ed]; linear_combination 4*C.y2 i
    ring
  rw [Fintype.sum_option]
  simp only [pt,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
  change G.y i ^ 2 + _ = _
  rw [C.y2]; ring

private lemma normBound (hk : 1 ≤ k) : G.normK ≤ 4+16*k+2*G.zz+5*G.ell := by
  have pt (i : V) : ∑ j, G.E i j ^ 2 ≤ 2*G.z i^2 + 5*(G.y i*G.z i) + 2*G.y i := by
    have t := sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_right
      (C.balance hk i j) (G.E_nonneg i j))
    simp only [← mul_sum,← pow_two] at t
    change ∑ j, G.E i j ^ 2 ≤ _*G.w i at t
    rw [C.wz] at t
    linear_combination t + 2*C.y2 i
  have b := sum_le_sum (s := univ) (fun i _ => pt i)
  rw [normK,Fintype.sum_option,C.sqBase]
  simp only [C.sqRow,sum_add_distrib,← mul_sum,C.sy] at b ⊢
  unfold zz ell; linarith only [b]

-- At order 95 with eight low vertices, the low pairs alone force
-- at least eight units of red deficit, counted with orientation.
private lemma eight (hm : m = 21) (hk : k = 4) :
    24 ≤ G.ee ∧ G.ell ≤ 28 ∧ -112 ≤ G.moment := by
  subst m k
  have cap := C.cap 41 (by norm_num; rintro d ⟨r,hr⟩; omega)
  have big : (21 : ℤ)+6 < G.sc := by have a := C.strict; norm_num at a; omega
  have pt (i) (hi : i ∈ G.lows) :
      G.r i ≤ G.red i + G.z i*(4-G.z i)+2 := by
    have b := C.zr i
    have y := G.low.mp hi
    have h := C.positive (by decide) (by exact_mod_cast big) hi
    have r : G.r i ≤ G.w i := sum_le_sum_of_subset_of_nonneg
      (subset_univ G.lows) (fun j _ _ => G.E_nonneg i j)
    rw [C.wz,y] at r
    have non : 0 ≤ G.red i := sum_nonneg fun _ _ => mul_nonneg (G.E_nonneg _ _) (G.a0 _ _)
    have t := sum_le_sum (s := G.lows) (fun j _ =>
      show G.E i j ≤ G.E i j*G.A i j+(G.z i+2)*(1-G.A i j-(if i = j then 1 else 0)) by
        by_cases ij : i = j
        · subst j; simp [G.ed,G.loopless]
        have := C.balance (by decide) i j
        rcases G.zero_one i j with e|e <;> simp [ij,e]
        omega)
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_sub_distrib,C.degL,sum_const,nsmul_eq_mul,
      C.cardL,sum_ite_eq,if_pos hi] at t
    have a : ∑ j ∈ G.lows, G.E i j*G.A i j ≤ G.red i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ G.lows)
        (fun j _ _ => mul_nonneg (G.E_nonneg _ _) (G.a0 _ _))
    change G.r i ≤ _ at t
    have u : G.z i ≤ 4 := by omega
    interval_cases G.z i <;> norm_num at r t ⊢ <;> omega
  have t := sum_le_sum pt
  rw [C.sumR,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,C.cardL,
    C.onLow (fun i => G.z i*(4-G.z i))] at t
  simp_rw [mul_comm _ (G.y _)] at t
  have a : ∑ i ∈ G.lows, G.red i ≤ ∑ i, G.red i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ G.lows) (fun _ _ _ =>
      sum_nonneg fun _ _ => mul_nonneg (G.E_nonneg _ _) (G.a0 _ _))
  have b := C.tight
  have n := sum_nonneg (s := univ) (fun i _ => C.nonneg i)
  have e := C.mass
  rw [C.rowMoment]
  norm_num at b ⊢
  omega

private lemma higherBounds :
    -(2*k+4)*G.rows ≤ G.higher ∧ G.higher ≤ 3*(2*k+4)*G.rows := by
  have b (r t) : -1 ≤ G.B r t ∧ G.B r t ≤ 3 := by
    cases r with
    | none => cases t <;> simp [B]
    | some r =>
      cases t with
      | none => simp [B]
      | some t =>
        have := G.twoDegrees C.size r
        have := G.zero_one r t
        by_cases h : r = t
        · subst t; simp [B,G.loopless]; omega
        simp [B,h]; omega
  have point (i j r t) :
      -(G.K i j * G.K j r * G.K i t) ≤ G.K i j * G.K j r * G.B r t * G.K i t ∧
      G.K i j * G.K j r * G.B r t * G.K i t ≤ 3*(G.K i j * G.K j r * G.K i t) := by
    have q := mul_nonneg (mul_nonneg (C.kn i j) (C.kn j r)) (C.kn i t)
    constructor <;> linarith only [mul_le_mul_of_nonneg_right (b r t).1 q,
      mul_le_mul_of_nonneg_right (b r t).2 q]
  have u := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ =>
    sum_le_sum (s := univ) (fun r _ => sum_le_sum (s := univ) (fun t _ => (point i j r t).2))))
  have l := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ =>
    sum_le_sum (s := univ) (fun r _ => sum_le_sum (s := univ) (fun t _ => (point i j r t).1))))
  have cap : (∑ i, ∑ j, ∑ r, ∑ t, G.K i j * G.K j r * G.K i t) ≤ (2*k+4)*G.rows := by
    rw [rows,mul_sum]
    apply sum_le_sum
    intro i _
    simp only [← mul_sum,← sum_mul]
    rw [pow_two,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => C.kn _ _)
    rw [mul_sum]
    exact sum_le_sum fun j _ => by
      have := (C.rangeK j).1
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by omega) (C.kn _ _)
  simp only [← mul_sum,sum_neg_distrib] at u l cap
  unfold higher
  constructor <;> linarith only [u,l,cap]

private lemma normMin : 4+12*k+G.W ≤ G.normK := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    show 5*G.y i+G.w i ≤ ∑ j, G.K (some i) j ^ 2 by
      rw [C.sqRow]
      exact add_le_add_right (sum_le_sum fun j _ => by
        rcases le_or_gt (G.E i j) 0 with a|a
        · exact a.trans (sq_nonneg _)
        nlinarith [show 1 ≤ G.E i j by omega]) _)
  rw [sum_add_distrib,← mul_sum,C.sy] at h
  rw [normK,Fintype.sum_option,C.sqBase]
  unfold W
  linarith only [h]

private lemma form (f : Option V → ℤ) (nn : ∀ i, 0 ≤ f i) :
    let a := ∑ j, ∑ r, f j*G.B j r*f r
    2*(∑ i, f i^2) - (∑ i, f i)^2 - 6*f none^2 +
      4*f none*(∑ i, f i) + 2*(∑ i, (1-G.level i)*f i) ≤ a ∧
    a ≤ 2*(∑ i, f i^2) + (∑ i, f i)^2 - 2*∑ i, G.level i*f i^2 := by
  have b (j r) :
      (-1 + (if j = none then 2 else 0) + (if r = none then 2 else 0) +
        (if j = r then 4 - 2*G.level j - (if j = none then 4 else 0) else 0) ≤ G.B j r) ∧
      (G.B j r ≤ 1 + (if j = r then 2-2*G.level j else 0)) := by
    cases j with
    | none => cases r <;> simp [B,level]
    | some j =>
      cases r with
      | none => simp [B]
      | some r =>
        by_cases e : j = r
        · subst j
          have := G.twoDegrees C.size r
          simp [B,level,G.loopless,y]; omega
        rcases G.zero_one j r with a|a <;> simp [B,e,a]
  have pt (j r) :
      -f j*f r + (if j = none then 2*f j*f r else 0) + (if r = none then 2*f j*f r else 0) +
        (if j = r then 2*f j^2 + 2*((1-G.level j)*f j) - (if j = none then 6*f j^2 else 0) else 0)
          ≤ f j*G.B j r*f r ∧
      f j*G.B j r*f r ≤ f j*f r + (if j = r then 2*f j^2-2*(G.level j*f j^2) else 0) := by
    have l := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b j r).1 (nn j)) (nn r)
    have u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b j r).2 (nn j)) (nn r)
    have d : 0 ≤ (1-G.level j)*(f j^2-f j) ∨ j = none := by
      cases j with
      | none => exact Or.inr rfl
      | some v =>
        left
        apply mul_nonneg (by simp only [level]; have := C.yr v; omega)
        rcases le_or_gt (f (some v)) 0 with h|h
        · linarith [sq_nonneg (f (some v))]
        nlinarith [show 1 ≤ f (some v) by omega]
    by_cases h : j = none
    · subst j
      split_ifs at * <;> subst_vars <;> (try contradiction) <;> (try simp only [level] at l u ⊢) <;>
        constructor <;> linarith only [l,u,nn none]
    have w := d.resolve_right h
    split_ifs at * <;> subst_vars <;> constructor <;> linarith only [l,u,w]
  have l := sum_le_sum (s := univ) (fun j _ => sum_le_sum (s := univ) (fun r _ => (pt j r).1))
  have u := sum_le_sum (s := univ) (fun j _ => sum_le_sum (s := univ) (fun r _ => (pt j r).2))
  simp only [sum_add_distrib,← mul_sum,← sum_mul,sum_ite_eq,sum_ite_eq',sum_sub_distrib,
    mem_univ,if_true,sum_neg_distrib] at l u
  rw [sum_comm (f := fun x j => if x = none then 2*f x*f j else 0)] at l
  simp only [sum_ite_eq',mem_univ,if_true,← mul_sum] at l
  dsimp only
  constructor <;> linarith only [l,u]

private lemma energyBounds :
    2*G.normK-G.rows-8+36*k+8*G.ell+2*(2*(vN-5*k)-2*G.ell-(2+2*k)) ≤ G.energy ∧
    G.energy ≤ 2*G.normK+G.rows-2*(8+16*k+2*G.ell) := by
  have a : ∑ i, G.K i none^2 = 4+2*k := by simp_rw [G.symK _ none]; exact C.sqBase
  have b : 8+16*k+2*G.ell ≤ ∑ i, ∑ j, G.level j*G.K i j^2 := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    have r (j : V) : 6*G.y j+2*(G.y j*G.z j) ≤ G.level (some j)*∑ i, G.K i (some j)^2 := by
      simp_rw [G.symK _ (some j),C.sqRow]
      have t : G.w j ≤ ∑ i, G.E j i^2 :=
        sum_le_sum fun i _ => by
          have h := G.E_nonneg j i
          rcases eq_or_lt_of_le h with e|e
          · rw [← e]; simp
          nlinarith [show 1 ≤ G.E j i by omega]
      rw [C.wz] at t
      change _ ≤ G.y j * _
      rcases C.yr j with h|h <;> rw [h] at t ⊢ <;> linarith
    have t := sum_le_sum (s := univ) (fun j _ => r j)
    simp only [sum_add_distrib,← mul_sum,C.sy] at t
    rw [Fintype.sum_option,a,show G.level none = 2 by rfl]
    unfold ell
    linarith only [t]
  have scale : ∑ i, G.K i none * (∑ j, G.K i j) = 4+12*k+2*G.ell := by
    rw [Fintype.sum_option,C.base,show G.K none none = 2 by rfl]
    have pt (i : V) : G.K (some i) none * (∑ j, G.K (some i) j) =
        2*(G.y i*G.z i)+4*G.y i := by
      rw [C.rowK,C.wz]
      change G.y i * _ = _
      linear_combination 4*C.y2 i
    simp only [pt,sum_add_distrib,← mul_sum,C.sy,ell]
    ring
  have normals : ∑ i, ∑ j, (1-G.level j)*G.K i j = 2*(vN-5*k)-2*G.ell-(2+2*k) := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    have col (j) : ∑ i, G.K i j = ∑ i, G.K j i := sum_congr rfl fun i _ => G.symK i j
    simp_rw [col]
    rw [Fintype.sum_option,C.base,show G.level none = 2 by rfl]
    have pt (i : V) : (1-G.level (some i)) * (∑ j, G.K (some i) j) =
        2*G.z i-2*(G.y i*G.z i) := by
      rw [C.rowK,C.wz]
      simp only [level]
      linear_combination -4*C.y2 i
    simp only [pt,sum_sub_distrib,← mul_sum,C.sz,ell]
    ring
  have l := sum_le_sum (s := univ) (fun i _ => (C.form (G.K i) (C.kn i)).1)
  have u := sum_le_sum (s := univ) (fun i _ => (C.form (G.K i) (C.kn i)).2)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,a,mul_assoc (4 : ℤ),scale,normals] at l u
  unfold normK rows energy
  constructor <;> linarith only [l,u,b]

end Profile

end UniversalCompass.BookGraph

namespace UniversalCompass.BookGraph.SignedSpectrum
noncomputable section
open Polynomial
open scoped IntermediateField
set_option maxHeartbeats 800000
private abbrev Cycl := ↥(algebraicClosure ℚ ℂ)
local notation "L" => Cycl

local instance : IsAlgClosure ℚ L := algebraicClosure.isAlgClosure ℚ ℂ
local instance : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ

-- The two powers of a reciprocal pair with sum t.
private def powerSum (t : ℕ) : ℕ → ℤ × ℤ
  | 0 => (2,t)
  | n+1 => let a := powerSum t n; (a.2,t*a.2-a.1)

private def prim (t q : ℕ) : ℕ := ((primitiveNorms t 224)[224-q]?.getD (0,0)).2
private def factor (t q : ℕ) := if q ≤ 2 then prim t q else prim t q ^ 2

private def partialProd (t q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => partialProd t q n * (if n+1 ∣ q then factor t (n+1) else 1)

private def testNorm (t q : ℕ) : Bool :=
  let v := prim t q
  (decide (0 < v)) && (decide ((powerSum t q).1 = (partialProd t q q : ℤ)+2)) &&
    (!(v.sqrt*v.sqrt == v) || ((t == 23 && q == 2) || ((t == 24 && q == 3) || (t == 26 && q == 6))))

set_option maxHeartbeats 48000000 in
private lemma arithmetic :
    [22,23,24,26,28,30].all (fun t => (List.range 224).all (fun n => testNorm t (n+1))) := by
  decide +kernel

private lemma table {t q : ℕ} (ht : t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 26 ∨ t = 28 ∨ t = 30) (hq : 0 < q) (hb : q ≤ 224) :
    0 < factor t q ∧ (powerSum t q).1 = (partialProd t q q : ℤ)+2 ∧
      (IsSquare (prim t q) → (t = 23 ∧ q = 2) ∨ (t = 24 ∧ q = 3) ∨ (t = 26 ∧ q = 6)) := by
  have a : (List.range 224).all (fun n => testNorm t (n+1)) := by
    exact List.all_eq_true.mp arithmetic t (by simp; omega)
  have b := List.all_eq_true.mp a (q-1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hq,testNorm,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,beq_eq_false_iff_ne] at b
  refine ⟨?_,b.1.2,?_⟩
  · have := b.1.1
    unfold factor; split <;> positivity
  rintro ⟨v,hv⟩
  exact b.2.resolve_left (not_not.mpr ((Nat.exists_mul_self _).mp ⟨v,hv.symm⟩))

private lemma partial_eq (t q : ℕ) (hq : 0 < q) :
    partialProd t q q = ∏ d ∈ q.divisors, factor t d := by
  have a (n : ℕ) : partialProd t q n =
      ∏ d ∈ range (n+1), if d ∣ q then factor t d else 1 := by
    induction n with
    | zero => simp [partialProd,hq.ne']
    | succ n ih => rw [partialProd,ih,prod_range_succ _ (n+1)]
  have b : q.divisors = (range (q+1)).filter (· ∣ q) := by
    ext d
    simp only [Nat.mem_divisors,mem_filter,mem_range]
    exact ⟨fun h => ⟨Nat.lt_succ_iff.mpr (Nat.le_of_dvd hq h.1),h.1⟩,fun h => ⟨h.2,hq.ne'⟩⟩
  rw [a,b,prod_filter]

private lemma reciprocal {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (t : F) :
    ∃ z w : F, z+w = t ∧ z*w = 1 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (t^2-4) (by decide : 0 < 2)
  exact ⟨(t+r)/2,(t-r)/2,by ring,by linear_combination -hr/4⟩

private def cosine (z : L) := z + z⁻¹
private def full (t q : ℕ) : L := ∏ z ∈ primitiveRoots q L, ((t : L)-cosine z)

private lemma divisorProduct (t n : ℕ) (hn : 0 < n) :
    ∏ q ∈ n.divisors, full t q = ((powerSum t n).1 : L) - 2 := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L n
  obtain ⟨z,w,add,mul⟩ := reciprocal (t : L)
  have ps (q : ℕ) : ((powerSum t q).1 : L) = z^q + w^q ∧
      ((powerSum t q).2 : L) = z^(q+1) + w^(q+1) := by
    induction q with
    | zero => simp [powerSum,add]; ring
    | succ q ih =>
      refine ⟨ih.2,?_⟩
      simp only [powerSum,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ih.1,ih.2,← add,pow_succ]
      linear_combination (z^q+w^q)*mul
  have ev (a : L) : ∏ q ∈ n.divisors, (∏ x ∈ primitiveRoots q L, (a-x)) = a^n-1 := by
    have e := congrArg (eval a) (prod_cyclotomic'_eq_X_pow_sub_one hn hζ)
    simpa [cyclotomic',eval_prod] using e
  have e : (∏ q ∈ n.divisors, full t q)*(∏ q ∈ n.divisors, ∏ x ∈ primitiveRoots q L, (0-x)) =
      (∏ q ∈ n.divisors, ∏ x ∈ primitiveRoots q L, (z-x)) *
      (∏ q ∈ n.divisors, ∏ x ∈ primitiveRoots q L, (w-x)) := by
    rw [← prod_mul_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun q hq => ?_
    have hp : 0 < q := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hq).1 hn
    rw [full,← prod_mul_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun x hx => ?_
    have nz := ((mem_primitiveRoots hp).mp hx).ne_zero hp.ne'
    unfold cosine
    rw [← add]
    linear_combination -mul + inv_mul_cancel₀ nz
  rw [ev,ev,ev,zero_pow hn.ne'] at e
  rw [(ps n).1]
  have h : z^n*w^n = 1 := by rw [← mul_pow,mul,one_pow]
  linear_combination -e - h

private lemma full_eq {t q : ℕ} (ht : t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 26 ∨ t = 28 ∨ t = 30) (hq : 0 < q) (hb : q ≤ 224) :
    full t q = (factor t q : L) := by
  have h : ∏ d ∈ q.divisors, full t d = ∏ d ∈ q.divisors, (factor t d : L) := by
    rw [divisorProduct t q hq,(table ht hq hb).2.1,partial_eq t q hq]
    push_cast; ring
  have self := Nat.mem_divisors_self q hq.ne'
  rw [← mul_prod_erase _ _ self,← mul_prod_erase _ (fun d => (factor t d : L)) self] at h
  have a (d) (hd : d ∈ q.divisors.erase q) : 0 < d ∧ d < q := by
    obtain ⟨ne,hd⟩ := mem_erase.mp hd
    have u := (Nat.mem_divisors.mp hd).1
    exact ⟨Nat.pos_of_dvd_of_pos u hq,lt_of_le_of_ne (Nat.le_of_dvd hq u) ne⟩
  have same := prod_congr (s₁ := q.divisors.erase q) rfl (fun d hd =>
    full_eq ht (a d hd).1 ((a d hd).2.le.trans hb))
  rw [same] at h
  exact mul_right_cancel₀ (prod_ne_zero_iff.mpr (fun d hd => by
    exact_mod_cast (table ht (a d hd).1 ((a d hd).2.le.trans hb)).1.ne')) h
termination_by q
decreasing_by exact (a d hd).2

-- A rational function of the cosine has a rational product over the distinct conjugates.
private lemma conjugateProduct {t q : ℕ} (hq : 0 < q) (z : L) (hz : IsPrimitiveRoot z q)
    (b : L) (hb : b ∈ ℚ⟮cosine z⟯) (sq : b^2 = (t : L) - cosine z) :
    ∃ r : ℚ, full t q = if q ≤ 2 then (r : L)^2 else ((r : L)^2)^2 := by
  classical
  obtain ⟨u,v,eq⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ b).mp hb
  let f := fun a : L => aeval a u / aeval a v
  let D := (primitiveRoots q L).image cosine
  have act (σ : L ≃ₐ[ℚ] L) (a : L) : σ (f a) = f (σ a) := by
    simp only [f,map_div₀,aeval_algHom_apply]
  have cosact (σ : L ≃ₐ[ℚ] L) (a) : σ (cosine a) = cosine (σ a) := by simp [cosine]
  have perm (σ : L ≃ₐ[ℚ] L) (x) (hx : x ∈ D) : σ x ∈ D := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨σ a,(mem_primitiveRoots hq).mpr
      (((mem_primitiveRoots hq).mp ha).map_of_injective σ.injective),(cosact σ a).symm⟩
  have rat : (∏ x ∈ D, f x) ∈ (⊥ : IntermediateField ℚ L) := by
    apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
    intro σ
    rw [map_prod]
    exact prod_bij (fun x _ => σ x) (perm σ) (fun _ _ _ _ h => σ.injective h)
      (fun x hx => ⟨σ.symm x,perm σ.symm x hx,σ.apply_symm_apply x⟩) (fun x _ => act σ x)
  obtain ⟨r,hr⟩ := IntermediateField.mem_bot.mp rat
  have value (a : L) (ha : a ∈ primitiveRoots q L) :
      f (cosine a)^2 = (t : L) - cosine a := by
    have root := (mem_primitiveRoots hq).mp ha
    have conj : IsConjRoot ℚ z a := (cyclotomic_eq_minpoly_rat hz hq).symm.trans
      (cyclotomic_eq_minpoly_rat root hq)
    obtain ⟨σ,rfl⟩ := conj.symm.exists_algEquiv
    change b = f (cosine z) at eq
    rw [eq] at sq
    simpa only [map_pow,act,cosact,map_sub,map_natCast] using congrArg σ sq
  have fiber (x : L) (hx : x ∈ D) :
      ∏ a ∈ (primitiveRoots q L).filter (fun a => cosine a = x), ((t : L)-cosine a) =
      if q ≤ 2 then f x^2 else (f x^2)^2 := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have ra := (mem_primitiveRoots hq).mp ha
    have na := ra.ne_zero hq.ne'
    have h : (primitiveRoots q L).filter (fun w => cosine w = cosine a) = {a,a⁻¹} := by
      ext w
      rw [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hw,e⟩
        have nw := ((mem_primitiveRoots hq).mp hw).ne_zero hq.ne'
        unfold cosine at e
        have : (w-a)*(w-a⁻¹) = 0 := by
          linear_combination w*e - mul_inv_cancel₀ nw + mul_inv_cancel₀ na
        simpa [sub_eq_zero] using this
      rintro (rfl|rfl)
      · exact ⟨ha,rfl⟩
      exact ⟨(mem_primitiveRoots hq).mpr ra.inv,by simp [cosine,add_comm]⟩
    rw [h,value a ha]
    split
    · have h2 : a = a⁻¹ := by
        rcases (show q = 1 ∨ q = 2 by omega) with e|e
        · rw [e] at ra
          rw [show a = 1 by simpa using ra.pow_eq_one]; simp
        rw [e] at ra
        rw [ra.eq_neg_one_of_two_right]; simp
      simp [← h2]
    · have h2 : a ≠ a⁻¹ := by
        intro e
        have v := ra.dvd_of_pow_eq_one 2 (by rw [pow_two,← mul_inv_cancel₀ na]; exact congrArg (a*·) e)
        have := Nat.le_of_dvd (by decide : 0 < 2) v
        omega
      rw [prod_insert (by simpa using h2),prod_singleton,pow_two]
      simp [cosine,add_comm]
  refine ⟨r,?_⟩
  have e : (r : L) = ∏ x ∈ D, f x := hr
  rw [e,full,← prod_fiberwise_of_maps_to (t := D) (g := cosine)
    (fun a ha => mem_image_of_mem cosine ha),prod_congr rfl fiber]
  split <;> simp_all only [↓reduceIte,prod_pow]

private lemma squareOrder {t q : ℕ} (ht : t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 26 ∨ t = 28 ∨ t = 30) (hq : 0 < q) (hb : q ≤ 224)
    (z : L) (hz : IsPrimitiveRoot z q)
    (b : L) (hm : b ∈ ℚ⟮cosine z⟯) (sq : b^2 = (t : L) - cosine z) :
    (t = 23 ∧ q = 2) ∨ (t = 24 ∧ q = 3) ∨ (t = 26 ∧ q = 6) := by
  obtain ⟨r,e⟩ := conjugateProduct hq z hz b hm sq
  rw [full_eq ht hq hb,factor] at e
  have h : (prim t q : ℚ) = r^2 := by
    split at e
    · apply (Rat.cast_injective (α := L))
      push_cast; exact e
    have u : (prim t q : ℚ)^2 = (r^2)^2 := by
      apply (Rat.cast_injective (α := L))
      push_cast at e ⊢
      exact e
    nlinarith [Nat.cast_nonneg (α := ℚ) (prim t q)]
  exact (table ht hq hb).2.2 (Rat.isSquare_natCast_iff.mp ⟨r,by rw [h,pow_two]⟩)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- Traversing either of the two incidences multiplies the corresponding
-- complex amplitude by z. There are at most twice as many amplitudes as vertices.
private lemma orderBound (K : ι → ι → ℤ) (ks : ∀ i j, K i j = K j i)
    (nn : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j, K i j = 2)
    (bound : Fintype.card ι ≤ 112) (v : ι → ℂ) (nz : ∃ i, v i ≠ 0)
    (z : ℂ) (hz : z ≠ 0)
    (vec : ∀ i, ∑ j, (K i j : ℂ)*v j = (z+z⁻¹)*v i) :
    ∃ q, 0 < q ∧ q ≤ 224 ∧ IsPrimitiveRoot z q := by
  classical
  suffices ∃ d : ℕ, 0 < d ∧ d ≤ 224 ∧ z^d = 1 by
    obtain ⟨d,hd,le,e⟩ := this
    have u := orderOf_dvd_of_pow_eq_one e
    exact ⟨orderOf z,Nat.pos_of_dvd_of_pos u hd,(Nat.le_of_dvd hd u).trans le,IsPrimitiveRoot.orderOf z⟩
  by_cases z2 : z^2 = 1
  · exact ⟨2,by decide,by decide,z2⟩
  choose a b ab using fun i => rowTwo (K i) (nn i) (row i)
  have edge (i j) : 0 < K i j ↔ a i = j ∨ b i = j := by
    by_cases h : a i = j <;> by_cases k : b i = j <;> norm_num [ab,h,k]
  have val (i) : v (a i)+v (b i) = (z+z⁻¹)*v i := by
    have h := vec i
    simpa [ab,add_mul,ite_mul,sum_add_distrib] using h
  let f := fun i j => z*v i-v j
  let D := (univ.image fun i => f i (a i)) ∪ (univ.image fun i => f i (b i))
  have mem (i j) (e : 0 < K i j) : f i j ∈ D := by
    rcases (edge i j).mp e with rfl|rfl
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have step (i j r) (e : v j + v r = (z+z⁻¹)*v i) (hr : 0 < K i r) :
      z * f i j ∈ D := by
    have t : z*f i j = f r i := by
      unfold f
      linear_combination -z*e - v i*mul_inv_cancel₀ hz
    rw [t]
    exact mem r i (by rw [ks]; exact hr)
  have closed (x) (hx : x ∈ D) : z*x ∈ D := by
    rcases mem_union.mp hx with e|e
    · obtain ⟨i,_,rfl⟩ := mem_image.mp e
      exact step i (a i) (b i) (val i) ((edge _ _).mpr (Or.inr rfl))
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    exact step i (b i) (a i) ((add_comm _ _).trans (val i)) ((edge _ _).mpr (Or.inl rfl))
  obtain ⟨i,hi⟩ := nz
  have pos := (edge i (a i)).mpr (Or.inl rfl)
  obtain ⟨x,hx,nx⟩ : ∃ x ∈ D, x ≠ 0 := by
    by_cases h : f i (a i) = 0
    · refine ⟨_,mem (a i) i (by rw [ks]; exact pos),?_⟩
      intro e
      unfold f at h e
      exact mul_ne_zero (sub_ne_zero.mpr z2) hi (by linear_combination z*h + e)
    exact ⟨_,mem i (a i) pos,h⟩
  have reach (n : ℕ) : z^n*x ∈ D := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ',mul_assoc]; exact closed _ ih
  have card : D.card < (range 225).card := by
    have h := card_union_le (univ.image fun i => f i (a i)) (univ.image fun i => f i (b i))
    have l := h.trans (add_le_add card_image_le card_image_le)
    rw [card_range]
    exact lt_of_le_of_lt l (by rw [card_univ]; omega)
  obtain ⟨j,hj,r,hr,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to card
    (f := fun n => z^n*x) (fun n _ => reach n)
  have rep (l u : ℕ) (hu : u ∈ range 225) (lt : l < u) (eq : z^l*x = z^u*x) :
      ∃ d : ℕ, 0 < d ∧ d ≤ 224 ∧ z^d = 1 := by
    rw [mem_range] at hu
    exact ⟨u-l,by omega,by omega,by rw [pow_sub₀ _ hz lt.le,← mul_right_cancel₀ nx eq,
      mul_inv_cancel₀ (pow_ne_zero _ hz)]⟩
  rcases ne.lt_or_gt with h|h
  · exact rep j r hr h e
  exact rep r j hj h e.symm

-- A non-paired square root would be in the real cyclotomic field.
private lemma exceptional {t q : ℕ} (ht : t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 26 ∨ t = 28 ∨ t = 30) (hq : 0 < q) (hb : q ≤ 224)
    {z : ℂ} (hz : IsPrimitiveRoot z q) (x : ℝ)
    (link : (x : ℂ)^2 = 4*((t : ℂ)-(z+z⁻¹))) :
    (∃ F : Subfield ℝ, x^2 ∈ F ∧ x ∉ F) ∨ ((t = 23 ∨ t = 24 ∨ t = 26) ∧ x^2 = 100) := by
  let a : L := ⟨z,mem_algebraicClosure_iff.mpr (IsIntegral.isAlgebraic
    ((hz.isIntegral hq).tower_top (A := ℚ)))⟩
  let incl := (algebraicClosure ℚ ℂ).val.toRingHom
  have ha : incl a = z := rfl
  have root : IsPrimitiveRoot a q :=
    IsPrimitiveRoot.of_map_of_injective (f := incl) (by rwa [ha]) incl.injective
  let D := ℚ⟮cosine a⟯
  let F := (D.toSubfield.map incl).comap Complex.ofRealHom
  have sq : x^2 ∈ F := by
    refine Subfield.mem_comap.mpr (Subfield.mem_map.mpr ⟨4*((t : L)-cosine a),?_,?_⟩)
    · exact D.mul_mem (by norm_num) (D.sub_mem (D.natCast_mem t)
        (IntermediateField.mem_adjoin_simple_self ℚ _))
    change incl _ = ((x^2 : ℝ) : ℂ)
    simp only [cosine,map_mul,map_sub,map_ofNat,map_natCast,map_add,map_inv₀,ha,Complex.ofReal_pow]
    exact link.symm
  by_cases hx : x ∈ F
  · obtain ⟨y,hy,ey⟩ := Subfield.mem_map.mp (Subfield.mem_comap.mp hx)
    have e : (y/2)^2 = (t : L) - cosine a := by
      apply incl.injective
      rw [map_pow,map_div₀,map_ofNat,ey,map_sub,map_natCast,cosine,map_add,map_inv₀,ha]
      change ((x : ℂ)/2)^2 = _
      linear_combination link/4
    have ex := squareOrder ht hq hb a root (y/2) (D.div_mem hy (by norm_num)) e
    right
    rcases ex with ⟨e,q2⟩|⟨e,q3⟩|⟨e,q6⟩
    · rw [q2] at hz
      rw [hz.eq_neg_one_of_two_right,e] at link
      exact ⟨Or.inl e,by exact_mod_cast (show (x : ℂ)^2 = 100 by norm_num at link; exact link)⟩
    · rw [q3] at hz
      have nz : z ≠ 0 := by intro h; have := hz.pow_eq_one; rw [h] at this; norm_num at this
      have n1 : z ≠ 1 := hz.ne_one (by decide)
      have p : z^2+z+1 = 0 := by
        have prod : (z-1)*(z^2+z+1) = 0 := by linear_combination hz.pow_eq_one
        exact (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr n1)
      have u : z+z⁻¹ = -1 := by
        apply mul_left_cancel₀ nz
        rw [mul_add,mul_inv_cancel₀ nz]
        linear_combination p
      rw [u,e] at link
      exact ⟨Or.inr (Or.inl e),by exact_mod_cast (show (x : ℂ)^2 = 100 by norm_num at link; exact link)⟩
    rw [q6] at hz
    have z3 : z^3 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by decide) (by decide)
    have z2 : z^2 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by decide) (by decide)
    have nz : z ≠ 0 := by intro h; rw [h] at z3; have := hz.pow_eq_one; rw [h] at this; norm_num at this
    have p : z^2-z+1 = 0 := by
      have prod : (z^3-1)*(z+1)*(z^2-z+1) = 0 := by linear_combination hz.pow_eq_one
      have plus : z+1 ≠ 0 := by intro h; apply z2; linear_combination (z-1)*h
      exact (mul_eq_zero.mp prod).resolve_left (mul_ne_zero (sub_ne_zero.mpr z3) plus)
    have u : z+z⁻¹ = 1 := by
      apply mul_left_cancel₀ nz
      rw [mul_add,mul_inv_cancel₀ nz]
      linear_combination p
    rw [u,e] at link
    exact ⟨Or.inr (Or.inr e),by exact_mod_cast (show (x : ℂ)^2 = 100 by norm_num at link; exact link)⟩
  exact Or.inl ⟨F,sq,hx⟩

private lemma regularModes (A : Matrix ι ι ℤ) (K : ι → ι → ℤ)
    (h : (A.map (Int.castRingHom ℝ)).IsHermitian) (t : ℕ) (ht : t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 26 ∨ t = 28 ∨ t = 30)
    (ks : ∀ i j, K i j = K j i) (nn : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j, K i j = 2)
    (bound : Fintype.card ι ≤ 112)
    (sq : ∀ i j, (A*A) i j = (if i = j then 4*(t : ℤ) else 0) - 4*K i j)
    (j : ι) :
    (∃ F : Subfield ℝ, h.eigenvalues j ^ 2 ∈ F ∧ h.eigenvalues j ∉ F) ∨
      ((t = 23 ∨ t = 24 ∨ t = 26) ∧ h.eigenvalues j ^ 2 = 100) := by
  let B := A.map (Int.castRingHom ℝ)
  let x := h.eigenvalues j
  let v : ι → ℝ := (h.eigenvectorBasis j).ofLp
  have bu (i) : ∑ r, B i r*v r = x*v i := by
    simpa [B,x,v,Matrix.mulVec,dotProduct] using congrFun (h.mulVec_eigenvectorBasis j) i
  have uu (i) : ∑ r, (B*B) i r * v r = x^2*v i := by
    simp only [Matrix.mul_apply,sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum,bu,mul_left_comm _ x,← mul_sum,bu]
    ring
  have kv (i) : ∑ r, (K i r : ℝ)*v r = ((t : ℝ)-x^2/4)*v i := by
    have e := uu i
    rw [show B*B = (A*A).map (Int.castRingHom ℝ) from Matrix.map_mul.symm] at e
    simp only [Matrix.map_apply,sq,map_sub,map_mul,map_ofNat,map_natCast,apply_ite
      (Int.castRingHom ℝ),map_zero,sub_mul,ite_mul,zero_mul,sum_sub_distrib,
      sum_ite_eq,mem_univ,if_true,mul_assoc,← mul_sum] at e
    simp only [Int.coe_castRingHom] at e
    linarith only [e]
  obtain ⟨z,w,u,e⟩ := reciprocal ((t : ℂ)-(x : ℂ)^2/4)
  have nz : z ≠ 0 := left_ne_zero_of_mul_eq_one e
  have a : z+z⁻¹ = (t : ℂ)-(x : ℂ)^2/4 := by rwa [show w = z⁻¹ by exact eq_inv_of_mul_eq_one_right e] at u
  have nonzero : ∃ i, (v i : ℂ) ≠ 0 := by
    by_contra! bad
    exact (WithLp.ofLp_eq_zero 2).ne.mpr (h.eigenvectorBasis.orthonormal.ne_zero j)
      (funext fun i => Complex.ofReal_eq_zero.mp (bad i))
  have vc (i) : ∑ r, (K i r : ℂ)*(v r : ℂ) = (z+z⁻¹)*(v i : ℂ) := by
    rw [a]
    exact_mod_cast kv i
  obtain ⟨q,hq,hb,hz⟩ := orderBound K ks nn row bound (fun i => v i) nonzero z nz vc
  exact exceptional ht hq hb hz x (by rw [a]; ring)

-- Pair opposite signs on each fiber of the squared eigenvalue.
omit [DecidableEq ι] in
private lemma sumPairs (l : ι → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (rule : ∀ j, (l j ≠ 0 ∧ #{i | l j = l i} = #{i | -l j = l i}) ∨
      (l j ≠ 0 ∧ l j ^ 2 = c^2)) :
    ∑ i, l i = c * ∑ i, (if 0 ≤ l i then (1 : ℝ) else -1) := by
  let f (x : ℝ) := x - c*(if 0 ≤ x then 1 else -1)
  have fiber (u : ℝ) (hu : u ∈ univ.image fun i => l i ^ 2) :
      ∑ i ∈ univ.filter (fun i => l i^2 = u), f (l i) = 0 := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    have nz : l j ≠ 0 := (rule j).elim And.left And.left
    have neg : f (-l j) = -f (l j) := by
      unfold f
      split_ifs <;> first | (solve | ring) | (exfalso; apply nz; linarith)
    have eq (i) : (if l i^2 = l j^2 then f (l i) else 0) =
        (if l j = l i then f (l j) else 0) - (if -l j = l i then f (l j) else 0) := by
      by_cases a : l j = l i
      · rw [← a]; simp [show -l j ≠ l j by intro e; apply nz; linarith]
      by_cases b : -l j = l i
      · rw [← b]; simp [neg,show l j ≠ -l j by intro e; apply nz; linarith]
      have r : l i^2 ≠ l j^2 := by
        intro e
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp e.symm with r|r
        · exact a r
        exact b (by linarith)
      simp [r,a,b]
    rw [sum_filter]
    simp only [eq,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul]
    rcases rule j with ⟨_,cnt⟩|⟨_,e⟩
    · rw [cnt,sub_self]
    have z : f (l j) = 0 := by
      unfold f
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with r|r <;> split <;> nlinarith
    rw [z]; ring
  have e := sum_eq_zero fiber
  rw [sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem (fun j => l j^2) hi)] at e
  simp only [f,sum_sub_distrib,← mul_sum] at e
  exact sub_eq_zero.mp e

private lemma regularTrace (A : Matrix ι ι ℤ) (K : ι → ι → ℤ)
    (h : (A.map (Int.castRingHom ℝ)).IsHermitian) (t : ℕ) (ht : t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 26 ∨ t = 28 ∨ t = 30)
    (ks : ∀ i j, K i j = K j i) (nn : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j, K i j = 2)
    (bound : Fintype.card ι ≤ 112)
    (sq : ∀ i j, (A*A) i j = (if i = j then 4*(t : ℤ) else 0) - 4*K i j) :
    ∃ n : ℤ, A.trace = (if (t = 23 ∨ t = 24 ∨ t = 26) then 10 else 0)*(2*n-Fintype.card ι) := by
  let c : ℝ := if (t = 23 ∨ t = 24 ∨ t = 26) then 10 else 0
  have rule (j) :
      (h.eigenvalues j ≠ 0 ∧ #{i | h.eigenvalues j = h.eigenvalues i} =
        #{i | -h.eigenvalues j = h.eigenvalues i}) ∨
      (h.eigenvalues j ≠ 0 ∧ h.eigenvalues j ^ 2 = c^2) := by
    rcases regularModes A K h t ht ks nn row bound sq j with ⟨F,u,v⟩|⟨a,b⟩
    · exact Or.inl ⟨fun z => v (z.symm ▸ F.zero_mem),pairedCount A h F _ u v⟩
    exact Or.inr ⟨by intro z; rw [z] at b; norm_num at b,by rw [show c = 10 from if_pos a,b]; norm_num⟩
  have e := sumPairs h.eigenvalues c (by unfold c; split <;> norm_num) rule
  let f (i) : ℤ := if 0 ≤ h.eigenvalues i then 1 else 0
  have pt (i) : (if 0 ≤ h.eigenvalues i then (1 : ℝ) else -1) = 2*(f i : ℝ)-1 := by
    unfold f; split <;> norm_num
  have tr : ∑ i, h.eigenvalues i = (A.trace : ℝ) := by
    simpa [Matrix.trace] using h.trace_eq_sum_eigenvalues.symm
  simp only [tr,pt,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one] at e
  refine ⟨∑ i, f i,?_⟩
  unfold c at e
  split_ifs at * <;> exact_mod_cast e

end
end UniversalCompass.BookGraph.SignedSpectrum

namespace UniversalCompass.BookGraph
open SignedSpectrum
variable {m : ℕ} (G : BookGraph (4*m+11) m (m+5))
local notation "V" => Fin (4*m+11)
local notation "p" => (2*(m : ℤ)+4)

private theorem regular_impossible (size : m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 21 ∨ m = 23 ∨ m = 25) (ne : m ≠ 19) (reg : ∀ i, G.deg i = p) : False := by
  have z (i) : G.x p i = 0 := sub_eq_zero.mpr (reg i)
  have tot : G.T p = 0 := by simp [T,z]
  have C : Profile G 0 := ⟨size,by rw [tot]; ring⟩
  have row (i) : ∑ j, G.K i j = 2 := by
    cases i with
    | none => rw [C.base]; ring
    | some i => rw [C.rowK,G.rowW,tot]; simp [S,y,z]
  let A := Matrix.of G.B
  have h : (A.map (Int.castRingHom ℝ)).IsHermitian := by
    ext i j; simp [A,Matrix.conjTranspose_apply,G.symB j i]
  have sq (i j) : (A*A) i j = (if i = j then 4*(↑(m+5) : ℤ) else 0) - 4*G.K i j := by
    rw [show 4*(↑(m+5) : ℤ) = 4*m+11+9 by push_cast; ring]
    exact G.squareB i j
  obtain ⟨n,e⟩ := regularTrace A G.K h (m+5) (by omega) G.symK C.kn row
    (by rw [Fintype.card_option,Fintype.card_fin]; omega) sq
  change ∑ i, G.B i i = _ at e
  rw [G.traceB,tot,Fintype.card_option,Fintype.card_fin] at e
  rcases size with a|a|a|a|a|a <;> norm_num [a] at e <;> omega

end UniversalCompass.BookGraph

namespace UniversalCompass.BookGraph
open SignedSpectrum
variable {m : ℕ} (G : BookGraph (4*m+11) m (m+5))
local notation "V" => Fin (4*m+11)
local notation "p" => (2*(m : ℤ)+4)
local notation "vN" => (4*(m : ℤ)+11)

namespace Profile
variable {G : BookGraph (4*m+11) m (m+5)} {k : ℤ} (C : Profile G k)
include C

-- Separate the trace interval from two consecutive even multiplicities.
private lemma between (l₀ u₀ a₀ b₀ M L U j : ℤ)
    (data : vN+9 = 104 ∧ l₀ = 56 ∧ u₀ = 144 ∧ a₀ = 620 ∧ b₀ = 22 ∧ M = 540 ∨
      vN+9 = 120 ∧ l₀ = 88 ∧ u₀ = 144 ∧ a₀ = 510 ∧ b₀ = 15 ∧ M = 150 ∨
      vN+9 = 120 ∧ l₀ = 64 ∧ u₀ = 168 ∧ a₀ = 540 ∧ b₀ = 17 ∧ M = 600 ∨
      vN+9 = 96 ∧ l₀ = 80 ∧ u₀ = 104 ∧ a₀ = 620 ∧ b₀ = 22 ∧ M = 400 ∨
      vN+9 = 112 ∧ l₀ = 80 ∧ u₀ = 136 ∧ a₀ = 540 ∧ b₀ = 17 ∧ M = 300 ∨
      vN+9 = 92 ∧ l₀ = 60 ∧ u₀ = 116 ∧ a₀ = 670 ∧ b₀ = 27 ∧ M = 340)
    (lo : l₀ ≤ vN+9-4*(2*k+4)) (hi : vN+9+4*(2*k+2) ≤ u₀)
    (left : 0 ≤ j ∧ 0 < L ∧ (20000*j)^2*(vN+9)^3 < L^2)
    (right : U^2 < (20000*(j+1))^2*(vN+9)^3)
    (bounds : L ≤ 10000*((vN+9)*(3*vN-4*k-1)+2*G.moment)+a₀*G.energy+b₀*G.higher-M*G.normK ∧
        10000*((vN+9)*(3*vN-4*k-1)+2*G.moment)+a₀*G.energy+b₀*G.higher+M*G.normK ≤ U) : False := by
  have even : Even (Fintype.card (Option V)) := by
    rw [Fintype.card_option,Fintype.card_fin]; exact ⟨2*m+6,by omega⟩
  have t := G.traceB
  rw [C.total] at t
  obtain ⟨n,l,u⟩ := intSpectrum G.B G.K (vN+9) l₀ u₀ a₀ b₀ M data
    G.symB G.symK G.squareB C.kn (fun i => by have := C.rangeK i; omega) even _ G.moment G.normK
    G.energy G.higher t rfl rfl rfl rfl
  let s := Real.sqrt (↑(vN+9) : ℝ)
  have ss : s^2 = (↑(vN+9) : ℝ) := Real.sq_sqrt (by exact_mod_cast (show 0 ≤ vN+9 by omega))
  have sp : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < vN+9 by omega))
  let r := 20000*s*(↑(vN+9) : ℝ)
  have rp : 0 ≤ r := by unfold r; positivity
  have rs (i : ℤ) : (r*i)^2 = (↑((20000*i)^2*(vN+9)^3 : ℤ) : ℝ) := by
    unfold r
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← ss]
    ring
  have a := Int.cast_le (R := ℝ) |>.mpr bounds.1
  have b := Int.cast_le (R := ℝ) |>.mpr bounds.2
  change _ ≤ 10000*(s * _ * _ - _) - _ - _ at l
  change 10000*(s * _ * _ - _) - _ - _ ≤ _ at u
  have q : (L : ℝ) ≤ r*n ∧ r*n ≤ (U : ℝ) := by
    unfold r
    push_cast at a b l u ⊢
    constructor <;> linarith only [a,b,l,u]
  rcases le_or_gt n j with h|h
  · have d : (L : ℝ) ≤ r*j := q.1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h) rp)
    have e := pow_le_pow_left₀ (by exact_mod_cast left.2.1.le : 0 ≤ (L : ℝ)) d 2
    rw [rs] at e
    exact left.2.2.not_ge (by exact_mod_cast e)
  have d : r*↑(j+1) ≤ (U : ℝ) :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (show j+1 ≤ n by omega)) rp).trans q.2
  have e := pow_le_pow_left₀ (mul_nonneg rp (by exact_mod_cast (show 0 ≤ j+1 by omega))) d 2
  rw [rs] at e
  exact right.not_ge (by exact_mod_cast e)

-- When m = 19, the regular trace is itself a multiple of twenty.
-- The signed multiplicity also excludes this case.
private lemma near (cases₀ : (m = 19 ∧ k = 0) ∨ (m = 23 ∧ k = 2) ∨ (m = 18 ∧ (k = 1 ∨ k = 2))) : False := by
  have q : G.normK ≤ G.rows := by
    apply sum_le_sum
    intro i _
    rw [pow_two,sum_mul]
    exact sum_le_sum fun j _ => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (single_le_sum (s := univ) (fun u _ => C.kn i u)
        (mem_univ j)) (C.kn i j)
  rw [C.rowSquares] at q
  have q' := C.normMin
  rw [C.w] at q'
  have h := C.higherBounds
  rw [C.rowSquares] at h
  have r := C.coarse
  have a := C.second
  have b := C.er.1
  have e := C.energyBounds
  rw [C.rowSquares] at e
  have l := C.mass.1
  have u : G.ell ≤ 2*k*k := by
    rw [← C.sy]
    unfold ell
    rw [sum_mul]
    exact sum_le_sum fun i _ => by
      have := C.zr i
      rcases C.yr i with z|z <;> rw [z] at this ⊢ <;> linarith
  rcases cases₀ with ⟨hm,hk⟩|⟨hm,hk⟩|⟨hm,hk⟩ <;> subst m
  · subst k
    apply C.between 80 104 620 22 400 246000000 254000000 13
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at q q' h r a e u ⊢
    constructor <;> linarith only [q,q',h,r,a,b,e,l,u]
  · subst k
    apply C.between 80 136 540 17 300 332000000 345000000 14
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at q q' h r a e u ⊢
    constructor <;> linarith only [q,q',h,r,a,b,e,l,u]
  apply C.between 60 116 670 27 340 217000000 229300000 12
    (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num)
  rcases hk with t|t <;> subst k <;> norm_num at q q' h r a e u ⊢ <;>
    constructor <;> linarith only [q,q',h,r,a,b,e,l,u]

set_option maxHeartbeats 3000000 in
private lemma large (size : m = 21 ∨ m = 25) (hk : 2 ≤ k) : False := by
  have q := C.normBound (by omega)
  have q' := C.normMin
  rw [C.w] at q'
  have h := C.higherBounds
  rw [C.rowSquares] at h
  have r := C.momentBounds (by omega)
  have a := C.second
  have b := C.er.1
  have e := C.energyBounds
  rw [C.rowSquares] at e
  have l := C.mass.1
  have u : G.ell ≤ 2*k*k := by
    rw [← C.sy]
    unfold ell
    rw [sum_mul]
    exact sum_le_sum fun i _ => by
      have := C.zr i
      rcases C.yr i with z|z <;> rw [z] at this ⊢ <;> linarith
  rcases C.small size with ⟨hm,up⟩|⟨hm,up⟩
  · subst m
    apply C.between 56 144 620 22 540 275780000 293000000 13
      (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num)
    have f : k = 4 → 24 ≤ G.ee ∧ G.ell ≤ 28 ∧ -112 ≤ G.moment := C.eight rfl
    interval_cases k
    all_goals norm_num at q q' h r a e u f ⊢
    all_goals constructor <;> linarith only [q,q',h,r,a,b,e,l,u,f]
  subst m
  by_cases two : k = 2
  · subst k
    apply C.between 88 144 510 15 150 370000000 394359000 14
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    norm_num at q q' h r a e u ⊢
    constructor <;> linarith only [q,q',h,r,a,b,e,l,u]
  apply C.between 64 168 540 17 600 370000000 394359000 14
    (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num)
  have low : 3 ≤ k := by omega
  interval_cases k <;> norm_num at q q' h r a e u ⊢ <;>
    constructor <;> linarith only [q,q',h,r,a,b,e,l,u]

end Profile

include G in
private theorem exclusion (size : m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 21 ∨ m = 23 ∨ m = 25) : False := by
  obtain ⟨k,C⟩ := G.hasProfile size
  rcases show k = 0 ∨ k = 1 ∨ 2 ≤ k by have := C.kr; omega with a|a|a
  · subst k
    by_cases h : m = 19
    · exact C.near (Or.inl ⟨h,rfl⟩)
    apply G.regular_impossible size h
    intro i
    have e := (sum_eq_zero_iff_of_nonneg (s := univ) (fun v _ =>
      show 0 ≤ G.y v by have := C.yr v; omega)).mp (by rw [C.sy]; decide)
    have t := e i (mem_univ i)
    unfold y x at t
    omega
  · subst k
    by_cases h : m = 18
    · exact C.near (Or.inr (Or.inr ⟨h,Or.inl rfl⟩))
    exact C.one h
  by_cases h : m = 21 ∨ m = 25
  · exact C.large h a
  by_cases t : (m = 23 ∧ k = 2) ∨ (m = 18 ∧ (k = 1 ∨ k = 2))
  · exact C.near (Or.inr t)
  exact C.counted (by omega) a (by omega)

end UniversalCompass.BookGraph

theorem r_b17_b22_le_79 (G : UniversalCompass.BookGraph 79 17 22) : False :=
  UniversalCompass.BookGraph.exclusion (m := 17) G (by omega)

theorem r_b19_b24_le_87 (G : UniversalCompass.BookGraph 87 19 24) : False :=
  UniversalCompass.BookGraph.exclusion (m := 19) G (by omega)

theorem r_b21_b26_le_95 (G : UniversalCompass.BookGraph 95 21 26) : False :=
  UniversalCompass.BookGraph.exclusion (m := 21) G (by omega)

theorem r_b23_b28_le_103 (G : UniversalCompass.BookGraph 103 23 28) : False :=
  UniversalCompass.BookGraph.exclusion (m := 23) G (by omega)

theorem r_b25_b30_le_111 (G : UniversalCompass.BookGraph 111 25 30) : False :=
  UniversalCompass.BookGraph.exclusion (m := 25) G (by omega)

theorem r_b18_b23_le_83 (G : UniversalCompass.BookGraph 83 18 23) : False :=
  UniversalCompass.BookGraph.exclusion (m := 18) G (by omega)

#check r_b17_b22_le_79
#check r_b19_b24_le_87
#check r_b21_b26_le_95
#check r_b23_b28_le_103
#check r_b25_b30_le_111
#check r_b18_b23_le_83
#print axioms r_b17_b22_le_79
#print axioms r_b19_b24_le_87
#print axioms r_b21_b26_le_95
#print axioms r_b23_b28_le_103
#print axioms r_b25_b30_le_111
#print axioms r_b18_b23_le_83
