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
# Book Ramsey upper bounds at orders 39, 47, 63 and 71

Write p = 2m + 4. The bordered sign matrix B satisfies B² = (4m+20)I − 4K.
The rows of K that vanish give a lower bound for the multiplicity of the two
opposite square roots. The trace and the second moment give an upper bound.
These bounds exclude degrees below p−1 and restrict the number 2k of vertices
of degree p−1.

For k = 0 the row sums of K are two. Cyclotomic norms pair the eigenvalues
of B except possibly at ±8. For k = 1 the commutation relation and parity in
red neighbourhoods give a contradiction. For k = 2 the two smaller orders
require a count of the low vertices seen from each zero row. At the two
larger orders an odd polynomial of degree seven excludes k = 2 and k = 3.
-/
open Finset
open UniversalCompass
namespace UniversalCompass.BookGraph.SignedSpectrum

set_option maxHeartbeats 800000

-- Positivity on each interval follows by expressing a scaled polynomial
-- in the nonnegative products of the distances from the two endpoints.
set_option maxHeartbeats 3000000 in
private lemma estimate (s y k M : ℝ) (sp : 0 ≤ s) (yp : 0 ≤ y)
    (data : s^2 = 72 ∧ M = 2240 ∨ s^2 = 80 ∧ M = 896)
    (xl : s^2-40 ≤ y^2) (xu : y^2 ≤ s^2+32) (hk : 4*k = s^2-y^2) :
    (y*(664+28*k)-M)*(s+y)^2 ≤ 64000*(y+2*s) ∧
    64000*(y+2*s) ≤ (y*(664+28*k)+M)*(s+y)^2 := by
  rcases data with ⟨ss,me⟩|⟨ss,me⟩
  · have sl : 848/100 ≤ s := by nlinarith
    have su : s ≤ 849/100 := by nlinarith
    have yl : 0 ≤ 100*y-565 := by nlinarith
    have yu : 0 ≤ 1020-100*y := by nlinarith
    have ka : 664+7*72-7*y^2 = 664+28*k := by linarith
    have kp : 0 ≤ y*(664+28*k)-2240 := by
      have : -8 ≤ k := by linarith
      nlinarith only [yl,this,mul_nonneg yl (show 0 ≤ k+8 by linarith)]
    have up : 0 ≤ (y*(664+7*72-7*y^2)+2240)*(848/100+y)^2 - 64000*(y+2*(849/100)) := by
      have eq : 195010045343750000000000 * ((y*(664+7*72-7*y^2)+2240)*(848/100+y)^2 - 64000*(y+2*(849/100))) =
          644134711956125*(1020-100*y)^5 +
          14571618639675500*(100*y-565)^1*(1020-100*y)^4 +
          51420793904948000*(100*y-565)^2*(1020-100*y)^3 +
          69267826516720000*(100*y-565)^3*(1020-100*y)^2 +
          37982702448288000*(100*y-565)^4*(1020-100*y)^1 +
          6071678877056000*(100*y-565)^5 := by ring
      exact nonneg_of_mul_nonneg_right (by rw [eq]; positivity) (by norm_num : (0 : ℝ) < 195010045343750000000000)
    have down : 0 ≤ 64000*(y+2*(848/100)) - (y*(664+7*72-7*y^2)-2240)*(849/100+y)^2 := by
      have eq : 195010045343750000000000 * (64000*(y+2*(848/100)) - (y*(664+7*72-7*y^2)-2240)*(849/100+y)^2) =
          8278940135735500*(1020-100*y)^5 +
          35795055125630500*(100*y-565)^1*(1020-100*y)^4 +
          61747508358739875*(100*y-565)^2*(1020-100*y)^3 +
          57271885491467500*(100*y-565)^3*(1020-100*y)^2 +
          32443735630698000*(100*y-565)^4*(1020-100*y)^1 +
          9539750539816000*(100*y-565)^5 := by ring
      exact nonneg_of_mul_nonneg_right (by rw [eq]; positivity) (by norm_num : (0 : ℝ) < 195010045343750000000000)
    rw [ka] at up down
    rw [me]
    constructor
    · have h := mul_le_mul_of_nonneg_left (show (s+y)^2 ≤ (849/100+y)^2 by nlinarith) kp
      linarith only [h,down,sl]
    have h := mul_le_mul_of_nonneg_left (show (848/100+y)^2 ≤ (s+y)^2 by nlinarith)
      (show 0 ≤ y*(664+28*k)+2240 by linarith only [kp])
    linarith only [h,up,su]
  · have sl : 894/100 ≤ s := by nlinarith
    have su : s ≤ 895/100 := by nlinarith
    have yl : 0 ≤ 100*y-632 := by nlinarith
    have yu : 0 ≤ 1059-100*y := by nlinarith
    have ka : 664+7*80-7*y^2 = 664+28*k := by linarith
    have kp : 0 ≤ y*(664+28*k)-896 := by
      have : -8 ≤ k := by linarith
      nlinarith only [yl,this,mul_nonneg yl (show 0 ≤ k+8 by linarith)]
    have up : 0 ≤ (y*(664+7*80-7*y^2)+896)*(894/100+y)^2 - 64000*(y+2*(895/100)) := by
      have eq : 141951300309070000000000 * ((y*(664+7*80-7*y^2)+896)*(894/100+y)^2 - 64000*(y+2*(895/100))) =
          484694994151424*(1059-100*y)^5 +
          12466996987377408*(100*y-632)^1*(1059-100*y)^4 +
          42781133051889568*(100*y-632)^2*(1059-100*y)^3 +
          54265600153639756*(100*y-632)^3*(1059-100*y)^2 +
          26480879648512044*(100*y-632)^4*(1059-100*y)^1 +
          2914744643319523*(100*y-632)^5 := by ring
      exact nonneg_of_mul_nonneg_right (by rw [eq]; positivity) (by norm_num : (0 : ℝ) < 141951300309070000000000)
    have down : 0 ≤ 64000*(y+2*(894/100)) - (y*(664+7*80-7*y^2)-896)*(895/100+y)^2 := by
      have eq : 141951300309070000000000 * (64000*(y+2*(894/100)) - (y*(664+7*80-7*y^2)-896)*(895/100+y)^2) =
          3660005663880704*(1059-100*y)^5 +
          10582494134519360*(100*y-632)^1*(1059-100*y)^4 +
          8302541590352920*(100*y-632)^2*(1059-100*y)^3 +
          2139214019581325*(100*y-632)^3*(1059-100*y)^2 +
          4552651382728460*(100*y-632)^4*(1059-100*y)^1 +
          3892856393077748*(100*y-632)^5 := by ring
      exact nonneg_of_mul_nonneg_right (by rw [eq]; positivity) (by norm_num : (0 : ℝ) < 141951300309070000000000)
    rw [ka] at up down
    rw [me]
    constructor
    · have h := mul_le_mul_of_nonneg_left (show (s+y)^2 ≤ (895/100+y)^2 by nlinarith) kp
      linarith only [h,down,sl]
    have h := mul_le_mul_of_nonneg_left (show (894/100+y)^2 ≤ (s+y)^2 by nlinarith)
      (show 0 ≤ y*(664+28*k)+896 by linarith only [kp])
    linarith only [h,up,su]

private lemma signError (s x k M : ℝ) (sp : 0 ≤ s)
    (data : s^2 = 72 ∧ M = 2240 ∨ s^2 = 80 ∧ M = 896)
    (xl : s^2-40 ≤ x^2) (xu : x^2 ≤ s^2+32) (hk : 4*k = s^2 - x^2) :
    let e := s^3 * (if 0 ≤ x then 1 else -1) - s^2*x - 2*x*k;
    -M*k^2 ≤ 8000*e - 664*(x*k^2) - 28*(x*k^2*k) ∧
    8000*e - 664*(x*k^2) - 28*(x*k^2*k) ≤ M*k^2 := by
  have approx (y : ℝ) (yp : 0 ≤ y) (eq : 4*k = s^2 - y^2) :
      (y*(664+28*k)-M)*k^2 ≤ 8000*(s^3-s^2*y-2*y*k) ∧
      8000*(s^3-s^2*y-2*y*k) ≤ (y*(664+28*k)+M)*k^2 := by
    obtain ⟨a,b⟩ := estimate s y k M sp yp data (by linarith) (by linarith) eq
    have d : 8000*(s^3-s^2*y-2*y*k) = 4000*(s-y)^2*(y+2*s) := by
      linear_combination -4000*y*eq
    have q : 16*k^2 = (s-y)^2*(s+y)^2 := by
      linear_combination (4*k+s^2-y^2)*eq
    rw [d]
    constructor
    · linear_combination ((y*(664+28*k)-M)*q + mul_le_mul_of_nonneg_left a (sq_nonneg (s-y)))/16
    linear_combination (mul_le_mul_of_nonneg_left b (sq_nonneg (s-y)) - (y*(664+28*k)+M)*q)/16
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
    (B K : Matrix ι ι ℝ) (s M : ℝ) (sp : 0 ≤ s)
    (data : s^2 = 72 ∧ M = 2240 ∨ s^2 = 80 ∧ M = 896)
    (sym : B.IsHermitian) (sq : ∀ i j, (B*B) i j = (if i = j then s^2 else 0) - 4*K i j)
    (off : ∀ i j, i ≠ j → 0 ≤ K i j)
    (lo : ∀ i, s^2-40 ≤ s^2 - 4*(∑ j, K i j))
    (hi : ∀ i, s^2 + 4*((∑ j, K i j)-2*K i i) ≤ s^2+32)
    (even : Even (Fintype.card ι)) :
    ∃ n : ℤ, let e := s^3*(2*(n : ℝ)) - s^2*B.trace - 2*(B*K).trace;
             -M*(K*K).trace ≤ 8000*e - 664*(B*(K*K)).trace - 28*(K*K*B*K).trace ∧
             8000*e - 664*(B*(K*K)).trace - 28*(K*K*B*K).trace ≤ M*(K*K).trace := by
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
  have range (j) : s^2-40 ≤ l j ^ 2 ∧ l j ^ 2 ≤ s^2+32 := by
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
  have err (j) := signError s (l j) (k j) M sp data (range j).1 (range j).2 (by unfold k; ring)
  have p := sum_le_sum (s := univ) (fun j _ => (err j).1)
  have q := sum_le_sum (s := univ) (fun j _ => (err j).2)
  simp only [sum_sub_distrib,mul_assoc (2 : ℝ),← mul_sum] at p q
  exact ⟨p,q⟩

private lemma intSpectrum {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B K : ι → ι → ℤ) (S M : ℤ) (data : S = 72 ∧ M = 2240 ∨ S = 80 ∧ M = 896)
    (sym : ∀ i j, B i j = B j i) (ks : ∀ i j, K i j = K j i)
    (sq : ∀ i j, ∑ k, B i k * B k j = (if i = j then S else 0) - 4*K i j)
    (nn : ∀ i j, 0 ≤ K i j)
    (bounds : ∀ i, S-40 ≤ S - 4*(∑ j, K i j) ∧ S + 4*((∑ j, K i j)-2*K i i) ≤ S+32)
    (even : Even (Fintype.card ι)) (T R Q L H : ℤ)
    (t : ∑ i, B i i = T) (r : ∑ i, ∑ j, B i j*K i j = R)
    (q : ∑ i, ∑ j, K i j ^ 2 = Q)
    (l : ∑ i, (∑ j, ∑ k, K i j * B j k * K i k) = L)
    (high : ∑ i, ∑ j, ∑ r, ∑ t, K i j * K j r * B r t * K i t = H) :
    ∃ n : ℤ, let e := Real.sqrt S*(2*(n : ℝ))*S - (S*T+2*R : ℤ);
      -(M : ℝ)*(Q : ℝ) ≤ 8000*e - 664*(L : ℝ) - 28*(H : ℝ) ∧ 8000*e - 664*(L : ℝ) - 28*(H : ℝ) ≤ (M : ℝ)*(Q : ℝ) := by
  let s := Real.sqrt S
  have sp : 0 ≤ s := Real.sqrt_nonneg _
  have ss : s^2 = (S : ℝ) := Real.sq_sqrt (by exact_mod_cast (show 0 ≤ S by omega))
  have data' : s^2 = 72 ∧ (M : ℝ) = 2240 ∨ s^2 = 80 ∧ (M : ℝ) = 896 := by
    rw [ss]; exact_mod_cast data
  let A : Matrix ι ι ℝ := Matrix.of fun i j => B i j
  let D : Matrix ι ι ℝ := Matrix.of fun i j => K i j
  have h : A.IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply,A,sym j i]
  have eq (i j) : (A*A) i j = (if i = j then s^2 else 0) - 4*D i j := by
    simp only [Matrix.mul_apply,A,D,Matrix.of_apply,ss]
    by_cases a : i = j <;> have v := sq i j <;> simp only [a,↓reduceIte] at v ⊢ <;> exact_mod_cast v
  have lo (i) : s^2-40 ≤ s^2 - 4*(∑ j, D i j) := by
    simp only [D,Matrix.of_apply,ss]
    exact_mod_cast (bounds i).1
  have hi (i) : s^2 + 4*((∑ j, D i j)-2*D i i) ≤ s^2+32 := by
    simp only [D,Matrix.of_apply,ss]
    exact_mod_cast (bounds i).2
  obtain ⟨n,e⟩ := spectralBound A D s M sp data' h eq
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

-- The subspace with square S has trace zero. Restrict its shifted
-- operator to the rows and columns outside the clean set.
private lemma compress (A : Matrix ι ι ℤ) (C : Finset ι) (S : ℤ)
    (size : S = (Fintype.card ι : ℤ)+8) (hs : 0 < S) (irr : Irrational (Real.sqrt S))
    (h : (A.map (Int.castRingHom ℝ)).IsHermitian)
    (sq : ∀ i ∈ C, ∀ j, (A*A) i j = if i = j then S else 0)
    (row : ∀ i ∈ C, ∀ j, A i j ^ 2 = if i = j then 9 else 1)
    (diag : ∀ i ∈ C, A i i = 3) (lt : (A*A).trace < S*(Fintype.card ι : ℤ)) :
    ∃ d : ℤ, Even d ∧ 132*A.trace + (9*S+484)*d < 9*(A*A).trace + 484*(Fintype.card ι : ℤ) ∧
      216*A.trace + (16*S+729)*d ≤ 16*(A*A).trace + 729*(Fintype.card ι : ℤ) ∧
      0 ≤ (S+16)*d + (C.card : ℤ)^2 - (2*S+32)*C.card := by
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
  let f := fun k => if l k ^ 2 = (S : ℝ) then l k + 4 else 0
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
  have fl : ∑ k, f k^2 = ((S : ℝ)+16)*d := by
    simp only [f,ite_pow,show (0 : ℝ)^2 = 0 by norm_num]
    rw [moments (fun x => (x+4)^2)]
    dsimp [d]; push_cast; linear_combination 2*(P.card : ℝ)*ss
  have outside : ∃ k, l k^2 ≠ (S : ℝ) := by
    by_contra! e
    simp only [e,sum_const,card_univ,nsmul_eq_mul] at sumSq
    have q : ((A*A).trace : ℝ) < (S : ℝ)*Fintype.card ι := by exact_mod_cast lt
    linarith
  obtain ⟨j,hj⟩ := outside
  have nz : 3*l j-22 ≠ 0 := by
    intro eq
    have rt := Matrix.mem_spectrum_iff_isRoot_charpoly.mp (h.eigenvalues_mem_spectrum_real j)
    rw [Matrix.charpoly_map,Polynomial.IsRoot.def,Polynomial.eval_map] at rt
    have val : h.eigenvalues j = algebraMap ℚ ℝ (22/3) := by
      change l j = _
      norm_num
      linarith
    have int : IsIntegral ℤ (22/3 : ℚ) := by
      refine ⟨A.charpoly,A.charpoly_monic,?_⟩
      apply (algebraMap ℚ ℝ).injective
      rw [← Polynomial.aeval_def,← Polynomial.aeval_algebraMap_apply,← val,Polynomial.aeval_def,map_zero]
      exact rt
    obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral int
    have ha' : 3*a = 22 := by
      exact_mod_cast (show 3*(a : ℚ) = 22 by norm_num at ha; linarith)
    omega
  have out : (∑ k, if l k^2 = (S : ℝ) then (3*l k-22)^2 else 0) <
      ∑ k, (9*l k^2-132*l k+484) := by
    apply sum_lt_sum
    · intro k _
      split <;> nlinarith [sq_nonneg (3*l k-22)]
    refine ⟨j,mem_univ _,?_⟩
    rw [if_neg hj]
    nlinarith [sq_pos_of_ne_zero nz]
  rw [moments (fun x => (3*x-22)^2)] at out
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sumSq,sumL,sum_const,card_univ,nsmul_eq_mul] at out
  refine ⟨d,⟨P.card,by simp [d,two_mul]⟩,?_,?_,?_⟩
  · have u : 132*(A.trace : ℝ) + (9*(S : ℝ)+484)*d <
        9*((A*A).trace : ℝ) + 484*(Fintype.card ι : ℝ) := by
      dsimp [d]; push_cast; linear_combination out - 18*(P.card : ℝ)*ss
    exact_mod_cast u
  · have near := sum_le_sum (s := univ) (fun k _ =>
      show (if l k^2 = (S : ℝ) then (4*l k-27)^2 else 0) ≤ 16*l k^2-216*l k+729 by
        split <;> nlinarith [sq_nonneg (4*l k-27)])
    rw [moments (fun x => (4*x-27)^2)] at near
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sumSq,sumL,sum_const,card_univ,nsmul_eq_mul] at near
    have u : 216*(A.trace : ℝ) + (16*(S : ℝ)+729)*d ≤
        16*((A*A).trace : ℝ) + 729*(Fintype.card ι : ℝ) := by
      dsimp [d]; push_cast; linear_combination near - 32*(P.card : ℝ)*ss
    exact_mod_cast u
  let F := fun i j => ∑ k, U i k*f k*U j k
  have sym (i j) : F i j = F j i := sum_congr rfl fun k _ => by ring
  have value (i) (hi : i ∈ C) (j) :
      F i j ^ 2 = (1 : ℝ) + (if i = j then 48 else 0) := by
    have e (k) : U i k * f k = U i k * l k + 4*U i k := by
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
    simp only [F,e,add_mul,mul_assoc (4 : ℝ),sum_add_distrib,rep,← mul_sum,ort]
    by_cases z : i = j
    · subst j; norm_num [B,diag i hi]
    simp [B,z,← Int.cast_pow,row i hi]
  have rc : ∑ i ∈ C, ∑ j, F i j^2 = (C.card : ℝ)*(Fintype.card ι + 48 : ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi
    simp [value i hi,sum_add_distrib]
  have cc : ∑ i ∈ C, ∑ j ∈ C, F i j^2 = (C.card : ℝ)*(C.card + 48 : ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi
    simp [value i hi,sum_add_distrib,hi]
  have z : ∑ i ∈ C, ∑ j ∈ Cᶜ, F i j^2 ≤ ∑ j ∈ Cᶜ, ∑ i, F j i^2 := by
    rw [sum_comm]
    apply sum_le_sum
    intro j _
    simp_rw [sym _ j]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have full : ∑ i, ∑ j, F i j^2 = ((S : ℝ)+16)*d := (frobenius U col f).trans fl
  have u := sum_add_sum_compl C (fun i => ∑ j, F i j^2)
  have v := sum_congr (s₁ := C) rfl (fun i _ => sum_add_sum_compl C (fun j => F i j^2))
  rw [sum_add_distrib] at v
  have bound : 0 ≤ ((S : ℝ)+16)*d + (C.card : ℝ)^2 -
      (2*(Fintype.card ι : ℝ)+48)*C.card := by linarith only [rc,cc,z,full,u,v]
  rw [size]; exact_mod_cast (show 0 ≤ ((Fintype.card ι : ℝ)+8+16)*d + (C.card : ℝ)^2 -
      (2*((Fintype.card ι : ℝ)+8)+32)*C.card by rw [size] at bound; push_cast at bound; linarith only [bound])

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

private lemma compression (size : m = 7 ∨ m = 9 ∨ m = 13 ∨ m = 15) :
    ∃ d : ℤ, Even d ∧ 132*(3*vN + 2*G.T p - 1) + (9*(vN+9)+484)*d <
      (vN+1)*(9*(vN+9)+484) - 36*(2-G.Q p-3*G.T p) ∧
      216*(3*vN + 2*G.T p - 1) + (16*(vN+9)+729)*d ≤
      (vN+1)*(16*(vN+9)+729) - 64*(2-G.Q p-3*G.T p) ∧
      0 ≤ (vN+25)*d + G.sc^2 - (2*vN+50)*G.sc := by
  let A := Matrix.of G.B
  let C := G.clean.image (some : V → Option V)
  have sizeA : vN+9 = (Fintype.card (Option V) : ℤ)+8 := by simp; ring
  have irr : Irrational (Real.sqrt (↑(vN+9) : ℝ)) := by
    rw [irrational_sqrt_intCast_iff_of_nonneg (by omega)]
    rintro ⟨a,ha⟩
    rcases size with h|h|h|h <;> rw [h] at ha <;> norm_num at ha
    · rcases le_or_gt a (-7) with l|l <;> rcases le_or_gt a 6 with b|b <;>
        nlinarith [show -6 ≤ a ∨ a ≤ -7 by omega,show a ≤ 6 ∨ 7 ≤ a by omega]
    · rcases le_or_gt a (-8) with l|l <;> rcases le_or_gt a 7 with b|b <;>
        nlinarith [show -7 ≤ a ∨ a ≤ -8 by omega,show a ≤ 7 ∨ 8 ≤ a by omega]
    all_goals rcases le_or_gt a (-9) with l|l <;> rcases le_or_gt a 8 with b|b <;>
      nlinarith [show -8 ≤ a ∨ a ≤ -9 by omega,show a ≤ 8 ∨ 9 ≤ a by omega]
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
  have lt : (A*A).trace < (vN+9)*(Fintype.card (Option V) : ℤ) := by
    have r : 2*G.T p + G.Q p ≤ 0 := by
      rw [T,Q,mul_sum,← sum_add_distrib]
      exact sum_nonpos fun j _ => by have := G.offsetRange j; nlinarith
    have q : 0 ≤ G.Q p := sum_nonneg fun j _ => sq_nonneg _
    rw [t2]
    nlinarith only [r,q,congrArg ((vN+9)*·) sizeA]
  obtain ⟨d,ev,u,w,v⟩ := compress A C (vN+9) sizeA (by omega) irr sym sq row diag lt
  have c : (C.card : ℤ) = G.sc := by
    simp [C,sc,card_image_of_injective _ (Option.some_injective _)]
  rw [t,t2] at u w
  rw [c] at v
  exact ⟨d,ev,by linarith only [u,sizeA],by linarith only [w,sizeA],by linarith only [v]⟩

private lemma twoDegrees (size : m = 7 ∨ m = 9 ∨ m = 13 ∨ m = 15) (i : V) :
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
  obtain ⟨d,_,a,_,b⟩ := G.compression size
  have c := G.scMax
  rcases size with h|h|h|h <;> have hm : (m : ℤ) = _ := congrArg (Nat.cast : ℕ → ℤ) h <;>
    norm_num at hm <;> rw [hm] at lb w t r a b c <;>
    nlinarith only [w,t,r,a,b,c,lb,mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr lb)]

private def y (i : V) : ℤ := -G.x p i
private def z (i : V) := G.w i / 2
private def ell := ∑ i, G.y i * G.z i
private def ee := ∑ i, G.y i * (-G.R p i)
private def Z (i : V) := ∑ j, G.A i j * G.z j
private def zz := ∑ i, G.z i ^ 2

private structure Profile (G : BookGraph (4*m+11) m (m+5)) (k : ℤ) : Prop where
  size : m = 7 ∨ m = 9 ∨ m = 13 ∨ m = 15
  total : G.T p = -2*k

private lemma hasProfile (size : m = 7 ∨ m = 9 ∨ m = 13 ∨ m = 15) : ∃ k, Profile G k := by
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

private lemma ellEven : Even G.ell := by
  obtain ⟨d,hd⟩ := even_sym (fun i j => G.y i*(G.A i j*G.y j))
    (fun i j => by rw [G.symm]; ring) (fun i => by simp [G.loopless])
  simp only [← mul_sum,C.ay,mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib,
    ← sum_mul,C.sy] at hd
  refine ⟨d-k*(k-1),?_⟩
  unfold ell; linarith only [hd]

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
    (test : ∀ d : ℤ, Even d → 132*(3*vN-4*k-1)+(9*(vN+9)+484)*d <
        (vN+1)*(9*(vN+9)+484)-36*(2+4*k) →
      216*(3*vN-4*k-1)+(16*(vN+9)+729)*d ≤ (vN+1)*(16*(vN+9)+729)-64*(2+4*k) →
      (vN+25)*d+c^2-(2*vN+50)*c < 0) : G.sc < c := by
  obtain ⟨d,ev,a,f,b⟩ := G.compression C.size
  rw [C.total,C.q] at a f
  have t := test d ev (by linarith only [a]) (by linarith only [f])
  by_contra! h
  have u := G.scMax
  nlinarith only [b,t,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr u),
    mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ vN+50-c by omega)]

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

private def moment := ∑ i, ∑ j, G.B i j*G.K i j
private def normK := ∑ i, ∑ j, G.K i j^2
private def energy := ∑ i, ∑ j, ∑ r, G.K i j*G.B j r*G.K i r
private def higher := ∑ i, ∑ j, ∑ r, ∑ t, G.K i j * G.K j r * G.B r t * G.K i t
private def rows := ∑ i, (∑ j, G.K i j)^2
private def level : Option V → ℤ
  | none => 2
  | some i => G.y i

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

namespace Profile
variable {G : BookGraph (4*m+11) m (m+5)} {k : ℤ} (C : Profile G k)
include C

private lemma rangeK (hk : k = 2 ∨ k = 3) (i) :
    vN+9-40 ≤ vN+9 - 4*(∑ j, G.K i j) ∧ vN+9 + 4*((∑ j, G.K i j)-2*G.K i i) ≤ vN+9+32 := by
  cases i with
  | none => rw [C.base,show G.K none none = 2 by rfl]; omega
  | some i =>
    rw [C.rowK,C.entries,if_pos rfl,G.ed,C.wz]
    have := C.zr i
    have := C.yr i
    omega

private lemma y2 (i) : G.y i ^ 2 = G.y i := by rcases C.yr i with h|h <;> simp [h]

private lemma rowMoment :
    -(2*vN-8*k)+8*k-2 ≤ G.moment ∧ G.moment ≤ 2*vN-2 := by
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
  have b : -G.W ≤ ∑ i, ∑ j, r i j := by
    simp only [W,BookGraph.w,← sum_neg_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
      rcases G.zero_one i j with u|u <;> simp [r,u,neg_le_self (G.E_nonneg i j)]
  have c : ∑ i, ∑ j, r i j ≤ G.W := sum_le_sum fun i _ => sum_le_sum fun j _ => by
    rcases G.zero_one i j with u|u <;> simp [r,u,neg_le_self (G.E_nonneg i j)]
  rw [C.w] at b c
  omega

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

-- If the c-th row of K vanishes then KB e_c = 0. On its support each row
-- of K therefore balances the two signs in the c-th column of B.
private lemma balance (hk : k = 2 ∨ k = 3) (i j : V) :
    2*G.E i j ≤ G.w i + (2*k-1)*G.y i := by
  have pos : 0 < G.clean.card := by have := C.mass; unfold sc at this; omega
  obtain ⟨c,hc⟩ := card_pos.mp pos
  have eq := G.commuteK (some i) (some c)
  have zero (r) : G.K r (some c) = 0 := (G.symK _ _).trans (G.zeroK hc r)
  have ec : G.E i c = 0 := by
    have e := zero (some i)
    rw [C.entries] at e
    have := C.yr i
    have := G.E_nonneg i c
    split at e <;> omega
  simp only [zero,mul_zero,sum_const_zero] at eq
  rw [Fintype.sum_option] at eq
  have pt (r : V) : G.K (some i) (some r)*G.B (some r) (some c) =
      G.E i r*(2*G.A r c-1) + (if i = r then 2*G.y i*(2*G.A i c-1) else 0) := by
    rw [C.entries]
    by_cases h : r = c
    · subst r
      by_cases z : i = c
      · subst i; simp [ec,y,(mem_filter.mp hc).2.1]
      simp [z,ec]
    simp only [B,if_neg h,add_zero]
    split <;> subst_vars <;> ring
  simp only [pt,sum_add_distrib,sum_ite_eq,mem_univ,if_true] at eq
  change G.y i * 1 + _ = 0 at eq
  have small : G.y i*(4*G.A i c-1) ≤ (2*k-1)*G.y i ∧
      -(G.y i*(4*G.A i c-1)) ≤ (2*k-1)*G.y i := by
    have a := single_le_sum (f := fun j => G.A c j*G.y j)
      (s := univ) (fun j _ => mul_nonneg (G.a0 c j) (by have := C.yr j; omega)) (mem_univ i)
    rw [C.ay,G.symm c i,show G.z c = 0 by simp [z,(mem_filter.mp hc).2.2]] at a
    rcases C.yr i with f|f <;> rcases G.zero_one i c with g|g <;> rw [f,g] at a ⊢ <;> omega
  have a (b : ℤ) (hb : b = 1 ∨ b = -1) (hj : 2*G.A j c-1 = b) :
      2*G.E i j ≤ G.w i + (2*k-1)*G.y i := by
    have t := single_le_sum (s := univ) (f := fun r => G.E i r + b*(G.E i r*(2*G.A r c-1)))
      (fun r _ => by
        have := G.E_nonneg i r
        rcases G.zero_one r c with u|u <;> rcases hb with q|q <;> rw [q,u] <;> linarith)
      (mem_univ j)
    rw [sum_add_distrib,← mul_sum,hj] at t
    unfold BookGraph.w
    rcases hb with q|q <;> rw [q] at t <;> linarith only [eq,t,small.1,small.2]
  exact a _ (by rcases G.zero_one j c with e|e <;> omega) rfl

private lemma normBound (hk : k = 2 ∨ k = 3) :
    2*G.normK ≤ 8+24*k + 4*G.zz+4*G.ell+2*k+(2*k-1)*(2*G.ell+2*k) := by
  have pt (i) : 2*∑ j, G.E i j ^ 2 ≤ 4*G.z i^2 + 4*(G.y i*G.z i) + G.y i +
      (2*k-1)*(2*(G.y i*G.z i)+G.y i) := by
    have t := sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_right
      (C.balance hk i j) (G.E_nonneg i j))
    simp only [mul_assoc,← mul_sum,← pow_two] at t
    change 2*∑ j, G.E i j ^ 2 ≤ (G.w i + _)*G.w i at t
    rw [C.wz] at t
    linear_combination t + 2*k*C.y2 i
  have b := sum_le_sum (s := univ) (fun i _ => pt i)
  rw [normK,Fintype.sum_option,C.sqBase]
  simp only [C.sqRow,sum_add_distrib,← mul_sum,C.sy] at b ⊢
  unfold zz ell; linarith only [b]

end Profile

namespace Profile
variable {G : BookGraph (4*m+11) m (m+5)} {k : ℤ} (C : Profile G k)
include C

private lemma higherBounds (hk : k = 2 ∨ k = 3) :
    -10*G.rows ≤ G.higher ∧ G.higher ≤ 30*G.rows := by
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
  have cap : (∑ i, ∑ j, ∑ r, ∑ t, G.K i j * G.K j r * G.K i t) ≤ 10*G.rows := by
    rw [rows,mul_sum]
    apply sum_le_sum
    intro i _
    simp only [← mul_sum,← sum_mul]
    rw [pow_two,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => C.kn _ _)
    rw [mul_sum]
    exact sum_le_sum fun j _ => by
      have := (C.rangeK hk j).1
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

private lemma errorBounds (hm : m = 13 ∨ m = 15) (hk : k = 2 ∨ k = 3) :
    (if m = 15 ∧ k = 3 then -2056000 else -2400000) ≤
      16000*G.moment + 664*G.energy + 28*G.higher - (if m = 13 then 2240 else 896)*G.normK ∧
    16000*G.moment + 664*G.energy + 28*G.higher + (if m = 13 then 2240 else 896)*G.normK ≤
      (if m = 13 ∧ k = 2 then 3760000 else 4480000) := by
  have u := C.normBound hk
  have minQ := C.normMin
  rw [C.w] at minQ
  have high := C.higherBounds hk
  rw [C.rowSquares] at high
  have r := C.rowMoment
  have a := C.second
  have b := C.er.1
  have e := C.energyBounds
  rw [C.rowSquares] at e
  have low := C.mass.1
  have hi : G.ell ≤ 2*k*k := by
    rw [← C.sy]
    unfold ell
    rw [sum_mul]
    exact sum_le_sum fun i _ => by
      have := C.zr i
      rcases C.yr i with z|z <;> rw [z] at this ⊢ <;> linarith

  rcases hm with h|h <;> rcases hk with f|f <;>
    subst m <;> subst k <;> norm_num at u r a e hi minQ high ⊢ <;>
    constructor <;> linarith only [u,r.1,r.2,a,b,e.1,e.2,low,hi,minQ,high.1,high.2]

private lemma large (hm : m = 13 ∨ m = 15) (hk : k = 2 ∨ k = 3) : False := by
  have even : Even (Fintype.card (Option V)) := by
    rw [Fintype.card_option,Fintype.card_fin]; exact ⟨2*m+6,by omega⟩
  have t := G.traceB
  rw [C.total] at t
  obtain ⟨n,l,u⟩ := intSpectrum G.B G.K (vN+9) (if m = 13 then 2240 else 896)
    (by split <;> omega) G.symB G.symK G.squareB C.kn (C.rangeK hk) even _ G.moment G.normK
    G.energy G.higher t rfl rfl rfl rfl
  obtain ⟨a,b⟩ := C.errorBounds hm hk
  let s := Real.sqrt (↑(vN+9) : ℝ)
  have ss : s^2 = (↑(vN+9) : ℝ) := Real.sq_sqrt (by exact_mod_cast (show 0 ≤ vN+9 by omega))
  have sp : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < vN+9 by omega))
  change _ ≤ 8000*(s * _ * _ - _) - _ - _ at l
  change 8000*(s * _ * _ - _) - _ - _ ≤ _ at u
  have ar := Int.cast_le (R := ℝ) |>.mpr a
  have br := Int.cast_le (R := ℝ) |>.mpr b
  rcases hm with h|h
  · have hl : 8485/1000 ≤ s := by norm_num [h] at ss; nlinarith only [sp,ss]
    have hu : s ≤ 8486/1000 := by norm_num [h] at ss; nlinarith only [sp,ss]
    rcases hk with f|f <;> norm_num [h,f] at ar br l u <;> rcases le_or_gt n 10 with e|e
    all_goals
      first
      | have d : (n : ℝ) ≤ 10 := by exact_mod_cast e
        linarith only [mul_le_mul_of_nonneg_left d sp.le,hu,l,ar]
      | have d : (11 : ℝ) ≤ n := by exact_mod_cast (show 11 ≤ n by omega)
        linarith only [mul_le_mul_of_nonneg_left d sp.le,hl,u,br]
  have hl : 89442/10000 ≤ s := by norm_num [h] at ss; nlinarith only [sp,ss]
  have hu : s ≤ 89443/10000 := by norm_num [h] at ss; nlinarith only [sp,ss]
  rcases hk with f|f <;> norm_num [h,f] at ar br l u <;> rcases le_or_gt n 11 with e|e
  all_goals
    first
    | have d : (n : ℝ) ≤ 11 := by exact_mod_cast e
      linarith only [mul_le_mul_of_nonneg_left d sp.le,hu,l,ar]
    | have d : (12 : ℝ) ≤ n := by exact_mod_cast (show 12 ≤ n by omega)
      linarith only [mul_le_mul_of_nonneg_left d sp.le,hl,u,br]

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

private def prim (t q : ℕ) : ℕ := ((primitiveNorms t 144)[144-q]?.getD (0,0)).2
private def factor (t q : ℕ) := if q ≤ 2 then prim t q else prim t q ^ 2

private def partialProd (t q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => partialProd t q n * (if n+1 ∣ q then factor t (n+1) else 1)

private def testNorm (t q : ℕ) : Bool :=
  let v := prim t q
  (decide (0 < v)) && (decide ((powerSum t q).1 = (partialProd t q q : ℤ)+2)) &&
    (!(v.sqrt*v.sqrt == v) || ((t == 14 && q == 2) || (t == 18 && q == 1)))

set_option maxHeartbeats 16000000 in
private lemma arithmetic :
    (List.range 144).all (fun n => testNorm 12 (n+1)) ∧
    (List.range 144).all (fun n => testNorm 14 (n+1)) ∧
    (List.range 144).all (fun n => testNorm 18 (n+1)) ∧
    (List.range 144).all (fun n => testNorm 20 (n+1)) := by
  decide +kernel

private lemma table {t q : ℕ} (ht : t = 12 ∨ t = 14 ∨ t = 18 ∨ t = 20) (hq : 0 < q) (hb : q ≤ 144) :
    0 < factor t q ∧ (powerSum t q).1 = (partialProd t q q : ℤ)+2 ∧
      (IsSquare (prim t q) → (t = 14 ∧ q = 2) ∨ (t = 18 ∧ q = 1)) := by
  have a : (List.range 144).all (fun n => testNorm t (n+1)) := by
    rcases ht with e|e|e|e <;> subst t
    · exact arithmetic.1
    · exact arithmetic.2.1
    · exact arithmetic.2.2.1
    exact arithmetic.2.2.2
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

private lemma full_eq {t q : ℕ} (ht : t = 12 ∨ t = 14 ∨ t = 18 ∨ t = 20) (hq : 0 < q) (hb : q ≤ 144) :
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

private lemma squareOrder {t q : ℕ} (ht : t = 12 ∨ t = 14 ∨ t = 18 ∨ t = 20) (hq : 0 < q) (hb : q ≤ 144)
    (z : L) (hz : IsPrimitiveRoot z q)
    (b : L) (hm : b ∈ ℚ⟮cosine z⟯) (sq : b^2 = (t : L) - cosine z) :
    (t = 14 ∧ q = 2) ∨ (t = 18 ∧ q = 1) := by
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

-- Traversing either of the two incidences multiplies the corresponding
-- complex amplitude by z. There are at most twice as many amplitudes as vertices.
private lemma orderBound (K : ι → ι → ℤ) (ks : ∀ i j, K i j = K j i)
    (nn : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j, K i j = 2)
    (bound : Fintype.card ι ≤ 72) (v : ι → ℂ) (nz : ∃ i, v i ≠ 0)
    (z : ℂ) (hz : z ≠ 0)
    (vec : ∀ i, ∑ j, (K i j : ℂ)*v j = (z+z⁻¹)*v i) :
    ∃ q, 0 < q ∧ q ≤ 144 ∧ IsPrimitiveRoot z q := by
  classical
  suffices ∃ d : ℕ, 0 < d ∧ d ≤ 144 ∧ z^d = 1 by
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
  have card : D.card < (range 145).card := by
    have h := card_union_le (univ.image fun i => f i (a i)) (univ.image fun i => f i (b i))
    have l := h.trans (add_le_add card_image_le card_image_le)
    rw [card_range]
    exact lt_of_le_of_lt l (by rw [card_univ]; omega)
  obtain ⟨j,hj,r,hr,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to card
    (f := fun n => z^n*x) (fun n _ => reach n)
  have rep (l u : ℕ) (hu : u ∈ range 145) (lt : l < u) (eq : z^l*x = z^u*x) :
      ∃ d : ℕ, 0 < d ∧ d ≤ 144 ∧ z^d = 1 := by
    rw [mem_range] at hu
    exact ⟨u-l,by omega,by omega,by rw [pow_sub₀ _ hz lt.le,← mul_right_cancel₀ nx eq,
      mul_inv_cancel₀ (pow_ne_zero _ hz)]⟩
  rcases ne.lt_or_gt with h|h
  · exact rep j r hr h e
  exact rep r j hj h e.symm

-- A non-paired square root would be in the real cyclotomic field.
private lemma exceptional {t q : ℕ} (ht : t = 12 ∨ t = 14 ∨ t = 18 ∨ t = 20) (hq : 0 < q) (hb : q ≤ 144)
    {z : ℂ} (hz : IsPrimitiveRoot z q) (x : ℝ)
    (link : (x : ℂ)^2 = 4*((t : ℂ)-(z+z⁻¹))) :
    (∃ F : Subfield ℝ, x^2 ∈ F ∧ x ∉ F) ∨ ((t = 14 ∨ t = 18) ∧ x^2 = 64) := by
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
    refine ⟨by omega,?_⟩
    rcases ex with ⟨e,q2⟩|⟨e,q1⟩
    · rw [q2] at hz
      rw [hz.eq_neg_one_of_two_right,e] at link
      exact_mod_cast (show (x : ℂ)^2 = 64 by norm_num at link; exact link)
    rw [q1] at hz
    have z1 : z = 1 := by simpa using hz.pow_eq_one
    rw [z1,e] at link
    exact_mod_cast (show (x : ℂ)^2 = 64 by norm_num at link; exact link)
  exact Or.inl ⟨F,sq,hx⟩

private lemma regularModes (A : Matrix ι ι ℤ) (K : ι → ι → ℤ)
    (h : (A.map (Int.castRingHom ℝ)).IsHermitian) (t : ℕ) (ht : t = 12 ∨ t = 14 ∨ t = 18 ∨ t = 20)
    (ks : ∀ i j, K i j = K j i) (nn : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j, K i j = 2)
    (bound : Fintype.card ι ≤ 72)
    (sq : ∀ i j, (A*A) i j = (if i = j then 4*(t : ℤ) else 0) - 4*K i j)
    (j : ι) :
    (∃ F : Subfield ℝ, h.eigenvalues j ^ 2 ∈ F ∧ h.eigenvalues j ∉ F) ∨
      ((t = 14 ∨ t = 18) ∧ h.eigenvalues j ^ 2 = 64) := by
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
    (h : (A.map (Int.castRingHom ℝ)).IsHermitian) (t : ℕ) (ht : t = 12 ∨ t = 14 ∨ t = 18 ∨ t = 20)
    (ks : ∀ i j, K i j = K j i) (nn : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j, K i j = 2)
    (bound : Fintype.card ι ≤ 72)
    (sq : ∀ i j, (A*A) i j = (if i = j then 4*(t : ℤ) else 0) - 4*K i j) :
    ∃ n : ℤ, A.trace = (if (t = 14 ∨ t = 18) then 8 else 0)*(2*n-Fintype.card ι) := by
  let c : ℝ := if (t = 14 ∨ t = 18) then 8 else 0
  have rule (j) :
      (h.eigenvalues j ≠ 0 ∧ #{i | h.eigenvalues j = h.eigenvalues i} =
        #{i | -h.eigenvalues j = h.eigenvalues i}) ∨
      (h.eigenvalues j ≠ 0 ∧ h.eigenvalues j ^ 2 = c^2) := by
    rcases regularModes A K h t ht ks nn row bound sq j with ⟨F,u,v⟩|⟨a,b⟩
    · exact Or.inl ⟨fun z => v (z.symm ▸ F.zero_mem),pairedCount A h F _ u v⟩
    exact Or.inr ⟨by intro z; rw [z] at b; norm_num at b,by norm_num [c,a,b]⟩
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

private theorem regular_impossible (size : m = 7 ∨ m = 9 ∨ m = 13 ∨ m = 15) (reg : ∀ i, G.deg i = p) : False := by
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
  rcases size with a|a|a|a <;> norm_num [a] at e <;> omega

end UniversalCompass.BookGraph

namespace UniversalCompass.BookGraph
variable {m : ℕ} (G : BookGraph (4*m+11) m (m+5))
local notation "V" => Fin (4*m+11)
local notation "p" => (2*(m : ℤ)+4)

private def lows := univ.filter fun i => G.y i = 1
private def r (i : V) := ∑ j ∈ G.lows, G.E i j
private def g (i : V) := ∑ j ∈ G.clean, G.A i j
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
private lemma eeEven : Even G.ee := by
  obtain ⟨n,e⟩ := even_sym (fun i j => G.y i*(G.E i j*G.y j))
    (fun i j => by rw [G.E_symm]; ring) (fun i => by simp [G.ed])
  simp only [← mul_sum,← C.onLow] at e
  exact ⟨n,by rw [← C.sumR,C.onLow]; simp only [r]; simpa only [mul_comm] using e⟩

private lemma normal {i} (h : i ∉ G.lows) : G.y i = 0 :=
  (C.yr i).resolve_right (mt G.low.mpr h)

-- With eight low vertices the lower degree moments nearly attain equality.
-- A vertex at the bottom of the induced degree range forces divisibility by three.
private lemma four (hm : m = 15) (hk : k = 4) : False := by
  subst k
  have cap := C.cap 29 (by rw [hm]; norm_num; rintro d ⟨r,hr⟩; omega)
  have w := C.tight
  rw [show (m : ℤ) = 15 by omega] at w
  have e := C.er.2
  have l := C.mass.2
  let f := fun v => G.z v*(4-G.z v)
  have eq : ∑ v ∈ G.lows, f v = ∑ v, G.y v*(G.z v*(4-G.z v)) := by
    rw [C.onLow]
    exact sum_congr rfl fun v _ => mul_comm _ _
  rw [← eq] at w
  obtain ⟨i,hi,zi⟩ : ∃ i ∈ G.lows, G.z i = 0 := by
    by_contra! h
    have a := sum_le_sum (s := G.lows) (fun v hv => show 4-G.z v ≤ f v by
      have := C.zr v
      have := G.low.mp hv
      have := h v hv
      unfold f
      nlinarith [show 1 ≤ G.z v by omega,show G.z v ≤ 4 by omega])
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,C.cardL,C.sumZ] at a
    omega
  have top (v) (hv : v ∈ G.lows) (zv : G.z v = 4) : G.A i v = 1 := by
    have ne : v ≠ i := by rintro rfl; omega
    have a := single_le_sum (s := G.lows) (f := fun u => 1-G.A v u-(if v = u then 1 else 0))
      (fun u _ => by
        split
        · subst u; simp [G.loopless]
        have := G.zero_one v u
        omega) hi
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,C.cardL,C.degL,sum_ite_eq,
      if_pos hv,if_neg ne,G.symm v i] at a
    have := G.zero_one i v
    omega
  have b (v) (hv : v ∈ G.lows) : 0 ≤ 4*G.A i v + f v - G.z v := by
    have lo := (C.zr v).1
    have up : G.z v ≤ 4 := by have := C.zr v; have := G.low.mp hv; omega
    have := G.a0 i v
    by_cases h : G.z v = 4
    · rw [top v hv h]; unfold f; rw [h]; decide
    unfold f
    nlinarith [show G.z v ≤ 3 by omega]
  have sum : ∑ v ∈ G.lows, (4*G.A i v + f v - G.z v) = 12+(∑ v ∈ G.lows, f v)-G.ell := by
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,C.degL,C.sumZ,zi]; ring
  have nn := sum_nonneg b
  rw [sum] at nn
  have ex := (sum_eq_zero_iff_of_nonneg b).mp (by rw [sum]; omega)
  have div : 3 ∣ ∑ v ∈ G.lows, f v := by
    apply Finset.dvd_sum
    intro v hv
    have a := ex v hv
    have lo := (C.zr v).1
    have up : G.z v ≤ 4 := by have := C.zr v; have := G.low.mp hv; omega
    unfold f at a ⊢
    interval_cases G.z v <;> norm_num at a ⊢
    omega
  omega

private lemma small : k = 0 ∨ k = 1 ∨ k = 2 := by
  have w := C.lowerClean
  have l := C.mass.2
  obtain ⟨lo,hi⟩ := C.kr
  by_contra bad
  have hk : 3 ≤ k := by omega
  have strict : k*(2*m+1-k) ≤ (k+3)*(G.sc-3*k) := by linarith only [w,l]
  by_cases top : m = 15
  · by_cases eq : k = 3
    · exact C.large (Or.inr top) (Or.inr eq)
    by_cases four : k = 4
    · exact C.four top four
    have c := C.cap 32 (by rw [top]; rw [top] at hi; norm_num at hi ⊢; rintro d ⟨r,hr⟩; omega)
    rw [show (m : ℤ) = 15 by omega] at strict
    norm_num at strict
    nlinarith [show 5 ≤ k by omega,show G.sc ≤ 31 by omega]
  by_cases big : m = 13
  · by_cases eq : k = 3
    · exact C.large (Or.inl big) (Or.inr eq)
    by_cases largeK : 6 ≤ k
    · have c := C.cap 30 (by rw [big]; rw [big] at hi; norm_num at hi ⊢; rintro d ⟨r,hr⟩; omega)
      rw [show (m : ℤ) = 13 by omega] at strict
      norm_num at strict
      nlinarith [show G.sc ≤ 29 by omega]
    have c := C.cap 26 (by rw [big]; rw [big] at hi; norm_num at hi ⊢; rintro d ⟨r,hr⟩; omega)
    rw [show (m : ℤ) = 13 by omega] at strict
    norm_num at strict
    nlinarith [show 4 ≤ k by omega,show G.sc ≤ 25 by omega]
  have sizes : m = 7 ∨ m = 9 := by have := C.size; omega
  rcases sizes with h|h
  · have c := C.cap 15 (by rw [h]; rw [h] at hi; norm_num at hi ⊢; rintro d ⟨r,hr⟩; omega)
    rw [show (m : ℤ) = 7 by omega] at strict
    norm_num at strict
    nlinarith [show G.sc ≤ 14 by omega]
  by_cases eq : k = 3
  · have c := C.cap 18 (by rw [h,eq]; norm_num; rintro d ⟨r,hr⟩; omega)
    have t := C.tight
    have e := C.er.2
    rw [show (m : ℤ) = 9 by omega,eq] at t w
    norm_num at t w
    have div : 3 ∣ G.ell := by
      apply Finset.dvd_sum
      intro i _
      have le := single_le_sum (s := univ) (fun j _ => C.nonneg j) (mem_univ i)
      rw [eq] at le
      have := C.zr i
      rcases C.yr i with u|u
      · simp [u]
      rw [u] at le ⊢
      have lo' : 0 ≤ G.z i := this.1
      have hi' : G.z i ≤ 3 := by omega
      interval_cases G.z i <;> norm_num at le ⊢ <;> omega
    omega
  have c := C.cap 20 (by rw [h]; rw [h] at hi; norm_num at hi ⊢; rintro d ⟨r,hr⟩; omega)
  rw [show (m : ℤ) = 9 by omega] at strict
  norm_num at strict
  nlinarith [show 4 ≤ k by omega,show G.sc ≤ 19 by omega]

private lemma redEven (i) : Even (G.red i) := by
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
  rcases C.size with h|h|h|h
  · exact ⟨3*G.deg i-n,by rw [show (m : ℤ) = 7 by omega]; ring⟩
  · exact ⟨4*G.deg i-n,by rw [show (m : ℤ) = 9 by omega]; ring⟩
  · exact ⟨6*G.deg i-n,by rw [show (m : ℤ) = 13 by omega]; ring⟩
  exact ⟨7*G.deg i-n,by rw [show (m : ℤ) = 15 by omega]; ring⟩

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

private lemma blue {i} (hi : i ∈ G.lows) : ∃ t, 0 < G.E i t ∧ G.A i t = 0 := by
  by_contra! h
  have eq : G.red i = G.w i := by
    exact sum_congr rfl fun j _ => by
      have := G.E_nonneg i j
      rcases G.zero_one i j with u|u
      · have : G.E i j = 0 := by by_contra e; exact h j (by omega) u
        rw [this,zero_mul]
      rw [u,mul_one]
  obtain ⟨n,hn⟩ := C.redEven i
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

private lemma separation {i} (hi : i ∈ G.lows) :
    G.z i = 1 ∧ ∀ j ∈ G.lows, G.E i j = 0 := by
  obtain ⟨t,e,b⟩ := C.blue hi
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

private lemma universalUnique {u v} (hu : ∀ c ∈ G.clean, G.A u c = 1)
    (hv : ∀ c ∈ G.clean, G.A v c = 1) : u = v := by
  have pos : 0 < G.lows.card := by have := C.cardL; omega
  obtain ⟨i,hi⟩ := card_pos.mp pos
  have := (C.cleanCount hi).2 (C.separation hi).2
  by_contra n
  have := G.seenCommon hu hv
  have := G.common n
  have := G.E_nonneg u v
  omega

-- The two deficit incidences at a regular vertex force a common neighbour
-- of every clean vertex. Its adjacency to a low vertex violates parity.
private lemma one : False := by
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < G.lows.card by have := C.cardL; omega)
  obtain ⟨t,et,bt⟩ := C.blue hj
  obtain ⟨_,_,u,eu,hu,_⟩ := C.bluePair hj et bt
  have zu : 0 < G.z u := by
    have le := single_le_sum (f := G.E u) (fun v _ => G.E_nonneg u v) (mem_univ t)
    change G.E u t ≤ G.w u at le
    rw [G.E_symm,C.wz] at le
    rcases C.yr u with y|y
    · omega
    rw [(C.separation (G.low.mpr y)).1]; decide
  obtain ⟨i,hi,ai⟩ : ∃ i ∈ G.lows, G.A u i = 1 := by
    by_contra! h
    have q := C.degL u
    rw [sum_eq_zero (fun v hv => (G.zero_one u v).resolve_right (h v hv))] at q
    omega
  have z := (C.separation hi).1
  have f (v) : G.E i v*G.links i v = G.E i v - G.E i v*G.A i v := by
    have := G.E_nonneg i v
    by_cases e : G.E i v = 0
    · simp [e]
    have nv := C.normal (show v ∉ G.lows from fun hv => e ((C.separation hi).2 v hv))
    rcases G.zero_one i v with b|b
    · obtain ⟨_,zv,w,_,hw,l,ev⟩ := C.bluePair hi (by omega : 0 < G.E i v) b
      have q := C.relation hi nv
      rw [l,C.universalUnique hw hu,G.loopless,ai] at q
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
  obtain ⟨r,hr⟩ := C.redEven i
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

private lemma full {i} (hi : i ∈ G.lows) (zi : G.z i = 2)
    {j} (hj : j ∈ G.lows) (ne : i ≠ j) : G.A i j = 1 := by
  have e := single_le_sum (s := G.lows) (f := fun v => 1-G.A i v-(if i = v then 1 else 0))
    (fun v _ => by
      split
      · subst v; simp [G.loopless]
      have := G.zero_one i v
      omega) hj
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,C.cardL,C.degL,sum_ite_eq,
    if_pos hi,if_neg ne] at e
  have := G.zero_one i j
  omega

-- Each clean vertex sees just one of the four low vertices. Counting the
-- missed incidences leaves only a clique of low vertices at order 47.
private lemma parameters : m = 9 ∧ 14 ≤ G.sc ∧ G.sc ≤ 15 ∧ G.ell = 8 ∧
    12 ≤ G.ee ∧ G.ee ≤ 14 := by
  have size : m = 7 ∨ m = 9 := by
    have := C.size
    have hn : ¬(m = 13 ∨ m = 15) := fun h => C.large h (Or.inl rfl)
    omega
  have cap : G.sc ≤ (if m = 7 then 12 else 15) := by
    rcases size with h|h
    · have a := C.cap 13 (by rw [h]; norm_num; rintro d ⟨r,hr⟩; omega)
      rw [if_pos h]; omega
    have a := C.cap 16 (by rw [h]; norm_num; rintro d ⟨r,hr⟩; omega)
    rw [if_neg (by omega)]; omega
  have w := C.tight
  have n := sum_nonneg (s := univ) (fun i _ => C.nonneg i)
  have l := C.limit
  have d := C.mass.2
  obtain ⟨a,ha⟩ := C.ellEven
  obtain ⟨b,hb⟩ := C.eeEven
  have lo : 6 ≤ G.ell := by have := C.size; split at cap <;> omega
  have pos (i) (hi : i ∈ G.lows) : 1 ≤ G.z i := by
    by_contra! h
    have m1 (j) (hj : j ∈ G.lows) : G.z j ≤ 1 + G.A i j := by
      have := C.zr j
      have := G.low.mp hj
      have := G.a0 i j
      by_contra! h'
      have t := C.full hj (by omega) hi (by rintro rfl; omega)
      rw [G.symm j i] at t
      omega
    have u := sum_le_sum m1
    rw [C.sumZ,sum_add_distrib,sum_const,nsmul_eq_mul,C.cardL,C.degL] at u
    omega
  have slack : 8-G.ell ≤ ∑ i, G.y i * (G.z i * (2-G.z i)) := by
    have q := sum_le_sum (s := G.lows) (fun i hi => show 2-G.z i ≤ G.z i*(2-G.z i) by
      have := C.zr i
      have := G.low.mp hi
      nlinarith [pos i hi])
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,C.cardL,C.sumZ,C.onLow] at q
    simp_rw [mul_comm (G.y _)]
    linarith only [q]
  have hi : G.ell ≤ 8 := by
    have q := sum_le_sum (s := G.lows) (fun i hi => show G.z i ≤ 2 by
      have := C.zr i; have := G.low.mp hi; omega)
    rw [C.sumZ,sum_const,nsmul_eq_mul,C.cardL] at q
    omega
  have := C.size
  split at cap <;> omega

private lemma clique {i} (hi : i ∈ G.lows) : G.z i = 2 := by
  have b := single_le_sum (s := G.lows) (f := fun v => 2-G.z v)
    (fun v hv => by have := C.zr v; have := G.low.mp hv; omega) hi
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,C.cardL,C.sumZ] at b
  have := C.zr i
  have := G.low.mp hi
  have := C.parameters
  omega

private lemma rx {i} (hi : i ∈ G.lows) : G.r i ≤ G.g i := by
  have a := sum_le_sum (s := univ) (fun v _ =>
    show G.A i v * G.y v ≤ G.A i v * G.z v - G.A i v + (if v ∈ G.clean then G.A i v else 0) by
      by_cases h : v ∈ G.lows
      · rw [C.clique h,G.low.mp h]
        have := G.a0 i v
        split <;> omega
      rw [C.normal h]
      by_cases c : v ∈ G.clean
      · rw [if_pos c,(G.cz c).1]; ring_nf; exact le_rfl
      rw [if_neg c]
      have z : G.z v ≠ 0 := fun z => c (mem_filter.mpr
        ⟨mem_univ _,neg_eq_zero.mp (C.normal h),by rw [C.wz,C.normal h,z]; ring⟩)
      have := C.zr v
      rcases G.zero_one i v with b|b <;> rw [b] <;> omega)
  rw [sum_add_distrib,sum_sub_distrib,C.ay,← sum_filter,filter_mem_eq_inter,univ_inter] at a
  change _ ≤ G.Z i - G.deg i + G.g i at a
  have y := G.low.mp hi
  have x : G.x p i = -1 := by unfold BookGraph.y at y; omega
  rw [C.lowZ i y,G.dx,x,C.clique hi] at a
  have := C.rEq i
  have := C.parameters
  omega

private lemma visible {u} (hu : u ∈ G.lows) (pos : 0 < G.r u) :
    G.r u ≤ 4 ∧ ∀ i ∈ G.lows, i ≠ u → G.r i - 2 ≤ G.E i u := by
  have gu := C.rx hu
  obtain ⟨c,hc,e⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ c ∈ G.clean, G.A u c) ≠ 0 by change G.g u ≠ 0; omega)
  obtain ⟨v,hv,_,lab⟩ := C.label hc
  have eq : v = u := by by_contra n; rw [lab u hu,if_neg n] at e; contradiction
  subst v
  have a := (C.missed hu hc hu lab).1
  rw [C.clique hu,G.ed,lab u hu,if_pos rfl] at a
  refine ⟨by omega,fun i hi ne => ?_⟩
  have b := (C.missed hi hc hu lab).1
  rw [C.clique hi,lab i hi,if_neg ne.symm] at b
  omega

private lemma rMax {i} (hi : i ∈ G.lows) : G.r i ≤ 4 := by
  by_cases a : 0 < G.r i
  · exact (C.visible hi a).1
  omega

private lemma fourRow {i} (hi : i ∈ G.lows) (ri : G.r i = 4) :
    ∀ j ∈ G.lows, G.r j = (if i = j then 4 else 0) + 2*G.E i j ∧
      (G.r j = 0 ∨ G.r j = 4) := by
  have b (j) (hj : j ∈ G.lows) :
      0 ≤ (if i = j then 4 else 0) + 2*G.E i j - G.r j := by
    by_cases ne : i = j
    · subst j; simp [ri,G.ed]
    rw [if_neg ne]
    have := G.E_nonneg i j
    by_cases pos : 0 < G.r j
    · have := (C.visible hj pos).2 i hi ne
      have := C.rMax hj
      omega
    omega
  have a := sum_nonneg b
  rw [sum_sub_distrib,sum_add_distrib,sum_ite_eq,if_pos hi,← mul_sum,C.sumR] at a
  change 0 ≤ 4+2*G.r i-G.ee at a
  have eq := (sum_eq_zero_iff_of_nonneg b).mp (by
    rw [sum_sub_distrib,sum_add_distrib,sum_ite_eq,if_pos hi,← mul_sum,C.sumR]
    change 4+2*G.r i-G.ee = 0
    have := C.parameters
    omega)
  intro j hj
  have e := (sub_eq_zero.mp (eq j hj)).symm
  refine ⟨e,?_⟩
  have n : 0 ≤ G.r j := sum_nonneg fun _ _ => G.E_nonneg _ _
  by_cases pos : 0 < G.r j
  · by_cases ne : i = j
    · exact Or.inr (ne ▸ ri)
    have := (C.visible hj pos).2 i hi ne
    have := C.rMax hj
    rw [if_neg ne] at e
    omega
  omega

private lemma fourUniversal {i} (hi : i ∈ G.lows) (ri : G.r i = 4) :
    ∃ t, G.y t = 0 ∧ 0 < G.z t ∧ G.A t i = 0 ∧ ∀ c ∈ G.clean, G.A t c = 1 := by
  obtain ⟨t,et,b⟩ := C.blue hi
  have ti : i ≠ t := by rintro rfl; rw [G.ed] at et; omega
  have nt : t ∉ G.lows := fun ht => by rw [C.full hi (C.clique hi) ht ti] at b; contradiction
  have yt := C.normal nt
  have le := single_le_sum (f := G.E t) (fun u _ => G.E_nonneg t u) (mem_univ i)
  change G.E t i ≤ G.w t at le
  rw [G.E_symm,C.wz,yt] at le
  refine ⟨t,yt,by omega,by rw [G.symm]; exact b,?_⟩
  intro c hc
  obtain ⟨u,hu,_,lab⟩ := C.label hc
  have a := (C.missed hi hc hu lab).2 t nt
  rw [C.clique hi,lab i hi] at a
  have q := (C.fourRow hi ri u hu).1
  have := C.rMax hu
  rcases G.zero_one t c with g|g
  · rw [g] at a
    split_ifs at a q <;> omega
  exact g

private lemma three {i} (hi : i ∈ G.lows) : G.r i = 3 := by
  have cap (j) (hj : j ∈ G.lows) : G.r j ≤ 3 := by
    have := C.rMax hj
    by_contra! h
    have rj : G.r j = 4 := by omega
    obtain ⟨t,_,zt,_,ht⟩ := C.fourUniversal hj rj
    have b := sum_le_sum (s := G.lows) (fun v hv => show G.r v + 4*G.A t v ≤ 4 by
      rcases (C.fourRow hj rj v hv).2 with q|q
      · have := G.zero_one t v; omega
      obtain ⟨u,_,_,uv,hu⟩ := C.fourUniversal hv q
      have eq : t = u := by
        by_contra ne
        have := G.common ne
        have := G.seenCommon ht hu
        have := G.E_nonneg t u
        have := C.parameters
        omega
      rw [eq,uv,q]; decide)
    rw [sum_add_distrib,C.sumR,← mul_sum,C.degL,sum_const,nsmul_eq_mul,C.cardL] at b
    have := C.parameters
    omega
  have le := single_le_sum (s := G.lows) (f := fun j => 3-G.r j)
    (fun j hj => sub_nonneg.mpr (cap j hj)) hi
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,C.cardL,C.sumR] at le
  have := C.parameters
  have := cap i hi
  omega

private lemma unit {i j} (hi : i ∈ G.lows) (hj : j ∈ G.lows) (ne : i ≠ j) : G.E i j = 1 := by
  have b (v) (hv : v ∈ G.lows) : 0 ≤ G.E i v + (if i = v then 1 else 0) - 1 := by
    by_cases e : i = v
    · subst v; simp [G.ed]
    have := (C.visible hv (by rw [C.three hv]; decide)).2 i hi e
    rw [C.three hi] at this
    rw [if_neg e]; omega
  have a := single_le_sum b hj
  rw [sum_sub_distrib,sum_add_distrib,sum_ite_eq,if_pos hi,sum_const,nsmul_eq_mul,C.cardL,
    if_neg ne] at a
  change _ ≤ G.r i + _ - _ at a
  have z := b j hj
  rw [if_neg ne] at z
  rw [C.three hi] at a
  omega

private lemma least : ∃ i ∈ G.lows, G.g i = 3 := by
  by_contra! q
  have b := sum_le_sum (s := G.lows) (fun i hi => show 4 ≤ G.g i by
    have := C.rx hi; rw [C.three hi] at this; have := q i hi; omega)
  have e : ∑ i ∈ G.lows, G.g i = G.sc := by
    unfold g
    rw [sum_comm]
    have a (c) (hc : c ∈ G.clean) : ∑ i ∈ G.lows, G.A i c = 1 := by
      simp_rw [G.symm _ c,C.degL,(G.cz hc).1]; decide
    rw [sum_congr rfl a]; simp [sc]
  rw [e,sum_const,nsmul_eq_mul,C.cardL] at b
  have := C.parameters
  omega

private lemma high {i t} (hi : i ∈ G.lows) (gi : G.g i = 3) (nt : t ∉ G.lows)
    (et : 0 < G.E i t) : 2 ≤ G.z t := by
  have yt := C.normal nt
  have le := single_le_sum (f := G.E t) (fun v _ => G.E_nonneg t v) (mem_univ i)
  change G.E t i ≤ G.w t at le
  rw [G.E_symm,C.wz,yt] at le
  by_contra! h
  obtain ⟨u,eu,_,opp,_⟩ := C.partner (by decide) yt (by omega) et
  have ne : t ≠ u := by rintro rfl; rw [G.ed] at eu; omega
  have a (c) (hc : c ∈ G.clean) : 1-G.A i c ≤ G.A t c * G.A c u := by
    have q := opp c hc
    rw [G.symm c u]
    rcases G.zero_one i c with ai|ai
    · obtain ⟨v,hv,_,lab⟩ := C.label hc
      have iv : i ≠ v := by rintro rfl; rw [lab _ hi,if_pos rfl] at ai; contradiction
      have b := (C.missed hi hc hv lab).2 t nt
      rw [C.clique hi,ai,C.three hi,C.unit hi hv iv] at b
      rw [show G.A u c = 1 by omega,mul_one]
      rcases G.zero_one t c with atc|atc <;> rw [atc] at b ⊢ <;> omega
    rw [ai,sub_self]; exact mul_nonneg (G.a0 _ _) (G.a0 _ _)
  have lower := (sum_le_sum a).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ G.clean) (fun c _ _ => mul_nonneg (G.a0 _ _) (G.a0 _ _)))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at lower
  change G.sc-G.g i ≤ G.A2 t u at lower
  have := G.common ne
  have := C.parameters
  have eq : G.ee = 12 := by
    rw [← C.sumR,sum_congr rfl (fun v hv => C.three hv),sum_const,nsmul_eq_mul,C.cardL]
    decide
  have := C.tight
  have nn := sum_nonneg (s := univ) (fun v _ => C.nonneg v)
  omega

private lemma uniqueHigh {t u} (nt : t ∉ G.lows) (nu : u ∉ G.lows)
    (ht : 2 ≤ G.z t) (hu : 2 ≤ G.z u) : t = u := by
  by_contra ne
  let f := fun v => G.z v - 1 + (if v ∈ G.clean then 1 else 0) - G.y v
  have nn (v) : 0 ≤ f v := by
    unfold f
    by_cases h : v ∈ G.lows
    · rw [C.clique h,G.low.mp h]; split <;> decide
    rw [C.normal h]
    have := C.zr v
    by_cases a : G.z v = 0
    · have c : v ∈ G.clean := mem_filter.mpr
        ⟨mem_univ _,neg_eq_zero.mp (C.normal h),by rw [C.wz,a,C.normal h]; ring⟩
      rw [if_pos c]; omega
    split <;> omega
  have s := sum_le_sum_of_subset_of_nonneg (f := f) (subset_univ {t,u}) (fun v _ _ => nn v)
  rw [sum_pair ne] at s
  simp only [f,sum_sub_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_fin,C.sy,C.sz,C.normal nt,C.normal nu] at s
  have b := C.parameters
  unfold sc at b
  split_ifs at s <;> omega

private lemma two : False := by
  obtain ⟨i,hi,gi⟩ := C.least
  obtain ⟨t,et,b⟩ := C.blue hi
  have nt : t ∉ G.lows := by
    intro ht
    have ne : i ≠ t := by rintro rfl; rw [G.ed] at et; omega
    rw [C.full hi (C.clique hi) ht ne] at b
    contradiction
  have zt := C.high hi gi nt et
  obtain ⟨c,hc,ai⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ c ∈ G.clean, G.A i c) ≠ 0 by
    change G.g i ≠ 0; omega)
  obtain ⟨u,hu,_,lab⟩ := C.label hc
  have eq : u = i := by by_contra n; rw [lab i hi,if_neg n] at ai; contradiction
  subst u
  have a (v) : G.E i v*G.A v c =
      G.E i v*G.A t c - (if v ∈ G.lows then G.E i v*G.A t c else 0) := by
    by_cases hv : v ∈ G.lows
    · rw [if_pos hv,lab v hv]
      split
      · subst v; simp [G.ed]
      ring
    rw [if_neg hv]
    by_cases e : G.E i v = 0
    · simp [e]
    have := G.E_nonneg i v
    rw [C.uniqueHigh nt hv zt (C.high hi gi hv (by omega)),sub_zero]
  have e := sum_congr (s₁ := univ) rfl (fun v _ => a v)
  rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul,← sum_mul] at e
  change G.links i c = G.w i*G.A t c-G.r i*G.A t c at e
  rw [C.cleanLink hi hc,C.wz,C.clique hi,C.three hi,G.low.mp hi,lab i hi,if_pos rfl] at e
  omega

end Profile

include G in
private theorem exclusion (size : m = 7 ∨ m = 9 ∨ m = 13 ∨ m = 15) : False := by
  obtain ⟨k,C⟩ := G.hasProfile size
  rcases C.small with a|a|a <;> subst k
  · apply G.regular_impossible size
    intro i
    have e := (sum_eq_zero_iff_of_nonneg (s := univ) (fun v _ =>
      show 0 ≤ G.y v by have := C.yr v; omega)).mp (by rw [C.sy]; decide)
    have t := e i (mem_univ i)
    unfold y x at t
    omega
  · exact C.one
  exact C.two

end UniversalCompass.BookGraph

theorem r_b7_b12_le_39 (G : UniversalCompass.BookGraph 39 7 12) : False :=
  UniversalCompass.BookGraph.exclusion (m := 7) G (Or.inl rfl)

theorem r_b9_b14_le_47 (G : UniversalCompass.BookGraph 47 9 14) : False :=
  UniversalCompass.BookGraph.exclusion (m := 9) G (Or.inr (Or.inl rfl))

theorem r_b13_b18_le_63 (G : UniversalCompass.BookGraph 63 13 18) : False :=
  UniversalCompass.BookGraph.exclusion (m := 13) G (Or.inr (Or.inr (Or.inl rfl)))

theorem r_b15_b20_le_71 (G : UniversalCompass.BookGraph 71 15 20) : False :=
  UniversalCompass.BookGraph.exclusion (m := 15) G (Or.inr (Or.inr (Or.inr rfl)))

#check r_b7_b12_le_39
#check r_b9_b14_le_47
#check r_b13_b18_le_63
#check r_b15_b20_le_71
#print axioms r_b7_b12_le_39
#print axioms r_b9_b14_le_47
#print axioms r_b13_b18_le_63
#print axioms r_b15_b20_le_71
