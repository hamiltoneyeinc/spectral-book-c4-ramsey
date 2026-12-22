import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Gap5RegularScout
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.IntervalCases
open Finset
open UniversalCompass
namespace UniversalCompass.BookGraph.GapFive

set_option maxHeartbeats 800000

-- A cubic approximation to the sign on two intervals away from zero.
private lemma signError (s x k : ℝ) (sl : 721/100 ≤ s) (su : s ≤ 31/4)
    (xl : 20 ≤ x^2) (xu : x^2 ≤ 84) (hk : 4*k = s^2 - x^2) :
    let e := s^3 * (if 0 ≤ x then 1 else -1) - s^2*x - 2*x*k;
    -53*k^2 ≤ 100*e - 13*(x*k^2) ∧ 100*e - 13*(x*k^2) ≤ 53*k^2 := by
  have approx (y : ℝ) (yl : 447/100 ≤ y) (yu : y ≤ 917/100) (eq : 4*k = s^2 - y^2) :
      67*k^2 ≤ 100*(s^3-s^2*y-2*y*k) ∧ 100*(s^3-s^2*y-2*y*k) ≤ 111*k^2 := by
    have d : 100*(s^3-s^2*y-2*y*k) = 50*(s-y)^2*(y+2*s) := by
      linear_combination -50*y*eq
    have q : 16*k^2 = (s-y)^2*(s+y)^2 := by
      linear_combination (4*k+s^2-y^2)*eq
    have a : 67*(s+y)^2 ≤ 800*(y+2*s) := by
      nlinarith only [yu,su,yl,sl,mul_nonneg (show 0 ≤ 31/4+917/100-(s+y) by linarith)
        (show 0 ≤ (s+y)-(721/100+447/100) by linarith)]
    have b : 800*(y+2*s) ≤ 111*(s+y)^2 := by
      nlinarith only [yl,sl,sq_nonneg (s+y-(721/100+447/100))]
    rw [d]
    constructor <;> linarith only [q,mul_le_mul_of_nonneg_left a (sq_nonneg (s-y)),
      mul_le_mul_of_nonneg_left b (sq_nonneg (s-y))]
  dsimp only
  split
  · have l : 447/100 ≤ x := by nlinarith
    have u : x ≤ 917/100 := by nlinarith
    obtain ⟨a,b⟩ := approx x l u hk
    constructor <;> nlinarith only [a,b,mul_le_mul_of_nonneg_right u (sq_nonneg k),
      mul_le_mul_of_nonneg_right l (sq_nonneg k),sq_nonneg k]
  · have l : 447/100 ≤ -x := by nlinarith
    have u : -x ≤ 917/100 := by nlinarith
    obtain ⟨a,b⟩ := approx (-x) l u (by nlinarith)
    constructor <;> nlinarith only [a,b,mul_le_mul_of_nonneg_right u (sq_nonneg k),
      mul_le_mul_of_nonneg_right l (sq_nonneg k),sq_nonneg k]

-- When B² = s²I - 4K, a B-eigenvalue x has K-eigenvalue (s²-x²)/4.
-- Summing the approximation over an even number of eigenvalues gives
-- an even signed multiplicity, with errors bounded by traces of K² and BK².
open Matrix in
private lemma spectralBound {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B K : Matrix ι ι ℝ) (s : ℝ) (sl : 721/100 ≤ s) (su : s ≤ 31/4)
    (sym : B.IsHermitian) (sq : ∀ i j, (B*B) i j = (if i = j then s^2 else 0) - 4*K i j)
    (off : ∀ i j, i ≠ j → 0 ≤ K i j)
    (lo : ∀ i, 20 ≤ s^2 - 4*(∑ j, K i j))
    (hi : ∀ i, s^2 + 4*((∑ j, K i j)-2*K i i) ≤ 84)
    (even : Even (Fintype.card ι)) :
    ∃ n : ℤ, let e := s^3*(2*(n : ℝ)) - s^2*B.trace - 2*(B*K).trace;
             -53*(K*K).trace ≤ 100*e - 13*(B*(K*K)).trace ∧
             100*e - 13*(B*(K*K)).trace ≤ 53*(K*K).trace := by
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
  have range (j) : 20 ≤ l j ^ 2 ∧ l j ^ 2 ≤ 84 := by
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

private lemma intSpectrum {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B K : ι → ι → ℤ) (S : ℤ) (sl : 52 ≤ S) (su : S ≤ 60)
    (sym : ∀ i j, B i j = B j i) (ks : ∀ i j, K i j = K j i)
    (sq : ∀ i j, ∑ k, B i k * B k j = (if i = j then S else 0) - 4*K i j)
    (nn : ∀ i j, 0 ≤ K i j)
    (bounds : ∀ i, 20 ≤ S - 4*(∑ j, K i j) ∧ S + 4*((∑ j, K i j)-2*K i i) ≤ 84)
    (even : Even (Fintype.card ι)) (T R Q L : ℤ)
    (t : ∑ i, B i i = T) (r : ∑ i, ∑ j, B i j*K i j = R)
    (q : ∑ i, ∑ j, K i j ^ 2 = Q)
    (l : ∑ i, (∑ j, ∑ k, K i j * B j k * K i k) = L) :
    ∃ n : ℤ, let e := Real.sqrt S*(2*(n : ℝ))*S - (S*T+2*R : ℤ);
      -53*(Q : ℝ) ≤ 100*e - 13*(L : ℝ) ∧ 100*e - 13*(L : ℝ) ≤ 53*(Q : ℝ) := by
  let s := Real.sqrt S
  have sp : 0 ≤ s := Real.sqrt_nonneg _
  have ss : s^2 = (S : ℝ) := Real.sq_sqrt (by exact_mod_cast (show 0 ≤ S by omega))
  have lb : 52 ≤ (S : ℝ) := by exact_mod_cast sl
  have ub : (S : ℝ) ≤ 60 := by exact_mod_cast su
  let A : Matrix ι ι ℝ := Matrix.of fun i j => B i j
  let D : Matrix ι ι ℝ := Matrix.of fun i j => K i j
  have h : A.IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply,A,sym j i]
  have eq (i j) : (A*A) i j = (if i = j then s^2 else 0) - 4*D i j := by
    simp only [Matrix.mul_apply,A,D,Matrix.of_apply,ss]
    by_cases a : i = j <;> have v := sq i j <;> simp only [a,↓reduceIte] at v ⊢ <;> exact_mod_cast v
  have lo (i) : 20 ≤ s^2 - 4*(∑ j, D i j) := by
    simp only [D,Matrix.of_apply,ss]
    exact_mod_cast (bounds i).1
  have hi (i) : s^2 + 4*((∑ j, D i j)-2*D i i) ≤ 84 := by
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
  have ll : (A*(D*D)).trace = (L : ℝ) := by
    rw [Matrix.trace_mul_cycle']
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,A,D,Matrix.of_apply,mul_sum]
    simp_rw [show ∀ i j k, (K i j : ℝ) * ((B j k : ℝ)*K k i) = K i j * (B j k : ℝ)*K i k
      from fun i j k => by rw [ks k i,mul_assoc]]
    exact_mod_cast l
  refine ⟨n,?_⟩
  dsimp only at e ⊢
  rw [tt,rr,qq] at e
  rw [ll] at e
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
    (diag : ∀ i ∈ C, A i i = 3) :
    ∃ d : ℤ, 16*A.trace + (S+64)*d ≤ (A*A).trace + 64*(Fintype.card ι : ℤ) ∧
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
  have out := sum_le_sum (s := univ) (fun k _ =>
    show (if l k^2 = (S : ℝ) then (l k-8)^2 else 0) ≤ l k^2-16*l k+64 by
      split <;> nlinarith [sq_nonneg (l k-8)])
  rw [moments (fun x => (x-8)^2)] at out
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sumSq,sumL,sum_const,card_univ,nsmul_eq_mul] at out
  refine ⟨d,?_,?_⟩
  · have u : 16*(A.trace : ℝ) + ((S : ℝ)+64)*d ≤ ((A*A).trace : ℝ) + 64*(Fintype.card ι : ℝ) := by
      dsimp [d]; push_cast; linear_combination out - 2*(P.card : ℝ)*ss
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

end UniversalCompass.BookGraph.GapFive

namespace UniversalCompass.BookGraph
open GapFive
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

variable (G : BookGraph (4*m + 11) m (m + 5))
local notation "V" => Fin (4*m + 11)
local notation "p" => (2*(m : ℤ) + 4)
local notation "vN" => (4*(m : ℤ) + 11)

private lemma a0 (i j : V) : 0 ≤ G.A i j := by rcases G.zero_one i j with h|h <;> omega
private lemma ed (i : V) : G.E i i = 0 := by simp [E]
private lemma dx (i : V) : G.deg i = p + G.x p i := by unfold x; ring

private lemma params :
    G.bC p = m + 3 ∧ G.aC p = 4 ∧ G.hC p = m + 1 ∧ G.cC p = 2 ∧ G.LC p = -2 := by
  dsimp [cC, LC, aC, hC, bC]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

private lemma totalW : G.W = 2*vN + G.T p - 3*G.Q p := by
  rw [G.compass_global p, (G.params).2.2.2.1, (G.params).2.2.2.2]
  push_cast
  ring

private lemma rowW (i : V) :
    G.w i = 2 + G.T p - 2*G.x p i - G.x p i ^ 2 - 2*G.S p i := by
  rw [G.compass_row p, (G.params).2.2.2.1, (G.params).2.2.2.2]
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

private lemma compression (size : m = 8 ∨ m = 10) :
    ∃ d : ℤ, 16*(3*vN + 2*G.T p - 1) + (vN+73)*d ≤
      (vN+1)*(vN+73) - 4*(2-G.Q p-3*G.T p) ∧
      0 ≤ (vN+25)*d + G.sc^2 - (2*vN+50)*G.sc := by
  let A := Matrix.of G.B
  let C := G.clean.image (some : V → Option V)
  have sizeA : vN+9 = (Fintype.card (Option V) : ℤ)+8 := by simp; ring
  have irr : Irrational (Real.sqrt (↑(vN+9) : ℝ)) := by
    rw [irrational_sqrt_intCast_iff_of_nonneg (by omega)]
    rintro ⟨a,ha⟩
    rcases size with h|h <;> rw [h] at ha <;> norm_num at ha <;>
      rcases le_or_gt a (-8) with l|l <;> rcases le_or_gt a 7 with b|b <;>
      nlinarith [show -7 ≤ a ∨ a ≤ -8 by omega,show a ≤ 7 ∨ 8 ≤ a by omega]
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
  obtain ⟨d,u,v⟩ := compress A C (vN+9) sizeA (by omega) irr sym sq row diag
  have t : A.trace = 3*vN+2*G.T p-1 := G.traceB
  have t2 : (A*A).trace = (vN+1)*(vN+9) - 4*(2-G.Q p-3*G.T p) := by
    simp only [Matrix.trace,Matrix.diag_apply,aa,if_true,sum_sub_distrib,sum_const,
      card_univ,nsmul_eq_mul,← mul_sum,G.traceK]
    linear_combination -(vN+9)*sizeA
  have c : (C.card : ℤ) = G.sc := by
    simp [C,sc,card_image_of_injective _ (Option.some_injective _)]
  rw [t,t2] at u
  rw [c] at v
  exact ⟨d,by linarith only [u,sizeA],by linarith only [v]⟩

private lemma twoDegrees (size : m = 8 ∨ m = 10) (i : V) :
    G.x p i = -1 ∨ G.x p i = 0 := by
  by_contra bad
  have xi : G.x p i = -2 := by have := G.gap5_offset_range i; omega
  have sat := (G.gap5_bottom_saturation i xi).2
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
    have := G.gap5_offset_range j
    nlinarith [show G.x p j = 0 ∨ G.x p j ≤ -1 by omega]
  have r : 2*G.T p + G.Q p ≤ 0 := by
    rw [T,Q,mul_sum,← sum_add_distrib]
    exact sum_nonpos fun j _ => by have := G.gap5_offset_range j; nlinarith
  obtain ⟨d,a,b⟩ := G.compression size
  have c := G.scMax
  rcases size with h|h <;> have hm : (m : ℤ) = _ := congrArg (Nat.cast : ℕ → ℤ) h <;>
    norm_num at hm <;> rw [hm] at lb w t r a b c <;>
    nlinarith only [w,t,r,a,b,c,lb,mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr lb)]

private def y (i : V) : ℤ := -G.x p i
private def z (i : V) := G.w i / 2
private def ell := ∑ i, G.y i * G.z i
private def ee := ∑ i, G.y i * (-G.R p i)
private def Z (i : V) := ∑ j, G.A i j * G.z j
private def zz := ∑ i, G.z i ^ 2

private structure Profile (G : BookGraph (4*m+11) m (m+5)) (k : ℤ) : Prop where
  size : m = 8 ∨ m = 10
  total : G.T p = -2*k

private lemma hasProfile (size : m = 8 ∨ m = 10) : ∃ k, Profile G k := by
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

private lemma lowerClean :
    k*(2*m+1-k) ≤ 2*G.ell + (k+1)*(G.sc-3*k) := by
  have pt (i) : G.z i ^ 2 ≤ G.z i - 2*(G.y i * G.z i) +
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
  have e := C.er.2
  unfold sc ell
  unfold zz ell at b
  unfold ell at e
  linarith only [a,b,e]

private lemma small : k = 0 ∨ k = 1 ∨ k = 2 := by
  obtain ⟨d,a,b⟩ := G.compression C.size
  rw [C.total,C.q] at a
  have w := C.lowerClean
  have l := C.mass.2
  have u := G.scMax
  obtain ⟨e,he⟩ := C.ellEven
  obtain ⟨lo,hi⟩ := C.kr
  by_contra bad
  have hk : 3 ≤ k := by omega
  have big (cap : ℤ) (lb : 0 ≤ cap) (hcap : cap ≤ G.sc)
      (hd : (vN+25)*d + cap^2 - (2*vN+50)*cap < 0) : False := by
    nlinarith only [b,hd,mul_nonneg (sub_nonneg.mpr hcap) (sub_nonneg.mpr u),
      mul_nonneg (sub_nonneg.mpr hcap) (show 0 ≤ vN+50-cap by omega)]
  have strict : k*(2*m+1-k) ≤ (k+3)*(G.sc-3*k) := by linarith only [w,l]
  rcases C.size with h|h <;> have hm : (m : ℤ) = _ := congrArg (Nat.cast : ℕ → ℤ) h <;>
    norm_num at hm <;> rw [hm] at a big strict w hi
  · by_cases eq : k = 3
    · have c : G.sc < 16 := lt_of_not_ge fun z => big 16 (by decide) z (by norm_num; omega)
      rw [eq] at strict; omega
    have c : G.sc < 18 := lt_of_not_ge fun z => big 18 (by decide) z (by norm_num; omega)
    nlinarith [show 4 ≤ k by omega,show G.sc ≤ 17 by omega]
  by_cases eq : k = 3
  · have c : G.sc < 19 := lt_of_not_ge fun z => big 19 (by decide) z (by norm_num; omega)
    rw [eq] at w; omega
  have c : G.sc < 21 := lt_of_not_ge fun z => big 21 (by decide) z (by norm_num; omega)
  nlinarith [show 4 ≤ k by omega,show G.sc ≤ 20 by omega]

end Profile

private def moment := ∑ i, ∑ j, G.B i j*G.K i j
private def normK := ∑ i, ∑ j, G.K i j^2
private def energy := ∑ i, ∑ j, ∑ r, G.K i j*G.B j r*G.K i r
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

private lemma rangeK (hk : k = 1 ∨ k = 2) (i) :
    20 ≤ vN+9 - 4*(∑ j, G.K i j) ∧ vN+9 + 4*((∑ j, G.K i j)-2*G.K i i) ≤ 84 := by
  have := C.size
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

-- A clean column consists of signs, and is annihilated by K after multiplication by B.
private lemma balance (hk : k = 1 ∨ k = 2) (i j : V) :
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

private lemma normBound (hk : k = 1 ∨ k = 2) :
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

private lemma form (f : Option V → ℤ) (nn : ∀ i, 0 ≤ f i) :
    let a := ∑ j, ∑ r, f j*G.B j r*f r
    2*(∑ i, f i^2) - (∑ i, f i)^2 - 2*f none^2 ≤ a ∧
    a ≤ 2*(∑ i, f i^2) + (∑ i, f i)^2 - 2*∑ i, G.level i*f i^2 := by
  have b (j r) :
      (-1 + (if j = r then 2 - (if j = none then 2 else 0) else 0) ≤ G.B j r) ∧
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
        rcases G.zero_one j r with a|a <;> norm_num [B,e,a]
  have pt (j r) :
      -f j*f r + (if j = r then 2*f j^2 - (if j = none then 2*f j^2 else 0) else 0)
          ≤ f j*G.B j r*f r ∧
      f j*G.B j r*f r ≤ f j*f r + (if j = r then 2*f j^2-2*(G.level j*f j^2) else 0) := by
    have l := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b j r).1 (nn j)) (nn r)
    have u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (b j r).2 (nn j)) (nn r)
    split_ifs at * <;> subst_vars <;> constructor <;> linarith only [l,u]
  have l := sum_le_sum (s := univ) (fun j _ => sum_le_sum (s := univ) (fun r _ => (pt j r).1))
  have u := sum_le_sum (s := univ) (fun j _ => sum_le_sum (s := univ) (fun r _ => (pt j r).2))
  simp only [sum_add_distrib,← mul_sum,← sum_mul,sum_ite_eq,sum_ite_eq',sum_sub_distrib,
    mem_univ,if_true,sum_neg_distrib] at l u
  dsimp only
  constructor <;> linarith only [l,u]

private lemma energyBounds :
    2*G.normK-G.rows-2*(4+2*k) ≤ G.energy ∧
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
  have l := sum_le_sum (s := univ) (fun i _ => (C.form (G.K i) (C.kn i)).1)
  have u := sum_le_sum (s := univ) (fun i _ => (C.form (G.K i) (C.kn i)).2)
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,a] at l u
  unfold normK rows energy
  constructor <;> linarith only [l,u,b]

-- Bounds for the total error in the signed multiplicity.
private lemma errors (hk : k = 1 ∨ k = 2) :
    -(if m = 8 then 23300 else 27000) ≤ 200*G.moment + 13*G.energy - 53*G.normK ∧
    200*G.moment + 13*G.energy + 53*G.normK ≤ (if m = 8 then 30100 else 41000) + 15000*(k-1) := by
  have u := C.normBound hk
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
  rcases C.size with h|h <;> rcases hk with f|f <;>
    simp only [h,f,Nat.cast_ofNat,↓reduceIte] at u r a e hi ⊢ <;>
    norm_num at u r a e hi ⊢ <;> constructor <;> linarith only [u,r.1,r.2,a,b,e.1,e.2,low,hi]

private lemma exclude (hk : k = 1 ∨ k = 2) : False := by
  have size := C.size
  have even : Even (Fintype.card (Option V)) := by
    rw [Fintype.card_option,Fintype.card_fin]; exact ⟨2*m+6,by omega⟩
  have t := G.traceB
  rw [C.total] at t
  obtain ⟨n,l,u⟩ := intSpectrum G.B G.K (vN+9) (by omega) (by omega) G.symB G.symK
    G.squareB C.kn (C.rangeK hk) even _ G.moment G.normK G.energy t rfl rfl rfl
  obtain ⟨a,b⟩ := C.errors hk
  let s := Real.sqrt (↑(vN+9) : ℝ)
  have ss : s^2 = (↑(vN+9) : ℝ) := Real.sq_sqrt (by exact_mod_cast (show 0 ≤ vN+9 by omega))
  have sp : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < vN+9 by omega))
  change _ ≤ 100*(s * _ * _ - _) - _ at l
  change 100*(s * _ * _ - _) - _ ≤ _ at u
  have ar := Int.cast_le (R := ℝ) |>.mpr a
  have br := Int.cast_le (R := ℝ) |>.mpr b
  rcases size with h|h <;> rcases hk with f|f <;>
    norm_num [h,f] at ar br ss l u <;>
    first
    | have sl : 7211/1000 ≤ s := by nlinarith only [sp,ss]
      have su : s ≤ 7212/1000 := by nlinarith only [sp,ss]
      rcases le_or_gt n 8 with e|e
      · have d : (n : ℝ) ≤ 8 := by exact_mod_cast e
        linarith only [mul_le_mul_of_nonneg_left d sp.le,su,l,ar]
      · have d : (9 : ℝ) ≤ n := by exact_mod_cast (show 9 ≤ n by omega)
        linarith only [mul_le_mul_of_nonneg_left d sp.le,sl,u,br]
    | have sl : 7745/1000 ≤ s := by nlinarith only [sp,ss]
      have su : s ≤ 7746/1000 := by nlinarith only [sp,ss]
      rcases le_or_gt n 9 with e|e
      · have d : (n : ℝ) ≤ 9 := by exact_mod_cast e
        linarith only [mul_le_mul_of_nonneg_left d sp.le,su,l,ar]
      · have d : (10 : ℝ) ≤ n := by exact_mod_cast (show 10 ≤ n by omega)
        linarith only [mul_le_mul_of_nonneg_left d sp.le,sl,u,br]

end Profile

theorem gap5_forced_regular (size : m = 8 ∨ m = 10) (i : V) : G.deg i = p := by
  obtain ⟨k,C⟩ := G.hasProfile size
  rcases C.small with z|hk
  · have a := single_le_sum (f := G.y) (s := univ) (fun j _ => by have := C.yr j; omega)
      (mem_univ i)
    rw [C.sy,z] at a
    unfold y at a
    rw [G.dx]
    have := G.gap5_offset_range i
    omega
  exact (C.exclude hk).elim

end UniversalCompass.BookGraph

open Finset Polynomial
open scoped IntermediateField
namespace UniversalCompass.BookGraph.GapFive
noncomputable section
set_option maxHeartbeats 800000
private abbrev Cycl := ↥(algebraicClosure ℚ ℂ)
local notation "L" => Cycl

local instance : IsAlgClosure ℚ L := algebraicClosure.isAlgClosure ℚ ℂ
local instance : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ

-- The two powers of a reciprocal pair with sum t.
private def powerSum (t : ℕ) : ℕ → ℤ × ℤ
  | 0 => (2,t)
  | n+1 => let a := powerSum t n; (a.2,t*a.2-a.1)

private def prim (t q : ℕ) : ℕ := ((gap5Norms t 104)[104-q]?.getD (0,0)).2
private def factor (t q : ℕ) := if q ≤ 2 then prim t q else prim t q ^ 2

private def partialProd (t q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => partialProd t q n * (if n+1 ∣ q then factor t (n+1) else 1)

private def testNorm (t q : ℕ) : Bool :=
  let v := prim t q
  (decide (0 < v)) && (decide ((powerSum t q).1 = (partialProd t q q : ℤ)+2)) &&
    (!(v.sqrt*v.sqrt == v) || (t == 15 && q == 3))

set_option maxHeartbeats 6000000 in
private lemma arithmetic :
    (List.range 104).all (fun n => testNorm 13 (n+1)) ∧
    (List.range 104).all (fun n => testNorm 15 (n+1)) := by
  decide +kernel

private lemma table {t q : ℕ} (ht : t = 13 ∨ t = 15) (hq : 0 < q) (hb : q ≤ 104) :
    0 < factor t q ∧ (powerSum t q).1 = (partialProd t q q : ℤ)+2 ∧
      (IsSquare (prim t q) → t = 15 ∧ q = 3) := by
  have a : (List.range 104).all (fun n => testNorm t (n+1)) := by
    rcases ht with e|e <;> subst t
    · exact arithmetic.1
    exact arithmetic.2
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

private lemma full_eq {t q : ℕ} (ht : t = 13 ∨ t = 15) (hq : 0 < q) (hb : q ≤ 104) :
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

private lemma squareOrder {t q : ℕ} (ht : t = 13 ∨ t = 15) (hq : 0 < q) (hb : q ≤ 104)
    (z : L) (hz : IsPrimitiveRoot z q)
    (b : L) (hm : b ∈ ℚ⟮cosine z⟯) (sq : b^2 = (t : L) - cosine z) :
    t = 15 ∧ q = 3 := by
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
    (bound : Fintype.card ι ≤ 52) (v : ι → ℂ) (nz : ∃ i, v i ≠ 0)
    (z : ℂ) (hz : z ≠ 0)
    (vec : ∀ i, ∑ j, (K i j : ℂ)*v j = (z+z⁻¹)*v i) :
    ∃ q, 0 < q ∧ q ≤ 104 ∧ IsPrimitiveRoot z q := by
  classical
  suffices ∃ d : ℕ, 0 < d ∧ d ≤ 104 ∧ z^d = 1 by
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
  have card : D.card < (range 105).card := by
    have h := card_union_le (univ.image fun i => f i (a i)) (univ.image fun i => f i (b i))
    have l := h.trans (add_le_add card_image_le card_image_le)
    rw [card_range]
    exact lt_of_le_of_lt l (by rw [card_univ]; omega)
  obtain ⟨j,hj,r,hr,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to card
    (f := fun n => z^n*x) (fun n _ => reach n)
  have rep (l u : ℕ) (hu : u ∈ range 105) (lt : l < u) (eq : z^l*x = z^u*x) :
      ∃ d : ℕ, 0 < d ∧ d ≤ 104 ∧ z^d = 1 := by
    rw [mem_range] at hu
    exact ⟨u-l,by omega,by omega,by rw [pow_sub₀ _ hz lt.le,← mul_right_cancel₀ nx eq,
      mul_inv_cancel₀ (pow_ne_zero _ hz)]⟩
  rcases ne.lt_or_gt with h|h
  · exact rep j r hr h e
  exact rep r j hj h e.symm

-- A non-paired square root would be in the real cyclotomic field.
private lemma exceptional {t q : ℕ} (ht : t = 13 ∨ t = 15) (hq : 0 < q) (hb : q ≤ 104)
    {z : ℂ} (hz : IsPrimitiveRoot z q) (x : ℝ)
    (link : (x : ℂ)^2 = 4*((t : ℂ)-(z+z⁻¹))) :
    (∃ F : Subfield ℝ, x^2 ∈ F ∧ x ∉ F) ∨ (t = 15 ∧ x^2 = 64) := by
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
    obtain ⟨t15,q3⟩ := squareOrder ht hq hb a root (y/2) (D.div_mem hy (by norm_num)) e
    right
    refine ⟨t15,?_⟩
    rw [q3] at hz
    have r := hz.isRoot_cyclotomic (by decide : 0 < 3)
    rw [cyclotomic_three,IsRoot.def] at r
    simp only [eval_add,eval_pow,eval_X,eval_one] at r
    have nz := hz.ne_zero (by decide)
    have c : z+z⁻¹ = -1 := by linear_combination z⁻¹*r - (z+1)*mul_inv_cancel₀ nz
    rw [c,t15] at link
    exact_mod_cast (show (x : ℂ)^2 = 64 by norm_num at link; exact link)
  exact Or.inl ⟨F,sq,hx⟩

private lemma regularModes (A : Matrix ι ι ℤ) (K : ι → ι → ℤ)
    (h : (A.map (Int.castRingHom ℝ)).IsHermitian) (t : ℕ) (ht : t = 13 ∨ t = 15)
    (ks : ∀ i j, K i j = K j i) (nn : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j, K i j = 2)
    (bound : Fintype.card ι ≤ 52)
    (sq : ∀ i j, (A*A) i j = (if i = j then 4*(t : ℤ) else 0) - 4*K i j)
    (j : ι) :
    (∃ F : Subfield ℝ, h.eigenvalues j ^ 2 ∈ F ∧ h.eigenvalues j ∉ F) ∨
      (t = 15 ∧ h.eigenvalues j ^ 2 = 64) := by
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
    (h : (A.map (Int.castRingHom ℝ)).IsHermitian) (t : ℕ) (ht : t = 13 ∨ t = 15)
    (ks : ∀ i j, K i j = K j i) (nn : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j, K i j = 2)
    (bound : Fintype.card ι ≤ 52)
    (sq : ∀ i j, (A*A) i j = (if i = j then 4*(t : ℤ) else 0) - 4*K i j) :
    ∃ n : ℤ, A.trace = (if t = 15 then 8 else 0)*(2*n-Fintype.card ι) := by
  let c : ℝ := if t = 15 then 8 else 0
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
end UniversalCompass.BookGraph.GapFive

namespace UniversalCompass.BookGraph
open GapFive
variable {m : ℕ} (G : BookGraph (4*m+11) m (m+5))
local notation "V" => Fin (4*m+11)
local notation "p" => (2*(m : ℤ)+4)

theorem gap5_regular_exclusion (size : m = 8 ∨ m = 10) (reg : ∀ i, G.deg i = p) : False := by
  have z (i) : G.x p i = 0 := sub_eq_zero.mpr (reg i)
  have tot : G.T p = 0 := by simp [T,z]
  have C : Profile G 0 := ⟨size,by rw [tot]; ring⟩
  have row (i) : ∑ j, G.K i j = 2 := by
    cases i with
    | none => rw [C.base]; ring
    | some i => rw [C.rowK,(G.gap5_regular_data reg i i).1,y,z]; ring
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
  rcases size with a|a <;> norm_num [a] at e; omega

include G in
theorem gap5_exclusion (size : m = 8 ∨ m = 10) : False :=
  G.gap5_regular_exclusion size (G.gap5_forced_regular size)

end UniversalCompass.BookGraph

theorem r_b8_b13_le_43 (G : UniversalCompass.BookGraph 43 8 13) : False :=
  UniversalCompass.BookGraph.gap5_exclusion (m := 8) G (Or.inl rfl)

theorem r_b10_b15_le_51 (G : UniversalCompass.BookGraph 51 10 15) : False :=
  UniversalCompass.BookGraph.gap5_exclusion (m := 10) G (Or.inr rfl)

#print axioms UniversalCompass.BookGraph.gap5_forced_regular
#print axioms UniversalCompass.BookGraph.gap5_regular_exclusion
#print axioms UniversalCompass.BookGraph.gap5_exclusion
#check r_b8_b13_le_43
#check r_b10_b15_le_51
#print axioms r_b8_b13_le_43
#print axioms r_b10_b15_le_51
