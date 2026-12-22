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
# Upper bounds for pairs of books

For N = 4m + 11, put S = N + 9. The bordered sign matrix satisfies
B² = SI − 4K. On the eigenspace of B² for S use B + 6I, and on its
orthogonal complement use B − 15I. The first compression controls
repeated rows of K. The second controls distinct pairs of endpoints
and also yields an inequality summed over all nonzero rows.

In the regular case the real cyclotomic norms are tested up to
twice the dimension. The only possible unpaired eigenvalues are
14 and −14, and their multiplicities are constrained by the trace.
-/

open Finset
open UniversalCompass
namespace UniversalCompass.BookGraph.SignedSpectrum

set_option maxHeartbeats 800000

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

-- If distinct rows are separated in squared distance, their total
-- squared norm is bounded below by the variance about their mean.
omit [Fintype ι] in
private lemma variance (T U : Finset ι) (F : ι → ι → ℝ) (b : ℝ)
    (ht : T.Nonempty)
    (sep : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2*b ≤ ∑ t ∈ U, (F i t-F j t)^2) :
    ((T.card : ℝ)-1)*b ≤ ∑ i ∈ T, ∑ t ∈ U, F i t^2 := by
  let r := fun i => ∑ t ∈ U, F i t^2
  have a := sum_le_sum (s := T) (fun i hi => sum_le_sum (s := T) (fun j hj =>
    show 2*b-(if i = j then 2*b else 0) ≤ r i+r j-2*(∑ t ∈ U, F i t*F j t) by
      by_cases ne : i = j
      · subst j; simp only [if_true,r,← pow_two]; linarith
      rw [if_neg ne,sub_zero]
      have h := sep i hi j hj ne
      simp only [sub_sq,sum_sub_distrib,sum_add_distrib,mul_assoc,← mul_sum] at h
      unfold r; linarith only [h]))
  have q : 0 ≤ ∑ i ∈ T, ∑ j ∈ T, ∑ t ∈ U, F i t*F j t := by
    have e : ∑ i ∈ T, ∑ j ∈ T, ∑ t ∈ U, F i t*F j t = ∑ t ∈ U, (∑ i ∈ T, F i t)^2 := by
      simp only [pow_two,sum_mul_sum]
      rw [sum_comm (s := U)]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [e]; exact sum_nonneg fun _ _ => sq_nonneg _
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    sum_ite_eq] at a
  have e : ∑ i ∈ T, (if i ∈ T then 2*b else 0) = (T.card : ℝ)*(2*b) := by
    rw [sum_congr rfl (fun i hi => if_pos hi),sum_const,nsmul_eq_mul]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr ht))
  change _ ≤ (T.card : ℝ) * ∑ i ∈ T, r i
  linarith only [a,e,q]

private def pairValue (A : Matrix ι ι ℤ) (K : ι → ι → ℤ) (S : ℤ) (i j : ι) :=
  S+225-2*(K i i+K j j+2*K i j)-15*(A i i+A j j+2*A i j)

private def endsAt (K : ι → ι → ℤ) (i j : ι) : Prop :=
  ∃ t, ∀ v, K t v = (if i = v then 1 else 0) + (if j = v then 1 else 0)

private structure Costs (A : Matrix ι ι ℤ) (K : ι → ι → ℤ) (C : Finset ι)
    (S : ℤ) (D R : ι → ℝ) : Prop where
  dn : ∀ i, 0 ≤ D i
  rn : ∀ i, 0 ≤ R i
  pair : ∀ i j, i ≠ j → endsAt K i j →
    (pairValue A K S i j : ℝ) ≤ D i + D j
  upper : ∀ i, i ∉ C → D i ≤ (↑(S+225-4*K i i-30*A i i-C.card : ℤ) : ℝ)
  weighted : ∀ i, (∀ j, 0 ≤ K i j) →
    (↑(∑ j, ∑ r, K i j*K i r*((if j = r then S+225 else 0)-4*K j r-30*A j r) : ℤ) : ℝ)
      ≤ (∑ j, (K i j : ℝ)) * ∑ j, (K i j : ℝ)*D j
  equal : ∀ T : Finset ι, T.Nonempty → (∀ i ∈ T, i ∉ C ∧ K i i = 0 ∧ A i i = 3) →
    (∀ i ∈ T, ∀ j ∈ T, i ≠ j → K i = K j ∧ A i j ≤ 1) →
    ((T.card : ℝ)-1)*(↑(S+60-2*(C.card : ℤ) : ℤ) : ℝ) ≤ ∑ i ∈ T, R i ∧
    ((T.card : ℝ)-1)*(↑(S+60 : ℤ) : ℝ) - T.card*(C.card : ℝ) ≤ ∑ i ∈ T, R i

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
      (∑ i, D i) = ((A*A).trace : ℝ) + 225*(Fintype.card ι : ℝ) -
        30*(A.trace : ℝ) - ((S : ℝ)+225)*d ∧
      (∑ i, R i) = ((S : ℝ)+36)*d + (C.card : ℝ)^2 - (2*S+64 : ℝ)*C.card ∧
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
  let f := fun k => if l k ^ 2 = (S : ℝ) then l k + 6 else 0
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
  have fl : ∑ k, f k^2 = ((S : ℝ)+36)*d := by
    simp only [f,ite_pow,show (0 : ℝ)^2 = 0 by norm_num]
    rw [moments (fun x => (x+6)^2)]
    dsimp [d]; push_cast; linear_combination 2*(P.card : ℝ)*ss
  refine ⟨d,⟨P.card,by simp [d,two_mul]⟩,?_⟩
  let F := fun i j => ∑ k, U i k*f k*U j k
  have sym (i j) : F i j = F j i := sum_congr rfl fun k _ => by ring
  have value (i) (hi : i ∈ C) (j) :
      F i j ^ 2 = (1 : ℝ) + (if i = j then 80 else 0) := by
    have e (k) : U i k * f k = U i k * l k + 6*U i k := by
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
    simp only [F,e,add_mul,mul_assoc (6 : ℝ),sum_add_distrib,rep,← mul_sum,ort]
    by_cases z : i = j
    · subst j; norm_num [B,diag i hi]
    simp [B,z,← Int.cast_pow,row i hi]
  have rc : ∑ i ∈ C, ∑ j, F i j^2 = (C.card : ℝ)*(Fintype.card ι + 80 : ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi
    simp [value i hi,sum_add_distrib]
  have cc : ∑ i ∈ C, ∑ j ∈ C, F i j^2 = (C.card : ℝ)*(C.card + 80 : ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi
    simp [value i hi,sum_add_distrib,hi]
  have full : ∑ i, ∑ j, F i j^2 = ((S : ℝ)+36)*d := (frobenius U col f).trans fl
  have u := sum_add_sum_compl C (fun i => ∑ j, F i j^2)
  have v := sum_congr (s₁ := C) rfl (fun i _ => sum_add_sum_compl C (fun j => F i j^2))
  rw [sum_add_distrib] at v
  let g := fun k => if l k ^ 2 = (S : ℝ) then 0 else (l k - 15)^2
  let D := fun i => ∑ k, U i k ^ 2 * g k
  let R := fun i => if i ∈ C then 0 else ∑ j ∈ Cᶜ, F i j ^ 2
  have gn (k) : 0 ≤ g k := by unfold g; split <;> positivity
  have dt : ∑ i, D i = ((A*A).trace : ℝ) + 225*(Fintype.card ι : ℝ) -
      30*(A.trace : ℝ) - ((S : ℝ)+225)*d := by
    have gg (k) : g k = l k^2-30*l k+225-(if l k^2 = (S : ℝ) then (l k-15)^2 else 0) := by
      unfold g; split <;> ring
    have a : ∑ i, D i = ∑ k, g k := by
      unfold D
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [← sum_mul,show ∑ i, U i k^2 = 1 by simp only [pow_two,col,if_true],one_mul]
    rw [a]
    simp only [gg,sum_sub_distrib,sum_add_distrib,← mul_sum,sumSq,sumL,sum_const,card_univ,nsmul_eq_mul]
    rw [moments (fun x => (x-15)^2)]
    dsimp [d]; push_cast; linear_combination -2*(P.card : ℝ)*ss
  have rt : ∑ i, R i = ((S : ℝ)+36)*d + (C.card : ℝ)^2 -
      (2*(Fintype.card ι : ℝ)+80)*C.card := by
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
  have opp {i j} (e : endsAt K i j) (k) (hk : l k^2 = (S : ℝ)) : U i k = -U j k := by
    obtain ⟨t,hr⟩ := e
    have a := ku t k
    simp [hr,add_mul,ite_mul,hk,sum_add_distrib] at a
    exact eq_neg_of_add_eq_zero_left a
  have parseval (v : ι → ℝ) : ∑ j, (∑ k, v k * U j k)^2 = ∑ k, v k^2 := by
    simp only [pow_two,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [sum_comm]
    simp only [mul_mul_mul_comm (v k) (U _ k),← mul_sum,col]
    simp
  refine ⟨D,R,dt,?_,fun i => sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (gn k),
    fun i => by unfold R; split <;> positivity,?_,?_,?_,?_⟩
  · rw [size] at rt ⊢
    push_cast at rt ⊢
    linarith only [rt]
  · intro i j ne hr
    have e := sum_le_sum (s := univ) (fun k _ =>
      show U i k*U i k*(l k+ -15)^2+U j k*U j k*(l k+ -15)^2+
        2*(U i k*U j k*(l k+ -15)^2) ≤ 2*(U i k^2*g k + U j k^2*g k) by
        unfold g
        split
        · rename_i h; rw [opp hr k h]; exact le_of_eq (by ring)
        linarith only [mul_nonneg (sq_nonneg (U i k-U j k)) (sq_nonneg (l k+ -15))])
    simp only [sum_add_distrib,← mul_sum,moment,if_true,if_neg ne] at e
    unfold D pairValue
    push_cast
    linarith only [e]
  · intro i ni
    let v := fun k => if l k^2 = (S : ℝ) then U i k*(l k-15) else 0
    have clean (j) (hj : j ∈ C) : (∑ k, v k * U j k)^2 = 1 := by
      have ne : i ≠ j := by rintro rfl; contradiction
      have step (k) : v k * U j k = U i k*l k*U j k - 15*(U i k*U j k) := by
        unfold v
        split
        · ring
        rename_i nk
        have z (r) : K j r = 0 := by linarith only [sq j hj r,aa j r]
        have e := ku j k
        simp only [z,Int.cast_zero,zero_mul,sum_const_zero] at e
        have eq := (mul_eq_zero.mp (show ((S : ℝ)-l k^2)*U j k = 0 by linarith only [e])).resolve_left
          (sub_ne_zero.mpr (Ne.symm nk))
        rw [eq]; ring
      rw [sum_congr rfl (fun k _ => step k),sum_sub_distrib,← mul_sum,rep,ort,if_neg ne]
      have s : B i j = B j i := by simpa [B,Matrix.conjTranspose_apply] using congrArg (· j i) h.eq
      rw [s]
      simp [B,← Int.cast_pow,row j hj,ne.symm]
    have b := sum_le_sum_of_subset_of_nonneg (f := fun j => (∑ k, v k * U j k)^2)
      (subset_univ C) (fun _ _ _ => sq_nonneg _)
    rw [sum_congr rfl clean,sum_const,nsmul_eq_mul,mul_one,parseval] at b
    have a : D i + ∑ k, v k^2 = ∑ k, U i k*U i k*(l k+ -15)^2 := by
      unfold D
      rw [← sum_add_distrib]
      exact sum_congr rfl fun k _ => by unfold v g; split <;> ring
    rw [moment,if_pos rfl] at a
    push_cast; linarith only [a,b]
  · intro i nn
    let w := fun j => (K i j : ℝ)
    have step (k) :
        (∑ j, ∑ r, w j*w r*(U j k*U r k*(l k+ -15)^2)) ≤
        (∑ j, w j) * ∑ r, w r*(U r k^2*g k) := by
      unfold g
      split
      · rename_i eq
        have z : ∑ j, w j*U j k = 0 := by unfold w; rw [ku,eq]; ring
        simp only [show ∀ j r, w j*w r*(U j k*U r k*(l k+ -15)^2) =
          w j*U j k*(w r*U r k)*(l k+ -15)^2 from fun _ _ => by ring,
          ← sum_mul,← mul_sum,z,mul_zero,zero_mul,sum_const_zero,le_refl]
      have b := sum_le_sum (s := univ) (fun j _ => sum_le_sum (s := univ) (fun r _ =>
        show 2*(w j*w r*(U j k*U r k*(l k+ -15)^2)) ≤
          w j*(w r*(U r k^2*(l k-15)^2)) + w r*(w j*(U j k^2*(l k-15)^2)) by
          have nw (t) : 0 ≤ w t := Int.cast_nonneg (nn t)
          linarith only [mul_nonneg (mul_nonneg (nw j) (nw r))
            (mul_nonneg (sq_nonneg (U j k-U r k)) (sq_nonneg (l k-15)))]))
      simp only [sum_add_distrib,← mul_sum,← sum_mul] at b
      linarith only [b]
    have b := sum_le_sum (s := univ) (fun k _ => step k)
    rw [sum_comm,← mul_sum,sum_comm (f := fun k r => w r*(U r k^2*g k))] at b
    have swap (j) : (∑ k, ∑ r, w j*w r*(U j k*U r k*(l k+ -15)^2)) =
        ∑ r, w j*w r*((if j = r then (S : ℝ)+225 else 0)-4*K j r-30*A j r) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [← mul_sum,moment]; split <;> ring
    simp only [swap,← mul_sum] at b
    unfold D
    push_cast
    simpa only [w] using b
  intro T ht diagT sameT
  rw [sum_congr rfl (fun i hi => show R i = ∑ j ∈ Cᶜ, F i j^2 from if_neg (diagT i hi).1)]
  have dist (i) (hi : i ∈ T) (j) (hj : j ∈ T) (ne : i ≠ j) :
      2*(↑(S+60 : ℤ) : ℝ) ≤ ∑ t, (F i t-F j t)^2 ∧
      2*(↑(S+60-2*(C.card : ℤ) : ℤ) : ℝ) ≤ ∑ t ∈ Cᶜ, (F i t-F j t)^2 := by
    obtain ⟨ni,ki,ai⟩ := diagT i hi
    obtain ⟨nj,kj,aj⟩ := diagT j hj
    obtain ⟨same,ij⟩ := sameT i hi j hj ne
    have ein (k) (hk : l k^2 ≠ (S : ℝ)) : U i k = U j k := by
      have a := ku i k
      simp_rw [same] at a
      rw [ku] at a
      exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hk)) (by linarith only [a])
    have e := sum_congr (s₁ := univ) rfl (fun k _ =>
      show U i k*U i k*(l k+6)^2+U j k*U j k*(l k+6)^2-
        2*(U i k*U j k*(l k+6)^2) = (U i k*f k-U j k*f k)^2 by
        unfold f
        split
        · ring
        rename_i h
        rw [ein k h]; ring)
    have ij0 : K i j = 0 := by rw [same,kj]
    simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,moment,if_true,if_neg ne,ki,kj,ij0,ai,aj] at e
    have parse := parseval (fun k => U i k*f k-U j k*f k)
    simp only [sub_mul,sum_sub_distrib] at parse
    have clean := sum_le_sum (s := C) (fun r hr => show (F i r-F j r)^2 ≤ 4 by
      have a : F i r^2 = 1 := by rw [sym i r,value r hr,if_neg (show r ≠ i by rintro rfl; contradiction),add_zero]
      have b : F j r^2 = 1 := by rw [sym j r,value r hr,if_neg (show r ≠ j by rintro rfl; contradiction),add_zero]
      linarith only [a,b,sq_nonneg (F i r+F j r)])
    rw [sum_const,nsmul_eq_mul] at clean
    have lo : 2*(↑(S+60 : ℤ) : ℝ) ≤ ∑ t, (F i t-F j t)^2 := by
      unfold F
      push_cast at e ⊢
      linarith only [e,parse,show (A i j : ℝ) ≤ 1 by exact_mod_cast ij]
    refine ⟨lo,?_⟩
    rw [← sum_add_sum_compl C] at lo
    push_cast at lo ⊢
    linarith only [lo,clean]
  refine ⟨variance T Cᶜ F _ ht (fun i hi j hj ne => (dist i hi j hj ne).2),?_⟩
  have v := variance T univ F _ ht (fun i hi j hj ne => (dist i hi j hj ne).1)
  have cut (i) (hi : i ∈ T) : ∑ j, F i j^2 = C.card + ∑ j ∈ Cᶜ, F i j^2 := by
    rw [← sum_add_sum_compl C]
    congr 1
    have e (j) (hj : j ∈ C) : F i j^2 = 1 := by
      have ne : j ≠ i := by rintro rfl; exact (diagT _ hi).1 hj
      rw [sym i j,value j hj,if_neg ne,add_zero]
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul,mul_one]
  rw [sum_congr rfl cut,sum_add_distrib,sum_const,nsmul_eq_mul] at v
  linarith only [v]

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


private def GoodSize (m : ℕ) : Prop := m = 34 ∨ m = 37 ∨ m = 38 ∨ m = 39 ∨ m = 40 ∨ m = 41 ∨ m = 42 ∨ m = 43 ∨ m = 45 ∨ m = 46 ∨ m = 47 ∨ m = 48 ∨ m = 49 ∨ m = 50

private lemma allocation (size : GoodSize m) :
    ∃ d : ℤ, Even d ∧ ∃ D R : Option V → ℝ,
      (∑ i, D i) = (↑((vN+1)*(vN+234)-4*(2-G.Q p-3*G.T p)-
        30*(3*vN+2*G.T p-1)-(vN+234)*d : ℤ) : ℝ) ∧
      (∑ i, R i) = (↑((vN+45)*d+G.sc^2-(2*vN+82)*G.sc : ℤ) : ℝ) ∧
      Costs (Matrix.of G.B) G.K (G.clean.image some) (vN+9) D R := by
  let A := Matrix.of G.B
  let C := G.clean.image (some : V → Option V)
  have sizeA : vN+9 = (Fintype.card (Option V) : ℤ)+8 := by simp; ring
  have irr : Irrational (Real.sqrt (↑(vN+9) : ℝ)) := by
    rw [irrational_sqrt_intCast_iff_of_nonneg (by omega)]
    rintro ⟨a,ha⟩
    unfold GoodSize at size
    rcases show 144 < vN+9 ∧ vN+9 < 169 ∨ 169 < vN+9 ∧ vN+9 < 196 ∨
        196 < vN+9 ∧ vN+9 < 225 by omega with q|q|q
    · rcases le_or_gt a (-13) with l|l <;> rcases le_or_gt a 12 with b|b <;> nlinarith
    · rcases le_or_gt a (-14) with l|l <;> rcases le_or_gt a 13 with b|b <;> nlinarith
    · rcases le_or_gt a (-15) with l|l <;> rcases le_or_gt a 14 with b|b <;> nlinarith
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

private def y (i : V) : ℤ := -G.x p i
private def z (i : V) := G.w i / 2
private def ell := ∑ i, G.y i * G.z i
private def ee := ∑ i, G.y i * (-G.R p i)
private def Z (i : V) := ∑ j, G.A i j * G.z j
private def zz := ∑ i, G.z i ^ 2
private def thin := univ.filter fun i => G.y i = 0 ∧ G.z i = 1
private def countThin : ℤ := G.thin.card

private def massK (i : Option V) := ∑ j, G.K i j
private def clearSet := G.clean.image (some : V → Option V)
private lemma clearSize : (G.clearSet.card : ℤ) = G.sc := by
  simp [clearSet,sc,card_image_of_injective _ (Option.some_injective _)]

private lemma totalMass : ∑ i, G.massK i = 2*vN+2-4*(G.Q p + G.T p) := by
  unfold massK
  rw [Fintype.sum_option]
  simp only [Fintype.sum_option,K,sum_add_distrib,sum_sub_distrib,sum_neg_distrib,
    sum_ite_eq,mem_univ,if_true,← mul_sum]
  have h := G.totalW
  unfold W BookGraph.w T Q at *
  linarith only [h]

private lemma nonnegK (i j) : 0 ≤ G.K i j := by
  cases i with
  | none => cases j with
    | none => exact show (0 : ℤ) ≤ 2 by decide
    | some j => exact neg_nonneg.mpr (G.offsetNonpositive j)
  | some i =>
    cases j with
    | none => exact neg_nonneg.mpr (G.offsetNonpositive i)
    | some j =>
      have := G.E_nonneg i j
      obtain ⟨ox,oy⟩ := G.offsetRange i
      simp only [K]
      interval_cases G.x p i <;> split <;> norm_num <;> omega

private lemma diagK (i) : 2*G.K i i + 15*G.B i i ≤ 45 := by
  cases i with
  | none => simp [B,K]
  | some i =>
    simp only [K,B,G.ed,G.loopless,if_true]
    obtain ⟨ox,oy⟩ := G.offsetRange i
    interval_cases G.x p i <;> norm_num

private lemma upperB (i j) : G.B i j ≤ 1 + (if i = j then 2 else 0) := by
  cases i with
  | none => cases j <;> simp [B]
  | some i =>
    cases j with
    | none => simp [B]
    | some j =>
      simp only [B,Option.some.injEq]
      have := G.offsetNonpositive i
      split
      · subst j; rw [G.loopless]; omega
      have := G.zero_one i j; omega

private lemma offB (i j) (ne : i ≠ j) : G.B i j = -1 ∨ G.B i j = 1 := by
  cases i with
  | none => cases j <;> simp_all [B]
  | some i =>
    cases j with
    | none => simp [B]
    | some j => simp only [B,if_neg (show i ≠ j by simpa using ne)]; have := G.zero_one i j; omega

private structure Frame (G : BookGraph (4*m+11) m (m+5)) (k : ℤ) : Prop where
  size : GoodSize m
  total : G.T p = -2*k
  pos : 1 ≤ k

namespace Frame
variable {G : BookGraph (4*m+11) m (m+5)} {k : ℤ} (C : Frame G k)
include C

private lemma basis : G.massK none = 2+2*k := by
  simp only [massK,Fintype.sum_option,K,sum_neg_distrib]
  change 2 + -G.T p = _
  rw [C.total]; ring

private lemma row (i : V) :
    G.massK (some i) = G.w i - 4*G.x p i - G.x p i^2 ∧
    0 ≤ G.massK (some i) ∧ G.massK (some i) ≤ 2*k+4 ∧
    (if i ∈ G.clean then G.massK (some i) = 0 else
      if i ∈ G.thin then G.massK (some i) = 2 else 4 ≤ G.massK (some i)) := by
  have e : G.massK (some i) = G.w i - 4*G.x p i - G.x p i^2 := by
    simp [massK,Fintype.sum_option,K,BookGraph.w,sum_sub_distrib]; ring
  have a : G.T p ≤ G.S p i + G.x p i := by
    have h := sum_le_sum (s := univ) (fun j _ =>
      show G.x p j ≤ G.A i j*G.x p j + (if i = j then G.x p j else 0) by
        by_cases ij : i = j
        · subst j; simp [G.loopless]
        rw [if_neg ij]
        have := G.offsetNonpositive j
        rcases G.zero_one i j with u|u <;> rw [u] <;> omega)
    rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ _)] at h
    exact h
  have w := G.rowW i
  obtain ⟨ox,oy⟩ := G.offsetRange i
  have := G.w_nonneg i
  rw [C.total] at a w
  refine ⟨e,?_⟩
  rw [e]
  have u : G.x p i = -2 ∨ G.x p i = -1 ∨ G.x p i = 0 := by omega
  by_cases hc : i ∈ G.clean
  · rw [if_pos hc,(mem_filter.mp hc).2.1,(mem_filter.mp hc).2.2]
    have := C.pos
    omega
  rw [if_neg hc]
  by_cases ht : i ∈ G.thin
  · rw [if_pos ht]
    have xi := neg_eq_zero.mp (mem_filter.mp ht).2.1
    have wi := (mem_filter.mp ht).2.2
    unfold z at wi
    rw [xi] at w ⊢
    have := C.pos
    omega
  rw [if_neg ht]
  have cc : ¬(G.x p i = 0 ∧ G.w i = 0) := fun h => hc (mem_filter.mpr ⟨mem_univ _,h⟩)
  have tt : ¬(-G.x p i = 0 ∧ G.w i/2 = 1) := fun h => ht (mem_filter.mpr ⟨mem_univ _,h⟩)
  rcases u with h|h|h <;> rw [h] at w a ⊢ <;> omega

private lemma cap (i) : G.massK i ≤ 2*k+4 := by
  cases i with
  | none => rw [C.basis]; omega
  | some i => exact (C.row i).2.2.1

private lemma lower (i) (ni : i ∉ G.clearSet) : 0 < G.massK i := by
  cases i with
  | none => rw [C.basis]; have := C.pos; omega
  | some i =>
    have e := (C.row i).2.2.2
    simp [clearSet] at ni
    rw [if_neg ni] at e
    split at e <;> omega

end Frame

private def chargeD (d : ℤ) := (vN+1-d)*(vN+234)-4*(2-G.Q p-3*G.T p)-30*(3*vN+2*G.T p-1)
private def chargeR (d : ℤ) := (vN+45)*d+G.sc^2-(2*vN+82)*G.sc

private theorem totalOffset : 0 ≤ G.Q p + G.T p := by
  rw [Q,T,← sum_add_distrib]
  exact sum_nonneg fun i _ => by linarith only [convexInt (-G.x p i)]

namespace Frame
variable {G : BookGraph (4*m+11) m (m+5)} {k : ℤ} (C : Frame G k)
include C

-- Apply the squared norm estimate to every nonzero row of K.
private lemma individual (D R : Option V → ℝ)
    (cost : Costs (Matrix.of G.B) G.K G.clearSet (vN+9) D R)
    (i) (ni : i ∉ G.clearSet) :
    (↑(vN+174-4*(2*k+4)-30*G.massK i : ℤ) : ℝ) ≤ ∑ j, (G.K i j : ℝ)*D j := by
  let f := G.K i
  let M := 2*k+4
  have pos : 0 < G.massK i := C.lower i ni
  have a : ∑ j, ∑ r, f j*f r*G.K j r ≤ M * ∑ j, f j^2 := by
    have e := sum_le_sum (s := univ) (fun j _ => sum_le_sum (s := univ) (fun r _ =>
      show 2*(f j*f r*G.K j r) ≤ f j^2*G.K j r + f r^2*G.K r j by
        rw [G.symK r j]
        linarith only [mul_nonneg (sq_nonneg (f j-f r)) (G.nonnegK j r)]))
    simp only [← mul_sum,sum_add_distrib] at e
    have u : (∑ j, ∑ r, f r^2*G.K r j) = ∑ r, f r^2*G.massK r := by
      rw [sum_comm]; simp only [← mul_sum,massK]
    have b := sum_le_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (C.cap j) (sq_nonneg (f j)))
    rw [← sum_mul] at b
    change 2*_ ≤ (∑ j, f j^2*G.massK j) + _ at e
    rw [u] at e
    unfold M; linarith only [e,b]
  have b := sum_le_sum (s := univ) (fun j _ => sum_le_sum (s := univ) (fun r _ =>
    show (if j = r then (vN+174)*f j^2 else 0)-4*(f j*f r*G.K j r)-30*(f j*f r) ≤
      f j*f r*((if j = r then vN+9+225 else 0)-4*G.K j r-30*G.B j r) by
      have l := mul_le_mul_of_nonneg_left (G.upperB j r)
        (show 0 ≤ f j*f r from mul_nonneg (G.nonnegK i j) (G.nonnegK i r))
      by_cases ne : j = r
      · subst r; simp only [if_true] at l ⊢; linarith only [l]
      simp only [if_neg ne] at l ⊢; linarith only [l]))
  simp only [sum_sub_distrib,sum_ite_eq,mem_univ,if_true,← mul_sum,← sum_mul] at b
  have c : G.massK i ≤ ∑ j, f j^2 := sum_le_sum fun j _ => convexInt _
  by_cases bound : 0 ≤ vN+174-4*M
  case neg =>
    refine le_trans (b := 0) ?_ (sum_nonneg fun j _ =>
      mul_nonneg (Int.cast_nonneg (G.nonnegK _ _)) (cost.dn j))
    unfold M at bound
    exact_mod_cast (show vN+174-4*(2*k+4)-30*G.massK i ≤ 0 by omega)
  have lb : G.massK i * (vN+174-4*(2*k+4)-30*G.massK i) ≤
      ∑ j, ∑ r, f j*f r*((if j = r then vN+9+225 else 0)-4*G.K j r-30*G.B j r) := by
    have v := mul_le_mul_of_nonneg_left c bound
    change (∑ j, f j)*_ ≤ _
    change (vN+174-4*M)*(∑ j, f j) ≤ _ at v
    unfold M at a v
    change (∑ j, f j)*(vN+174-4*(2*k+4)-30*(∑ j, f j)) ≤ _
    linarith only [a,b,v]
  have z := cost.weighted i (G.nonnegK i)
  simp only [Matrix.of_apply,← Int.cast_sum] at z
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < G.massK i by exact_mod_cast pos)
  rw [← Int.cast_mul]
  exact (Int.cast_le.mpr lb).trans z

private lemma allRows (D R : Option V → ℝ)
    (cost : Costs (Matrix.of G.B) G.K G.clearSet (vN+9) D R) :
    (↑((vN+1-G.sc)*(vN+174-4*(2*k+4))-30*(2*vN+2) : ℤ) : ℝ) ≤
      ∑ i, (G.massK i : ℝ)*D i := by
  have a := sum_le_sum (s := univ) (fun i _ =>
    show (↑((vN+174-4*(2*k+4))-(if i ∈ G.clearSet then vN+174-4*(2*k+4) else 0)-
        30*G.massK i : ℤ) : ℝ) ≤ ∑ j, (G.K i j : ℝ)*D j by
      by_cases t : i ∈ G.clearSet
      · rw [if_pos t,sub_self]
        refine le_trans (b := 0) ?_ (sum_nonneg fun j _ => mul_nonneg
          (Int.cast_nonneg (G.nonnegK i j)) (cost.dn j))
        have h : 0 ≤ G.massK i := sum_nonneg fun j _ => G.nonnegK _ _
        exact_mod_cast (show 0-30*G.massK i ≤ 0 by omega)
      rw [if_neg t,sub_zero]; exact C.individual D R cost i t)
  rw [sum_comm (f := fun i j => (G.K i j : ℝ)*D j)] at a
  simp only [← Int.cast_sum,sum_sub_distrib,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,card_univ,nsmul_eq_mul,Fintype.card_option,Fintype.card_fin,
    ← mul_sum,← sum_mul,G.totalMass,G.clearSize] at a
  have eq (j) : ∑ i, G.K i j = G.massK j := sum_congr rfl fun i _ => G.symK i j
  simp only [eq] at a
  refine le_trans ?_ a
  apply Int.cast_le.mpr
  push_cast; linarith only [G.totalOffset]

-- For four low vertices, pay for mass above four using the diagonal
-- bound. The two-unit rows determine the total excess above four.
private lemma specialRows (D R : Option V → ℝ)
    (cost : Costs (Matrix.of G.B) G.K G.clearSet (vN+9) D R)
    (two : k = 2) (degrees : ∀ i, G.x p i = -1 ∨ G.x p i = 0) :
    ∑ i, (G.massK i : ℝ)*D i ≤ 4*(∑ i, D i) +
      (↑((2*vN+2-4*(vN+1-G.sc)+2*G.countThin)*(vN+144-G.sc)+1056 : ℤ) : ℝ) := by
  subst k
  let b := vN+144-G.sc
  have nb : 0 ≤ b := by unfold b; have := G.scMax; omega
  have pt (i : V) :
      (G.massK (some i) : ℝ)*D (some i) ≤ 4*D (some i) +
        (↑((G.massK (some i)-4+(if i ∈ G.clean then 4 else 0)+(if i ∈ G.thin then 2 else 0))*b -
          208*G.x p i : ℤ) : ℝ) := by
    have h := (C.row i).2.2.2
    have nn := cost.dn (some i)
    by_cases hc : i ∈ G.clean
    · have nt : i ∉ G.thin := by
        intro u
        have zt := (mem_filter.mp u).2.2
        simp [z,(mem_filter.mp hc).2.2] at zt
      rw [if_pos hc] at h
      rw [if_pos hc,if_neg nt,(mem_filter.mp hc).2.1,h]
      push_cast; linarith only [nn]
    rw [if_neg hc] at h ⊢
    by_cases ht : i ∈ G.thin
    · rw [if_pos ht] at h
      rw [if_pos ht,neg_eq_zero.mp (mem_filter.mp ht).2.1,h]; push_cast; linarith only [nn]
    rw [if_neg ht] at h ⊢
    have ub := cost.upper (some i) (by simpa [clearSet])
    rw [G.clearSize] at ub
    simp only [Matrix.of_apply,B,K,G.loopless,G.ed,if_true] at ub
    have cap := C.cap (some i)
    have a := mul_le_mul_of_nonneg_left ub
      (show 0 ≤ (G.massK (some i) : ℝ)-4 by exact_mod_cast sub_nonneg.mpr h)
    unfold b
    rcases degrees i with u|u <;> rw [u] at a ⊢ <;> push_cast at a ⊢ <;>
      linarith only [a,show (G.massK (some i) : ℝ) ≤ 8 by exact_mod_cast cap]
  have base := cost.upper none (by simp [clearSet])
  rw [G.clearSize] at base
  simp only [Matrix.of_apply,B,K] at base
  have a := sum_le_sum (s := univ) (fun i _ => pt i)
  simp only [sum_add_distrib,← Int.cast_sum,sum_sub_distrib,← sum_mul,← mul_sum,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at a
  have q : ∑ i, G.massK (some i) ≤ 2*vN+2-6 := by
    have e := G.totalMass
    rw [Fintype.sum_option,C.basis] at e
    linarith only [e,G.totalOffset]
  have t : ∑ i, G.x p i = -4 := C.total
  rw [t] at a
  have qb := mul_le_mul_of_nonneg_right q nb
  rw [Fintype.sum_option,Fintype.sum_option,C.basis]
  unfold b at a qb
  unfold countThin sc at *
  push_cast at base a ⊢
  have cast := (Int.cast_le (R := ℝ)).mpr qb
  push_cast at cast
  linarith only [base,a,cast]

end Frame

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

open SignedSpectrum
local notation "vN" => (4*(m : ℤ)+11)
local notation "W'" => Option V

private lemma vanish (i) {c} (hc : c ∈ G.clearSet) :
    ∑ j, G.K i j*G.B j c = 0 := by
  obtain ⟨c,hc0,rfl⟩ := mem_image.mp hc
  let A := Matrix.of G.B
  have e := congrArg (fun M : Matrix W' W' ℤ => M i (some c)) (Matrix.mul_assoc A A A)
  change (A*A*A) i (some c) = (A*(A*A)) i (some c) at e
  have sq (u v) : (A*A) u v = (if u = v then vN+9 else 0)-4*G.K u v := G.squareB u v
  conv_lhs at e => rw [Matrix.mul_apply]
  conv_rhs at e => rw [Matrix.mul_apply]
  simp only [sq,G.symK _ (some c),G.zeroK hc0,sub_mul,ite_mul,mul_ite,
    zero_mul,mul_zero,sub_zero,sum_sub_distrib,sum_ite_eq,sum_ite_eq',mem_univ,if_true,
    mul_assoc,← mul_sum] at e
  simp only [A,Matrix.of_apply] at e
  linarith only [e]

private lemma clearB {i c} (ni : i ∉ G.clearSet) (hc : c ∈ G.clearSet) :
    G.B i c = -1 ∨ G.B i c = 1 :=
  G.offB i c (by rintro rfl; contradiction)

private lemma zeroCol {j} (hj : j ∈ G.clearSet) (i) : G.K i j = 0 := by
  obtain ⟨j,hj0,rfl⟩ := mem_image.mp hj
  rw [G.symK,G.zeroK hj0]

namespace Frame
variable {G : BookGraph (4*m+11) m (m+5)} {k : ℤ} (C : Frame G k)
include C

-- On every clean column the positive and negative signs split the row mass equally.
private lemma side (i) {c} (hc : c ∈ G.clearSet) (s : ℤ) (hs : s = -1 ∨ s = 1) :
    ∑ j, (if G.B j c = s then G.K i j else 0) ≤ k+2 := by
  have a := sum_le_sum (s := univ) (fun j _ =>
    show 2*(if G.B j c = s then G.K i j else 0) ≤ G.K i j + s*(G.K i j*G.B j c) by
      by_cases hj : j ∈ G.clearSet
      · simp [G.zeroCol hj]
      rcases G.clearB hj hc with h|h <;> rcases hs with rfl|rfl <;> rw [h] <;> norm_num <;> omega)
  rw [← mul_sum,sum_add_distrib,← mul_sum,G.vanish i hc] at a
  change _ ≤ G.massK i + _ at a
  have := C.cap i
  omega

-- If two different pairs meet, the signed sum of three rows has
-- magnitude three on every clean column and is odd everywhere else.
private lemma three (i j r : W') (ij : i ≠ j) (ir : i ≠ r) (jr : j ≠ r)
    (ni : i ∉ G.clearSet) (nj : j ∉ G.clearSet)
    (same : ∀ c ∈ G.clearSet, G.B i c = -G.B j c ∧ G.B i c = -G.B r c)
    (big : (m : ℤ)+8+k < G.sc) : False := by
  have cp : 0 < G.clearSet.card := by have := G.clearSize; have := C.pos; omega
  obtain ⟨c,hc⟩ := card_pos.mp cp
  have cap : G.K i j + G.K i r ≤ k+2 := by
    have e := sum_le_sum_of_subset_of_nonneg
      (f := fun t => if G.B t c = G.B j c then G.K i t else 0)
      (subset_univ ({j,r} : Finset W')) (fun t _ _ => by split; exact G.nonnegK _ _; omega)
    rw [sum_pair jr,show G.B r c = G.B j c by have := same c hc; omega,if_pos rfl,if_pos rfl] at e
    exact e.trans (C.side i hc _ (G.clearB nj hc))
  have odd (u : W') (t) : ∃ a : ℤ, G.B u t = 2*a+1 := by
    cases u with
    | none => cases t with
      | none => exact ⟨-1,rfl⟩
      | some _ => exact ⟨0,rfl⟩
    | some u =>
      cases t with
      | none => exact ⟨0,rfl⟩
      | some v =>
        simp only [B]
        split
        · exact ⟨G.A u v+1+G.x p u,by ring⟩
        exact ⟨G.A u v-1,by ring⟩
  have lo := sum_le_sum (s := univ) (fun t _ => show
      1+(if t ∈ G.clearSet then 8 else 0) ≤ (-G.B i t + G.B j t + G.B r t)^2 by
    split
    · rename_i ht
      obtain ⟨e,g⟩ := same t ht
      rcases G.clearB ni ht with a|a <;> rw [show G.B j t = -G.B i t by omega,
        show G.B r t = -G.B i t by omega,a] <;> norm_num
    obtain ⟨a,ha⟩ := odd i t
    obtain ⟨b,hb⟩ := odd j t
    obtain ⟨d,hd⟩ := odd r t
    rw [ha,hb,hd]
    nlinarith only [convexInt (-a+b+d+1)])
  have dot (u v : W') : ∑ t, G.B u t*G.B v t = (if u = v then vN+9 else 0)-4*G.K u v := by
    simp_rw [G.symB v]
    exact G.squareB u v
  simp only [show ∀ x y z : ℤ, (-x+y+z)^2 = x*x+y*y+z*z-2*(x*y)-2*(x*z)+2*(y*z)
    from fun _ _ _ => by ring,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one,card_univ,
    Fintype.card_option,Fintype.card_fin,dot,if_neg ij,if_neg ir,if_neg jr,if_true,G.clearSize] at lo
  have := G.nonnegK i i
  have := G.nonnegK j j
  have := G.nonnegK r r
  have := G.nonnegK j r
  omega

private lemma ends (big : (m : ℤ)+8+k < G.sc) (t : V) (ht : t ∈ G.thin) :
    ∃ i j : W', i ≠ j ∧ i ∉ G.clearSet ∧ j ∉ G.clearSet ∧
      (∀ c ∈ G.clearSet, G.B i c = -G.B j c) ∧
      (∀ r, G.K (some t) r = (if i = r then 1 else 0) + (if j = r then 1 else 0)) := by
  have w : G.massK (some t) = 2 := by
    have h := (C.row t).2.2.2
    have nt : t ∉ G.clean := by
      intro c
      have := (mem_filter.mp ht).2.2
      simp [z,(mem_filter.mp c).2.2] at this
    rwa [if_neg nt,if_pos ht] at h
  obtain ⟨i,j,e⟩ := rowTwo _ (G.nonnegK (some t)) w
  have ni : i ∉ G.clearSet := by intro h; have := e i; rw [G.zeroCol h,if_pos rfl] at this; split_ifs at this <;> omega
  have nj : j ∉ G.clearSet := by intro h; have := e j; rw [G.zeroCol h,if_pos rfl] at this; split_ifs at this <;> omega
  have opp (c) (hc : c ∈ G.clearSet) : G.B i c = -G.B j c := by
    have h := G.vanish (some t) hc
    simp only [e,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,sum_ite_eq,mem_univ,if_true] at h
    omega
  refine ⟨i,j,?_,ni,nj,opp,e⟩
  rintro rfl
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < G.clearSet.card by have := G.clearSize; have := C.pos; omega)
  have := opp c hc
  have := G.clearB ni hc
  omega

private lemma incidentSum (big : (m : ℤ)+8+k < G.sc) (T : Finset V)
    (sub : T ⊆ G.thin) (inj : ∀ i ∈ T, ∀ j ∈ T, G.K (some i) = G.K (some j) → i = j)
    (D R : W' → ℝ) (cost : Costs (Matrix.of G.B) G.K G.clearSet (vN+9) D R) :
    (↑((vN+114-4*(k+2))*T.card : ℤ) : ℝ) ≤ ∑ j, D j := by
  have pointed (t) (ht : t ∈ T) (i) (hit : G.K (some t) i ≠ 0) :
      ∃ j, i ≠ j ∧ i ∉ G.clearSet ∧ j ∉ G.clearSet ∧
      (∀ c ∈ G.clearSet, G.B i c = -G.B j c) ∧
      (∀ r, G.K (some t) r = (if i = r then 1 else 0) + (if j = r then 1 else 0)) := by
    obtain ⟨u,v,ne,nu,nv,opp,e⟩ := C.ends big t (sub ht)
    by_cases h : u = i
    · subst u; exact ⟨v,ne,nu,nv,opp,e⟩
    have a : v = i := by by_contra b; simp [e,h,b] at hit
    subst v
    exact ⟨u,ne.symm,nv,nu,fun c hc => by have := opp c hc; omega,fun r => by rw [e,add_comm]⟩
  have use (i) : ∑ t ∈ T, G.K (some t) i ≤ 1 := by
    by_cases h : ∀ t ∈ T, G.K (some t) i = 0
    · rw [sum_eq_zero h]; omega
    push Not at h
    obtain ⟨t,ht,hit⟩ := h
    obtain ⟨j,ij,ni,nj,oj,ej⟩ := pointed t ht i hit
    rw [sum_eq_single_of_mem t ht]
    · simp [ej,ij.symm]
    intro u hu ne
    by_contra bad
    obtain ⟨r,ir,_,_,or',er⟩ := pointed u hu i bad
    have jr : j ≠ r := by
      rintro rfl
      exact ne (inj _ hu _ ht (funext fun a => (er a).trans (ej a).symm))
    exact C.three i j r ij ir jr ni nj (fun c hc => ⟨oj c hc,or' c hc⟩) big
  have lower := sum_le_sum (s := T) (fun t ht =>
    show (↑(vN+114-4*(k+2) : ℤ) : ℝ) ≤ ∑ r, (G.K (some t) r : ℝ)*D r by
      obtain ⟨i,j,ne,ni,nj,_,e⟩ := C.ends big t (sub ht)
      obtain ⟨c,hc⟩ := card_pos.mp (show 0 < G.clearSet.card by have := G.clearSize; have := C.pos; omega)
      have a := single_le_sum (f := fun r => if G.B r c = G.B j c then G.K i r else 0)
        (fun r _ => by split; exact G.nonnegK _ _; omega) (mem_univ j)
      rw [if_pos rfl] at a
      have b := a.trans (C.side i hc _ (G.clearB nj hc))
      have ub := G.upperB i j
      rw [if_neg ne] at ub
      have d := G.diagK i
      have d := G.diagK j
      have price : vN+114-4*(k+2) ≤ pairValue (Matrix.of G.B) G.K (vN+9) i j := by
        simp only [pairValue,Matrix.of_apply]; omega
      simp only [e,Int.cast_add,Int.cast_ite,Int.cast_one,Int.cast_zero,add_mul,ite_mul,zero_mul,
        one_mul,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
      exact (Int.cast_le.mpr price).trans (cost.pair i j ne ⟨some t,e⟩))
  rw [sum_const,nsmul_eq_mul,mul_comm,sum_comm] at lower
  push_cast
  push_cast at lower
  refine lower.trans (sum_le_sum fun i _ => ?_)
  rw [← sum_mul,← Int.cast_sum]
  exact mul_le_of_le_one_left (cost.dn _) (by exact_mod_cast use i)

private lemma charge (big : (m : ℤ)+8+k < G.sc) :
    ∃ d r : ℤ, Even d ∧ 0 ≤ G.chargeD d ∧ 0 ≤ G.chargeR d ∧
      (vN+114-4*(k+2))*r ≤ G.chargeD d ∧
      (G.countThin-r)*(vN+69-2*G.sc) ≤ G.chargeR d ∧
      (G.countThin-r)*(vN+69)-G.countThin*G.sc ≤ G.chargeR d ∧
      (vN+1-G.sc)*(vN+174-4*(2*k+4))-30*(2*vN+2) ≤ (2*k+4)*G.chargeD d ∧
      (k = 2 → (∀ i, G.x p i = -1 ∨ G.x p i = 0) →
        (vN+1-G.sc)*(vN+174-4*(2*k+4))-30*(2*vN+2) ≤ 4*G.chargeD d +
        (2*vN+2-4*(vN+1-G.sc)+2*G.countThin)*(vN+144-G.sc)+1056) := by
  classical
  obtain ⟨d,ev,D,R,ds,rs,cost⟩ := G.allocation C.size
  have ds' : (∑ i, D i) = (G.chargeD d : ℝ) := by
    rw [ds]; unfold chargeD; congr 1; ring
  change (∑ i, R i) = (G.chargeR d : ℝ) at rs
  have a := sum_nonneg (s := univ) (fun i _ => cost.dn i)
  have b := sum_nonneg (s := univ) (fun i _ => cost.rn i)
  rw [ds',← Int.cast_zero (R := ℝ),Int.cast_le] at a
  rw [rs,← Int.cast_zero (R := ℝ),Int.cast_le] at b
  let f := fun t => G.K (some t)
  let Y := G.thin.image f
  obtain ⟨T,sub,inj,img⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := f) (↑G.thin) Y (by intro x hx; exact mem_image.mp hx)
  have ub := C.incidentSum big T sub (fun _ hi _ hj e => inj hi hj e) D R cost
  rw [ds'] at ub
  refine ⟨d,T.card,ev,a,b,Int.cast_le.mp ub,?_⟩
  suffices z : (G.countThin-T.card)*(vN+69-2*G.sc) ≤ G.chargeR d ∧
      (G.countThin-T.card)*(vN+69)-G.countThin*G.sc ≤ G.chargeR d by
    refine ⟨z.1,z.2,?_,?_⟩
    · have e := sum_le_sum (s := univ) (fun i _ =>
        mul_le_mul_of_nonneg_right (show (G.massK i : ℝ) ≤ ↑(2*k+4 : ℤ) by exact_mod_cast C.cap i) (cost.dn i))
      rw [← mul_sum,ds'] at e
      exact_mod_cast (C.allRows D R cost).trans e
    · intro h f
      have e := C.specialRows D R cost h f
      rw [ds'] at e
      rw [add_assoc (4*G.chargeD d)]
      exact_mod_cast (C.allRows D R cost).trans e
  -- Subtract the clean columns either before or after taking the variance.
  have bound (M L : ℤ) (choice : M = vN+69-2*G.sc ∧ L = 0 ∨ M = vN+69 ∧ L = G.sc) :
      (G.countThin-T.card)*M-G.countThin*L ≤ G.chargeR d := by
    let P := (M : ℝ)
    let Q' := (L : ℝ)
    have step (x) (hx : x ∈ Y) :
        (∑ _i ∈ G.thin.filter (fun t => f t = x), (P-Q')) - P ≤
          ∑ i ∈ G.thin.filter (fun t => f t = x), R (some i) := by
      let U := G.thin.filter fun t => f t = x
      obtain ⟨t,ht,et⟩ := mem_image.mp hx
      have nonempty : (U.image some).Nonempty :=
        ⟨_,mem_image_of_mem some (show t ∈ U from mem_filter.mpr ⟨ht,et⟩)⟩
      have di (i) (hi : i ∈ U.image some) :
          i ∉ G.clean.image some ∧ G.K i i = 0 ∧ Matrix.of G.B i i = 3 := by
        obtain ⟨i,hui,rfl⟩ := mem_image.mp hi
        obtain ⟨y,z⟩ := (mem_filter.mp (mem_filter.mp hui).1).2
        have nc : i ∉ G.clean := by
          intro h
          simp [BookGraph.z,(mem_filter.mp h).2.2] at z
        simp [K,G.ed,B,G.loopless,neg_eq_zero.mp y,nc]
      have e := cost.equal _ nonempty di (by
        intro i hi j hj ne
        obtain ⟨i,hui,rfl⟩ := mem_image.mp hi
        obtain ⟨j,huj,rfl⟩ := mem_image.mp hj
        refine ⟨(mem_filter.mp hui).2.trans (mem_filter.mp huj).2.symm,?_⟩
        simp only [Matrix.of_apply,B,if_neg (show i ≠ j by simpa using ne)]
        have := G.zero_one i j; omega)
      rw [card_image_of_injective _ (Option.some_injective _),
        card_image_of_injective _ (Option.some_injective _),sum_image (Option.some_injective _).injOn] at e
      change (∑ _i ∈ U, (P-Q')) - P ≤ ∑ i ∈ U, R (some i)
      rw [sum_const,nsmul_eq_mul]
      unfold P Q'
      rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold sc <;> push_cast at e ⊢ <;> linarith only [e]
    have z := sum_le_sum step
    have maps : ∀ t ∈ G.thin, f t ∈ Y := fun t ht => mem_image_of_mem f ht
    rw [sum_sub_distrib,sum_fiberwise_of_maps_to maps,sum_fiberwise_of_maps_to maps,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← img,card_image_of_injOn inj] at z
    have rn := sum_le_sum_of_subset_of_nonneg (f := fun i => R (some i))
      (subset_univ G.thin) (fun _ _ _ => cost.rn _)
    have goal : ((G.thin.card : ℝ)-T.card)*P-G.thin.card*Q' ≤ ∑ i, R i := by
      rw [Fintype.sum_option]; linarith only [z,rn,cost.rn none]
    rw [rs] at goal
    unfold P Q' at goal
    unfold countThin
    exact_mod_cast goal
  constructor
  · simpa only [mul_zero,sub_zero] using bound _ 0 (Or.inl ⟨rfl,rfl⟩)
  exact bound _ _ (Or.inr ⟨rfl,rfl⟩)

end Frame

private def excessBound (k c : ℤ) := min (2*k*k) (c-3*k)
private def lowBound (k c : ℤ) := if k = 2 then 6 else excessBound k c + 2*k

-- The two alternatives distinguish the presence of a vertex of degree 2m+2.
private def possible (m k c : ℤ) (b : Bool) : Prop :=
  if b then 1 ≤ k ∧ 4*k+2 ≤ c ∧ 2*m+8 ≤ c
  else 2 ≤ k ∧ 5*k ≤ 4*m+11 ∧
    k*(2*m+3-k) ≤ excessBound k c+lowBound k c+(k+1)*(c-3*k)

private instance (m k c : ℤ) (b : Bool) : Decidable (possible m k c b) := by
  unfold possible; split <;> infer_instance

private def lowerRows (m k c : ℤ) (b : Bool) :=
  if b then k*(4*m+14-2*c+2*k) else k*(6*m+20)-(2*k+2)*c-lowBound k c

private def allowance (n k c : ℤ) (b : Bool) :=
  (n+1)*(n+234)-4*(2+4*k)+4*(if b then c-4*k+1 else 0)-30*(3*n-4*k-1)

private def checkDimension (m k c d : ℤ) (b : Bool) : Bool :=
  let n := 4*m+11
  let X := allowance n k c b - (n+234)*d
  let Y := (n+45)*d-c*(2*n+82-c)
  let H := (n+1-c)*(n+174-4*(2*k+4))-30*(2*n+2)
  let P := n+114-4*(k+2)
  let L := n+69-2*c
  let r := X/P
  let t := min (r+Y/L) ((Y+r*(n+69))/(n+69-c))
  if 0 ≤ X ∧ 0 ≤ Y ∧ H ≤ (2*k+4)*X then
    decide (0 < P ∧ 0 < L ∧ (lowerRows m k c b ≤ k*t →
      b = false ∧ k = 2 ∧ 4*X+(2*n+2-4*(n+1-c)+2*t)*(n+144-c)+1056 < H))
  else true

-- Only even dimensions with nonnegative squared norms need to be tested.
private def checkSize (m k c : ℤ) (b : Bool) : Bool :=
  let n := 4*m+11
  let lo := c*(2*n+82-c)/(2*(n+45))
  let hi := allowance n k c b/(2*(n+234))
  if c ≤ n ∧ possible m k c b then
    (List.range (hi+1-lo).toNat).all (fun i => checkDimension m k c (2*(lo+i)) b)
  else true

private def checked (m : ℤ) :=
  (List.range 53).all (fun k => (List.range 212).all fun c =>
    checkSize m k c false && checkSize m k c true)

set_option maxHeartbeats 60000000 in
private lemma check34 : checked 34 := by decide +kernel
set_option maxHeartbeats 60000000 in
private lemma check37 : checked 37 := by decide +kernel
set_option maxHeartbeats 60000000 in
private lemma check38 : checked 38 := by decide +kernel
set_option maxHeartbeats 60000000 in
private lemma check39 : checked 39 := by decide +kernel
set_option maxHeartbeats 60000000 in
private lemma check40 : checked 40 := by decide +kernel
set_option maxHeartbeats 60000000 in
private lemma check41 : checked 41 := by decide +kernel
set_option maxHeartbeats 60000000 in
private lemma check42 : checked 42 := by decide +kernel
set_option maxHeartbeats 60000000 in
private lemma check43 : checked 43 := by decide +kernel
set_option maxHeartbeats 60000000 in
private lemma check45 : checked 45 := by decide +kernel
set_option maxHeartbeats 60000000 in
private lemma check46 : checked 46 := by decide +kernel
set_option maxHeartbeats 60000000 in
private lemma check47 : checked 47 := by decide +kernel
set_option maxHeartbeats 60000000 in
private lemma check48 : checked 48 := by decide +kernel
set_option maxHeartbeats 60000000 in
private lemma check49 : checked 49 := by decide +kernel
set_option maxHeartbeats 60000000 in
private lemma check50 : checked 50 := by decide +kernel

private lemma checks {m : ℕ} (size : GoodSize m) : checked m := by
  unfold GoodSize at size
  rcases size with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check34
  · exact check37
  · exact check38
  · exact check39
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check45
  · exact check46
  · exact check47
  · exact check48
  · exact check49
  · exact check50

namespace Frame
variable {G : BookGraph (4*m+11) m (m+5)} {k : ℤ} (C : Frame G k)
include C

private lemma counted (b : Bool) (pre : possible m k G.sc b)
    (many : lowerRows m k G.sc b ≤ k*G.countThin)
    (extra : G.Q p + G.T p ≤ if b then G.sc-4*k+1 else 0)
    (normal : b = false → ∀ i, G.x p i = -1 ∨ G.x p i = 0)
    (big : (m : ℤ)+8+k < G.sc) : False := by
  obtain ⟨d,r,⟨j,hj⟩,dx,dy,pair,sep,allSep,allD,special⟩ := C.charge big
  let c := G.sc
  let X := allowance vN k c b - (vN+234)*d
  let Y := (vN+45)*d-c*(2*vN+82-c)
  let H := (vN+1-c)*(vN+174-4*(2*k+4))-30*(2*vN+2)
  let P := vN+114-4*(k+2)
  let L := vN+69-2*c
  have x : G.chargeD d ≤ X := by
    unfold X allowance c chargeD
    rw [C.total] at extra ⊢
    linarith only [extra]
  have y : G.chargeR d = Y := by unfold chargeR Y c; ring
  rw [y] at dy sep allSep
  have size := C.size
  have cap := G.scMax
  have pos := C.pos
  have sk : k ≤ 52 ∧ G.sc ≤ 211 := by
    unfold GoodSize at size
    unfold possible at pre
    split at pre <;> omega
  have nn : 0 ≤ G.sc := by unfold sc; omega
  have tab := List.all_eq_true.mp (checks size) k.toNat (List.mem_range.mpr (by omega))
  have a := List.all_eq_true.mp tab G.sc.toNat (List.mem_range.mpr (by omega))
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ k),Int.toNat_of_nonneg nn,Bool.and_eq_true] at a
  have test : checkSize m k G.sc b := by cases b; exact a.1; exact a.2
  dsimp only [checkSize] at test
  rw [if_pos (And.intro cap pre)] at test
  let lo := c*(2*vN+82-c)/(2*(vN+45))
  let hi := allowance vN k c b/(2*(vN+234))
  have lj : lo ≤ j := Int.ediv_le_of_le_mul (by omega) (by unfold Y at dy; rw [hj] at dy; linarith only [dy])
  have uj : j ≤ hi := Int.le_ediv_of_mul_le (by omega) (by
    have e := dx.trans x; unfold X at e; rw [hj] at e; linarith only [e])
  have idx : (j-lo).toNat ∈ List.range (hi+1-lo).toNat := List.mem_range.mpr (by omega)
  have f := List.all_eq_true.mp test _ idx
  change checkDimension m k c (2*(lo+↑(j-lo).toNat)) b = true at f
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ j-lo),show 2*(lo+(j-lo)) = d by omega] at f
  have hp : H ≤ (2*k+4)*X := allD.trans (mul_le_mul_of_nonneg_left x (by omega))
  dsimp only [checkDimension] at f
  rw [if_pos ⟨dx.trans x,dy,hp⟩,decide_eq_true_eq] at f
  obtain ⟨pp,lp,rule⟩ := f
  change 0 < P at pp
  change 0 < L at lp
  have rb : r ≤ X/P := Int.le_ediv_of_mul_le pp (by rw [mul_comm]; exact pair.trans x)
  let t := min (X/P+Y/L) ((Y+X/P*(vN+69))/(vN+69-c))
  have ub : G.countThin ≤ t := by
    apply le_min
    · have h : G.countThin-r ≤ Y/L := Int.le_ediv_of_mul_le lp sep
      omega
    apply Int.le_ediv_of_mul_le (by unfold c; omega)
    unfold c
    linarith only [allSep,mul_le_mul_of_nonneg_right rb (by omega : 0 ≤ vN+69)]
  obtain ⟨zero,two,lt⟩ := rule (many.trans (mul_le_mul_of_nonneg_left ub (by omega)))
  apply lt.not_ge
  change H ≤ 4*X+(2*vN+2-4*(vN+1-G.sc)+2*t)*(vN+144-G.sc)+1056
  unfold H c
  linarith only [x,special two (normal zero),
    mul_le_mul_of_nonneg_right ub (by omega : 0 ≤ vN+144-G.sc)]

end Frame

private lemma twoDegrees (size : GoodSize m) (i : V) :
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
  -- All non-clean vertices of full degree have positive even deficit.
  -- The saturated vertex also accounts for the offsets of all other vertices.
  obtain ⟨a,ha⟩ := even_sym G.A G.symm G.loopless
  have ht : G.T p = 2*a-vN*p := by
    simp only [T,x,deg,sum_sub_distrib,ha,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast; ring
  have wi : G.w i = -G.T p-2 := by
    rw [w,T,← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (G.x p) (mem_univ i)]
    rw [G.ed,xi,sum_congr rfl (fun j hj => (G.bottomSaturation i xi).1 j
      (mem_erase.mp hj).1.symm),sum_neg_distrib]; ring
  have pt (j) : 2 + G.x p j - 2*(if j ∈ G.clean then 1 else 0) +
      (if i = j then G.w i else 0) ≤ G.w j := by
    by_cases h : i = j
    · subst j; rw [xi,if_pos rfl]; split <;> omega
    rw [if_neg h]
    have := G.w_nonneg j
    have := G.offsetRange j
    have e := G.rowW j
    rw [ht,show vN*p = 2*(vN*(m+2)) by ring] at e
    by_cases c : j ∈ G.clean
    · rw [if_pos c]; omega
    rw [if_neg c]
    have : G.x p j ≠ 0 ∨ G.w j ≠ 0 := by
      by_contra! h'; exact c (mem_filter.mpr ⟨mem_univ _,h'⟩)
    rcases show G.x p j = -2 ∨ G.x p j = -1 ∨ G.x p j = 0 by omega with f|f|f <;>
      rw [f] at e <;> omega
  have w := sum_le_sum (s := univ) (fun j _ => pt j)
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true] at w
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,
    ← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,mul_one] at w
  change (↑(4*m+11) : ℤ) * 2 + G.T p - 2*G.sc + G.w i ≤ G.W at w
  rw [G.totalW,wi] at w
  have t : 2 ≤ G.T p + G.Q p := by
    rw [T,Q,← sum_add_distrib,← add_sum_erase _ _ (mem_univ i),xi]
    have nn := sum_nonneg (s := univ.erase i) (fun j _ =>
      show 0 ≤ G.x p j + G.x p j^2 by linarith only [convexInt (-G.x p j)])
    linarith only [nn]
  let k := vN*(m+2) - a
  have total : G.T p = -2*k := by rw [ht]; unfold k; ring
  have kp : 1 ≤ k := by have := G.w_nonneg i; omega
  have C : Frame G k := ⟨size,total,kp⟩
  have bound : 4*k+2 ≤ G.sc := by omega
  have many : vN+3-2*G.sc+2*k ≤ G.countThin := by
    have e := sum_le_sum (s := univ) (fun j _ =>
      show 4 - (if j ∈ G.clean then 4 else 0) - (if j ∈ G.thin then 2 else 0) +
          (if i = j then 2*k-2 else 0) ≤ G.massK (some j) by
        by_cases ij : i = j
        · subst j; rw [(C.row i).1,xi,if_pos rfl]; split_ifs <;> omega
        rw [if_neg ij]
        have h := (C.row j).2.2.2
        split_ifs at * <;> omega)
    simp only [sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,
      ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin] at e
    have full := G.totalMass
    rw [Fintype.sum_option,C.basis] at full
    unfold countThin sc
    omega
  have hm : 34 ≤ (m : ℤ) := by unfold GoodSize at size; omega
  apply C.counted true (by simp [possible,kp,bound,lb]) _ _ (by simp) (by omega)
  · exact mul_le_mul_of_nonneg_left (by linarith only [many] : 4*(m : ℤ)+14-2*G.sc+2*k ≤ G.countThin)
      (by omega : 0 ≤ k)
  simp only [if_true]; omega

private structure Profile (G : BookGraph (4*m+11) m (m+5)) (k : ℤ) : Prop where
  size : GoodSize m
  total : G.T p = -2*k

private lemma hasProfile (size : GoodSize m) : ∃ k, Profile G k := by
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

private lemma entries (i j : V) :
    G.K (some i) (some j) = G.E i j + (if i = j then 2*G.y i else 0) := by
  simp only [K,y]
  rcases G.twoDegrees C.size i with h|h <;> rw [h] <;> split <;> ring

private lemma rowK (i : V) : ∑ j, G.K (some i) j = G.w i + 3*G.y i := by
  rw [Fintype.sum_option]
  simp only [C.entries,sum_add_distrib,sum_ite_eq,mem_univ,if_true]
  change G.y i + (G.w i + _) = _
  ring

private lemma base : ∑ j, G.K none j = 2+2*k := by
  rw [Fintype.sum_option]; exact congrArg (2+·) C.sy

end Profile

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

private lemma lowSet {i j} (hi : i ∈ G.lows) (hj : j ∈ G.lows) (ne : i ≠ j) :
    G.lows = {i,j} := by
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · intro t ht; simp at ht; rcases ht with rfl|rfl <;> assumption
  rw [card_pair ne]; have := C.cardL; omega

private lemma noLowEdge {i c} (hi : i ∈ G.lows) (hc : c ∈ G.clean) : G.A i c = 0 := by
  obtain ⟨j,_,_,f⟩ := C.pairData hi
  have := (G.cz hc).1
  rw [f] at this
  have := G.a0 i c
  have := G.a0 j c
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
namespace Profile
variable {G : BookGraph (4*m+11) m (m+5)} {k : ℤ} (C : Profile G k)
include C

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
variable {G : BookGraph (4*m+11) m (m+5)} (C : Profile G 1)
include C

private lemma lowEdge {i} (hi : i ∈ G.lows) : G.z i = 1 := by
  by_contra hn
  have yi := G.low.mp hi
  have zi : G.z i = 0 := by have := C.zr i; omega
  have wi : G.w i = 1 := by rw [C.wz,yi,zi]; decide
  obtain ⟨t,ht⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ j, G.E i j ≠ 0 by
    change G.w i ≠ 0; omega)
  have et : 0 < G.E i t := by have := G.E_nonneg i t; omega
  have allT (c) (hc : c ∈ G.clean) : G.A t c = 1 := by
    apply G.fullLink _ et
    rw [C.cleanLink hi hc,C.noLowEdge hi hc,zi,wi]; decide
  have nt : G.y t = 0 := by
    rcases C.yr t with u|u
    · exact u
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < G.clean.card by have := C.mass; unfold sc at this; omega)
    have := C.noLowEdge (G.low.mpr u) hc
    have := allT c hc
    omega
  have b : G.A i t = 0 := by
    have := C.bound hi nt
    have := G.link0 i t
    have := C.zr t
    have := G.a0 i t
    omega
  obtain ⟨j,hj,ij,f⟩ := C.pairData hi
  have zt : G.z t = 1 := by
    have := C.balance (by decide) t i
    rw [G.E_symm t i] at this
    have := G.zero_one j t
    have ft := f t
    omega
  obtain ⟨u,eu,_,opp,_,_⟩ := C.partner (by decide) nt zt et
  have allU (c) (hc : c ∈ G.clean) : G.A u c = 1 := by
    have a := opp c hc; rw [C.noLowEdge hi hc] at a; omega
  have el : G.ell = 0 := by
    rw [← C.sumZ,C.lowSet hi hj ij,sum_pair ij,zi,f j,G.loopless]
    rw [f i,G.loopless,G.symm j i] at zi
    omega
  have ne : t ≠ u := by rintro rfl; rw [G.ed] at eu; omega
  have := G.seenCommon allT allU
  have := G.common ne
  have := C.lowerClean
  omega

private lemma lowPairBound {i j} (hi : i ∈ G.lows) (hj : j ∈ G.lows) : G.E i j ≤ 1 := by
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < G.clean.card by have := C.mass; unfold sc at this; omega)
  have a := single_le_sum (f := fun u => G.E i u-G.E i u*G.A u c)
    (fun u _ => by rcases G.zero_one u c with e|e <;> simp [e,G.E_nonneg]) (mem_univ j)
  rw [sum_sub_distrib,C.noLowEdge hj hc] at a
  change _ ≤ G.w i-G.links i c at a
  rw [C.wz,G.low.mp hi,C.cleanLink hi hc,C.noLowEdge hi hc,C.lowEdge hi] at a
  omega

-- With two low vertices, count the paths beginning with an incidence
-- of the deficit at i and ending with an edge. Their second moment has
-- a lower bound from common neighbours and an upper bound by commutation.
omit C in
private lemma pairMoment (G : BookGraph (4*m+11) m (m+5)) (i : V) :
    ∑ t, G.links i t ^ 2 = ∑ u, ∑ v, G.E i u*G.E i v*G.A2 u v := by
  simp only [links,pow_two,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [A2,mul_sum]
  exact sum_congr rfl fun t _ => by rw [G.symm v t]; ring

private lemma pairLower {i} (hi : i ∈ G.lows) :
    9*((m : ℤ)-1)+((m : ℤ)+5)*(∑ t, G.E i t^2)-12+4*G.red i-7*G.r i ≤
      ∑ t, G.links i t ^ 2 := by
  have wi : ∑ t, G.E i t = 3 := by
    change G.w i = 3; rw [C.wz,C.lowEdge hi,G.low.mp hi]; decide
  have point (u v) :
      ((m : ℤ)-1)-2*G.A u v+(if u = v then (m : ℤ)+5-G.y u else 0) ≤ G.A2 u v := by
    rw [G.A2_eq p,(G.params).1,(G.params).2.1,(G.params).2.2.1]
    by_cases ne : u = v
    · subst v; rw [if_pos rfl,if_pos rfl,G.loopless,G.ed]; unfold y; linarith
    have e : G.E u v ≤ 2 := by
      rcases C.yr u with a|a
      · have := C.balance (by decide) u v; have := C.zr u; omega
      rcases C.yr v with b|b
      · have := C.balance (by decide) v u; rw [G.E_symm v u] at this; have := C.zr v; omega
      exact (C.lowPairBound (G.low.mpr a) (G.low.mpr b)).trans (by decide)
    have := G.twoDegrees C.size u
    have := G.twoDegrees C.size v
    rcases G.zero_one u v with a|a <;> rw [if_neg ne,if_neg ne,a] <;> omega
  have row (u) : 2*(G.E i u*G.links i u)+G.E i u^2*G.y u ≤
      4*(G.E i u-G.E i u*G.A i u)+7*(G.E i u*G.y u) := by
    have e := G.E_nonneg i u
    rcases C.yr u with y|y
    · have h := C.bound hi y
      have := C.zr u
      rw [C.lowEdge hi] at h
      by_cases z : G.E i u = 0
      · simp [z]
      have h' : G.links i u ≤ 2-2*G.A i u := by omega
      rw [y]
      linarith only [mul_le_mul_of_nonneg_left h' e]
    have a := C.lowPairBound hi (G.low.mpr y)
    have l := G.linkLe i u
    change G.links i u ≤ ∑ t, G.E i t at l
    rw [wi] at l
    rcases show G.E i u = 0 ∨ G.E i u = 1 by omega with h|h <;>
      rw [h,y] <;> have := G.zero_one i u <;> omega
  have r := sum_le_sum (s := univ) (fun u _ => row u)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,← mul_sum,sum_sub_distrib,wi,← mul_sum,
    ← C.onLow (G.E i)] at r
  change _ ≤ 4*(3-G.red i)+7*G.r i at r
  have a := sum_le_sum (s := univ) (fun u _ => sum_le_sum (s := univ) (fun v _ =>
    mul_le_mul_of_nonneg_left (point u v) (mul_nonneg (G.E_nonneg i u) (G.E_nonneg i v))))
  have id (u v) : G.E i u*G.E i v*(((m : ℤ)-1)-2*G.A u v+
      (if u = v then (m : ℤ)+5-G.y u else 0)) =
      ((m : ℤ)-1)*(G.E i u*G.E i v)-2*(G.E i u*(G.E i v*G.A v u))+
      (if u = v then ((m : ℤ)+5)*G.E i u^2-G.E i u^2*G.y u else 0) := by
    rw [G.symm u v]; split <;> subst_vars <;> ring
  simp only [id,sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,← mul_sum,wi] at a
  rw [← sum_mul,wi] at a
  rw [pairMoment G]
  unfold links at r
  linarith only [a,r,wi]

private lemma pathUpper {i} (hi : i ∈ G.lows) (t : V) :
    G.links i t^2 ≤ G.links i t+2*(G.z t-1)^2+
      3*((1-G.A i t)*(G.links i t-2+G.z t+G.E i t))+3*G.y t+3*(G.A i t*G.y t) := by
  have l := G.link0 i t
  have h := G.linkLe i t
  rw [C.wz,C.lowEdge hi,G.low.mp hi] at h
  have e := G.E_nonneg i t
  have z := C.zr t
  rcases C.yr t with y|y
  · have u := C.bound hi y
    have r := C.relation hi y
    have := G.link0 t i
    rw [C.lowEdge hi] at u r
    have n : G.z t = 0 → G.E i t = 0 := fun z =>
      G.e0 (mem_filter.mpr ⟨mem_univ _,neg_eq_zero.mp y,by rw [C.wz,y,z]; decide⟩) i
    rcases G.zero_one i t with a|a <;> rw [a,y]
    · have h' : G.links i t-2+G.z t+G.E i t ≥ 0 := by omega
      have d : G.z t ≤ 1 := by obtain ⟨j,_,_,f⟩ := C.pairData hi; rw [f,a]; have := G.zero_one j t; omega
      rcases show G.z t = 0 ∨ G.z t = 1 by omega with b|b
      · have := n b; rw [b,show G.links i t = 2 by omega]; omega
      rw [b]
      interval_cases G.links i t <;> omega
    have d : G.links i t ≤ G.z t := by omega
    rcases show G.z t = 0 ∨ G.z t = 1 ∨ G.z t = 2 by omega with b|b|b <;>
      rw [b] <;> interval_cases G.links i t <;> omega
  rw [C.lowEdge (G.low.mpr y),y]
  rcases G.zero_one i t with a|a <;> rw [a] <;> interval_cases G.links i t <;> omega

private lemma pairUpper {i} (hi : i ∈ G.lows) :
    ∑ t, G.links i t ^ 2 ≤ 10*(m : ℤ)+27-5*G.r i+3*(∑ t, G.E i t^2)+3*G.red i := by
  have wi : ∑ t, G.E i t = 3 := by
    change G.w i = 3; rw [C.wz,C.lowEdge hi,G.low.mp hi]; decide
  have total : ∑ t, G.links i t = 3*p-G.r i := by
    unfold links
    rw [sum_comm]
    simp_rw [← mul_sum]
    change ∑ t, G.E i t*G.deg t = _
    simp only [G.dx,mul_add,sum_add_distrib,← sum_mul,wi]
    rw [r,C.onLow]
    simp only [y,mul_neg,sum_neg_distrib]; ring
  have common : 3*((m : ℤ)+1)-2*G.red i-(∑ t, G.E i t^2) ≤ ∑ t, G.A i t*G.links i t := by
    have b := sum_le_sum (s := univ) (fun u _ =>
      show ((m : ℤ)+1)*G.E i u-2*(G.E i u*G.A i u)-G.E i u^2 ≤ G.E i u*G.A2 i u by
        by_cases ne : i = u
        · subst u; simp [G.ed]
        have l : (m : ℤ)+1-2*G.A i u-G.E i u ≤ G.A2 i u := by
          rw [G.A2_eq p,(G.params).1,(G.params).2.1,if_neg ne]
          have := G.twoDegrees C.size i
          have := G.twoDegrees C.size u
          rcases G.zero_one i u with a|a <;> rw [a] <;> omega
        linarith only [mul_le_mul_of_nonneg_left l (G.E_nonneg i u)])
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,wi,← mul_sum] at b
    have a : ∑ t, G.A i t*G.links i t = ∑ u, G.E i u*G.A2 i u := by
      simp only [links,A2,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun t _ => ?_
      rw [G.symm u t]; ring
    rw [a]
    unfold red
    linarith only [b]
  have lowZ := C.lowZ i (G.low.mp hi)
  rw [C.lowEdge hi,show G.R p i = -G.r i by rw [C.rEq,neg_neg]] at lowZ
  have ell : G.ell = 2 := by
    rw [← C.sumZ,sum_congr rfl (fun t ht => C.lowEdge ht),sum_const,nsmul_eq_mul,C.cardL]
    decide
  have ee : G.ee = 2*G.r i := by
    obtain ⟨j,hj,ne,_⟩ := C.pairData hi
    have eq := C.lowSet hi hj ne
    rw [← C.sumR,eq,sum_pair ne]
    simp only [r,eq,sum_pair ne,G.ed,G.E_symm j i]; ring
  have second := C.second
  rw [ell,ee] at second
  have d := G.dx i
  have xi : G.x p i = -1 := by have := G.low.mp hi; unfold y at this; omega
  rw [xi] at d
  have a := sum_le_sum (s := univ) (fun t _ => C.pathUpper hi t)
  simp only [sub_sq,one_pow,mul_one,sub_mul,one_mul,mul_add,mul_sub,
    sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,total,C.sz,wi,C.sy,C.ay,C.lowEdge hi] at a
  have q : ∑ t, G.A i t*G.E i t = G.red i := sum_congr rfl fun t _ => mul_comm _ _
  rw [q] at a
  unfold Z at lowZ
  unfold zz at second
  unfold deg at d
  push_cast at a
  linarith only [a,common,lowZ,second,d]

private lemma one : False := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < G.lows.card by have := C.cardL; omega)
  have low := C.pairLower hi
  have high := C.pairUpper hi
  have q : 3 ≤ ∑ t, G.E i t^2 := by
    have a := sum_le_sum (s := univ) (fun t _ => convexInt (G.E i t))
    change G.w i ≤ _ at a
    rw [C.wz,C.lowEdge hi,G.low.mp hi] at a; exact a
  have r : G.r i ≤ 1 ∧ G.r i ≤ G.red i := by
    obtain ⟨j,hj,ne,f⟩ := C.pairData hi
    have eq := C.lowSet hi hj ne
    have a := f j
    rw [G.loopless,add_zero,C.lowEdge hj] at a
    rw [r,eq,sum_pair ne,G.ed,zero_add]
    refine ⟨C.lowPairBound hi hj,?_⟩
    have b := single_le_sum (s := univ) (f := fun t => G.E i t*G.A i t)
      (fun t _ => mul_nonneg (G.E_nonneg _ _) (G.a0 _ _)) (mem_univ j)
    rw [← a,mul_one] at b
    exact b
  have h : 22 ≤ (m : ℤ) := by have h := C.size; unfold GoodSize at h; omega
  linarith only [low,high,r,h,mul_nonneg (show 0 ≤ (m : ℤ)+2 by omega) (sub_nonneg.mpr q)]

end Profile

namespace Profile
variable {G : BookGraph (4*m+11) m (m+5)} {k : ℤ} (C : Profile G k)
include C

private lemma counted (hk : 2 ≤ k) : False := by
  have size := C.size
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
  have hm : 34 ≤ (m : ℤ) := by unfold GoodSize at size; omega
  have big : (m : ℤ)+8+k < G.sc := by
    by_contra! h
    have ee : e ≤ 2*k*k := min_le_left _ _
    rcases show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega with u|u|u
    · subst k; unfold a at pre; norm_num at pre ee; omega
    · subst k; unfold a at pre; norm_num at pre ee; omega
    have aa : a = e+2*k := if_neg (by omega)
    have le : e ≤ G.sc-3*k := min_le_right _ _
    nlinarith only [pre,aa,le,mul_nonneg (show 0 ≤ k+3 by omega) (sub_nonneg.mpr h),
      mul_nonneg (show 0 ≤ k-4 by omega) (show 0 ≤ (m : ℤ)-34 by omega),
      hm,sq_nonneg (k-4),u]
  have F : Frame G k := ⟨C.size,C.total,by omega⟩
  apply F.counted false _ _ _ (fun _ => G.twoDegrees C.size) big
  · exact show 2 ≤ k ∧ 5*k ≤ vN ∧ k*(2*m+3-k) ≤ e+a+(k+1)*(G.sc-3*k) from ⟨hk,C.kr.2,pre⟩
  · change k*(6*m+20)-(2*k+2)*G.sc-a ≤ k*G.countThin
    linarith only [many]
  rw [C.q,C.total]; simp

end Profile
end UniversalCompass.BookGraph

namespace UniversalCompass.BookGraph.SignedSpectrum
noncomputable section
open Polynomial
open scoped IntermediateField
set_option maxHeartbeats 800000
private def GoodOrder (t : ℕ) : Prop := t = 39 ∨ t = 42 ∨ t = 43 ∨ t = 44 ∨ t = 45 ∨ t = 46 ∨ t = 47 ∨ t = 48 ∨ t = 50 ∨ t = 51 ∨ t = 52 ∨ t = 53 ∨ t = 54 ∨ t = 55

private abbrev Cycl := ↥(algebraicClosure ℚ ℂ)
local notation "L" => Cycl

local instance : IsAlgClosure ℚ L := algebraicClosure.isAlgClosure ℚ ℂ
local instance : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ

-- For t = m + 5, twice the order of the bordered matrix is 8t − 16.
-- The two powers of a reciprocal pair with sum t determine the full product.
private def powerSum (t : ℕ) : ℕ → ℤ × ℤ
  | 0 => (2,t)
  | n+1 => let a := powerSum t n; (a.2,t*a.2-a.1)

private def prim (t q : ℕ) : ℕ := ((primitiveNorms t (8*t-16))[(8*t-16)-q]?.getD (0,0)).2
private def factor (t q : ℕ) := if q ≤ 2 then prim t q else prim t q ^ 2

private def partialProd (t q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => partialProd t q n * (if n+1 ∣ q then factor t (n+1) else 1)

private def testNorm (t q : ℕ) : Bool :=
  let v := prim t q
  (decide (0 < v)) && (decide ((powerSum t q).1 = (partialProd t q q : ℤ)+2)) &&
    (!(v.sqrt*v.sqrt == v) || ((t == 47 && q == 2) || ((t == 48 && q == 3) || ((t == 50 && q == 6) || (t == 51 && q == 1)))))

set_option maxHeartbeats 60000000 in
private lemma norms39 : (List.range (8*39-16)).all (fun n => testNorm 39 (n+1)) := by
  decide +kernel

set_option maxHeartbeats 60000000 in
private lemma norms42 : (List.range (8*42-16)).all (fun n => testNorm 42 (n+1)) := by
  decide +kernel

set_option maxHeartbeats 60000000 in
private lemma norms43 : (List.range (8*43-16)).all (fun n => testNorm 43 (n+1)) := by
  decide +kernel

set_option maxHeartbeats 60000000 in
private lemma norms44 : (List.range (8*44-16)).all (fun n => testNorm 44 (n+1)) := by
  decide +kernel

set_option maxHeartbeats 60000000 in
private lemma norms45 : (List.range (8*45-16)).all (fun n => testNorm 45 (n+1)) := by
  decide +kernel

set_option maxHeartbeats 60000000 in
private lemma norms46 : (List.range (8*46-16)).all (fun n => testNorm 46 (n+1)) := by
  decide +kernel

set_option maxHeartbeats 60000000 in
private lemma norms47 : (List.range (8*47-16)).all (fun n => testNorm 47 (n+1)) := by
  decide +kernel

set_option maxHeartbeats 60000000 in
private lemma norms48 : (List.range (8*48-16)).all (fun n => testNorm 48 (n+1)) := by
  decide +kernel

set_option maxHeartbeats 60000000 in
private lemma norms50 : (List.range (8*50-16)).all (fun n => testNorm 50 (n+1)) := by
  decide +kernel

set_option maxHeartbeats 60000000 in
private lemma norms51 : (List.range (8*51-16)).all (fun n => testNorm 51 (n+1)) := by
  decide +kernel

set_option maxHeartbeats 60000000 in
private lemma norms52 : (List.range (8*52-16)).all (fun n => testNorm 52 (n+1)) := by
  decide +kernel

set_option maxHeartbeats 60000000 in
private lemma norms53 : (List.range (8*53-16)).all (fun n => testNorm 53 (n+1)) := by
  decide +kernel

set_option maxHeartbeats 60000000 in
private lemma norms54 : (List.range (8*54-16)).all (fun n => testNorm 54 (n+1)) := by
  decide +kernel

set_option maxHeartbeats 60000000 in
private lemma norms55 : (List.range (8*55-16)).all (fun n => testNorm 55 (n+1)) := by
  decide +kernel

private lemma table {t q : ℕ} (ht : GoodOrder t) (hq : 0 < q) (hb : q ≤ (8*t-16)) :
    0 < factor t q ∧ (powerSum t q).1 = (partialProd t q q : ℤ)+2 ∧
      (IsSquare (prim t q) → (t = 47 ∧ q = 2) ∨ (t = 48 ∧ q = 3) ∨ (t = 50 ∧ q = 6) ∨ (t = 51 ∧ q = 1)) := by
  have a : (List.range (8*t-16)).all (fun n => testNorm t (n+1)) := by
    unfold GoodOrder at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact norms39
    · exact norms42
    · exact norms43
    · exact norms44
    · exact norms45
    · exact norms46
    · exact norms47
    · exact norms48
    · exact norms50
    · exact norms51
    · exact norms52
    · exact norms53
    · exact norms54
    · exact norms55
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

private lemma full_eq {t q : ℕ} (ht : GoodOrder t) (hq : 0 < q) (hb : q ≤ (8*t-16)) :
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

private lemma squareOrder {t q : ℕ} (ht : GoodOrder t) (hq : 0 < q) (hb : q ≤ (8*t-16))
    (z : L) (hz : IsPrimitiveRoot z q)
    (b : L) (hm : b ∈ ℚ⟮cosine z⟯) (sq : b^2 = (t : L) - cosine z) :
    (t = 47 ∧ q = 2) ∨ (t = 48 ∧ q = 3) ∨ (t = 50 ∧ q = 6) ∨ (t = 51 ∧ q = 1) := by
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
private lemma orderBound {t : ℕ} (K : ι → ι → ℤ) (ks : ∀ i j, K i j = K j i)
    (nn : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j, K i j = 2)
    (bound : Fintype.card ι ≤ 4*t-8) (v : ι → ℂ) (nz : ∃ i, v i ≠ 0)
    (z : ℂ) (hz : z ≠ 0)
    (vec : ∀ i, ∑ j, (K i j : ℂ)*v j = (z+z⁻¹)*v i) :
    ∃ q, 0 < q ∧ q ≤ (8*t-16) ∧ IsPrimitiveRoot z q := by
  classical
  suffices ∃ d : ℕ, 0 < d ∧ d ≤ (8*t-16) ∧ z^d = 1 by
    obtain ⟨d,hd,le,e⟩ := this
    have u := orderOf_dvd_of_pow_eq_one e
    exact ⟨orderOf z,Nat.pos_of_dvd_of_pos u hd,(Nat.le_of_dvd hd u).trans le,IsPrimitiveRoot.orderOf z⟩
  by_cases z2 : z^2 = 1
  · exact ⟨2,by decide,by have := Fintype.card_pos_iff.mpr (show Nonempty ι from ⟨nz.choose⟩); omega,z2⟩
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
  have card : D.card < (range (8*t-16+1)).card := by
    have h := card_union_le (univ.image fun i => f i (a i)) (univ.image fun i => f i (b i))
    have l := h.trans (add_le_add card_image_le card_image_le)
    rw [card_range]
    exact lt_of_le_of_lt l (by rw [card_univ]; omega)
  obtain ⟨j,hj,r,hr,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to card
    (f := fun n => z^n*x) (fun n _ => reach n)
  have rep (l u : ℕ) (hu : u ∈ range (8*t-16+1)) (lt : l < u) (eq : z^l*x = z^u*x) :
      ∃ d : ℕ, 0 < d ∧ d ≤ (8*t-16) ∧ z^d = 1 := by
    rw [mem_range] at hu
    exact ⟨u-l,by omega,by omega,by rw [pow_sub₀ _ hz lt.le,← mul_right_cancel₀ nx eq,
      mul_inv_cancel₀ (pow_ne_zero _ hz)]⟩
  rcases ne.lt_or_gt with h|h
  · exact rep j r hr h e
  exact rep r j hj h e.symm

-- A non-paired square root would be in the real cyclotomic field.
private lemma exceptional {t q : ℕ} (ht : GoodOrder t) (hq : 0 < q) (hb : q ≤ (8*t-16))
    {z : ℂ} (hz : IsPrimitiveRoot z q) (x : ℝ)
    (link : (x : ℂ)^2 = 4*((t : ℂ)-(z+z⁻¹))) :
    (∃ F : Subfield ℝ, x^2 ∈ F ∧ x ∉ F) ∨ (x ^ 2 = (if 47 ≤ t ∧ t ≤ 51 then 14 else 12 : ℝ)^2) := by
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
    rcases ex with ⟨e,q2⟩|⟨e,q3⟩|⟨e,q6⟩|⟨e,q1⟩
    · rw [q2] at hz
      rw [hz.eq_neg_one_of_two_right,e] at link
      rw [e]; norm_num; exact_mod_cast (show (x : ℂ)^2 = 196 by norm_num at link; exact link)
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
      rw [e]; norm_num; exact_mod_cast (show (x : ℂ)^2 = 196 by norm_num at link; exact link)
    · rw [q6] at hz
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
      rw [e]; norm_num; exact_mod_cast (show (x : ℂ)^2 = 196 by norm_num at link; exact link)
    · rw [q1] at hz
      have hz1 := hz.pow_eq_one
      rw [pow_one] at hz1
      rw [hz1,e] at link
      rw [e]; norm_num; exact_mod_cast (show (x : ℂ)^2 = 196 by norm_num at link; exact link)
  exact Or.inl ⟨F,sq,hx⟩

private lemma regularModes (A : Matrix ι ι ℤ) (K : ι → ι → ℤ)
    (h : (A.map (Int.castRingHom ℝ)).IsHermitian) (t : ℕ) (ht : GoodOrder t)
    (ks : ∀ i j, K i j = K j i) (nn : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j, K i j = 2)
    (bound : Fintype.card ι ≤ 4*t-8)
    (sq : ∀ i j, (A*A) i j = (if i = j then 4*(t : ℤ) else 0) - 4*K i j)
    (j : ι) :
    (∃ F : Subfield ℝ, h.eigenvalues j ^ 2 ∈ F ∧ h.eigenvalues j ∉ F) ∨
      (h.eigenvalues j ^ 2 = (if 47 ≤ t ∧ t ≤ 51 then 14 else 12 : ℝ)^2) := by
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
  obtain ⟨q,hq,hb,hz⟩ := orderBound (t := t) K ks nn row bound (fun i => v i) nonzero z nz vc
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
    (h : (A.map (Int.castRingHom ℝ)).IsHermitian) (t : ℕ) (ht : GoodOrder t)
    (ks : ∀ i j, K i j = K j i) (nn : ∀ i j, 0 ≤ K i j) (row : ∀ i, ∑ j, K i j = 2)
    (bound : Fintype.card ι ≤ 4*t-8)
    (sq : ∀ i j, (A*A) i j = (if i = j then 4*(t : ℤ) else 0) - 4*K i j) :
    ∃ n : ℤ, A.trace = (if 47 ≤ t ∧ t ≤ 51 then 14 else 12)*(2*n-Fintype.card ι) := by
  let c : ℝ := if 47 ≤ t ∧ t ≤ 51 then 14 else 12
  have rule (j) :
      (h.eigenvalues j ≠ 0 ∧ #{i | h.eigenvalues j = h.eigenvalues i} =
        #{i | -h.eigenvalues j = h.eigenvalues i}) ∨
      (h.eigenvalues j ≠ 0 ∧ h.eigenvalues j ^ 2 = c^2) := by
    rcases regularModes A K h t ht ks nn row bound sq j with ⟨F,u,v⟩|b
    · exact Or.inl ⟨fun z => v (z.symm ▸ F.zero_mem),pairedCount A h F _ u v⟩
    exact Or.inr ⟨by intro z; rw [z] at b; split at b <;> norm_num at b,b⟩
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

private theorem regular_impossible (size : GoodSize m) (reg : ∀ i, G.deg i = p) : False := by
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
  obtain ⟨n,e⟩ := regularTrace A G.K h (m+5) (by unfold GoodOrder; unfold GoodSize at size; omega) G.symK G.nonnegK row
    (by rw [Fintype.card_option,Fintype.card_fin]; omega) sq
  change ∑ i, G.B i i = _ at e
  rw [G.traceB,tot,Fintype.card_option,Fintype.card_fin] at e
  unfold GoodSize at size
  rcases size with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num at e <;> omega

include G in
private theorem exclusion (size : GoodSize m) : False := by
  obtain ⟨k,C⟩ := G.hasProfile size
  rcases eq_or_lt_of_le C.kr.1 with h|h
  · subst k
    apply G.regular_impossible size
    intro i
    have e := (sum_eq_zero_iff_of_nonneg (s := univ) (fun v _ =>
      show 0 ≤ G.y v by have := C.yr v; omega)).mp (by rw [C.sy]; decide)
    have t := e i (mem_univ i)
    unfold y x at t
    omega
  by_cases one : k = 1
  · subst k; exact C.one
  exact C.counted (by omega)

end UniversalCompass.BookGraph

theorem r_b34_b39_le_147 (G : UniversalCompass.BookGraph 147 34 39) : False :=
  UniversalCompass.BookGraph.exclusion (m := 34) G (by unfold UniversalCompass.BookGraph.GoodSize; omega)

theorem r_b37_b42_le_159 (G : UniversalCompass.BookGraph 159 37 42) : False :=
  UniversalCompass.BookGraph.exclusion (m := 37) G (by unfold UniversalCompass.BookGraph.GoodSize; omega)

theorem r_b38_b43_le_163 (G : UniversalCompass.BookGraph 163 38 43) : False :=
  UniversalCompass.BookGraph.exclusion (m := 38) G (by unfold UniversalCompass.BookGraph.GoodSize; omega)

theorem r_b39_b44_le_167 (G : UniversalCompass.BookGraph 167 39 44) : False :=
  UniversalCompass.BookGraph.exclusion (m := 39) G (by unfold UniversalCompass.BookGraph.GoodSize; omega)

theorem r_b40_b45_le_171 (G : UniversalCompass.BookGraph 171 40 45) : False :=
  UniversalCompass.BookGraph.exclusion (m := 40) G (by unfold UniversalCompass.BookGraph.GoodSize; omega)

theorem r_b41_b46_le_175 (G : UniversalCompass.BookGraph 175 41 46) : False :=
  UniversalCompass.BookGraph.exclusion (m := 41) G (by unfold UniversalCompass.BookGraph.GoodSize; omega)

theorem r_b42_b47_le_179 (G : UniversalCompass.BookGraph 179 42 47) : False :=
  UniversalCompass.BookGraph.exclusion (m := 42) G (by unfold UniversalCompass.BookGraph.GoodSize; omega)

theorem r_b43_b48_le_183 (G : UniversalCompass.BookGraph 183 43 48) : False :=
  UniversalCompass.BookGraph.exclusion (m := 43) G (by unfold UniversalCompass.BookGraph.GoodSize; omega)

theorem r_b45_b50_le_191 (G : UniversalCompass.BookGraph 191 45 50) : False :=
  UniversalCompass.BookGraph.exclusion (m := 45) G (by unfold UniversalCompass.BookGraph.GoodSize; omega)

theorem r_b46_b51_le_195 (G : UniversalCompass.BookGraph 195 46 51) : False :=
  UniversalCompass.BookGraph.exclusion (m := 46) G (by unfold UniversalCompass.BookGraph.GoodSize; omega)

theorem r_b47_b52_le_199 (G : UniversalCompass.BookGraph 199 47 52) : False :=
  UniversalCompass.BookGraph.exclusion (m := 47) G (by unfold UniversalCompass.BookGraph.GoodSize; omega)

theorem r_b48_b53_le_203 (G : UniversalCompass.BookGraph 203 48 53) : False :=
  UniversalCompass.BookGraph.exclusion (m := 48) G (by unfold UniversalCompass.BookGraph.GoodSize; omega)

theorem r_b49_b54_le_207 (G : UniversalCompass.BookGraph 207 49 54) : False :=
  UniversalCompass.BookGraph.exclusion (m := 49) G (by unfold UniversalCompass.BookGraph.GoodSize; omega)

theorem r_b50_b55_le_211 (G : UniversalCompass.BookGraph 211 50 55) : False :=
  UniversalCompass.BookGraph.exclusion (m := 50) G (by unfold UniversalCompass.BookGraph.GoodSize; omega)

#check r_b34_b39_le_147
#check r_b37_b42_le_159
#check r_b38_b43_le_163
#check r_b39_b44_le_167
#check r_b40_b45_le_171
#check r_b41_b46_le_175
#check r_b42_b47_le_179
#check r_b43_b48_le_183
#check r_b45_b50_le_191
#check r_b46_b51_le_195
#check r_b47_b52_le_199
#check r_b48_b53_le_203
#check r_b49_b54_le_207
#check r_b50_b55_le_211
#print axioms r_b34_b39_le_147
#print axioms r_b37_b42_le_159
#print axioms r_b38_b43_le_163
#print axioms r_b39_b44_le_167
#print axioms r_b40_b45_le_171
#print axioms r_b41_b46_le_175
#print axioms r_b42_b47_le_179
#print axioms r_b43_b48_le_183
#print axioms r_b45_b50_le_191
#print axioms r_b46_b51_le_195
#print axioms r_b47_b52_le_199
#print axioms r_b48_b53_le_203
#print axioms r_b49_b54_le_207
#print axioms r_b50_b55_le_211
