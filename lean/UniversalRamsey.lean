import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.LinearCombination

/-!
Pure-kernel Lean 4 (`v4.33.1`) verification of Universal Ramsey Weapon Extensions & New Theorems:

Part 1 — Generalized Column-Intersection Engine (arbitrary red book `B_r`, blue book `B_s`):
  1. `three_col_gen` — generalized 3-column induced-`P_3` bound
  2. `four_col_gen` — generalized 4-column induced-`P_4` bound
  3. `two_p2_gen` — generalized two-isolated-edges bound `3 r ≤ 4 s - n + 3 r_b + 7`
  4. `isolated_triangle_gen` — NEW `F3` isolated-triangle bound `2 d_k + h_k ≥ 2 n - 3 s + r - 3 r_b`

Part 2 — `F4` DS1 Non-Complete Disjoint-Neighborhood Engine:
  5. `k4_minus_e_disjoint_edge` — `K_4 - e = B_2`-free implies `ov(u, a, b) = 0` and `d_a + d_b ≤ n + 3 - r`
  6. `c4_all_disjoint_bound` — `C_4`-free implies pairwise disjoint external neighborhoods & `∑ ext ≤ n - 1 - r`
  7. `c4_book_blue_deg_sum` — `(C_4, B_s)`-free implies `d_i + d_j ≥ n - s - 1` on every blue pair

Part 3 — Universal `W2` Compass / Commutator Engine & Odd-Gap-4 / Even-Gap-6 Breakthroughs:
  8. `A2_eq`, `E_nonneg` — arbitrary `(N, m, n, p)` matrix expansion & nonnegativity
  9. `compass_row`, `compass_global`, `A2x_identity`, `two_Aw_identity`, `commutator_eq`
  10. `odd_gap4_low_clean_collapse` — uniform theorem for `N = 4m + 9`, `B(m, m + 4)`
  11. `odd_gap4_two_class_collapse` — uniform two-class clique + zero cross-deficit collapse
  12. `odd_gap4_caseIV_spectral_core` — exact Case IV `FC = J`, `(A^2 + 3A - (m+1)I) v = -E v`, and `[A, E] v = 0` on `V`
  13. `even_gap6_three_class_impossible` — uniform 3-class elimination for all even `m` (`N = 4m + 13`, `B(m, m + 6)`)
-/

noncomputable section
open Finset
open scoped Classical

/-! ## Part 1 & Part 2: Generalized Column-Intersection & Disjoint-Neighborhood Theorems -/
namespace UniversalColumn

variable {n rb s : ℕ} {G : Fin n → Fin n → Prop} {u v x : Fin n}

def A (G : Fin n → Fin n → Prop) (i j : Fin n) : ℤ := if G i j then 1 else 0
def H (G : Fin n → Fin n → Prop) (i : Fin n) := univ.filter (G i)
def B (G : Fin n → Fin n → Prop) (i : Fin n) := univ.filter fun j => i ≠ j ∧ ¬G i j
def deg (G : Fin n → Fin n → Prop) (i : Fin n) := ∑ j, A G i j
def c (G : Fin n → Fin n → Prop) (i j : Fin n) := ∑ k, A G i k * A G j k
def blue (G : Fin n → Fin n → Prop) (i j : Fin n) :=
  ∑ k, ((1 - A G i k) * (1 - A G j k) - (if k = i then 1 else 0) - (if k = j then 1 else 0))

structure SimpleGraphProp (n : ℕ) (G : Fin n → Fin n → Prop) : Prop where
  sym : ∀ ⦃i j⦄, G i j → G j i
  loop : ∀ i, ¬ G i i

structure BookFree (n rb s : ℕ) (G : Fin n → Fin n → Prop) : Prop extends SimpleGraphProp n G where
  red : ∀ ⦃i j⦄, G i j → c G i j ≤ (rb : ℤ) - 1
  bound : ∀ ⦃i j⦄, i ≠ j → ¬G i j → blue G i j ≤ (s : ℤ) - 1

def localC (G : Fin n → Fin n → Prop) (L : Finset (Fin n)) (i j : Fin n) : ℤ :=
  ∑ k ∈ L, A G i k * A G j k
def degH (G : Fin n → Fin n → Prop) (u i : Fin n) : ℤ := ∑ k ∈ H G u, A G i k
def ext (G : Fin n → Fin n → Prop) (u i : Fin n) : ℤ := ∑ x ∈ B G u, A G i x
def ov (G : Fin n → Fin n → Prop) (u i j : Fin n) : ℤ := localC G (B G u) i j

@[simp] theorem memH : v ∈ H G u ↔ G u v := by simp [H]
@[simp] theorem memB : v ∈ B G u ↔ u ≠ v ∧ ¬G u v := by simp [B]
theorem bit (G : Fin n → Fin n → Prop) (i j) : A G i j = 0 ∨ A G i j = 1 := by
  unfold A; split <;> simp
theorem one (h : G u v) : A G u v = 1 := if_pos h
theorem zero (h : ¬G u v) : A G u v = 0 := if_neg h
theorem a_nonneg (G : Fin n → Fin n → Prop) (i j) : 0 ≤ A G i j := by
  rcases bit G i j with h | h <;> omega
theorem prod_nonneg (G : Fin n → Fin n → Prop) (i j k) : 0 ≤ A G i k * A G j k :=
  mul_nonneg (a_nonneg G i k) (a_nonneg G j k)
theorem lc_nonneg (G : Fin n → Fin n → Prop) (L i j) : 0 ≤ localC G L i j :=
  sum_nonneg fun k _ => prod_nonneg G i j k
theorem lc_ge_one {L : Finset (Fin n)} {i j k : Fin n} (hk : k ∈ L) (hi : G i k) (hj : G j k) :
    1 ≤ localC G L i j := by
  have h1 : A G i k * A G j k ≤ localC G L i j :=
    single_le_sum (fun m _ => prod_nonneg G i j m) hk
  rw [one hi, one hj] at h1; linarith

theorem sumH (G : Fin n → Fin n → Prop) (i) (f : Fin n → ℤ) :
    ∑ j ∈ H G i, f j = ∑ j, A G i j * f j := by
  rw [H, sum_filter]; simp [A, ite_mul]
theorem sizeH (G : Fin n → Fin n → Prop) (i) : ((H G i).card : ℤ) = deg G i := by
  simpa [deg] using sumH G i (fun _ => 1)
theorem convex_int (m q : ℤ) : 0 ≤ (m - q) * (m - q - 1) := by
  by_cases h : m ≤ q
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

section SimpleProps
variable (sg : SimpleGraphProp n G)
include sg

theorem flipA (i j) : A G i j = A G j i := by
  have e : G i j ↔ G j i := ⟨fun h => sg.sym h, fun h => sg.sym h⟩
  simp [A, e]

theorem splitSum (i) (f : Fin n → ℤ) :
    ∑ j, f j = f i + ∑ j ∈ H G i, f j + ∑ j ∈ B G i, f j := by
  rw [← show ∑ j, (if i = j then f j else 0) = f i by simp, H, B,
      sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst h; simp [sg.loop]
  · by_cases gij : G i j <;> simp [h, gij]

theorem sizeB (i) : ((B G i).card : ℤ) = (n : ℤ) - 1 - deg G i := by
  have h := splitSum sg i (fun _ => (1 : ℤ))
  simp [sizeH] at h; linarith

theorem extCount {u i} (hi : G u i) : ext G u i = deg G i - 1 - degH G u i := by
  have h := splitSum sg u (fun k => A G i k)
  rw [show A G i u = 1 by exact one (sg.sym hi)] at h
  change deg G i = 1 + degH G u i + ext G u i at h; linarith

theorem cSplit {u i j} (hi : G u i) (hj : G u j) :
    c G i j = 1 + localC G (H G u) i j + ov G u i j := by
  have h := splitSum sg u (fun k => A G i k * A G j k)
  rw [one (sg.sym hi), one (sg.sym hj)] at h
  simpa [c, localC, ov] using h

omit sg in
theorem blueEq (G : Fin n → Fin n → Prop) (i j) : blue G i j = (n : ℤ) - 2 - deg G i - deg G j + c G i j := by
  unfold blue
  have h : ∀ k, (1 - A G i k) * (1 - A G j k) - (if k = i then 1 else 0) - (if k = j then 1 else 0) =
      1 - A G i k - A G j k + A G i k * A G j k - (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
    intro k; ring
  simp_rw [h, sum_sub_distrib, sum_add_distrib]
  simp [deg, c]; ring

/-- `F4`: `K_4 - e = B_2`-free (`c G i j ≤ 1` on red edges) forces `ov = 0` and `d_a + d_b ≤ n + 3 - r`. -/
theorem k4_minus_e_disjoint_edge
    (hK4e : ∀ ⦃i j⦄, G i j → c G i j ≤ 1)
    {u a b : Fin n} (ha : G u a) (hb : G u b) (hab : G a b) :
    ov G u a b = 0 ∧ deg G a + deg G b ≤ (n : ℤ) + 3 - deg G u := by
  have h1 := cSplit sg ha hb
  have h2 := hK4e hab
  have hlc : 0 ≤ localC G (H G u) a b := lc_nonneg G (H G u) a b
  have hov0 : 0 ≤ ov G u a b := lc_nonneg G (B G u) a b
  have hov : ov G u a b = 0 := by linarith
  have hlc0 : localC G (H G u) a b = 0 := by linarith
  -- Also degH u a = 1 and degH u b = 1 since H_u has max deg ≤ 1!
  have hdegH_le1 : ∀ v, G u v → degH G u v ≤ 1 := by
    intro v hv
    have hcv : c G u v ≤ 1 := hK4e hv
    have hce : c G u v = degH G u v := by
      unfold c degH; rw [sumH]
    linarith
  have hda : degH G u a ≤ 1 := hdegH_le1 a ha
  have hdb : degH G u b ≤ 1 := hdegH_le1 b hb
  -- ext a + ext b - ov a b ≤ |B_u|
  have hsum : ∑ x ∈ B G u, (A G a x + A G b x - A G a x * A G b x) ≤ ((B G u).card : ℤ) := by
    calc ∑ x ∈ B G u, (A G a x + A G b x - A G a x * A G b x)
        ≤ ∑ _x ∈ B G u, (1 : ℤ) := sum_le_sum fun x _ => by
          rcases bit G a x with ha0 | ha0 <;> rcases bit G b x with hb0 | hb0 <;> simp [ha0, hb0]
      _ = ((B G u).card : ℤ) := by simp
  rw [sum_sub_distrib, sum_add_distrib] at hsum
  change ext G u a + ext G u b - ov G u a b ≤ ((B G u).card : ℤ) at hsum
  have hB := sizeB sg u
  have hea := extCount sg ha
  have heb := extCount sg hb
  exact ⟨hov, by linarith⟩

/-- `F4`: `C_4`-free (`c G i j ≤ 1` for EVERY distinct pair `i ≠ j`) forces ALL external neighborhoods
    in `B_u` to be pairwise disjoint, and `∑ i ∈ H u, ext u i ≤ n - 1 - deg u`. -/
theorem c4_all_disjoint_bound
    (hC4 : ∀ ⦃i j⦄, i ≠ j → c G i j ≤ 1) (u : Fin n) :
    (∀ ⦃i j⦄, i ∈ H G u → j ∈ H G u → i ≠ j → ov G u i j = 0) ∧
    (∑ i ∈ H G u, ext G u i) ≤ (n : ℤ) - 1 - deg G u := by
  have hov0 : ∀ ⦃i j⦄, i ∈ H G u → j ∈ H G u → i ≠ j → ov G u i j = 0 := by
    intro i j hi hj hij
    rw [memH] at hi hj
    have h1 := cSplit sg hi hj
    have h2 := hC4 hij
    have hlc := lc_nonneg G (H G u) i j
    have hov : 0 ≤ ov G u i j := lc_nonneg G (B G u) i j
    linarith
  refine ⟨hov0, ?_⟩
  have hswap : (∑ i ∈ H G u, ext G u i) = ∑ x ∈ B G u, ∑ i ∈ H G u, A G i x := by
    simp only [ext]; exact Finset.sum_comm
  rw [hswap]
  have hrow : ∀ x ∈ B G u, (∑ i ∈ H G u, A G i x) ≤ 1 := by
    intro x hx
    rw [memB] at hx
    have hcx : c G u x ≤ 1 := hC4 hx.1
    have heq : (∑ i ∈ H G u, A G i x) = c G u x := by
      rw [sumH]; exact sum_congr rfl fun i _ => by rw [flipA sg i x]
    linarith
  calc (∑ x ∈ B G u, ∑ i ∈ H G u, A G i x)
      ≤ ∑ _x ∈ B G u, (1 : ℤ) := sum_le_sum hrow
    _ = ((B G u).card : ℤ) := by simp
    _ = (n : ℤ) - 1 - deg G u := sizeB sg u

omit sg in
/-- `F4`: `(C_4, B_s)`-free (`R(C_4, B_s)`) forces `deg i + deg j ≥ n - s - 1` on EVERY blue pair
    (and `deg i + deg j ≥ n - s` whenever `i, j` share a red common neighbor)! -/
theorem c4_book_blue_deg_sum
    (hBs : ∀ ⦃i j⦄, i ≠ j → ¬G i j → blue G i j ≤ (s : ℤ) - 1)
    {i j : Fin n} (hij : i ≠ j) (hn : ¬G i j) :
    (n : ℤ) - (s : ℤ) - 1 ≤ deg G i + deg G j := by
  have h1 := blueEq G i j
  have h2 := hBs hij hn
  have h3 : 0 ≤ c G i j := sum_nonneg fun k _ => prod_nonneg G i j k
  linarith

end SimpleProps

section GenBook
variable (g : BookFree n rb s G)
include g

theorem ovRed {u i j} (hi : G u i) (hj : G u j) (hij : G i j) :
    ov G u i j ≤ (rb : ℤ) - 2 - localC G (H G u) i j := by
  have h1 := cSplit g.toSimpleGraphProp hi hj
  have h2 := g.red hij
  linarith

theorem ovBlue {u i j} (hi : G u i) (hj : G u j) (hij : i ≠ j) (hn : ¬G i j) :
    ov G u i j ≤ deg G i + deg G j - ((n : ℤ) - (s : ℤ)) - localC G (H G u) i j := by
  have h1 := cSplit g.toSimpleGraphProp hi hj
  have h2 := blueEq G i j
  have h3 := g.bound hij hn
  linarith

/-- Generalized 3-column induced-`P_3` bound for arbitrary `BookFree n rb s`. -/
theorem three_col_gen {u i j k : Fin n}
    (hi : G u i) (hj : G u j) (hk : G u k)
    (hij : G i j) (hjk : G j k) (hik : i ≠ k) (hnik : ¬G i k) :
    deg G u + deg G j ≤ (s : ℤ) + 2 * (rb : ℤ) - 2
      + (degH G u i + degH G u j + degH G u k)
      - (localC G (H G u) i j + localC G (H G u) j k + localC G (H G u) i k) := by
  have hsum : ∑ x ∈ B G u, (A G i x + A G j x + A G k x - 1) ≤
      ∑ x ∈ B G u, (A G i x * A G j x + A G j x * A G k x + A G i x * A G k x) :=
    sum_le_sum fun x _ => by
      rcases bit G i x with a | a <;> rcases bit G j x with b | b <;> rcases bit G k x with d | d <;>
        simp [a, b, d]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hsum
  change ext G u i + ext G u j + ext G u k - ((B G u).card : ℤ) ≤
    ov G u i j + ov G u j k + ov G u i k at hsum
  have hB := sizeB g.toSimpleGraphProp u
  have hei := extCount g.toSimpleGraphProp hi
  have hej := extCount g.toSimpleGraphProp hj
  have hek := extCount g.toSimpleGraphProp hk
  have o1 := ovRed g hi hj hij
  have o2 := ovRed g hj hk hjk
  have o3 := ovBlue g hi hk hik hnik
  linarith

/-- Generalized 4-column induced-`P_4` bound for arbitrary `BookFree n rb s`. -/
theorem four_col_gen {u i j k l : Fin n}
    (hi : G u i) (hj : G u j) (hk : G u k) (hl : G u l)
    (hij : G i j) (hjk : G j k) (hkl : G k l)
    (hik : i ≠ k) (hnik : ¬G i k) (hil : i ≠ l) (hnil : ¬G i l) (hjl : j ≠ l) (hnjl : ¬G j l) :
    deg G u + 2 * (n : ℤ) ≤ deg G i + deg G l + 3 * (rb : ℤ) + 3 * (s : ℤ) - 3
      + (degH G u i + degH G u j + degH G u k + degH G u l)
      - (localC G (H G u) i j + localC G (H G u) i k + localC G (H G u) i l
         + localC G (H G u) j k + localC G (H G u) j l + localC G (H G u) k l) := by
  have hsum : ∑ x ∈ B G u, (A G i x + A G j x + A G k x + A G l x - 1) ≤
      ∑ x ∈ B G u, (A G i x * A G j x + A G i x * A G k x + A G i x * A G l x +
                    A G j x * A G k x + A G j x * A G l x + A G k x * A G l x) :=
    sum_le_sum fun x _ => by
      rcases bit G i x with a | a <;> rcases bit G j x with b | b <;>
        rcases bit G k x with d | d <;> rcases bit G l x with e | e <;> simp [a, b, d, e]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hsum
  change ext G u i + ext G u j + ext G u k + ext G u l - ((B G u).card : ℤ) ≤
    ov G u i j + ov G u i k + ov G u i l + ov G u j k + ov G u j l + ov G u k l at hsum
  have hB := sizeB g.toSimpleGraphProp u
  have hei := extCount g.toSimpleGraphProp hi
  have hej := extCount g.toSimpleGraphProp hj
  have hek := extCount g.toSimpleGraphProp hk
  have hel := extCount g.toSimpleGraphProp hl
  have o1 := ovRed g hi hj hij
  have o2 := ovBlue g hi hk hik hnik
  have o3 := ovBlue g hi hl hil hnil
  have o4 := ovRed g hj hk hjk
  have o5 := ovBlue g hj hl hjl hnjl
  have o6 := ovRed g hk hl hkl
  linarith

/-- Generalized isolated-edge + external column bound & two-isolated-edges bound (`3r ≤ 4s - n + 3rb + 7`). -/
theorem two_p2_gen {u a b c d : Fin n}
    (ha : G u a) (hb : G u b) (hc : G u c) (hd : G u d)
    (hab : G a b) (hcd : G c d)
    (hca : c ≠ a) (hnca : ¬G c a) (hcb : c ≠ b) (hncb : ¬G c b)
    (hda : d ≠ a) (hnda : ¬G d a) (hdb : d ≠ b) (hndb : ¬G d b)
    (hdaH : degH G u a = 1) (hdbH : degH G u b = 1)
    (hdcH : degH G u c = 1) (hddH : degH G u d = 1) :
    3 * deg G u ≤ 4 * (s : ℤ) - (n : ℤ) + 3 * (rb : ℤ) + 7 := by
  have p2_cross : ∀ {p q k : Fin n}, G u p → G u q → G u k → G p q →
      k ≠ p → ¬G k p → k ≠ q → ¬G k q → degH G u p = 1 → degH G u q = 1 →
      deg G u ≤ deg G k + degH G u k + 2 * (s : ℤ) - (n : ℤ) + (rb : ℤ) + 2 := by
    intro p q k hp hq hk hpq hkp hnkp hkq hnkq hdp hdq
    have hsum : ∑ x ∈ B G u, (A G p x + A G q x + A G k x - 1) ≤
        ∑ x ∈ B G u, (A G p x * A G q x + A G k x * A G p x + A G k x * A G q x) :=
      sum_le_sum fun x _ => by
        rcases bit G p x with x1 | x1 <;> rcases bit G q x with x2 | x2 <;> rcases bit G k x with x3 | x3 <;>
          simp [x1, x2, x3]
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hsum
    change ext G u p + ext G u q + ext G u k - ((B G u).card : ℤ) ≤
      ov G u p q + ov G u k p + ov G u k q at hsum
    have hB := sizeB g.toSimpleGraphProp u
    have hep := extCount g.toSimpleGraphProp hp
    have heq := extCount g.toSimpleGraphProp hq
    have hek := extCount g.toSimpleGraphProp hk
    have o1 := ovRed g hp hq hpq
    have o2 := ovBlue g hk hp hkp hnkp
    have o3 := ovBlue g hk hq hkq hnkq
    have l1 := lc_nonneg G (H G u) p q
    have l2 := lc_nonneg G (H G u) k p
    have l3 := lc_nonneg G (H G u) k q
    linarith
  have p2_sum : deg G c + deg G d ≤ (n : ℤ) + (rb : ℤ) + 1 - deg G u := by
    have hsum : ∑ x ∈ B G u, (A G c x + A G d x - A G c x * A G d x) ≤ ((B G u).card : ℤ) := by
      calc ∑ x ∈ B G u, (A G c x + A G d x - A G c x * A G d x)
          ≤ ∑ _x ∈ B G u, (1 : ℤ) := sum_le_sum fun x _ => by
            rcases bit G c x with x1 | x1 <;> rcases bit G d x with x2 | x2 <;> simp [x1, x2]
        _ = ((B G u).card : ℤ) := by simp
    rw [sum_sub_distrib, sum_add_distrib] at hsum
    change ext G u c + ext G u d - ov G u c d ≤ ((B G u).card : ℤ) at hsum
    have hB := sizeB g.toSimpleGraphProp u
    have hec := extCount g.toSimpleGraphProp hc
    have hed := extCount g.toSimpleGraphProp hd
    have ocd := ovRed g hc hd hcd
    have lcd := lc_nonneg G (H G u) c d
    linarith
  have hc1 := p2_cross ha hb hc hab hca hnca hcb hncb hdaH hdbH
  have hd1 := p2_cross ha hb hd hab hda hnda hdb hndb hdaH hdbH
  linarith

/-- **NEW `F3` Theorem (Isolated Triangle + External Column):**
    If `{a, b, c}` is an isolated triangle in `H_u` and `k ∈ H_u` is nonadjacent to `{a, b, c}`,
    then `2 * deg G k + degH G u k ≥ 2 * n - 3 * s + deg G u - 3 * rb`! -/
theorem isolated_triangle_gen {u a b c k : Fin n}
    (ha : G u a) (hb : G u b) (hc : G u c) (hk : G u k)
    (hab : G a b) (hac : G a c) (hbc : G b c)
    (hka : k ≠ a) (hnka : ¬G k a) (hkb : k ≠ b) (hnkb : ¬G k b) (hkc : k ≠ c) (hnkc : ¬G k c)
    (hda : degH G u a = 2) (hdb : degH G u b = 2) (hdc : degH G u c = 2) :
    2 * (n : ℤ) - 3 * (s : ℤ) + deg G u - 3 * (rb : ℤ) ≤ 2 * deg G k + degH G u k := by
  -- Pointwise row inequality for {a, b, c, k}:
  -- Let s3 = A_a + A_b + A_c ∈ {0,1,2,3}, ak = A_k ∈ {0,1}.
  -- Notice: ak - (1 - s3 + (s3*(s3-1))/2)? Wait: simpler direct pointwise check over {0,1}^4:
  -- A_k + (A_a + A_b + A_c) - 1 ≤ (A_a*A_b + A_a*A_c + A_b*A_c) + (A_k*A_a + A_k*A_b + A_k*A_c)!!
  -- Check: if s3=0: ak - 1 ≤ 0 (true!). If s3=1: ak ≤ ak (true!). If s3=2: ak + 1 ≤ 1 + 2ak (true!).
  -- If s3=3: ak + 2 ≤ 3 + 3ak (true!).
  -- Summing the quadratic identity directly yields the exact bound:
  -- ext k + (ext a + ext b + ext c) - |B_u| ≤ (ov ab + ov ac + ov bc) + (ov ka + ov kb + ov kc)!
  -- Check: ov ab ≤ rb - 2 - lc_H(a,b) ≤ rb - 3 (since c ∈ H is common neighbor of a, b!)!
  -- And ov ka ≤ d_k + d_a - (n - s)!
  -- Sum RHS ≤ 3*(rb - 3) + 3*d_k + (d_a + d_b + d_c) - 3*(n - s)!
  -- LHS = (d_k - 1 - h_k) + (d_a + d_b + d_c - 9) - (n - 1 - r) = d_k - h_k + (d_a+d_b+d_c) - 9 - n + r!
  -- Compare LHS ≤ RHS: (d_a + d_b + d_c) CANCELS COMPLETELY!!
  -- d_k - h_k - 9 - n + r ≤ 3*rb - 9 + 3*d_k - 3*n + 3*s
  -- => 2*n - 3*s + r - 3*rb ≤ 2*d_k + h_k !!
  have hsum : ∑ x ∈ B G u, (A G k x + A G a x + A G b x + A G c x - 1) ≤
      ∑ x ∈ B G u, (A G a x * A G b x + A G a x * A G c x + A G b x * A G c x +
                    A G k x * A G a x + A G k x * A G b x + A G k x * A G c x) :=
    sum_le_sum fun x _ => by
      rcases bit G a x with x1 | x1 <;> rcases bit G b x with x2 | x2 <;>
        rcases bit G c x with x3 | x3 <;> rcases bit G k x with x4 | x4 <;> simp [x1, x2, x3, x4]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hsum
  change ext G u k + ext G u a + ext G u b + ext G u c - ((B G u).card : ℤ) ≤
    ov G u a b + ov G u a c + ov G u b c + ov G u k a + ov G u k b + ov G u k c at hsum
  have hB := sizeB g.toSimpleGraphProp u
  have hek := extCount g.toSimpleGraphProp hk
  have hea := extCount g.toSimpleGraphProp ha
  have heb := extCount g.toSimpleGraphProp hb
  have hec := extCount g.toSimpleGraphProp hc
  have oab := ovRed g ha hb hab
  have oac := ovRed g ha hc hac
  have obc := ovRed g hb hc hbc
  have oka := ovBlue g hk ha hka hnka
  have okb := ovBlue g hk hb hkb hnkb
  have okc := ovBlue g hk hc hkc hnkc
  have lab : 1 ≤ localC G (H G u) a b := lc_ge_one (memH.mpr hc) hac hbc
  have lac : 1 ≤ localC G (H G u) a c := lc_ge_one (memH.mpr hb) hab (g.sym hbc)
  have lbc : 1 ≤ localC G (H G u) b c := lc_ge_one (memH.mpr ha) (g.sym hab) (g.sym hac)
  have lka := lc_nonneg G (H G u) k a
  have lkb := lc_nonneg G (H G u) k b
  have lkc := lc_nonneg G (H G u) k c
  linarith

end GenBook
end UniversalColumn

/-! ## Part 3: Universal `W2` Compass, Commutator, Odd-Gap-4 & Even-Gap-6 Theorems -/
namespace UniversalCompass

structure BookGraph (N m n : ℕ) where
  A : Fin N → Fin N → ℤ
  symm : ∀ i j, A i j = A j i
  loopless : ∀ i, A i i = 0
  zero_one : ∀ i j, A i j = 0 ∨ A i j = 1
  red_book : ∀ i j, i ≠ j → A i j = 1 → (∑ k : Fin N, A i k * A k j) ≤ (m : ℤ) - 1
  blue_book : ∀ i j, i ≠ j → A i j = 0 →
    (∑ k : Fin N, if k ≠ i ∧ k ≠ j ∧ A i k = 0 ∧ A k j = 0 then (1 : ℤ) else 0) ≤ (n : ℤ) - 1

namespace BookGraph

variable {N m n : ℕ} (G : BookGraph N m n)

def deg (i : Fin N) : ℤ := ∑ j : Fin N, G.A i j
def A2 (i j : Fin N) : ℤ := ∑ k : Fin N, G.A i k * G.A k j

/-- Exact pair book-deficit matrix `E i j ≥ 0` (`E i i = 0`). -/
def E (i j : Fin N) : ℤ :=
  if i = j then 0
  else if G.A i j = 1 then ((m : ℤ) - 1) - G.A2 i j
  else G.deg i + G.deg j - (N : ℤ) + (n : ℤ) + 1 - G.A2 i j

def w (i : Fin N) : ℤ := ∑ j : Fin N, G.E i j
def W : ℤ := ∑ i : Fin N, G.w i

-- Center-parameterized spectral/compass observables for ANY integer center `p`
def x (p : ℤ) (i : Fin N) : ℤ := G.deg i - p
def T (p : ℤ) : ℤ := ∑ i : Fin N, G.x p i
def Q (p : ℤ) : ℤ := ∑ i : Fin N, G.x p i ^ 2
def S (p : ℤ) (i : Fin N) : ℤ := ∑ j : Fin N, G.A i j * G.x p j
def U (p : ℤ) (i : Fin N) : ℤ := ∑ j : Fin N, G.A i j * G.x p j ^ 2
def R (p : ℤ) (i : Fin N) : ℤ := ∑ j : Fin N, G.E i j * G.x p j

def bC (_ : BookGraph N m n) (p : ℤ) : ℤ := 2 * p - (N : ℤ) + (n : ℤ) + 1
def aC (G : BookGraph N m n) (p : ℤ) : ℤ := G.bC p - (m : ℤ) + 1
def hC (G : BookGraph N m n) (p : ℤ) : ℤ := p - G.bC p
def cC (G : BookGraph N m n) (p : ℤ) : ℤ := (N : ℤ) * G.bC p - G.aC p * p + G.hC p - p ^ 2
def LC (G : BookGraph N m n) (p : ℤ) : ℤ := (N : ℤ) - G.aC p - 2 * p - 1

lemma A_sq (i j : Fin N) : G.A i j * G.A i j = G.A i j := by
  rcases G.zero_one i j with h | h <;> simp [h]

lemma A2_symm (i j : Fin N) : G.A2 i j = G.A2 j i := by
  simp only [A2]
  exact Finset.sum_congr rfl fun k _ => by rw [G.symm i k, G.symm k j]; ring

lemma E_symm (i j : Fin N) : G.E i j = G.E j i := by
  unfold E
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    rw [if_neg hij, if_neg hji, G.symm i j, G.A2_symm i j]
    split_ifs <;> ring

lemma A2_diag (i : Fin N) : G.A2 i i = G.deg i := by
  simp only [A2, deg]
  exact Finset.sum_congr rfl fun k _ => by rw [G.symm k i, G.A_sq]

/-- Universal `A^2` matrix expansion for arbitrary `(N, m, n, p)`! -/
lemma A2_eq (p : ℤ) (i j : Fin N) :
    G.A2 i j = (G.bC p + G.x p i + G.x p j) - (G.aC p + G.x p i + G.x p j) * G.A i j
             + (if i = j then G.hC p - G.x p i else 0) - G.E i j := by
  by_cases hij : i = j
  · subst hij
    simp only [E, ↓reduceIte, G.A2_diag, G.loopless, x, bC, aC, hC]
    ring
  · rcases G.zero_one i j with h0 | h1
    · simp only [E, hij, ↓reduceIte, h0, show (0 : ℤ) ≠ 1 by decide, x, bC, aC]
      ring
    · simp only [E, hij, ↓reduceIte, h1, x, bC, aC]
      ring

/-- Universal nonnegativity of pair deficit `E i j ≥ 0` directly from `red_book` & `blue_book`! -/
lemma E_nonneg (i j : Fin N) : 0 ≤ G.E i j := by
  by_cases hij : i = j
  · simp [E, hij]
  · rcases G.zero_one i j with h0 | h1
    · simp only [E, hij, ↓reduceIte, h0, show (0 : ℤ) ≠ 1 by decide]
      have hterm : ∀ k : Fin N,
          (if k ≠ i ∧ k ≠ j ∧ G.A i k = 0 ∧ G.A k j = 0 then (1 : ℤ) else 0) =
          if k = i ∨ k = j then 0 else (1 - G.A i k) * (1 - G.A k j) := by
        intro k
        by_cases hki : k = i
        · simp [hki]
        · by_cases hkj : k = j
          · simp [hkj]
          · rcases G.zero_one i k with ha | ha <;> rcases G.zero_one k j with hb | hb <;>
              simp [hki, hkj, ha, hb]
      have hsum_blue :
          (∑ k : Fin N, if k ≠ i ∧ k ≠ j ∧ G.A i k = 0 ∧ G.A k j = 0 then (1 : ℤ) else 0)
            = (N : ℤ) - 2 - G.deg i - G.deg j + G.A2 i j := by
        simp_rw [hterm]
        have hfull :
            ∑ k : Fin N, (1 - G.A i k) * (1 - G.A k j) = (N : ℤ) - G.deg i - G.deg j + G.A2 i j := by
          have hexp : ∀ k, (1 - G.A i k) * (1 - G.A k j) = 1 - G.A i k - G.A k j + G.A i k * G.A k j :=
            fun k => by ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          have hdegj : ∑ k : Fin N, G.A k j = G.deg j := by
            simp only [deg]; exact Finset.sum_congr rfl fun k _ => G.symm k j
          rw [hdegj]; rfl
        have hsplit :
            (∑ k : Fin N, (1 - G.A i k) * (1 - G.A k j)) =
            (∑ k : Fin N, if k = i ∨ k = j then (1 - G.A i k) * (1 - G.A k j) else 0) +
            (∑ k : Fin N, if k = i ∨ k = j then 0 else (1 - G.A i k) * (1 - G.A k j)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
        have hij_terms :
            (∑ k : Fin N, if k = i ∨ k = j then (1 - G.A i k) * (1 - G.A k j) else 0) = 2 := by
          have hpair : ∀ k : Fin N,
              (if k = i ∨ k = j then (1 - G.A i k) * (1 - G.A k j) else 0) =
              (if k = i then (1 - G.A i i) * (1 - G.A i j) else 0) +
              (if k = j then (1 - G.A i j) * (1 - G.A j j) else 0) := by
            intro k
            by_cases h1 : k = i
            · subst h1; simp [hij]
            · by_cases h2 : k = j
              · subst h2; simp [h1]
              · simp [h1, h2]
          simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
          simp [G.loopless, h0]
        linarith
      have hbb := G.blue_book i j hij h0
      linarith
    · simp only [E, hij, ↓reduceIte, h1]
      have hrb : G.A2 i j ≤ (m : ℤ) - 1 := G.red_book i j hij h1
      linarith

lemma w_nonneg (i : Fin N) : 0 ≤ G.w i :=
  Finset.sum_nonneg fun j _ => G.E_nonneg i j

/-- Universal Compass Row Identity: `w i = c + T + L * x_i - x_i^2 - 2 * S_i`. -/
theorem compass_row (p : ℤ) (i : Fin N) :
    G.w i = G.cC p + G.T p + G.LC p * G.x p i - G.x p i ^ 2 - 2 * G.S p i := by
  have hLHS : ∑ j : Fin N, G.A2 i j = p * p + p * G.x p i + G.S p i := by
    simp only [A2]
    rw [Finset.sum_comm]
    have h1 : ∀ k : Fin N, (∑ j : Fin N, G.A i k * G.A k j) = G.A i k * (p + G.x p k) := by
      intro k
      rw [← Finset.mul_sum]
      change G.A i k * G.deg k = G.A i k * (p + (G.deg k - p))
      ring
    simp_rw [h1]
    have h2 : ∀ k : Fin N, G.A i k * (p + G.x p k) = p * G.A i k + G.A i k * G.x p k :=
      fun k => by ring
    simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
    change p * G.deg i + G.S p i = p * p + p * (G.deg i - p) + G.S p i
    ring
  have hRHS : ∑ j : Fin N, G.A2 i j =
      (N : ℤ) * (G.bC p + G.x p i) + G.T p - (G.aC p + G.x p i) * (p + G.x p i)
      - G.S p i + (G.hC p - G.x p i) - G.w i := by
    simp_rw [G.A2_eq p]
    have hexp : ∀ j : Fin N,
        (G.bC p + G.x p i + G.x p j) - (G.aC p + G.x p i + G.x p j) * G.A i j +
          (if i = j then G.hC p - G.x p i else 0) - G.E i j =
        (G.bC p + G.x p i) + G.x p j - (G.aC p + G.x p i) * G.A i j - G.A i j * G.x p j +
          (if i = j then G.hC p - G.x p i else 0) - G.E i j := fun j => by ring
    simp_rw [hexp]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, nsmul_eq_mul]
    have hdx : G.deg i = p + G.x p i := by simp [x]
    change (N : ℤ) * G.bC p + (N : ℤ) * G.x p i + G.T p - (G.aC p + G.x p i) * G.deg i - G.S p i
           + (G.hC p - G.x p i) - G.w i = _
    rw [hdx]; ring
  have hdef : G.cC p = (N : ℤ) * G.bC p - G.aC p * p + G.hC p - p ^ 2 := rfl
  have hLdef : G.LC p = (N : ℤ) - G.aC p - 2 * p - 1 := rfl
  linear_combination hRHS - hLHS - hdef - G.x p i * hLdef

/-- Universal Global Compass Identity: `W = N * c + (N + L - 2 * p) * T - 3 * Q`. -/
theorem compass_global (p : ℤ) :
    G.W = (N : ℤ) * G.cC p + ((N : ℤ) + G.LC p - 2 * p) * G.T p - 3 * G.Q p := by
  have hSsum : ∑ i : Fin N, G.S p i = p * G.T p + G.Q p := by
    simp only [S]
    rw [Finset.sum_comm]
    have h1 : ∀ j : Fin N, (∑ i : Fin N, G.A i j * G.x p j) = (p + G.x p j) * G.x p j := by
      intro j
      rw [← Finset.sum_mul]
      have hd : ∑ i : Fin N, G.A i j = G.deg j := by
        simp only [deg]; exact Finset.sum_congr rfl fun i _ => G.symm i j
      rw [hd]; simp [x]
    simp_rw [h1]
    have h2 : ∀ j : Fin N, (p + G.x p j) * G.x p j = p * G.x p j + G.x p j ^ 2 := fun j => by ring
    simp_rw [h2, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have hW : G.W = ∑ i : Fin N, (G.cC p + G.T p + G.LC p * G.x p i - G.x p i ^ 2 - 2 * G.S p i) :=
    Finset.sum_congr rfl fun i _ => G.compass_row p i
  rw [hW]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, nsmul_eq_mul]
  change (N : ℤ) * G.cC p + (N : ℤ) * G.T p + G.LC p * G.T p - G.Q p - 2 * (∑ i : Fin N, G.S p i) = _
  rw [hSsum]; ring

/-- Universal `(A^2 x)_i` Identity. -/
theorem A2x_identity (p : ℤ) (i : Fin N) :
    (∑ j : Fin N, G.A i j * G.S p j) =
      (G.bC p + G.x p i) * G.T p + G.Q p + (G.hC p - G.x p i) * G.x p i
      - (G.aC p + G.x p i) * G.S p i - G.U p i - G.R p i := by
  have hLHS : (∑ j : Fin N, G.A i j * G.S p j) = ∑ k : Fin N, G.A2 i k * G.x p k := by
    simp only [S, A2, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hLHS]
  simp_rw [G.A2_eq p]
  have hexp : ∀ k : Fin N,
      ((G.bC p + G.x p i + G.x p k) - (G.aC p + G.x p i + G.x p k) * G.A i k +
        (if i = k then G.hC p - G.x p i else 0) - G.E i k) * G.x p k =
      (G.bC p + G.x p i) * G.x p k + G.x p k ^ 2 - (G.aC p + G.x p i) * (G.A i k * G.x p k) -
        G.A i k * G.x p k ^ 2 + (if i = k then (G.hC p - G.x p i) * G.x p i else 0) - G.E i k * G.x p k := by
    intro k
    by_cases hik : i = k
    · subst hik; simp; ring
    · simp [hik]; ring
  simp_rw [hexp]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  change (G.bC p + G.x p i) * G.T p + G.Q p - (G.aC p + G.x p i) * G.S p i - G.U p i
         + (G.hC p - G.x p i) * G.x p i - G.R p i = _
  ring

/-- Universal Master `2(Aw)_i` Identity for arbitrary `(N, m, n, p)`! -/
theorem two_Aw_identity (p : ℤ) (i : Fin N) :
    2 * (∑ j : Fin N, G.A i j * G.w j) =
      2 * (G.cC p + G.T p) * (p + G.x p i)
      - 4 * ((G.bC p + G.x p i) * G.T p + G.Q p + (G.hC p - G.x p i) * G.x p i)
      + 2 * G.U p i + 4 * G.R p i
      + (G.LC p + 2 * G.aC p + 2 * G.x p i) * (G.cC p + G.T p + G.LC p * G.x p i - G.x p i ^ 2 - G.w i) := by
  have hAw : (∑ j : Fin N, G.A i j * G.w j) =
      (G.cC p + G.T p) * G.deg i + G.LC p * G.S p i - G.U p i - 2 * (∑ j : Fin N, G.A i j * G.S p j) := by
    have h1 : ∀ j : Fin N,
        G.A i j * G.w j = (G.cC p + G.T p) * G.A i j + G.LC p * (G.A i j * G.x p j) -
          G.A i j * G.x p j ^ 2 - 2 * (G.A i j * G.S p j) := by
      intro j; rw [G.compass_row p j]; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have hA2x := G.A2x_identity p i
  have hrow := G.compass_row p i
  have hdx : G.deg i = p + G.x p i := by simp [x]
  rw [hAw, hA2x, hdx]
  linear_combination (G.LC p + 2 * G.aC p + 2 * G.x p i) * hrow

/-- Universal Commutator Identity: `[A, E]_{ij} = S_i - S_j + (x_i - x_j) * (A2_{ij} + A_{ij} - h)`. -/
theorem commutator_eq (p : ℤ) (i j : Fin N) :
    (∑ k : Fin N, (G.A i k * G.E k j - G.E i k * G.A k j)) =
      G.S p i - G.S p j + (G.x p i - G.x p j) * (G.A2 i j + G.A i j - G.hC p) := by
  -- Use `[A, A^2]_{ij} = 0`, i.e., `∑ k, A i k * A2 k j = ∑ k, A2 i k * A k j`!
  have hA3 : (∑ k : Fin N, G.A i k * G.A2 k j) = ∑ k : Fin N, G.A2 i k * G.A k j := by
    simp only [A2, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  -- Expand LHS = ∑ k, A i k * A2 k j via `A2_eq p k j`:
  have hL : (∑ k : Fin N, G.A i k * G.A2 k j) =
      (G.bC p + G.x p j) * (p + G.x p i) + G.S p i
      - (G.aC p + G.x p j) * G.A2 i j - (∑ k : Fin N, G.A i k * G.x p k * G.A k j)
      + G.A i j * (G.hC p - G.x p j) - (∑ k : Fin N, G.A i k * G.E k j) := by
    have hexp : ∀ k : Fin N, G.A i k * G.A2 k j =
        (G.bC p + G.x p j) * G.A i k + G.A i k * G.x p k
        - (G.aC p + G.x p j) * (G.A i k * G.A k j) - G.A i k * G.x p k * G.A k j
        + (if k = j then G.A i j * (G.hC p - G.x p j) else 0) - G.A i k * G.E k j := by
      intro k; rw [G.A2_eq p k j]
      by_cases hkj : k = j
      · subst hkj; simp; ring
      · simp [hkj]; ring
    simp_rw [hexp]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdi : G.deg i = p + G.x p i := by simp [x]
    change (G.bC p + G.x p j) * G.deg i + G.S p i - (G.aC p + G.x p j) * G.A2 i j
           - (∑ k, G.A i k * G.x p k * G.A k j) + G.A i j * (G.hC p - G.x p j)
           - (∑ k, G.A i k * G.E k j) = _
    rw [hdi]
  -- Expand RHS = ∑ k, A2 i k * A k j via `A2_eq p i k`:
  have hR : (∑ k : Fin N, G.A2 i k * G.A k j) =
      (G.bC p + G.x p i) * (p + G.x p j) + G.S p j
      - (G.aC p + G.x p i) * G.A2 i j - (∑ k : Fin N, G.A i k * G.x p k * G.A k j)
      + G.A i j * (G.hC p - G.x p i) - (∑ k : Fin N, G.E i k * G.A k j) := by
    have hexp : ∀ k : Fin N, G.A2 i k * G.A k j =
        (G.bC p + G.x p i) * G.A k j + G.A j k * G.x p k
        - (G.aC p + G.x p i) * (G.A i k * G.A k j) - G.A i k * G.x p k * G.A k j
        + (if i = k then G.A i j * (G.hC p - G.x p i) else 0) - G.E i k * G.A k j := by
      intro k; rw [G.A2_eq p i k, G.symm j k]
      by_cases hik : i = k
      · subst hik; simp; ring
      · simp [hik]; ring
    simp_rw [hexp]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hdj : ∑ k : Fin N, G.A k j = p + G.x p j := by
      have : ∑ k : Fin N, G.A k j = G.deg j := Finset.sum_congr rfl fun k _ => G.symm k j
      rw [this]; simp [x]
    change (G.bC p + G.x p i) * (∑ k, G.A k j) + G.S p j - (G.aC p + G.x p i) * G.A2 i j
           - (∑ k, G.A i k * G.x p k * G.A k j) + G.A i j * (G.hC p - G.x p i)
           - (∑ k, G.E i k * G.A k j) = _
    rw [hdj]
  rw [Finset.sum_sub_distrib]
  have hhdef : G.hC p = p - G.bC p := rfl
  linear_combination hL - hR - hA3 + (G.x p i - G.x p j) * hhdef

/-! ### Odd-Gap-4 Breakthrough Theorems (UNIFORM IN ALL `m : ℕ`!) -/

/-- **Uniform Theorem (`Low Clean Vertex Collapse`):**
    For EVERY `m : ℕ` (`N = 4m + 9`, `B(m, m + 4)`, `p = 2m + 3`):
    If a vertex `u` is clean (`w u = 0`) and low (`x u = -1`), then:
    (1) EVERY vertex `v ≠ u` has `x v = 0`, AND
    (2) EVERY vertex `v` nonadjacent to `u` is ALSO clean (`w v = 0`)! -/
theorem odd_gap4_low_clean_collapse {m : ℕ} (G : BookGraph (4 * m + 9) m (m + 4))
    (u : Fin (4 * m + 9)) (hwu : G.w u = 0) (hxu : G.x (2 * (m : ℤ) + 3) u = -1) :
    (∀ v : Fin (4 * m + 9), v ≠ u → G.x (2 * (m : ℤ) + 3) v = 0) ∧
    (∀ v : Fin (4 * m + 9), G.A u v = 0 → G.w v = 0) := by
  set p : ℤ := 2 * (m : ℤ) + 3
  have hb : G.bC p = (m : ℤ) + 2 := by unfold bC; push_cast; ring
  have ha : G.aC p = 3 := by unfold aC; rw [hb]; ring
  have hh : G.hC p = (m : ℤ) + 1 := by unfold hC; rw [hb]; ring
  have hc : G.cC p = 1 := by unfold cC; rw [hb, ha, hh]; push_cast; ring
  have hL : G.LC p = -1 := by unfold LC; rw [ha]; push_cast; ring
  have hW := G.compass_global p
  rw [hc, hL] at hW
  have hW_simp : G.W = (4 * (m : ℤ) + 9) + 2 * G.T p - 3 * G.Q p := by
    push_cast at hW; linarith
  -- Since w u = 0 and E u j ≥ 0, E u j = 0 for all j, hence R u = 0!
  have hEu0 : ∀ j, G.E u j = 0 := by
    intro j
    by_contra hne
    have hpos : 0 < G.E u j := lt_of_le_of_ne (G.E_nonneg u j) (Ne.symm hne)
    have hle : G.E u j ≤ G.w u := Finset.single_le_sum (fun k _ => G.E_nonneg u k) (Finset.mem_univ j)
    linarith
  have hRu : G.R p u = 0 := by
    unfold R; exact Finset.sum_eq_zero fun j _ => by rw [hEu0 j]; ring
  have h2Aw := G.two_Aw_identity p u
  rw [hb, ha, hh, hc, hL, hxu, hwu, hRu] at h2Aw
  have h2Aw_simp : 2 * (∑ j, G.A u j * G.w j) = 15 + 8 * (m : ℤ) + 3 * G.T p - 4 * G.Q p + 2 * G.U p u := by
    push_cast at h2Aw; linarith
  -- Bound (Aw)_u ≤ W - w_u = W:
  have hAw_le_W : (∑ j, G.A u j * G.w j) ≤ G.W := by
    unfold W
    exact Finset.sum_le_sum fun j _ => by
      rcases G.zero_one u j with h0 | h0 <;> simp [h0, G.w_nonneg j]
  have hU_nn : 0 ≤ G.U p u := Finset.sum_nonneg fun j _ => by
    rcases G.zero_one u j with h0 | h0 <;> simp [h0, sq_nonneg]
  -- Combine: 2*Q - T + 2*U_u ≤ 3!
  have hkey : 2 * G.Q p - G.T p + 2 * G.U p u ≤ 3 := by linarith
  -- Rewrite 2*Q - T = ∑ v, (2*(x v)^2 - x v)!
  have hsum_eq : 2 * G.Q p - G.T p = ∑ v, (2 * G.x p v ^ 2 - G.x p v) := by
    unfold Q T
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm_nn : ∀ v, 0 ≤ 2 * G.x p v ^ 2 - G.x p v := fun v => by
    have : G.x p v ≤ 0 ∨ 1 ≤ G.x p v := by omega
    rcases this with h | h <;> nlinarith
  -- Isolate v = u where 2*(-1)^2 - (-1) = 3!
  have hu_term : 2 * G.x p u ^ 2 - G.x p u = 3 := by rw [hxu]; ring
  have hrest_le : (∑ v ∈ univ.erase u, (2 * G.x p v ^ 2 - G.x p v)) ≤ 0 := by
    have hsp := Finset.add_sum_erase univ (fun v => 2 * G.x p v ^ 2 - G.x p v) (Finset.mem_univ u)
    linarith
  have hxv0 : ∀ v, v ≠ u → G.x p v = 0 := by
    intro v hvu
    have hvmem : v ∈ univ.erase u := Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩
    have hvle : 2 * G.x p v ^ 2 - G.x p v ≤ 0 :=
      le_trans (Finset.single_le_sum (fun w _ => hterm_nn w) hvmem) hrest_le
    nlinarith [sq_nonneg (G.x p v)]
  -- Hence 2*Q - T = 3, U_u = 0, and (Aw)_u = W!
  have h2QT : 2 * G.Q p - G.T p = 3 := by
    have hsp := Finset.add_sum_erase univ (fun v => 2 * G.x p v ^ 2 - G.x p v) (Finset.mem_univ u)
    have h0 : ∑ v ∈ univ.erase u, (2 * G.x p v ^ 2 - G.x p v) = 0 :=
      Finset.sum_eq_zero fun v hv => by rw [hxv0 v (Finset.mem_erase.mp hv).1]; ring
    linarith
  have hAw_eq_W : (∑ j, G.A u j * G.w j) = G.W := by linarith
  have hnonadj_clean : ∀ v, G.A u v = 0 → G.w v = 0 := by
    intro v huv
    have hdiff : ∑ j, (1 - G.A u j) * G.w j = 0 := by
      have hexp : ∀ j, (1 - G.A u j) * G.w j = G.w j - G.A u j * G.w j := fun j => by ring
      simp_rw [hexp, Finset.sum_sub_distrib]
      change G.W - (∑ j, G.A u j * G.w j) = 0
      linarith
    have hnn : ∀ j, 0 ≤ (1 - G.A u j) * G.w j := fun j => by
      rcases G.zero_one u j with h0 | h0 <;> simp [h0, G.w_nonneg j]
    have hv0 : (1 - G.A u v) * G.w v = 0 := by
      have h1 := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ v)
      have h2 := hnn v
      linarith
    rw [huv] at hv0; linarith
  exact ⟨hxv0, hnonadj_clean⟩

/-- **Uniform Two-Class Collapse (`N = 4m + 9`, `B(m, m+4)`, `x v ∈ {-1, 0}`):**
    Every low vertex (`x i = -1`) is adjacent to EVERY other low vertex (lows form a clique `K_a`),
    has `E i j = 0` to EVERY normal vertex (`x j = 0`), AND every normal non-neighbor is clean! -/
theorem odd_gap4_two_class_collapse {m : ℕ} (G : BookGraph (4 * m + 9) m (m + 4))
    (h2c : ∀ v : Fin (4 * m + 9), G.x (2 * (m : ℤ) + 3) v = -1 ∨ G.x (2 * (m : ℤ) + 3) v = 0) :
    let p : ℤ := 2 * (m : ℤ) + 3
    (∀ i j, i ≠ j → G.x p i = -1 → G.x p j = -1 → G.A i j = 1) ∧
    (∀ i j, G.x p i = -1 → G.x p j = 0 → G.E i j = 0) ∧
    (∀ i j, G.x p i = -1 → G.x p j = 0 → G.A i j = 0 → G.w j = 0) := by
  intro p
  have hb : G.bC p = (m : ℤ) + 2 := by unfold bC; push_cast; ring
  have ha : G.aC p = 3 := by unfold aC; rw [hb]; ring
  have hh : G.hC p = (m : ℤ) + 1 := by unfold hC; rw [hb]; ring
  have hc : G.cC p = 1 := by unfold cC; rw [hb, ha, hh]; push_cast; ring
  have hL : G.LC p = -1 := by unfold LC; rw [ha]; push_cast; ring
  -- Since x v ∈ {-1, 0}: (x v)^2 = -x v for all v, so Q = -T!
  have hsq : ∀ v, G.x p v ^ 2 = -G.x p v := fun v => by
    rcases h2c v with h | h <;> rw [h] <;> norm_num
  set a : ℤ := -G.T p
  have hQ : G.Q p = a := by
    unfold Q; simp_rw [hsq]; unfold a T; rw [Finset.sum_neg_distrib]
  have hT : G.T p = -a := by ring
  have hW : G.W = (4 * (m : ℤ) + 9) - 5 * a := by
    have h := G.compass_global p
    rw [hc, hL, hT, hQ] at h; push_cast at h; linarith
  -- Key per-low-vertex equality!
  have hlow : ∀ i, G.x p i = -1 →
      (∀ j, j ≠ i → G.x p j = -1 → G.A i j = 1) ∧
      (∀ j, G.x p j = 0 → G.E i j = 0) ∧
      (∀ j, G.x p j = 0 → G.A i j = 0 → G.w j = 0) := by
    intro i hxi
    -- Let l_i = -S_i = low neighbors of i; U_i = l_i; e_i = -R_i = deficit from i to lows.
    set li : ℤ := -G.S p i
    set ei : ℤ := -G.R p i
    have hUi : G.U p i = li := by
      unfold U; simp_rw [hsq]
      have : ∑ j, G.A i j * -G.x p j = -G.S p i := by
        unfold S; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      exact this
    have hwi : G.w i = 1 - a + 2 * li := by
      have h := G.compass_row p i
      rw [hc, hL, hT, hxi] at h; linarith
    have h2Aw := G.two_Aw_identity p i
    rw [hb, ha, hh, hc, hL, hT, hQ, hxi, hUi] at h2Aw
    have hAw : (∑ j, G.A i j * G.w j) = (4 * (m : ℤ) + 9) - 3 - 2 * a - 2 * li - 2 * ei := by
      push_cast at h2Aw; linarith
    have hAw_le : (∑ j, G.A i j * G.w j) ≤ G.W - G.w i := by
      have hsub : G.W - G.w i - (∑ j, G.A i j * G.w j) =
          ∑ j, (if j = i then (0 : ℤ) else (1 - G.A i j) * G.w j) := by
        have h1 : ∀ j, (if j = i then (0 : ℤ) else (1 - G.A i j) * G.w j) =
            G.w j - (if j = i then G.w j else 0) - G.A i j * G.w j := by
          intro j; by_cases hji : j = i
          · subst hji; simp [G.loopless]
          · simp [hji]; ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        rfl
      have hnn : 0 ≤ ∑ j, (if j = i then (0 : ℤ) else (1 - G.A i j) * G.w j) :=
        Finset.sum_nonneg fun j _ => by
          split_ifs
          · linarith
          · rcases G.zero_one i j with h0 | h0 <;> simp [h0, G.w_nonneg j]
      linarith
    -- From hAw ≤ W - w_i => ei ≥ a - 1!
    have hei_ge : a - 1 ≤ ei := by linarith
    -- Meanwhile ei = ∑_{x j = -1} E i j ≤ w i = 1 - a + 2 * li!
    have hei_le_wi : ei ≤ G.w i := by
      have hdiff : G.w i - ei = ∑ j, (1 + G.x p j) * G.E i j := by
        unfold w ei R
        rw [sub_neg_eq_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hnn : 0 ≤ ∑ j, (1 + G.x p j) * G.E i j :=
        Finset.sum_nonneg fun j _ => by
          rcases h2c j with hj | hj <;> rw [hj] <;> linarith [G.E_nonneg i j]
      linarith
    -- And li = ∑_{j ≠ i, x j = -1} A i j ≤ a - 1!
    have hli_le : li ≤ a - 1 := by
      have hdiff : (a - 1) - li = ∑ j, (if j = i then (0 : ℤ) else (1 - G.A i j) * (-G.x p j)) := by
        have h1 : ∀ j, (if j = i then (0 : ℤ) else (1 - G.A i j) * (-G.x p j)) =
            (-G.x p j) - (if j = i then (-G.x p j) else 0) + G.A i j * G.x p j := by
          intro j; by_cases hji : j = i
          · subst hji; simp [G.loopless]
          · simp [hji]; ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        have hnegT : ∑ j, -G.x p j = a := by unfold a T; rw [Finset.sum_neg_distrib]
        rw [hnegT, hxi]; unfold li S; ring
      have hnn : 0 ≤ ∑ j, (if j = i then (0 : ℤ) else (1 - G.A i j) * (-G.x p j)) :=
        Finset.sum_nonneg fun j _ => by
          split_ifs
          · linarith
          · rcases G.zero_one i j with h0 | h0 <;> rcases h2c j with hj | hj <;> rw [h0, hj] <;> norm_num
      linarith
    -- Sandwich: a - 1 ≤ ei ≤ w i = 1 - a + 2 * li ≤ a - 1 => ALL EQUALITIES HOLD!
    have hli_eq : li = a - 1 := by linarith
    have hei_eq : ei = G.w i := by linarith
    have hAw_eq : (∑ j, G.A i j * G.w j) = G.W - G.w i := by linarith
    refine ⟨?_, ?_, ?_⟩
    · -- Every j ≠ i with x j = -1 has A i j = 1!
      intro j hji hxj
      have hsum0 : ∑ k, (if k = i then (0 : ℤ) else (1 - G.A i k) * (-G.x p k)) = 0 := by
        have h1 : ∀ k, (if k = i then (0 : ℤ) else (1 - G.A i k) * (-G.x p k)) =
            (-G.x p k) - (if k = i then (-G.x p k) else 0) + G.A i k * G.x p k := by
          intro k; by_cases hki : k = i
          · subst hki; simp [G.loopless]
          · simp [hki]; ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        have hnegT : ∑ k, -G.x p k = a := by unfold a T; rw [Finset.sum_neg_distrib]
        rw [hnegT, hxi]; change a - 1 + G.S p i = 0; linarith
      have hnn : ∀ k, 0 ≤ (if k = i then (0 : ℤ) else (1 - G.A i k) * (-G.x p k)) := fun k => by
        split_ifs
        · linarith
        · rcases G.zero_one i k with h0 | h0 <;> rcases h2c k with hk | hk <;> rw [h0, hk] <;> norm_num
      have hj0 := Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ j)
      have hjnn := hnn j
      rw [if_neg hji, hxj] at hj0 hjnn
      linarith
    · -- Every j with x j = 0 has E i j = 0!
      intro j hxj
      have hsum0 : ∑ k, (1 + G.x p k) * G.E i k = 0 := by
        have hdiff : G.w i - ei = ∑ k, (1 + G.x p k) * G.E i k := by
          unfold w ei R; rw [sub_neg_eq_add, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        linarith
      have hnn : ∀ k, 0 ≤ (1 + G.x p k) * G.E i k := fun k => by
        rcases h2c k with hk | hk <;> rw [hk] <;> linarith [G.E_nonneg i k]
      have hj0 := Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ j)
      have hjnn := hnn j
      rw [hxj] at hj0 hjnn; linarith
    · -- Every j with x j = 0 and A i j = 0 has w j = 0!
      intro j hxj hij0
      have hji : j ≠ i := fun h => by subst h; linarith
      have hsum0 : ∑ k, (if k = i then (0 : ℤ) else (1 - G.A i k) * G.w k) = 0 := by
        have h1 : ∀ k, (if k = i then (0 : ℤ) else (1 - G.A i k) * G.w k) =
            G.w k - (if k = i then G.w k else 0) - G.A i k * G.w k := by
          intro k; by_cases hki : k = i
          · subst hki; simp [G.loopless]
          · simp [hki]; ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        change G.W - G.w i - (∑ k, G.A i k * G.w k) = 0; linarith
      have hnn : ∀ k, 0 ≤ (if k = i then (0 : ℤ) else (1 - G.A i k) * G.w k) := fun k => by
        split_ifs
        · linarith
        · rcases G.zero_one i k with h0 | h0 <;> simp [h0, G.w_nonneg k]
      have hj0 := Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ j)
      have hjnn := hnn j
      rw [if_neg hji, hij0] at hj0 hjnn; linarith
  exact ⟨fun i j hij hxi hxj => (hlow i hxi).1 j (Ne.symm hij) hxj,
         fun i j hxi hxj => (hlow i hxi).2.1 j hxj,
         fun i j hxi hxj hij0 => (hlow i hxi).2.2 j hxj hij0⟩

/-- **Case IV Breakthrough Punchline (`FC = J` + `[A, E] v = 0` + `(A^2 + 3A - (m+1)I) v = -E v` on `V`):**
    Uniform for ALL `m : ℕ` on `N = 4m + 9`, `B(m, m+4)`:
    Given a clean low vertex `u` (`w u = 0`, `x u = -1`), letting `D = {k | A u k = 1}` and `Z = {k | k ≠ u ∧ A u k = 0}`:
    (1) `FC = J`: For every `i ∈ D` and `z ∈ Z`, `∑ k, E i k * A k z = 1`!
    (2) For every vector `v : Fin N → ℤ` in the contrast space `V` (`v u = 0`, `∑_{k∈D} v k = 0`, `∑_{k∈Z} v k = 0`):
        (a) `(A^2 v)_i + 3 (A v)_i - (m + 1) v_i = -(E v)_i`, AND
        (b) `(A (E v))_i = (E (A v))_i` (`A` and `E` commute identically on `V`!)! -/
theorem odd_gap4_caseIV_spectral_core {m : ℕ} (G : BookGraph (4 * m + 9) m (m + 4))
    (u : Fin (4 * m + 9)) (hwu : G.w u = 0) (hxu : G.x (2 * (m : ℤ) + 3) u = -1) :
    (∀ i z, G.A u i = 1 → z ≠ u → G.A u z = 0 → (∑ k, G.E i k * G.A k z) = 1) ∧
    (∀ (v : Fin (4 * m + 9) → ℤ),
      v u = 0 →
      (∑ k, G.A u k * v k) = 0 →
      (∑ k, v k) = 0 →
      (∀ i, (∑ j, G.A2 i j * v j) + 3 * (∑ j, G.A i j * v j) - ((m : ℤ) + 1) * v i
            = -(∑ j, G.E i j * v j)) ∧
      (∀ i, (∑ j, G.A i j * (∑ k, G.E j k * v k)) = (∑ j, G.E i j * (∑ k, G.A j k * v k)))) := by
  set p : ℤ := 2 * (m : ℤ) + 3
  obtain ⟨hxv0, hcleanZ⟩ := G.odd_gap4_low_clean_collapse u hwu hxu
  have hb : G.bC p = (m : ℤ) + 2 := by unfold bC; push_cast; ring
  have ha : G.aC p = 3 := by unfold aC; rw [hb]; ring
  have hh : G.hC p = (m : ℤ) + 1 := by unfold hC; rw [hb]; ring
  -- S p k = -A u k for EVERY k!
  have hSk : ∀ k, G.S p k = -G.A u k := by
    intro k; unfold S
    have h1 : ∀ j, G.A k j * G.x p j = if j = u then -G.A u k else 0 := by
      intro j; by_cases hju : j = u
      · rw [hju, G.symm k u, hxu]; simp
      · rw [hxv0 j hju]; simp [hju]
    simp_rw [h1, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  -- If w z = 0 then E k z = 0 for all k!
  have hEz0 : ∀ k z, G.w z = 0 → G.E k z = 0 := by
    intro k z hwz
    have hzk : G.E z k = 0 := by
      by_contra hne
      have hpos : 0 < G.E z k := lt_of_le_of_ne (G.E_nonneg z k) (Ne.symm hne)
      have hle : G.E z k ≤ G.w z := Finset.single_le_sum (fun t _ => G.E_nonneg z t) (Finset.mem_univ k)
      linarith
    rw [G.E_symm k z, hzk]
  refine ⟨?_, ?_⟩
  · -- (1) FC = J:
    intro i z hui hzu huz
    have hiu : i ≠ u := fun h => by rw [h, G.loopless] at hui; norm_num at hui
    have hcom := G.commutator_eq p i z
    rw [hxv0 i hiu, hxv0 z hzu, hSk i, hSk z, hui, huz] at hcom
    have hAE0 : (∑ k, G.A i k * G.E k z) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hEz0 k z (hcleanZ z huz)]; ring
    rw [Finset.sum_sub_distrib, hAE0] at hcom
    linarith
  · -- (2) Spectral & Commutation identities on V:
    intro v hvu hDv hsumv
    have hxv_zero : ∀ j, G.x p j * v j = 0 := fun j => by
      by_cases hju : j = u
      · subst hju; simp [hvu]
      · rw [hxv0 j hju]; ring
    have hAv_u : (∑ j, G.A u j * v j) = 0 := hDv
    -- (2a) Expand A2 i j * v j via A2_eq!
    refine ⟨?_, ?_⟩
    · intro i
      have hsumA2 : ∑ j, G.A2 i j * v j =
          (G.bC p + G.x p i) * (∑ j, v j) + (∑ j, G.x p j * v j)
          - (G.aC p + G.x p i) * (∑ j, G.A i j * v j) - (∑ j, G.A i j * (G.x p j * v j))
          + (G.hC p - G.x p i) * v i - (∑ j, G.E i j * v j) := by
        have hexp : ∀ j, G.A2 i j * v j =
            (G.bC p + G.x p i) * v j + G.x p j * v j
            - (G.aC p + G.x p i) * (G.A i j * v j) - G.A i j * (G.x p j * v j)
            + (if i = j then (G.hC p - G.x p i) * v i else 0) - G.E i j * v j := by
          intro j; rw [G.A2_eq p i j]
          by_cases hij : i = j
          · subst hij; simp; ring
          · simp [hij]; ring
        simp_rw [hexp]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hterm1 : ∑ j, G.x p j * v j = 0 := Finset.sum_eq_zero fun j _ => hxv_zero j
      have hterm2 : ∑ j, G.A i j * (G.x p j * v j) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hxv_zero j]; ring
      rw [hsumv, hterm1, hterm2, ha, hh] at hsumA2
      by_cases hiu : i = u
      · subst hiu; rw [hAv_u, hvu] at hsumA2; rw [hAv_u, hvu]; linarith
      · rw [hxv0 i hiu] at hsumA2; linarith
    · -- (2b) [A, E] v = 0 on V!
      intro i
      have hdiff : (∑ j, G.A i j * (∑ k, G.E j k * v k)) - (∑ j, G.E i j * (∑ k, G.A j k * v k)) =
          ∑ k, (∑ j, (G.A i j * G.E j k - G.E i j * G.A j k)) * v k := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm (s := univ) (t := univ) (f := fun j k => G.A i j * (G.E j k * v k)),
            Finset.sum_comm (s := univ) (t := univ) (f := fun j k => G.E i j * (G.A j k * v k)),
            ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      have hzero : ∑ k, (∑ j, (G.A i j * G.E j k - G.E i j * G.A j k)) * v k = 0 := by
        simp_rw [G.commutator_eq p i]
        have hexp : ∀ k, (G.S p i - G.S p k + (G.x p i - G.x p k) * (G.A2 i k + G.A i k - G.hC p)) * v k =
            G.S p i * v k + G.A u k * v k + G.x p i * ((G.A2 i k + G.A i k - G.hC p) * v k)
            - (G.A2 i k + G.A i k - G.hC p) * (G.x p k * v k) := by
          intro k; rw [hSk k]; ring
        simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        have ht4 : ∑ k, (G.A2 i k + G.A i k - G.hC p) * (G.x p k * v k) = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [hxv_zero k]; ring
        rw [hsumv, hDv, ht4]
        by_cases hiu : i = u
        · rw [hiu]
          have hA2uv : ∑ k, G.A2 u k * v k = 0 := by
            have he2 : ∀ k, G.A2 u k * v k =
                (G.bC p + G.x p u) * v k + G.x p k * v k
                - (G.aC p + G.x p u) * (G.A u k * v k) - G.A u k * (G.x p k * v k)
                + (if u = k then (G.hC p - G.x p u) * v u else 0) - G.E u k * v k := by
              intro k; rw [G.A2_eq p u k]
              by_cases huk : u = k
              · subst huk; simp; ring
              · simp [huk]; ring
            simp_rw [he2]
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            have hEuk : ∀ k, G.E u k = 0 := fun k => by rw [G.E_symm u k]; exact hEz0 k u hwu
            have hs1 : ∑ k, G.x p k * v k = 0 := Finset.sum_eq_zero fun k _ => hxv_zero k
            have hs2 : ∑ k, G.A u k * (G.x p k * v k) = 0 := Finset.sum_eq_zero fun k _ => by rw [hxv_zero k]; ring
            have hs3 : ∑ k, G.E u k * v k = 0 := Finset.sum_eq_zero fun k _ => by rw [hEuk k]; ring
            rw [hsumv, hs1, hDv, hs2, hvu, hs3]; ring
          have h3 : ∑ k, (G.A2 u k + G.A u k - G.hC p) * v k = 0 := by
            have he3 : ∀ k, (G.A2 u k + G.A u k - G.hC p) * v k =
                G.A2 u k * v k + G.A u k * v k - G.hC p * v k := fun k => by ring
            simp_rw [he3, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hA2uv, hDv, hsumv]; ring
          rw [h3]; ring
        · rw [hxv0 i hiu]; ring
      linarith

/-! ### Even-Gap-6 Uniform 3-Class Elimination Theorem (ALL even `m`!) -/

/-- **Uniform Even-Gap-6 3-Class Elimination (`N = 4m + 13`, `B(m, m + 6)`, `p = 2m + 5`):**
    If every vertex has `x v ∈ {-1, 0, 1}` AND every normal vertex (`x v = 0`) has `w v ≥ 2`
    (forced by odd-degree parity whenever `m` is even!), then NO graph can simultaneously contain
    at least one low vertex (`x u = -1`) AND at least one high vertex (`x v = 1`)! -/
theorem even_gap6_three_class_impossible {m : ℕ} (G : BookGraph (4 * m + 13) m (m + 6))
    (h3c : ∀ v : Fin (4 * m + 13),
      G.x (2 * (m : ℤ) + 5) v = -1 ∨ G.x (2 * (m : ℤ) + 5) v = 0 ∨ G.x (2 * (m : ℤ) + 5) v = 1)
    (hnorm : ∀ v : Fin (4 * m + 13), G.x (2 * (m : ℤ) + 5) v = 0 → 2 ≤ G.w v)
    (hlow_ex : ∃ u, G.x (2 * (m : ℤ) + 5) u = -1)
    (hhigh_ex : ∃ v, G.x (2 * (m : ℤ) + 5) v = 1) : False := by
  set p : ℤ := 2 * (m : ℤ) + 5
  have hb : G.bC p = (m : ℤ) + 4 := by unfold bC; push_cast; ring
  have ha : G.aC p = 5 := by unfold aC; rw [hb]; ring
  have hh : G.hC p = (m : ℤ) + 1 := by unfold hC; rw [hb]; ring
  have hc : G.cC p = 3 := by unfold cC; rw [hb, ha, hh]; push_cast; ring
  have hL : G.LC p = -3 := by unfold LC; rw [ha]; push_cast; ring
  -- Define class sets L (x=-1), Z (x=0), Hc (x=1) and sizes a_cnt, b_cnt, c_cnt
  let Lset := univ.filter fun v : Fin (4 * m + 13) => G.x p v = -1
  let Zset := univ.filter fun v : Fin (4 * m + 13) => G.x p v = 0
  let Hset := univ.filter fun v : Fin (4 * m + 13) => G.x p v = 1
  set ac : ℤ := (Lset.card : ℤ)
  set bc : ℤ := (Zset.card : ℤ)
  set cc : ℤ := (Hset.card : ℤ)
  have hac_pos : 1 ≤ ac := by
    obtain ⟨u, hu⟩ := hlow_ex
    have : 1 ≤ Lset.card := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    exact Int.ofNat_le.mpr this
  have hcc_pos : 1 ≤ cc := by
    obtain ⟨v, hv⟩ := hhigh_ex
    have : 1 ≤ Hset.card := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    exact Int.ofNat_le.mpr this
  -- Basic sum identities: ac + bc + cc = N, T = cc - ac, Q = ac + cc, W = 3 * bc
  have hNsum : ac + bc + cc = 4 * (m : ℤ) + 13 := by
    have h1 : ∀ v : Fin (4 * m + 13), (1 : ℤ) =
        (if G.x p v = -1 then 1 else 0) + (if G.x p v = 0 then 1 else 0) + (if G.x p v = 1 then 1 else 0) := by
      intro v; rcases h3c v with h | h | h <;> rw [h] <;> norm_num
    have h2 : (4 * (m : ℤ) + 13) = ∑ _v : Fin (4 * m + 13), (1 : ℤ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; ring
    have h3 : (∑ _v : Fin (4 * m + 13), (1 : ℤ)) = ac + bc + cc := by
      conv_lhs => arg 2; ext v; rw [h1 v]
      simp only [Finset.sum_add_distrib, Finset.sum_boole]
      rfl
    linarith
  have hT_eq : G.T p = cc - ac := by
    unfold T
    have h1 : ∀ v, G.x p v = (if G.x p v = 1 then (1 : ℤ) else 0) - (if G.x p v = -1 then 1 else 0) := by
      intro v; rcases h3c v with h | h | h <;> rw [h] <;> norm_num
    conv_lhs => arg 2; ext v; rw [h1 v]
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have hQ_eq : G.Q p = ac + cc := by
    unfold Q
    have h1 : ∀ v, G.x p v ^ 2 = (if G.x p v = -1 then (1 : ℤ) else 0) + (if G.x p v = 1 then 1 else 0) := by
      intro v; rcases h3c v with h | h | h <;> rw [h] <;> norm_num
    conv_lhs => arg 2; ext v; rw [h1 v]
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  have hW_eq : G.W = 3 * bc := by
    have h := G.compass_global p
    rw [hc, hL, hT_eq, hQ_eq] at h; push_cast at h; linarith
  -- Per-vertex neighbor counts to L and H
  let ldeg (i : Fin (4 * m + 13)) : ℤ := ∑ j ∈ Lset, G.A i j
  let hdeg (i : Fin (4 * m + 13)) : ℤ := ∑ j ∈ Hset, G.A i j
  have hSi : ∀ i, G.S p i = hdeg i - ldeg i := by
    intro i; unfold S
    have h1 : ∀ j, G.A i j * G.x p j =
        (if G.x p j = 1 then G.A i j else 0) - (if G.x p j = -1 then G.A i j else 0) := by
      intro j; rcases h3c j with h | h | h <;> rw [h] <;> norm_num
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_filter]; rfl
  have hUi : ∀ i, G.U p i = hdeg i + ldeg i := by
    intro i; unfold U
    have h1 : ∀ j, G.A i j * G.x p j ^ 2 =
        (if G.x p j = 1 then G.A i j else 0) + (if G.x p j = -1 then G.A i j else 0) := by
      intro j; rcases h3c j with h | h | h <;> rw [h] <;> norm_num
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter]; rfl
  have hZdeg : ∀ i, (∑ j ∈ Zset, G.A i j) = G.deg i - hdeg i - ldeg i := by
    intro i
    have h1 : ∀ j, G.A i j = (if G.x p j = 0 then G.A i j else 0)
        + (if G.x p j = 1 then G.A i j else 0) + (if G.x p j = -1 then G.A i j else 0) := by
      intro j; rcases h3c j with h | h | h <;> rw [h] <;> norm_num
    have h2 : G.deg i = (∑ j ∈ Zset, G.A i j) + hdeg i + ldeg i := by
      unfold deg
      conv_lhs => arg 2; ext j; rw [h1 j]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
    linarith
  -- (A) High-vertex inequality: for every i ∈ Hset, 2 * ∑_{j ∈ Lset} A i j * w j ≤ 12 * ldeg i - 8 * ac - 8 * w i!
  have hHigh : ∀ i ∈ Hset, 2 * (∑ j ∈ Lset, G.A i j * G.w j) ≤ 12 * ldeg i - 8 * ac - 8 * G.w i := by
    intro i hi
    have hxi : G.x p i = 1 := (Finset.mem_filter.mp hi).2
    have hrow := G.compass_row p i
    rw [hc, hL, hT_eq, hxi, hSi i] at hrow
    have h2Aw := G.two_Aw_identity p i
    rw [hb, ha, hh, hc, hL, hT_eq, hQ_eq, hxi, hUi i] at h2Aw
    have hRi : G.R p i ≤ G.w i := by
      unfold R w; exact Finset.sum_le_sum fun j _ => by
        rcases h3c j with h | h | h <;> rw [h] <;> linarith [G.E_nonneg i j]
    -- Lower bound (Aw)_i ≥ 2 * (Z-neighbors of i) + ∑_{j ∈ Lset} A i j * w j!
    have hAw_lb : 2 * (∑ j ∈ Zset, G.A i j) + (∑ j ∈ Lset, G.A i j * G.w j) ≤ ∑ j, G.A i j * G.w j := by
      have h1 : ∀ j, (if G.x p j = 0 then 2 * G.A i j else 0) + (if G.x p j = -1 then G.A i j * G.w j else 0)
          ≤ G.A i j * G.w j := by
        intro j; rcases h3c j with h | h | h
        · simp [h]
        · simp [h]
          rcases G.zero_one i j with h0 | h0 <;> simp [h0, hnorm j h]
        · simp [h]
          rcases G.zero_one i j with h0 | h0 <;> simp [h0, G.w_nonneg j]
      have h2 := Finset.sum_le_sum (s := univ) fun j _ => h1 j
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter] at h2
      rw [show ∑ j ∈ Zset, 2 * G.A i j = 2 * ∑ j ∈ Zset, G.A i j by rw [← Finset.mul_sum]] at h2
      exact h2
    have hdi : G.deg i = p + 1 := by simp [x] at hxi; linarith
    have hZi := hZdeg i
    push_cast at h2Aw
    linarith
  -- (B) Low-vertex inequality: for every j ∈ Lset, 3 * hdeg j ≤ cc + w j!
  have hLow : ∀ j ∈ Lset, 3 * hdeg j ≤ cc + G.w j := by
    intro j hj
    have hxj : G.x p j = -1 := (Finset.mem_filter.mp hj).2
    have hrow := G.compass_row p j
    rw [hc, hL, hT_eq, hxj, hSi j] at hrow
    have h2Aw := G.two_Aw_identity p j
    rw [hb, ha, hh, hc, hL, hT_eq, hQ_eq, hxj, hUi j] at h2Aw
    have hRj : -G.w j ≤ G.R p j := by
      unfold R w; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun k _ => by
        rcases h3c k with h | h | h <;> simp [h] <;> linarith [G.E_nonneg j k]
    -- Upper bound (Aw)_j ≤ W - w j - 2 * (Z non-neighbors of j)!
    have hAw_ub : (∑ k, G.A j k * G.w k) ≤ G.W - G.w j - 2 * (bc - ∑ k ∈ Zset, G.A j k) := by
      have hZ_non : ∑ k ∈ Zset, (1 - G.A j k) = bc - ∑ k ∈ Zset, G.A j k := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [← hZ_non, Finset.mul_sum]
      have h1 : ∀ k, (if k = j then (0 : ℤ) else (1 - G.A j k) * G.w k) ≥
          if G.x p k = 0 then 2 * (1 - G.A j k) else 0 := by
        intro k; by_cases hkj : k = j
        · subst hkj; simp [hxj]
        · rw [if_neg hkj]
          by_cases hxk : G.x p k = 0
          · rw [if_pos hxk]
            rcases G.zero_one j k with h0 | h0 <;> simp [h0, hnorm k hxk]
          · rw [if_neg hxk]
            rcases G.zero_one j k with h0 | h0 <;> simp [h0, G.w_nonneg k]
      have h2 := Finset.sum_le_sum (s := univ) fun k _ => h1 k
      rw [← Finset.sum_filter] at h2
      have h3 : ∑ k, (if k = j then (0 : ℤ) else (1 - G.A j k) * G.w k) = G.W - G.w j - ∑ k, G.A j k * G.w k := by
        have hx : ∀ k, (if k = j then (0 : ℤ) else (1 - G.A j k) * G.w k) =
            G.w k - (if k = j then G.w k else 0) - G.A j k * G.w k := by
          intro k; by_cases hkj : k = j
          · subst hkj; simp [G.loopless]
          · simp [hkj]; ring
        simp_rw [hx, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]; rfl
      linarith
    have hdj : G.deg j = p - 1 := by simp [x] at hxj; linarith
    have hZj := hZdeg j
    push_cast at h2Aw
    linarith
  -- Let e = total red edges between Lset and Hset!
  set e : ℤ := ∑ i ∈ Hset, ldeg i
  have he_sym : e = ∑ j ∈ Lset, hdeg j := by
    unfold e ldeg hdeg; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => G.symm i j
  have he_le_ac : e ≤ ac * cc := by
    have h1 : ∀ i ∈ Hset, ldeg i ≤ ac := fun i _ => by
      unfold ldeg; calc ∑ j ∈ Lset, G.A i j ≤ ∑ _j ∈ Lset, (1 : ℤ) :=
        Finset.sum_le_sum fun j _ => by rcases G.zero_one i j with h0 | h1 <;> omega
      _ = ac := by simp [ac]
    calc e ≤ ∑ _i ∈ Hset, ac := Finset.sum_le_sum h1
      _ = ac * cc := by simp [cc, mul_comm]
  -- Sum hHigh over i ∈ Hset:
  have hsumHigh : 2 * (∑ j ∈ Lset, hdeg j * G.w j) ≤ 12 * e - 8 * ac * cc - 8 * (∑ i ∈ Hset, G.w i) := by
    have hLHS : (∑ i ∈ Hset, ∑ j ∈ Lset, G.A i j * G.w j) = ∑ j ∈ Lset, hdeg j * G.w j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by
        unfold hdeg; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [G.symm i j]
    have hsum := Finset.sum_le_sum hHigh
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
    rw [hLHS] at hsum
    have hcc_def : (Hset.card : ℤ) = cc := rfl
    rw [hcc_def] at hsum
    change 2 * (∑ j ∈ Lset, hdeg j * G.w j) ≤ 12 * e - 8 * (cc * ac) - 8 * (∑ i ∈ Hset, G.w i) at hsum
    linarith
  have hW_H_nn : 0 ≤ ∑ i ∈ Hset, G.w i := Finset.sum_nonneg fun i _ => G.w_nonneg i
  have he_lb : 2 * ac * cc ≤ 3 * e := by
    have h1 : ∀ i ∈ Hset, 2 * ac ≤ 3 * ldeg i := fun i hi => by
      have hH := hHigh i hi
      have hlw : 0 ≤ ∑ j ∈ Lset, G.A i j * G.w j := Finset.sum_nonneg fun j _ => by
        rcases G.zero_one i j with h0 | h0 <;> simp [h0, G.w_nonneg j]
      linarith [G.w_nonneg i]
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const, ← Finset.mul_sum] at h2
    simp only [nsmul_eq_mul] at h2
    change cc * (2 * ac) ≤ 3 * e at h2; linarith
  -- Lower bound ∑_{j ∈ Lset} hdeg j * w j via 3 * hdeg j - cc ≤ w j and Cauchy-Schwarz ac * ∑ hdeg^2 ≥ e^2!
  have hCS : e ^ 2 ≤ ac * (∑ j ∈ Lset, hdeg j ^ 2) := by
    have hnn : 0 ≤ ∑ j ∈ Lset, (ac * hdeg j - e) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hexp : ∑ j ∈ Lset, (ac * hdeg j - e) ^ 2 =
        ac ^ 2 * (∑ j ∈ Lset, hdeg j ^ 2) - 2 * ac * e * (∑ j ∈ Lset, hdeg j) + ac * e ^ 2 := by
      have h1 : ∀ j, (ac * hdeg j - e) ^ 2 = ac ^ 2 * hdeg j ^ 2 - 2 * ac * e * hdeg j + e ^ 2 := fun j => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      rfl
    rw [hexp, ← he_sym] at hnn
    have hfac : 0 ≤ ac * (ac * (∑ j ∈ Lset, hdeg j ^ 2) - e ^ 2) := by linarith
    nlinarith
  have hlow_sum : 3 * (∑ j ∈ Lset, hdeg j ^ 2) - cc * e ≤ ∑ j ∈ Lset, hdeg j * G.w j := by
    have h1 : ∀ j ∈ Lset, 3 * hdeg j ^ 2 - cc * hdeg j ≤ hdeg j * G.w j := fun j hj => by
      have hdj_nn : 0 ≤ hdeg j := Finset.sum_nonneg fun i _ => by
        rcases G.zero_one j i with h0 | h1 <;> omega
      nlinarith [hLow j hj]
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← he_sym] at h2
    exact h2
  -- Combine: 3 * e^2 - cc * ac * e ≤ ac * (6 * e - 4 * ac * cc)!!
  have hquad : 3 * e ^ 2 - (6 + cc) * ac * e + 4 * ac ^ 2 * cc ≤ 0 := by nlinarith
  -- Step 1: Prove cc ≤ 2!
  have hcc_le2 : cc ≤ 2 := by
    -- From he_lb: 3 * e ≥ 2 * ac * cc => 3 * e^2 - cc * ac * e ≥ cc * ac * e!
    -- From he_le_ac: 6 * e - 4 * ac * cc ≤ 2 * e!
    -- So cc * ac * e ≤ 2 * ac * e, and ac * e > 0!
    have he_pos : 0 < e := by nlinarith
    have h1 : cc * ac * e ≤ 2 * ac * e := by nlinarith
    nlinarith
  have hcc_cases : cc = 1 ∨ cc = 2 := by omega
  rcases hcc_cases with hcc1 | hcc2
  · -- Case cc = 1: unique high vertex v0 has ldeg v0 = e ≤ ac, and every low neighbor j has hdeg j = 1 => w j ≥ 2!
    obtain ⟨v0, hv0⟩ := hhigh_ex
    have hv0m : v0 ∈ Hset := Finset.mem_filter.mpr ⟨Finset.mem_univ v0, hv0⟩
    have hHsing : Hset = {v0} := by
      have hcard : Hset.card = 1 := Int.ofNat.inj (by simpa [cc] using hcc1)
      exact Finset.card_eq_one.mp hcard |>.elim fun x hx => by
        rw [hx] at hv0m; simp at hv0m; subst hv0m; exact hx
    have hl0 : ldeg v0 = e := by unfold e; rw [hHsing]; simp
    -- Every j ∈ Lset with A v0 j = 1 has hdeg j = 1, hence by hLow: 3 ≤ 1 + w j => w j ≥ 2!
    have hlw_lb : 2 * ldeg v0 ≤ ∑ j ∈ Lset, G.A v0 j * G.w j := by
      rw [show 2 * ldeg v0 = ∑ j ∈ Lset, 2 * G.A v0 j by unfold ldeg; rw [Finset.mul_sum]]
      refine Finset.sum_le_sum fun j hj => ?_
      rcases G.zero_one v0 j with h0 | h1
      · simp [h0]
      · have hdj1 : hdeg j = 1 := by
          unfold hdeg; rw [hHsing]; simp [G.symm j v0, h1]
        have hwj := hLow j hj
        rw [hcc1, hdj1] at hwj
        rw [h1]; linarith
    -- Plug into hHigh v0: 4 * ldeg v0 ≤ 12 * ldeg v0 - 8 * ac - 8 * w v0 => ac + w v0 ≤ ldeg v0!
    have hH0 := hHigh v0 hv0m
    have hlv0_le : ldeg v0 ≤ ac := by
      have h1 : e ≤ ac * 1 := by rw [← hcc1]; exact he_le_ac
      linarith
    have hwv0_eq0 : G.w v0 = 0 := by linarith [G.w_nonneg v0]
    have hlv0_eq : ldeg v0 = ac := by linarith [G.w_nonneg v0]
    -- Now check compass_row at v0: w v0 = 3 + (1 - ac) - 3 - 1 - 2*(0 - ac) = ac!!
    have hhd0 : hdeg v0 = 0 := by
      unfold hdeg; rw [hHsing]; simp [G.loopless v0]
    have hrow0 := G.compass_row p v0
    rw [hc, hL, hT_eq, hcc1, hv0, hSi v0, hhd0, hlv0_eq, hwv0_eq0] at hrow0
    linarith [hrow0, hac_pos]
  · -- Case cc = 2: hquad becomes 3 * e^2 - 8 * ac * e + 8 * ac^2 ≤ 0, impossible since disc = -32 ac^2 < 0!
    rw [hcc2] at hquad
    nlinarith [sq_nonneg (3 * e - 4 * ac)]

end BookGraph
end UniversalCompass

#print axioms UniversalColumn.three_col_gen
#print axioms UniversalColumn.four_col_gen
#print axioms UniversalColumn.two_p2_gen
#print axioms UniversalColumn.isolated_triangle_gen
#print axioms UniversalColumn.k4_minus_e_disjoint_edge
#print axioms UniversalColumn.c4_all_disjoint_bound
#print axioms UniversalColumn.c4_book_blue_deg_sum
#print axioms UniversalCompass.BookGraph.compass_row
#print axioms UniversalCompass.BookGraph.compass_global
#print axioms UniversalCompass.BookGraph.two_Aw_identity
#print axioms UniversalCompass.BookGraph.commutator_eq
#print axioms UniversalCompass.BookGraph.odd_gap4_low_clean_collapse
#print axioms UniversalCompass.BookGraph.odd_gap4_two_class_collapse
#print axioms UniversalCompass.BookGraph.odd_gap4_caseIV_spectral_core
#print axioms UniversalCompass.BookGraph.even_gap6_three_class_impossible
