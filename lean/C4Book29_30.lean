import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Card
open Finset

/-- The red neighborhoods of a coloring with no red quadrilateral and no blue
book with n pages. At a blue edge the union of the two red neighborhoods
excludes both endpoints, so its complement has two more vertices than pages. -/
structure C4BookGraph (N n : ℕ) where
  red : Fin N → Finset (Fin N)
  loopless : ∀ x, x ∉ red x
  symm : ∀ {x y}, y ∈ red x ↔ x ∈ red y
  c4 : ∀ {x y}, x ≠ y → (red x ∩ red y).card ≤ 1
  pages : ∀ {x y}, x ≠ y → y ∉ red x →
    (univ.filter fun z => z ≠ x ∧ z ≠ y ∧ z ∉ red x ∧ z ∉ red y).card < n

namespace C4BookGraph

variable {N n : ℕ} (G : C4BookGraph N n)

theorem pages_iff {R : Fin N → Finset (Fin N)} (irr : ∀ x, x ∉ R x)
    (sym : ∀ {x y}, y ∈ R x ↔ x ∈ R y) {x y : Fin N} (hne : x ≠ y) (h : y ∉ R x) :
    (univ.filter fun z => z ≠ x ∧ z ≠ y ∧ z ∉ R x ∧ z ∉ R y).card < n ↔
      N ≤ n + (R x ∪ R y).card + 1 := by
  have hx : x ∉ R y := mt sym.mp h
  have hset : (univ.filter fun z => z ≠ x ∧ z ≠ y ∧ z ∉ R x ∧ z ∉ R y) =
      univ \ insert x (insert y (R x ∪ R y)) := by
    ext z
    simp [ne_eq]
  have hc := card_sdiff_add_card_eq_card (subset_univ (insert x (insert y (R x ∪ R y))))
  rw [card_insert_of_notMem (by simp [hne, irr, hx]),
    card_insert_of_notMem (by simp [irr, h]), card_univ, Fintype.card_fin] at hc
  rw [hset]
  omega

theorem book {x y : Fin N} (hne : x ≠ y) (h : y ∉ G.red x) :
    N ≤ n + (G.red x ∪ G.red y).card + 1 :=
  (pages_iff G.loopless G.symm hne h).mp (G.pages hne h)

def low := univ.filter fun x => (G.red x).card = 6

def a (x : Fin N) := (G.red x ∩ G.low).card

theorem mem_low {x} : x ∈ G.low ↔ (G.red x).card = 6 := by simp [low]

theorem exchange (S T : Finset (Fin N)) :
    ∑ y ∈ T, (G.red y ∩ S).card = ∑ z ∈ S, (G.red z ∩ T).card := by
  have count (x : Fin N) (U : Finset (Fin N)) :
      (G.red x ∩ U).card = ∑ y ∈ U, if y ∈ G.red x then 1 else 0 := by
    rw [sum_boole, filter_mem_eq_inter, inter_comm, Nat.cast_id]
  simp_rw [count]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => if_congr G.symm rfl rfl

theorem even_sum (S : Finset (Fin N)) :
    ∃ k : ℕ, ∑ y ∈ S, (G.red y ∩ S).card = k + k := by
  let f (x y : Fin N) : ℕ := if y ∈ G.red x ∧ x < y then 1 else 0
  refine ⟨∑ x ∈ S, ∑ y ∈ S, f x y, ?_⟩
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib, inter_comm, ← filter_mem_eq_inter, ← Nat.cast_id (S.filter fun y => y ∈ G.red x).card,
      ← sum_boole]
  refine sum_congr rfl fun y _ => ?_
  unfold f
  rcases lt_trichotomy x y with h | h | h
  · simp [h, not_lt_of_ge h.le]
  · subst y; simp [G.loopless]
  · simp [h, not_lt_of_ge h.le, G.symm (x := y) (y := x)]

/-- Inside any set, two-step walks from x cannot repeat an endpoint other than x. -/
theorem walks {S : Finset (Fin N)} {x : Fin N} (hx : x ∈ S)
    {T : Finset (Fin N)} (ht : T ⊆ G.red x) :
    (∑ y ∈ T, (G.red y ∩ S).card) + 1 ≤ T.card + S.card := by
  rw [G.exchange S T, ← sum_erase_add _ _ hx, inter_eq_right.mpr ht]
  have h := sum_le_sum (s := S.erase x) (f := fun z => (G.red z ∩ T).card)
    (g := fun _ => 1) fun z hz =>
      (card_le_card (inter_subset_inter (Subset.refl _) ht)).trans
        (G.c4 (mem_erase.mp hz).1)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, card_erase_of_mem hx] at h
  have := card_pos.mpr ⟨x, hx⟩
  omega

variable (gap : N = n + 13) (order : N ≤ 43)
include gap order

/-- If x has at most five neighbors, its blue neighborhood has minimum red
degree seven. A vertex there would need at least 42 other vertices there. -/
theorem min_degree (x : Fin N) : 6 ≤ (G.red x).card := by
  by_contra! h
  let S := (univ \ G.red x).erase x
  have hs : S.card = N - (G.red x).card - 1 := by
    dsimp [S]
    rw [card_erase_of_mem (by simp [G.loopless]), card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin]
  have d (y) (hy : y ∈ S) : 7 ≤ (G.red y ∩ S).card := by
    obtain ⟨hne, hmem⟩ := mem_erase.mp hy
    have hxy := (mem_sdiff.mp hmem).2
    have he : G.red y ∩ S = G.red y \ G.red x := by
      ext z
      simp only [S, mem_inter, mem_erase, mem_sdiff, mem_univ, true_and]
      exact ⟨fun p => ⟨p.1, p.2.2⟩, fun p =>
        ⟨p.1, fun e => hxy (G.symm.mp (e ▸ p.1 : x ∈ G.red y)), p.2⟩⟩
    rw [he]
    have := G.book hne.symm hxy
    have := card_union_add_card_inter (G.red x) (G.red y)
    have hc := card_sdiff_add_card_inter (G.red y) (G.red x)
    rw [inter_comm] at hc
    omega
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < S.card by omega)
  have hw := G.walks hy (inter_subset_left (s₁ := G.red y) (s₂ := S))
  have hl := sum_le_sum (s := G.red y ∩ S) (f := fun _ => 7)
    (g := fun z => (G.red z ∩ S).card) fun z hz => d z (mem_inter.mp hz).2
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at hl
  have := d y hy
  omega

omit order in
theorem low_adjacent {x y z : Fin N} (hx : x ∈ G.low) (hy : y ∈ G.low)
    (hne : x ≠ y) (hzx : z ∈ G.red x) (hzy : z ∈ G.red y) : y ∈ G.red x := by
  by_contra h
  have := G.book hne h
  have := G.mem_low.mp hx
  have := G.mem_low.mp hy
  have := card_union_add_card_inter (G.red x) (G.red y)
  have := card_pos.mpr (show (G.red x ∩ G.red y).Nonempty from
    ⟨z, mem_inter.mpr ⟨hzx, hzy⟩⟩)
  omega

omit order in
theorem at_most_two (x : Fin N) : G.a x ≤ 2 := by
  unfold a
  by_contra! h
  obtain ⟨y, hy, z, hz, w, hw, hyz, hyw, hzw⟩ := two_lt_card.mp h
  obtain ⟨ry, ly⟩ := mem_inter.mp hy
  obtain ⟨rz, lz⟩ := mem_inter.mp hz
  obtain ⟨rw, lw⟩ := mem_inter.mp hw
  have hxy : x ≠ y := by rintro rfl; exact G.loopless x ry
  exact hzw (card_le_one.mp (G.c4 hxy) z
    (mem_inter.mpr ⟨rz, G.low_adjacent gap ly lz hyz (G.symm.mp ry) (G.symm.mp rz)⟩) w
    (mem_inter.mpr ⟨rw, G.low_adjacent gap ly lw hyw (G.symm.mp ry) (G.symm.mp rw)⟩))

theorem sum_lower (S : Finset (Fin N)) :
    S.card * 7 ≤ (∑ y ∈ S, (G.red y).card) + (S ∩ G.low).card := by
  have h := sum_le_sum (s := S) (f := fun _ => 7)
    (g := fun y => (G.red y).card + if y ∈ G.low then 1 else 0) fun y _ => by
      have := G.min_degree gap order y
      split <;> rename_i h <;> rw [G.mem_low] at h <;> omega
  simpa only [sum_const, nsmul_eq_mul, Nat.cast_id, sum_add_distrib, sum_boole,
    filter_mem_eq_inter] using h

theorem max_degree (x : Fin N) : (G.red x).card ≤ 7 := by
  have hw := G.walks (mem_univ x) (Subset.refl (G.red x))
  simp only [inter_univ, card_univ, Fintype.card_fin] at hw
  have := G.sum_lower gap order (G.red x)
  have ha := G.at_most_two gap x
  unfold a at ha
  omega

theorem degree_high {x} (hx : x ∉ G.low) : (G.red x).card = 7 := by
  rw [G.mem_low] at hx
  have := G.min_degree gap order x
  have := G.max_degree gap order x
  omega

/-- At degree seven at least one neighbor is missed by two-step walks, since
the neighborhood induces a matching. Equality leaves no other missed vertex. -/
theorem high {x} (hx : x ∉ G.low) :
    44 ≤ N + G.a x ∧ (G.a x = 1 → ∀ z, z ≠ x → z ∉ G.red x →
      (G.red z ∩ G.red x).card = 1) := by
  have dx := G.degree_high gap order hx
  let c (z : Fin N) := (G.red z ∩ G.red x).card
  have sub : G.red x ⊆ univ.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨by rintro rfl; exact G.loopless y hy, mem_univ _⟩
  have hi : ∑ z ∈ G.red x, c z ≤ 6 := by
    have hu := sum_le_sum (s := G.red x) (f := c) (g := fun _ => 1)
      fun z hz => G.c4 (mem_erase.mp (sub hz)).1
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, dx] at hu
    obtain ⟨k, hk⟩ := G.even_sum (G.red x)
    change ∑ z ∈ G.red x, c z = k + k at hk
    omega
  let S := univ.erase x \ G.red x
  have hc : ∀ z ∈ S, c z ≤ 1 := fun z hz => G.c4 (mem_erase.mp (mem_sdiff.mp hz).1).1
  have hle := sum_le_sum (g := fun _ => 1) hc
  have hs : S.card = N - 1 - 7 := by
    unfold S
    rw [card_sdiff_of_subset sub, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin, dx]
  have hl : 49 ≤ (∑ z ∈ S, c z) + (∑ z ∈ G.red x, c z) + 7 + G.a x := by
    have h := G.sum_lower gap order (G.red x)
    have he := G.exchange univ (G.red x)
    simp only [inter_univ] at he
    rw [dx, he, ← sum_erase_add _ _ (mem_univ x), inter_self, dx, ← sum_sdiff sub] at h
    exact h
  have hu : ∑ z ∈ S, (1 : ℕ) = N - 1 - 7 := by simp [hs]
  refine ⟨by omega, ?_⟩
  intro ha z hz hn
  exact (sum_eq_sum_iff_of_le (g := fun _ => 1) hc).mp (by omega) z
    (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hz, mem_univ _⟩, hn⟩)

omit order in
theorem around_low {x} (hx : x ∈ G.low) :
    ∑ y ∈ G.red x, G.a y ≤ 6 + G.a x := by
  unfold a
  rw [G.exchange, ← sum_erase_add _ _ hx, inter_self, G.mem_low.mp hx]
  have h := sum_le_sum (s := G.low.erase x)
    (f := fun z => (G.red z ∩ G.red x).card) (g := fun z => if z ∈ G.red x then 1 else 0)
    fun z hz => by
      obtain ⟨hne, hz⟩ := mem_erase.mp hz
      split
      · exact G.c4 hne
      · rename_i hn
        by_contra! h
        obtain ⟨w, hw⟩ := card_pos.mp h
        exact hn (G.low_adjacent gap hx hz hne.symm (mem_inter.mp hw).2 (mem_inter.mp hw).1)
  rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_comm] at h
  have := card_le_card (inter_subset_inter (Subset.refl (G.red x)) (erase_subset x G.low))
  omega

omit gap order in
theorem incidences : ∑ y, G.a y = G.low.card * 6 := by
  unfold a
  rw [G.exchange]
  simp only [inter_univ]
  exact sum_const_nat fun _ hx => G.mem_low.mp hx

omit order in
/-- Count ordered pairs of low neighbors, with repetitions, by their center
and then by their first vertex. -/
theorem few_low : 5 * G.low.card ≤ N := by
  have hsq : ∑ y, G.a y * G.a y = ∑ x ∈ G.low, ∑ y ∈ G.red x, G.a y := by
    calc
      _ = ∑ y, ∑ _x ∈ G.red y ∩ G.low, G.a y := by
        simp only [sum_const, nsmul_eq_mul, Nat.cast_id, a]
      _ = _ := sum_comm' fun y x => by
        simp only [mem_univ, true_and, mem_inter, G.symm (x := y) (y := x)]
  have hu := sum_le_sum (s := G.low) (f := fun x => ∑ y ∈ G.red x, G.a y)
    (g := fun _ => 8) fun x hx =>
      (G.around_low gap hx).trans (Nat.add_le_add_left (G.at_most_two gap x) 6)
  have hl := sum_le_sum (s := univ) (f := fun y => G.a y * 3)
    (g := fun y => G.a y * G.a y + 2) fun y _ => by
      have ha := G.at_most_two gap y
      have : G.a y = 0 ∨ G.a y = 1 ∨ G.a y = 2 := by omega
      rcases this with h | h | h <;> simp [h]
  rw [← sum_mul, G.incidences, sum_add_distrib, hsq] at hl
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, card_univ, Fintype.card_fin] at hu hl
  omega

/-- If x has no low neighbor, each neighbor of x sees only x among the lows.
Every other low z must therefore meet all six of these neighbors by two-step
paths. The six intermediate vertices are distinct, and all are high. -/
theorem isolate {x} (hx : x ∈ G.low) (ha : G.a x = 0) :
    ∀ z ∈ G.low, G.a z = 0 := by
  have none : ∀ w ∈ G.red x, w ∉ G.low := by
    intro w hw lw
    have := card_pos.mpr (show (G.red x ∩ G.low).Nonempty from ⟨w, mem_inter.mpr ⟨hw, lw⟩⟩)
    unfold a at ha
    omega
  have unique (y) (hy : y ∈ G.red x) (w) (hw : w ∈ G.red y) (lw : w ∈ G.low) : w = x := by
    by_contra hn
    exact none w (G.low_adjacent gap hx lw (Ne.symm hn) hy (G.symm.mp hw)) lw
  intro z hz
  by_cases hne : z = x
  · exact hne ▸ ha
  let T := G.red z \ G.low
  have hl := sum_le_sum (s := G.red x) (f := fun _ => 1)
    (g := fun y => (G.red y ∩ T).card) fun y hy => by
      have m : x ∈ G.red y ∩ G.low := mem_inter.mpr ⟨G.symm.mp hy, hx⟩
      have ay : G.a y = 1 := by
        unfold a
        exact le_antisymm (card_le_one.mpr fun w hw u hu =>
          (unique y hy w (mem_inter.mp hw).1 (mem_inter.mp hw).2).trans
            (unique y hy u (mem_inter.mp hu).1 (mem_inter.mp hu).2).symm)
          (card_pos.mpr ⟨x, m⟩)
      have zy : z ≠ y := by rintro rfl; exact none z hy hz
      have h := (G.high gap order (none y hy)).2 ay z zy fun e => hne (unique y hy z e hz)
      obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (G.red z ∩ G.red y).card by omega)
      obtain ⟨wz, wy⟩ := mem_inter.mp hw
      have nw : w ∉ G.low := by
        intro lw
        have wx := unique y hy w wy lw
        exact none z (G.symm.mp (wx ▸ wz : x ∈ G.red z)) hz
      exact card_pos.mpr ⟨w, mem_inter.mpr ⟨wy, mem_sdiff.mpr ⟨wz, nw⟩⟩⟩
  have hu := sum_le_sum (s := T) (f := fun w => (G.red w ∩ G.red x).card)
    (g := fun _ => 1) fun w hw => G.c4 (by
      rintro rfl
      exact (mem_sdiff.mp hw).2 hx)
  rw [G.exchange] at hl
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, G.mem_low.mp hx] at hl hu
  have ht := card_sdiff_add_card_inter (G.red z) G.low
  change T.card + G.a z = _ at ht
  have := G.mem_low.mp hz
  omega

include G in
theorem impossible (lower : 42 ≤ N) : False := by
  have few := G.few_low gap
  have part := card_add_card_compl G.low
  rw [Fintype.card_fin] at part
  obtain ⟨k, hk⟩ := G.even_sum univ
  simp only [inter_univ] at hk
  rw [← sum_add_sum_compl G.low,
    sum_const_nat (fun _ hx => G.mem_low.mp hx),
    sum_const_nat (fun _ hx => G.degree_high gap order (mem_compl.mp hx))] at hk
  have total := sum_add_sum_compl G.low G.a
  rw [G.incidences] at total
  have bound := sum_le_sum (s := G.lowᶜ) (f := fun _ => 44 - N) (g := G.a) fun y hy => by
    have := (G.high gap order (mem_compl.mp hy)).1
    omega
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at bound
  have eq : N = 43 := by
    by_contra hn
    rw [show 44 - N = 2 by omega] at bound
    omega
  rw [show 44 - N = 1 by omega, mul_one] at bound
  have seven : G.low.card = 7 := by omega
  obtain ⟨x, hx, ha⟩ : ∃ x ∈ G.low, G.a x = 0 := by
    by_contra! h
    have hl := sum_le_sum (s := G.low) (f := fun _ => 1) (g := G.a)
      fun x hx => Nat.one_le_iff_ne_zero.mpr (h x hx)
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at hl
    omega
  have all := G.isolate gap order hx ha
  have cap (y) : G.a y ≤ 1 := by
    apply card_le_one.mpr
    intro z hz w hw
    obtain ⟨rz, lz⟩ := mem_inter.mp hz
    obtain ⟨rw, lw⟩ := mem_inter.mp hw
    by_contra hne
    have hzw := G.low_adjacent gap lz lw hne (G.symm.mp rz) (G.symm.mp rw)
    exact (Nat.ne_of_gt (card_pos.mpr ⟨w, mem_inter.mpr ⟨hzw, lw⟩⟩)) (all z lz)
  have last := sum_le_sum (s := G.lowᶜ) (f := G.a) (g := fun _ => 1) fun y _ => cap y
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at last
  rw [sum_const_nat all, mul_zero] at total
  omega

end C4BookGraph

theorem r_c4_b29_le_42 (G : C4BookGraph 42 29) : False :=
  G.impossible rfl (by decide) (by decide)

theorem r_c4_b30_le_43 (G : C4BookGraph 43 30) : False :=
  G.impossible rfl (by decide) (by decide)

namespace Polarity

/-- Row i encodes the neighbors of vertex i in increasing bit order. -/
def neighbors (N : ℕ) (rows : List ℕ) (i : Fin N) : Finset (Fin N) :=
  univ.filter fun j => (rows.getD i.val 0).testBit j.val

def weight (N r : ℕ) := ((List.range N).filter r.testBit).length

theorem degree {N : ℕ} (rows : List ℕ) (i : Fin N) :
    (neighbors N rows i).card = weight N (rows.getD i.val 0) := by
  unfold weight
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine card_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
  · intro j hj
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr j.isLt, (mem_filter.mp hj).2⟩)
  · intro j hj
    obtain ⟨h, b⟩ := List.mem_filter.mp (List.mem_toFinset.mp hj)
    exact ⟨⟨j, List.mem_range.mp h⟩, mem_filter.mpr ⟨mem_univ _, b⟩, rfl⟩

/-- Clearing the least set bit of each pairwise intersection must give zero. -/
def valid (N edges : ℕ) (rows : List ℕ) : Bool :=
  let r := fun i => rows.getD i 0
  let V := List.range N
  ((V.map fun i => weight N (r i)).sum == 2 * edges) &&
    V.all fun i => !(r i).testBit i && decide (6 ≤ weight N (r i)) &&
      V.all fun j =>
        let t := r i &&& r j
        ((r i).testBit j == (r j).testBit i) && (i == j || (t &&& (t - 1)) == 0)

theorem realize {N n e : ℕ} {rows : List ℕ} (hN : N = n + 12) (h : valid N e rows) :
    ∃ G : C4BookGraph N n, G.red = neighbors N rows ∧ ∑ i, (G.red i).card = 2 * e := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨total, good⟩ := h
  let R := neighbors N rows
  have sym {i j : Fin N} : j ∈ R i ↔ i ∈ R j := by
    simp only [R, neighbors, mem_filter, mem_univ, true_and, (good i i.isLt).2 j j.isLt |>.1]
  have irr (i : Fin N) : i ∉ R i := by
    exact fun h => Bool.false_ne_true ((good i i.isLt).1.1.symm.trans (mem_filter.mp h).2)
  have cap {i j : Fin N} (hne : i ≠ j) : (R i ∩ R j).card ≤ 1 := by
    let t := rows.getD i 0 &&& rows.getD j 0
    have bit (k : Fin N) (hk : k ∈ R i ∩ R j) : t.testBit k = true := by
      unfold t
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨(mem_filter.mp (mem_inter.mp hk).1).2, (mem_filter.mp (mem_inter.mp hk).2).2⟩
    refine card_le_one.mpr fun k hk l hl => ?_
    have a := bit k hk
    have b := bit l hl
    have nz : t ≠ 0 := by intro hz; simp [hz] at a
    have one := ((good i i.isLt).2 j j.isLt).2.resolve_left (mt Fin.ext hne)
    obtain ⟨p, hp⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo nz).mp one
    simp only [hp, Nat.testBit_two_pow, decide_eq_true_eq] at a b
    exact Fin.ext (a.symm.trans b)
  have minDeg (i : Fin N) : 6 ≤ (R i).card := (degree rows i).symm ▸ (good i i.isLt).1.2
  have pages {i j : Fin N} (hne : i ≠ j) (hij : j ∉ R i) :
      (univ.filter fun z => z ≠ i ∧ z ≠ j ∧ z ∉ R i ∧ z ∉ R j).card < n := by
    apply (C4BookGraph.pages_iff irr sym hne hij).mpr
    have := minDeg i
    have := minDeg j
    have := cap hne
    have := card_union_add_card_inter (R i) (R j)
    omega
  refine ⟨⟨R, irr, sym, cap, pages⟩, rfl, ?_⟩
  change ∑ i, (neighbors N rows i).card = 2 * e
  rw [← List.sum_toFinset _ List.nodup_range] at total
  rw [← total]
  refine sum_bij (fun i _ => i.val) (fun i _ => List.mem_toFinset.mpr
    (List.mem_range.mpr i.isLt)) (fun _ _ _ _ he => Fin.ext he) ?_ (fun i _ => degree rows i)
  exact fun j hj => ⟨⟨j, List.mem_range.mp (List.mem_toFinset.mp hj)⟩, mem_univ _, rfl⟩

/- The rows are indexed by the surviving normalized points of PG(2,7)
in lexicographic order. The polarity is xc + za = 2yb. For each listed seed
delete its orbit under (x,y,z) ↦ (x,2y,4z), normalizing after each step. -/

/-- Deleted orbit representatives: 010, 103, 111, 114, 131, 132. -/
def rows29 : List ℕ :=
  [0x00000000007e, 0x00007c000001, 0x00000000f801, 0x000f80000001, 0x0000001f0001,
   0x01f000000001, 0x000003e00001, 0x001084210800, 0x010842108000, 0x008421084000,
   0x004208442000, 0x008202001084, 0x004140800804, 0x0020a0428404, 0x001408100204,
   0x010000282104, 0x004801020090, 0x002400812010, 0x001240080410, 0x008110248210,
   0x00008a004110, 0x0000088880c0, 0x008804002440, 0x000440221040, 0x004022010240,
   0x002211100940, 0x010410400082, 0x004000304402, 0x002106080002, 0x0000c1002202,
   0x001820841102, 0x000120102088, 0x004090081008, 0x000402040c08, 0x010204824208,
   0x008040410108, 0x0020400440a0, 0x001012022020, 0x010109011420, 0x000800480a20,
   0x004404008120]

theorem witness29 :
    ∃ G : C4BookGraph 41 29, G.red = neighbors 41 rows29 ∧ ∑ i, (G.red i).card = 2 * 129 :=
  realize rfl (by decide +kernel)

/-- Deleted orbit representatives: 001, 010, 100, 101, 103, 111, 131. -/
def rows30 : List ℕ :=
  [0x00003f000000, 0x000000000fc0, 0x000fc0000000, 0x00000003f000, 0x03f000000000,
   0x000000fc0000, 0x010102800082, 0x0080a0204042, 0x004050102802, 0x002808081402,
   0x001404020202, 0x020200050102, 0x008800402208, 0x004402201108, 0x002201120088,
   0x001120090008, 0x010088048808, 0x000044804408, 0x002004210820, 0x020042008220,
   0x010801004120, 0x0004200420a0, 0x008210801020, 0x004108420060, 0x020408104001,
   0x010204082041, 0x008002060401, 0x004081810201, 0x002060400101, 0x001810208081,
   0x0000900a0104, 0x008048010084, 0x002400808044, 0x001002404804, 0x020101202404,
   0x010020101204, 0x004220008410, 0x000110044210, 0x001008802110, 0x020084401090,
   0x000802110050, 0x008401080810]

theorem witness30 :
    ∃ G : C4BookGraph 42 30, G.red = neighbors 42 rows30 ∧ ∑ i, (G.red i).card = 2 * 132 :=
  realize rfl (by decide +kernel)

/-- Deleted orbit representatives: 001, 010, 011, 103, 111, 131. -/
def rows31 : List ℕ :=
  [0x001f80000000, 0x07e000000000, 0x000001f80000, 0x002082082080, 0x041041041000,
   0x020820820800, 0x010208210200, 0x020205000108, 0x010140408080, 0x0080a0205040,
   0x005010102800, 0x002808040420, 0x0404000a0210, 0x011000804408, 0x008804402200,
   0x004402240100, 0x002240120040, 0x020110091020, 0x000089008810, 0x00400842100c,
   0x040084010404, 0x021002008244, 0x000840084104, 0x010421002024, 0x008210840094,
   0x040810208008, 0x020408104080, 0x0100040c0840, 0x008103020400, 0x0040c0800220,
   0x003020410110, 0x000120140209, 0x010090020101, 0x0048010100c1, 0x002004809001,
   0x040202404821, 0x020040202411, 0x00844001080a, 0x000220088402, 0x002011004202,
   0x040108802142, 0x0010042200a2, 0x010802101012]

theorem witness31 :
    ∃ G : C4BookGraph 43 31, G.red = neighbors 43 rows31 ∧ ∑ i, (G.red i).card = 2 * 138 :=
  realize rfl (by decide +kernel)

/-- Deleted orbit representatives: 001, 011, 013, 111, 131. -/
def rows32 : List ℕ :=
  [0x0000000000fe, 0x004104104101, 0x082082082081, 0x041041041041, 0x000820800821,
   0x020410420411, 0x010000210209, 0x008208008005, 0x04040a000202, 0x020280810140,
   0x01014040a020, 0x00a020205010, 0x005010080808, 0x080800140404, 0x022001008802,
   0x011008804480, 0x008804480240, 0x004480240020, 0x040220122008, 0x000112011004,
   0x008010842002, 0x080108020840, 0x042004010420, 0x001080108210, 0x020842004008,
   0x010421080104, 0x081020410002, 0x040810208180, 0x020008181020, 0x010206040810,
   0x008181000408, 0x006040820204, 0x000240280402, 0x020120040280, 0x009002020120,
   0x004009012010, 0x080404809008, 0x040080404804, 0x010880021002, 0x000440110880,
   0x004022008440, 0x080211004220, 0x002008440108, 0x021004202004]

theorem witness32 :
    ∃ G : C4BookGraph 44 32, G.red = neighbors 44 rows32 ∧ ∑ i, (G.red i).card = 2 * 142 :=
  realize rfl (by decide +kernel)

/-- Deleted orbit representatives: 111, 115, 131, 133. -/
def rows33 : List ℕ :=
  [0x0000000000fe, 0x000000007f01, 0x0007c0000001, 0x0000000f8001, 0x00f800000001,
   0x000001f00001, 0x1f0000000001, 0x00003e000001, 0x010842108002, 0x100420084002,
   0x008211002002, 0x004108041002, 0x082000820802, 0x040004410402, 0x021080200202,
   0x0020a0010108, 0x08140840a008, 0x040a00281008, 0x020104100808, 0x104003020208,
   0x080010240120, 0x048088124020, 0x024040012020, 0x012405001020, 0x001102880420,
   0x020009080180, 0x100880842080, 0x008402210880, 0x084220100480, 0x042110008280,
   0x108100400104, 0x00400420c004, 0x041061040804, 0x020c10020404, 0x010208810204,
   0x001204020110, 0x080901014010, 0x028020809010, 0x010090480810, 0x102048200410,
   0x044400800140, 0x002202444040, 0x010120222040, 0x101010111040, 0x088044080240]

theorem witness33 :
    ∃ G : C4BookGraph 45 33, G.red = neighbors 45 rows33 ∧ ∑ i, (G.red i).card = 2 * 149 :=
  realize rfl (by decide +kernel)

end Polarity

theorem r_c4_b29_ge_42 : Nonempty (C4BookGraph 41 29) :=
  ⟨Polarity.witness29.choose⟩

theorem r_c4_b30_ge_43 : Nonempty (C4BookGraph 42 30) :=
  ⟨Polarity.witness30.choose⟩

theorem r_c4_b31_ge_44 : Nonempty (C4BookGraph 43 31) :=
  ⟨Polarity.witness31.choose⟩

theorem r_c4_b32_ge_45 : Nonempty (C4BookGraph 44 32) :=
  ⟨Polarity.witness32.choose⟩

theorem r_c4_b33_ge_46 : Nonempty (C4BookGraph 45 33) :=
  ⟨Polarity.witness33.choose⟩

/-- Restricting the coloring to the first k vertices preserves both exclusions. -/
theorem C4BookGraph.least_order {N n : ℕ} (lo : Nonempty (C4BookGraph N n))
    (hi : C4BookGraph (N + 1) n → False) :
    IsLeast {k : ℕ | IsEmpty (C4BookGraph k n)} (N + 1) := by
  refine ⟨⟨hi⟩, ?_⟩
  intro k hk
  by_contra! h
  obtain ⟨G⟩ := lo
  let f := Fin.castLE (Nat.lt_succ_iff.mp h)
  have inj : Function.Injective f := Fin.castLE_injective _
  let R (x : Fin k) := univ.filter fun y => f y ∈ G.red (f x)
  have mem {x y} : y ∈ R x ↔ f y ∈ G.red (f x) := by simp [R]
  apply (isEmpty_iff.mp hk)
  refine ⟨R, fun x hx => G.loopless (f x) (mem.mp hx), mem.trans (G.symm.trans mem.symm), ?_, ?_⟩
  · intro x y hxy
    apply card_le_one.mpr
    intro z hz w hw
    simp only [mem_inter, mem] at hz hw
    exact inj (card_le_one.mp (G.c4 (inj.ne hxy)) _ (mem_inter.mpr hz) _ (mem_inter.mpr hw))
  · intro x y hxy hn
    refine lt_of_le_of_lt (card_le_card_of_injOn f ?_ inj.injOn)
      (G.pages (inj.ne hxy) (mt mem.mpr hn))
    intro z hz
    obtain ⟨hzx, hzy, hx, hy⟩ := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _, inj.ne hzx, inj.ne hzy, mt mem.mpr hx, mt mem.mpr hy⟩

theorem r_c4_b29_eq_42 : IsLeast {k : ℕ | IsEmpty (C4BookGraph k 29)} 42 :=
  C4BookGraph.least_order r_c4_b29_ge_42 r_c4_b29_le_42

theorem r_c4_b30_eq_43 : IsLeast {k : ℕ | IsEmpty (C4BookGraph k 30)} 43 :=
  C4BookGraph.least_order r_c4_b30_ge_43 r_c4_b30_le_43

#print axioms C4BookGraph.pages_iff
#print axioms C4BookGraph.book
#print axioms C4BookGraph.mem_low
#print axioms C4BookGraph.exchange
#print axioms C4BookGraph.even_sum
#print axioms C4BookGraph.walks
#print axioms C4BookGraph.min_degree
#print axioms C4BookGraph.low_adjacent
#print axioms C4BookGraph.at_most_two
#print axioms C4BookGraph.sum_lower
#print axioms C4BookGraph.max_degree
#print axioms C4BookGraph.degree_high
#print axioms C4BookGraph.high
#print axioms C4BookGraph.around_low
#print axioms C4BookGraph.incidences
#print axioms C4BookGraph.few_low
#print axioms C4BookGraph.isolate
#print axioms C4BookGraph.impossible
#print axioms r_c4_b29_le_42
#print axioms r_c4_b30_le_43
#print axioms Polarity.degree
#print axioms Polarity.realize
#print axioms Polarity.witness29
#print axioms Polarity.witness30
#print axioms Polarity.witness31
#print axioms Polarity.witness32
#print axioms Polarity.witness33
#print axioms r_c4_b29_ge_42
#print axioms r_c4_b30_ge_43
#print axioms r_c4_b31_ge_44
#print axioms r_c4_b32_ge_45
#print axioms r_c4_b33_ge_46
#print axioms C4BookGraph.least_order
#print axioms r_c4_b29_eq_42
#print axioms r_c4_b30_eq_43
