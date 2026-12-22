import C4Book29_30
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

namespace C4BookGraph

variable {N n : ℕ} (G : C4BookGraph N n)

/-- A vertex of small degree forces a large minimum degree on its blue neighbors. -/
theorem degree_floor (x : Fin N) (_size : N ≤ 46) (pages : n ≤ 32) :
    N ≤ n + 7 + (G.red x).card := by
  by_contra! h
  let S := (univ \ G.red x).erase x
  have hs : S.card = N - (G.red x).card - 1 := by
    dsimp [S]
    rw [card_erase_of_mem (by simp [G.loopless]), card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin]
  have d (y) (hy : y ∈ S) : S.card ≤ n + (G.red y ∩ S).card := by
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
  have hl := sum_le_sum (s := G.red y ∩ S) (f := fun _ => if S.card ≤ 42 then 7 else 8)
    (g := fun z => (G.red z ∩ S).card) fun z hz => by
      have := d z (mem_inter.mp hz).2
      split <;> omega
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at hl
  have := d y hy
  split at hl <;> omega

theorem regular46 (F : C4BookGraph 46 32) (x : Fin 46) : (F.red x).card = 7 := by
  have h := F.walks (mem_univ x) (Subset.refl (F.red x))
  simp only [inter_univ, card_univ, Fintype.card_fin] at h
  have hl := sum_le_sum (s := F.red x) (f := fun _ => 7) (g := fun y => (F.red y).card)
    fun y _ => by have := F.degree_floor y (by decide) (by decide); omega
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at hl
  have := F.degree_floor x (by decide) (by decide)
  omega

theorem equivalent46 : Nonempty (C4BookGraph 46 32) ↔
    ∃ R : Fin 46 → Finset (Fin 46), (∀ x, x ∉ R x) ∧ (∀ x y, y ∈ R x ↔ x ∈ R y) ∧
      (∀ x y, x ≠ y → (R x ∩ R y).card ≤ 1) ∧ ∀ x, (R x).card = 7 := by
  constructor
  · rintro ⟨F⟩
    exact ⟨F.red, F.loopless, fun _ _ => F.symm, fun _ _ => F.c4, F.regular46⟩
  rintro ⟨R, irr, sym, c, d⟩
  refine ⟨⟨R, irr, fun {x y} => sym x y, fun {x y} => c x y, ?_⟩⟩
  intro x y ne hn
  apply (pages_iff irr (fun {x y} => sym x y) ne hn).mpr
  have := c x y ne
  have h := card_union_add_card_inter (R x) (R y)
  rw [d, d] at h
  omega

/-- The missing endpoints of paths of length two, split by adjacency. -/
def D (x : Fin N) := (univ.erase x).filter fun z => (G.red z ∩ G.red x).card = 0
def M (x : Fin N) := G.red x ∩ G.D x
def Q (x : Fin N) := G.D x \ G.red x

theorem memD {x z} : z ∈ G.D x ↔ z ≠ x ∧ (G.red z ∩ G.red x).card = 0 := by
  simp [D]

theorem symD {x z} : z ∈ G.D x ↔ x ∈ G.D z := by
  rw [G.memD, G.memD, inter_comm, ne_comm]

theorem symM {x z} : z ∈ G.M x ↔ x ∈ G.M z :=
  mem_inter.trans ((and_congr G.symm G.symD).trans mem_inter.symm)

theorem no_common {x z w} (hz : z ∈ G.D x) (hw : w ∈ G.red x) (hwz : w ∈ G.red z) :
    False := by
  exact (notMem_empty w) (card_eq_zero.mp (G.memD.mp hz).2 ▸
    (mem_inter.mpr ⟨hwz, hw⟩ : w ∈ G.red z ∩ G.red x))

theorem red_ne {x z} (hz : z ∈ G.red x) : z ≠ x := by
  rintro rfl
  exact G.loopless _ hz

theorem splitD (x) : (G.Q x).card + (G.M x).card = (G.D x).card := by
  unfold Q M
  rw [inter_comm, card_sdiff_add_card_inter]

theorem second (x) (S : Finset (Fin N)) :
    (∑ y ∈ G.red x, (G.red y ∩ S).card) + (G.D x ∩ S).card +
      (if x ∈ S then 1 else 0) = S.card + (if x ∈ S then (G.red x).card else 0) := by
  rw [G.exchange, inter_comm (G.D x), ← filter_mem_eq_inter,
    ← Nat.cast_id (S.filter fun z => z ∈ G.D x).card, ← sum_boole, ← sum_add_distrib]
  have h : ∀ z ∈ S, (G.red z ∩ G.red x).card + (if z ∈ G.D x then 1 else 0) =
      if z = x then (G.red x).card else 1 := by
    intro z _
    simp only [G.memD]
    by_cases hz : z = x
    · simp [hz]
    rw [if_neg hz]
    have := G.c4 hz
    split <;> omega
  rw [sum_congr rfl h]
  by_cases hx : x ∈ S
  · rw [← sum_erase_add _ _ hx, sum_const_nat (m := 1) (fun z hz =>
      if_neg (mem_erase.mp hz).1), card_erase_of_mem hx]
    have := card_pos.mpr ⟨x, hx⟩
    simp [hx]
    omega
  rw [sum_const_nat (m := 1) (fun z hz => if_neg (show z ≠ x from
    fun e => hx (e ▸ hz)))]
  simp [hx]

theorem m_parity (x) : ∃ k, (G.M x).card + 2*k = (G.red x).card := by
  obtain ⟨k, hk⟩ := G.even_sum (G.red x)
  have h := G.second x (G.red x)
  rw [hk, inter_comm, if_neg (G.loopless x), if_neg (G.loopless x)] at h
  exact ⟨k, by unfold M; omega⟩

/-- Transport an edge with no common neighbor across an incident edge. -/
theorem transport {x y z} (hy : y ∈ G.red x) (ht : y ∉ G.M x) (hz : z ∈ G.M y) :
    1 + (G.red z).card ≤ (G.red x).card + (G.Q x ∩ G.red z).card := by
  have hyz := G.symM.mp hz
  have hne : z ≠ x := by rintro rfl; exact ht hyz
  have hn : z ∉ G.red x := fun h =>
    G.no_common (mem_inter.mp hz).2 (G.symm.mp hy) (G.symm.mp h)
  have hu : x ∉ G.red z := mt G.symm.mp hn
  have h := G.second x (G.red z)
  have k := G.second z (G.red x)
  rw [G.exchange, if_neg hu, if_neg hu] at h
  rw [if_neg hn, if_neg hn] at k
  have he : G.D x ∩ G.red z = G.Q x ∩ G.red z := by
    ext w
    simp only [Q, mem_inter, mem_sdiff]
    exact ⟨fun p => ⟨⟨p.1, fun hw => ht (mem_inter.mpr ⟨hy,
      (card_le_one.mp (G.c4 hne) w (mem_inter.mpr ⟨p.2, hw⟩) y
        (mem_inter.mpr ⟨(mem_inter.mp hyz).1, hy⟩)) ▸ p.1⟩)⟩, p.2⟩, fun p => ⟨p.1.1, p.2⟩⟩
  rw [he] at h
  have := card_pos.mpr (show (G.D z ∩ G.red x).Nonempty from
    ⟨y, mem_inter.mpr ⟨(mem_inter.mp hyz).2, hy⟩⟩)
  omega

theorem missing_count (x) :
    (∑ y ∈ G.red x, (G.red y).card) + (G.D x).card + 1 = N + (G.red x).card := by
  simpa using G.second x univ

theorem matching46 (F : C4BookGraph 46 32) (x) :
    (F.M x).card = 1 ∧ (F.Q x).card = 2 := by
  have h := F.missing_count x
  rw [sum_const_nat (fun y _ => F.regular46 y), F.regular46] at h
  obtain ⟨k, hk⟩ := F.m_parity x
  rw [F.regular46] at hk
  have hs := F.splitD x
  suffices (F.Q x).card ≠ 0 by omega
  intro he
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (F.red x \ F.M x).card by
    rw [card_sdiff_of_subset (show F.M x ⊆ F.red x from inter_subset_left), F.regular46]
    omega)
  obtain ⟨i, hi⟩ := F.m_parity y
  rw [F.regular46] at hi
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (F.M y).card by omega)
  have := F.transport (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2 hz
  rw [F.regular46, F.regular46, card_eq_zero.mp he, empty_inter, card_empty] at this
  omega

theorem high_degree (gap : N = n + 13) (hn : n ≤ 32) {x} (hx : x ∉ G.low) : (G.red x).card = 7 := by
  have lo (y) : 6 ≤ (G.red y).card := by
    have := G.degree_floor y (by omega) hn
    omega
  have hw := G.walks (mem_univ x) (Subset.refl (G.red x))
  simp only [inter_univ, card_univ, Fintype.card_fin] at hw
  have h := sum_le_sum (s := G.red x) (f := fun _ => 7)
    (g := fun y => (G.red y).card + if y ∈ G.low then 1 else 0) fun y _ => by
      have := lo y
      split <;> rename_i h <;> rw [G.mem_low] at h <;> omega
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, sum_add_distrib, sum_boole,
    filter_mem_eq_inter] at h
  have ha := G.at_most_two gap x
  unfold a at ha
  have := lo x
  rw [G.mem_low] at hx
  omega

theorem profile45 (F : C4BookGraph 45 32) :
    (∀ x, (F.red x).card = 6 ∨ (F.red x).card = 7) ∧
    F.low.card ∈ ({1, 3, 5, 7, 9} : Finset ℕ) ∧
    (∑ x, (F.red x).card) + F.low.card = 315 := by
  have high {x} (hx : x ∉ F.low) := F.high_degree rfl (by decide) hx
  have hf := F.few_low rfl
  obtain ⟨k, hk⟩ := F.even_sum univ
  simp only [inter_univ] at hk
  have part := card_add_card_compl F.low
  rw [Fintype.card_fin] at part
  have hs : (∑ x, (F.red x).card) + F.low.card = 315 := by
    rw [← sum_add_sum_compl F.low, sum_const_nat (fun _ hx => F.mem_low.mp hx),
      sum_const_nat (fun _ hx => high (mem_compl.mp hx))]
    omega
  refine ⟨fun x => or_iff_not_imp_left.mpr (fun h => high (mt F.mem_low.mp h)), ?_, hs⟩
  simp only [mem_insert, mem_singleton]
  omega

end C4BookGraph

namespace C4BookGraph

variable (G : C4BookGraph 44 31)

/- Partition the degree-seven vertices by their number of degree-six neighbors.
The sets good and double have zero and two such neighbors respectively.
The set W consists of those joined to a low vertex by an edge in no triangle. -/
def good := G.lowᶜ.filter fun x => G.a x = 0
def double := G.lowᶜ.filter fun x => G.a x = 2
def W := G.lowᶜ.filter fun x => (G.M x ∩ G.low).Nonempty

theorem hi {x} (hx : x ∉ G.low) : (G.red x).card = 7 :=
  G.high_degree rfl (by decide) hx

theorem miss (x) : (G.D x).card = (if x ∈ G.low then 7 else 1) + G.a x := by
  have h := G.missing_count x
  have e := sum_congr (s₁ := G.red x) (s₂ := G.red x) (f := fun _ => 7)
    (g := fun y => (G.red y).card + if y ∈ G.low then 1 else 0) rfl fun y _ => by
      split
      · rename_i hy; rw [G.mem_low.mp hy]
      · rename_i hy; rw [G.hi hy]
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, sum_add_distrib, sum_boole,
    filter_mem_eq_inter] at e
  unfold a
  split
  · rename_i hx; have := G.mem_low.mp hx; omega
  · rename_i hx; have := G.hi hx; omega

theorem m_high {x} (hx : x ∉ G.low) :
    1 ≤ (G.M x).card ∧ ((G.M x).card = 1 ∨ (G.M x).card = 3) ∧
    (G.Q x).card + (G.M x).card = 1 + G.a x := by
  have h := G.miss x
  rw [if_neg hx] at h
  obtain ⟨k, hk⟩ := G.m_parity x
  rw [G.hi hx] at hk
  have := G.splitD x
  have := G.at_most_two rfl x
  omega

theorem low_walks (x) :
    (∑ y ∈ G.red x, G.a y) + (G.D x ∩ G.low).card =
      G.low.card + (if x ∈ G.low then 5 else 0) := by
  have h := G.second x G.low
  unfold a
  split
  · rename_i hx; rw [if_pos hx, if_pos hx, G.mem_low.mp hx] at h; omega
  · rename_i hx; rw [if_neg hx, if_neg hx] at h; omega

theorem good_mem {x} : x ∈ G.good ↔ x ∉ G.low ∧ G.a x = 0 := by
  simp [good]

theorem double_mem {x} : x ∈ G.double ↔ x ∉ G.low ∧ G.a x = 2 := by
  simp [double]

theorem wh {x} : x ∈ G.W ↔ x ∉ G.low ∧ (G.M x ∩ G.low).Nonempty := by
  simp [W]

theorem low_neighbor {x y} (hy : y ∈ G.red x) (ly : y ∈ G.low) : 1 ≤ G.a x :=
  card_pos.mpr ⟨y, mem_inter.mpr ⟨hy, ly⟩⟩

theorem single {x y} (hy : y ∈ G.M x) (ly : y ∈ G.low) : G.red x ∩ G.low = {y} := by
  obtain ⟨ry, dy⟩ := mem_inter.mp hy
  refine eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨ry, ly⟩, ?_⟩
  intro z hz
  obtain ⟨rz, lz⟩ := mem_inter.mp hz
  by_contra hn
  exact G.no_common dy rz (G.low_adjacent rfl ly lz (Ne.symm hn) (G.symm.mp ry) (G.symm.mp rz))

theorem wa {x} (hx : x ∈ G.W) : G.a x = 1 := by
  obtain ⟨y, hy⟩ := (G.wh.mp hx).2
  unfold a
  rw [G.single (mem_inter.mp hy).1 (mem_inter.mp hy).2, card_singleton]

theorem high_mate {x} (hx : x ∉ G.low) (nw : x ∉ G.W) : ∃ z ∈ G.M x, z ∉ G.low := by
  obtain ⟨z, hz⟩ := card_pos.mp (G.m_high hx).1
  exact ⟨z, hz, fun lz => nw (G.wh.mpr ⟨hx, z, mem_inter.mpr ⟨hz, lz⟩⟩)⟩

theorem forcedW {x y} (hx : x ∉ G.low) (hq : (G.Q x).card = 0)
    (hy : y ∈ G.red x) (ny : y ∉ G.M x) (ly : y ∉ G.low) : y ∈ G.W := by
  by_contra hn
  obtain ⟨z, hz, lz⟩ := G.high_mate ly hn
  have := G.transport hy ny hz
  rw [G.hi hx, G.hi lz, card_eq_zero.mp hq, empty_inter, card_empty] at this
  omega

def b (x) := (G.red x ∩ G.double).card
def g (x) := (G.red x ∩ G.good).card
def w (x) := (G.red x ∩ G.W).card
def R := ∑ x ∈ G.low, G.a x

theorem stats (S : Finset (Fin 44)) :
    (∑ y ∈ S, G.a y) + (S ∩ G.good).card + (S ∩ G.low).card =
      S.card + (S ∩ G.double).card + ∑ y ∈ S ∩ G.low, G.a y := by
  have h := sum_congr (s₁ := S) (s₂ := S) (f := fun y => G.a y +
      (if y ∈ G.good then 1 else 0) + (if y ∈ G.low then 1 else 0))
    (g := fun y => 1 + (if y ∈ G.double then 1 else 0) + (if y ∈ G.low then G.a y else 0))
    rfl fun y _ => by
      have := G.at_most_two rfl y
      simp only [G.good_mem, G.double_mem]
      by_cases hy : y ∈ G.low
      · simp [hy, Nat.add_comm]
      simp only [hy, not_false_eq_true, true_and, if_false]
      split_ifs <;> omega
  simpa only [sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul, Nat.cast_id,
    mul_one, ← sum_filter, filter_mem_eq_inter] using h

theorem totals :
    7 * G.low.card + G.good.card = 44 + G.double.card + G.R ∧
    (∑ x ∈ G.low, G.b x) = 2 * G.double.card ∧
    (∑ x ∈ G.low, G.w x) = G.W.card ∧ G.low.card % 2 = 0 := by
  have h := G.stats univ
  rw [G.incidences, univ_inter, univ_inter, univ_inter, card_univ, Fintype.card_fin] at h
  obtain ⟨k, hk⟩ := G.even_sum univ
  simp only [inter_univ] at hk
  rw [← sum_add_sum_compl G.low,
    sum_const_nat (fun _ hx => G.mem_low.mp hx),
    sum_const_nat (fun _ hx => G.hi (mem_compl.mp hx))] at hk
  have part := card_add_card_compl G.low
  rw [Fintype.card_fin] at part
  refine ⟨by unfold R; omega, ?_, ?_, by omega⟩
  · unfold b
    rw [G.exchange]
    change (∑ z ∈ G.double, G.a z) = _
    rw [sum_const_nat (fun _ hx => (G.double_mem.mp hx).2), Nat.mul_comm]
  · unfold w
    rw [G.exchange]
    change (∑ z ∈ G.W, G.a z) = _
    rw [sum_const_nat (fun _ hx => G.wa hx), mul_one]

theorem same_low {x y} (hx : x ∈ G.low) (hy : y ∈ G.low) (ry : y ∈ G.red x) :
    G.a y = G.a x := by
  have le (u v) (hu : u ∈ G.low) (hv : v ∈ G.low) (e : v ∈ G.red u) :
      G.a u ≤ G.a v := by
    have hvu := G.symm.mp e
    have sub : (G.red u ∩ G.low).erase v ⊆ (G.red v ∩ G.low).erase u := by
      intro z hz
      obtain ⟨ne, hz⟩ := mem_erase.mp hz
      obtain ⟨rz, lz⟩ := mem_inter.mp hz
      exact mem_erase.mpr ⟨G.red_ne rz, mem_inter.mpr
        ⟨G.low_adjacent rfl hv lz ne.symm hvu (G.symm.mp rz), lz⟩⟩
    have h := card_le_card sub
    rw [card_erase_of_mem (mem_inter.mpr ⟨e, hv⟩), card_erase_of_mem
      (mem_inter.mpr ⟨hvu, hu⟩)] at h
    have := G.low_neighbor hvu hu
    unfold a at *
    omega
  exact le_antisymm (le _ _ hy hx (G.symm.mp ry)) (le _ _ hx hy ry)

theorem low_stats {x} (hx : x ∈ G.low) :
    G.g x = 0 ∧ G.b x ≤ 1 ∧ (G.b x = 1 → G.a x = 1) ∧
    (G.D x \ G.low).card + G.low.card = 8 + G.a x + G.b x +
      (if G.a x = 2 then 2 else 0) := by
  have gg : G.g x = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have := G.low_neighbor (G.symm.mp (mem_inter.mp hy).1) hx
    have := (G.good_mem.mp (mem_inter.mp hy).2).2
    omega
  have h := G.stats (G.red x)
  rw [G.mem_low.mp hx, sum_const_nat (fun y hy => G.same_low hx (mem_inter.mp hy).2
    (mem_inter.mp hy).1)] at h
  have p := G.low_walks x
  rw [if_pos hx] at p
  have d := G.miss x
  rw [if_pos hx] at d
  have := G.around_low rfl hx
  have := G.at_most_two rfl x
  have := card_sdiff_add_card_inter (G.D x) G.low
  change (∑ y ∈ G.red x, G.a y) + G.g x + G.a x =
    6 + G.b x + G.a x * G.a x at h
  have cases : G.a x = 0 ∨ G.a x = 1 ∨ G.a x = 2 := by omega
  split <;> rcases cases with c | c | c <;> rw [c] at h <;> omega

theorem low_W {x} (hx : x ∈ G.low) :
    G.red x ∩ G.W = G.M x \ G.low := by
  ext y
  constructor
  · intro h
    obtain ⟨ry, wy⟩ := mem_inter.mp h
    obtain ⟨ly, z, hz⟩ := G.wh.mp wy
    obtain ⟨mz, lz⟩ := mem_inter.mp hz
    have he := mem_inter.mpr ⟨G.symm.mp ry, hx⟩
    rw [G.single mz lz, mem_singleton] at he
    exact mem_sdiff.mpr ⟨G.symM.mp (he.symm ▸ mz), ly⟩
  · intro h
    obtain ⟨my, ly⟩ := mem_sdiff.mp h
    exact mem_inter.mpr ⟨(mem_inter.mp my).1,
      G.wh.mpr ⟨ly, x, mem_inter.mpr ⟨G.symM.mp my, hx⟩⟩⟩

theorem low_bound {x} (hx : x ∈ G.low) :
    G.w x + (G.Q x \ G.low).card = (G.D x \ G.low).card ∧
    G.w x + G.a x + G.b x ≤ 6 := by
  have e : (G.D x \ G.low) ∩ G.red x = G.red x ∩ G.W := by
    rw [G.low_W hx]
    ext
    simp only [M, mem_inter, mem_sdiff]
    tauto
  have f : (G.D x \ G.low) \ G.red x = G.Q x \ G.low := by
    ext
    simp only [Q, mem_sdiff]
    tauto
  have h := card_sdiff_add_card_inter (G.D x \ G.low) (G.red x)
  rw [e, f, Nat.add_comm] at h
  refine ⟨h, ?_⟩
  have sub : G.red x ∩ G.W ∪ (G.red x ∩ G.double) ⊆ G.red x \ G.low := by
    intro y hy
    rcases mem_union.mp hy with p | p
    · exact mem_sdiff.mpr ⟨(mem_inter.mp p).1, (G.wh.mp (mem_inter.mp p).2).1⟩
    exact mem_sdiff.mpr ⟨(mem_inter.mp p).1, (G.double_mem.mp (mem_inter.mp p).2).1⟩
  have le := card_le_card sub
  rw [card_union_of_disjoint (by
    apply disjoint_left.mpr
    intro y hy hz
    have := G.wa (mem_inter.mp hy).2
    have := (G.double_mem.mp (mem_inter.mp hz).2).2
    omega)] at le
  have := card_sdiff_add_card_inter (G.red x) G.low
  have := G.mem_low.mp hx
  unfold w a b
  omega

theorem coarse :
    G.R + 2 * G.double.card ≤ 2 * G.low.card ∧
    2 * G.double.card ≤ G.low.card := by
  obtain ⟨_, hb, _, _⟩ := G.totals
  have p := sum_le_sum (s := G.low) (f := fun x => G.a x + G.b x)
    (g := fun _ => 2) fun x hx => by
      obtain ⟨_, _, h, _⟩ := G.low_stats hx
      have := (G.low_stats hx).2.1
      have := G.at_most_two rfl x
      by_cases e : G.b x = 1
      · have := h e; omega
      omega
  have q := sum_le_sum (s := G.low) (f := G.b)
    (g := fun _ => 1) fun _ hx => (G.low_stats hx).2.1
  simp only [sum_add_distrib, hb, sum_const, nsmul_eq_mul, Nat.cast_id] at p q
  exact ⟨by unfold R; omega, by omega⟩

theorem good_neighbors {x} (hx : x ∈ G.good) :
    G.w x ≥ 6 ∧ ∃ y ∈ G.M x, y ∉ G.low ∧ G.low.card = 6 + G.a y := by
  obtain ⟨lx, ax⟩ := G.good_mem.mp hx
  obtain ⟨_, _, hm⟩ := G.m_high lx
  have := (G.m_high lx).1
  obtain ⟨y, hy⟩ := card_eq_one.mp (show (G.M x).card = 1 by omega)
  have hn (z) (hz : z ∈ G.red x) : z ∉ G.low := by
    intro lz
    have := G.low_neighbor hz lz
    omega
  have ry : y ∈ G.red x := (mem_inter.mp (show y ∈ G.M x by simp [hy])).1
  have sub : (G.red x).erase y ⊆ G.red x ∩ G.W := by
    intro z hz
    obtain ⟨ne, rz⟩ := mem_erase.mp hz
    exact mem_inter.mpr ⟨rz, G.forcedW lx (by omega) rz (by simp [hy, ne]) (hn z rz)⟩
  have hc : ((G.red x).erase y).card = 6 := by
    rw [card_erase_of_mem ry, G.hi lx]
  refine ⟨hc ▸ card_le_card sub, y, by simp [hy], hn y ry, ?_⟩
  have hd : (G.D x ∩ G.low).card = 0 := by
    have h := card_le_card (show G.D x ∩ G.low ⊆ G.Q x from fun z hz =>
      mem_sdiff.mpr ⟨(mem_inter.mp hz).1, fun rz => hn z rz (mem_inter.mp hz).2⟩)
    omega
  have h := G.low_walks x
  rw [if_neg lx, hd, ← sum_erase_add _ _ ry,
    sum_const_nat (fun z hz => G.wa (mem_inter.mp (sub hz)).2), hc] at h
  omega

theorem saturated {x y} (hx : x ∈ G.low) (hq : (G.Q x \ G.low).card = 0)
    (ry : y ∈ G.red x) (ly : y ∉ G.low) (wy : y ∉ G.W) :
    ∃ z ∈ G.M y, z ∈ G.double := by
  obtain ⟨z, mz, lz⟩ := G.high_mate ly wy
  have ny : y ∉ G.M x := fun my => wy (G.wh.mpr
    ⟨ly, x, mem_inter.mpr ⟨G.symM.mp my, hx⟩⟩)
  have h := G.transport ry ny mz
  rw [G.hi lz, G.mem_low.mp hx] at h
  have sub : G.Q x ∩ G.red z ⊆ G.red z ∩ G.low := by
    intro t ht
    obtain ⟨qt, rt⟩ := mem_inter.mp ht
    exact mem_inter.mpr ⟨rt, by
      by_contra hn
      have := card_pos.mpr (show (G.Q x \ G.low).Nonempty from
        ⟨t, mem_sdiff.mpr ⟨qt, hn⟩⟩)
      omega⟩
  have : (G.Q x ∩ G.red z).card ≤ G.a z := card_le_card sub
  have := G.at_most_two rfl z
  exact ⟨z, mz, G.double_mem.mpr ⟨lz, by omega⟩⟩

/-- Count pairs of vertices without low neighbors through a vertex of W.
Two linear lower bounds on the number of ordered pairs suffice. -/
theorem good_pairs :
    12 * G.good.card ≤ G.good.card * (G.good.card - 1) + 2 * G.W.card ∧
    24 * G.good.card ≤ G.good.card * (G.good.card - 1) + 6 * G.W.card := by
  have hl := sum_le_sum (s := G.good) (f := fun _ => 6) (g := G.w)
    fun _ hx => (G.good_neighbors hx).1
  unfold w at hl
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, G.exchange] at hl
  change G.good.card * 6 ≤ ∑ y ∈ G.W, G.g y at hl
  have hsq : ∑ y ∈ G.W, (G.g y * G.g y) =
      ∑ x ∈ G.good, ∑ y ∈ G.red x ∩ G.W, G.g y := by
    calc
      _ = ∑ y ∈ G.W, ∑ _x ∈ G.red y ∩ G.good, G.g y := by
        simp only [sum_const, nsmul_eq_mul, Nat.cast_id, g]
      _ = _ := sum_comm' fun y x => by
        simp only [mem_inter, G.symm (x := y) (y := x)]
        tauto
  have hu := sum_le_sum (s := G.good) (f := fun x => ∑ y ∈ G.red x ∩ G.W, G.g y)
    (g := fun x => G.good.card - 1 + G.w x) fun x hx => by
      unfold g w
      rw [G.exchange, ← sum_erase_add _ _ hx,
        inter_eq_right.mpr (inter_subset_left (s₁ := G.red x) (s₂ := G.W))]
      have h := sum_le_sum (s := G.good.erase x) (f := fun z => (G.red z ∩ (G.red x ∩ G.W)).card)
        (g := fun _ => 1) fun z hz =>
          (card_le_card (inter_subset_inter (Subset.refl _) inter_subset_left)).trans
            (G.c4 (mem_erase.mp hz).1)
      rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, card_erase_of_mem hx] at h
      omega
  unfold w at hu
  rw [← hsq, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, G.exchange] at hu
  change _ ≤ _ + ∑ y ∈ G.W, G.g y at hu
  have lin (k c : ℕ) (p : k = 3 ∧ c = 2 ∨ k = 5 ∧ c = 6) :
      k * (∑ y ∈ G.W, G.g y) ≤ (∑ y ∈ G.W, G.g y * G.g y) + G.W.card * c := by
    have h := sum_le_sum (s := G.W) (f := fun y => k * G.g y)
      (g := fun y => G.g y * G.g y + c) fun y hy => by
        have le : G.g y ≤ 7 := (card_le_card inter_subset_left).trans
          (G.hi (G.wh.mp hy).1).le
        rcases p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases G.g y <;> decide
    rwa [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at h
  have := lin 3 2 (by decide)
  have := lin 5 6 (by decide)
  omega

theorem six_bounds (six : G.low.card = 6) :
    G.W.card ≤ 24 ∧ 3 * G.W.card ≤ 36 + 4 * (G.R + G.double.card) := by
  have point (x) (hx : x ∈ G.low) :
      G.w x ≤ 4 ∧ 3 * G.w x ≤ 6 + 4 * G.a x + 2 * G.b x := by
    obtain ⟨_, hb, _, h⟩ := G.low_stats hx
    obtain ⟨_, _⟩ := G.low_bound hx
    have := G.at_most_two rfl x
    split at h <;> omega
  have p := sum_le_sum (s := G.low) (f := G.w) (g := fun _ => 4)
    fun x hx => (point x hx).1
  have q := sum_le_sum (s := G.low) (f := fun x => 3 * G.w x)
    (g := fun x => 6 + 4 * G.a x + 2 * G.b x) fun x hx => (point x hx).2
  obtain ⟨_, hb, hw, _⟩ := G.totals
  simp only [sum_add_distrib, ← mul_sum, hb, hw, sum_const, nsmul_eq_mul, Nat.cast_id] at p q
  unfold R
  omega

theorem six_impossible (six : G.low.card = 6) : False := by
  obtain ⟨ht, _, hw, _⟩ := G.totals
  obtain ⟨hc, _⟩ := G.coarse
  obtain ⟨hw1, hw2⟩ := G.six_bounds six
  obtain ⟨p, q⟩ := G.good_pairs
  have e : G.good.card = 2 := by
    have h : G.good.card ≤ 14 := by omega
    interval_cases G.good.card <;> omega
  rw [e] at p
  have hd : G.double.card = 0 := by omega
  obtain ⟨x, hx, wx⟩ : ∃ x ∈ G.low, 2 ≤ G.w x := by
    by_contra! h
    have := sum_le_sum (s := G.low) (f := G.w) (g := fun _ => 1)
      fun x hx => Nat.le_of_lt_succ (h x hx)
    rw [hw, sum_const, nsmul_eq_mul, Nat.cast_id] at this
    omega
  have ax : G.a x = 0 := by
    have : G.a x ≤ G.R := single_le_sum (f := G.a) (fun _ _ => Nat.zero_le _) hx
    omega
  obtain ⟨_, _, hb, h⟩ := G.low_stats hx
  obtain ⟨_, _⟩ := G.low_bound hx
  rw [if_neg (show G.a x ≠ 2 by omega)] at h
  have bx : G.b x ≠ 1 := fun he => by have := hb he; omega
  have qx : (G.Q x \ G.low).card = 0 := by omega
  have sub : G.red x ⊆ G.W := by
    intro y ry
    by_contra wy
    have ly : y ∉ G.low := fun ly => by have := G.low_neighbor ry ly; omega
    obtain ⟨z, _, dz⟩ := G.saturated hx qx ry ly wy
    have := card_pos.mpr (show G.double.Nonempty from ⟨z, dz⟩)
    omega
  have : G.w x = 6 := by unfold w; rw [inter_eq_left.mpr sub, G.mem_low.mp hx]
  omega

include G in
theorem eight : G.low.card = 8 := by
  have := G.few_low rfl
  obtain ⟨h, _, _, hp⟩ := G.totals
  have h6 : G.low.card ≠ 6 := G.six_impossible
  by_contra hn
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < G.good.card by omega)
  obtain ⟨_, _, _, _, _⟩ := G.good_neighbors hx
  omega

theorem at_high {x} (hx : x ∉ G.low) :
    (G.D x ∩ G.low).card + G.b x + ∑ y ∈ G.red x ∩ G.low, G.a y =
      1 + G.g x + G.a x := by
  have h := G.stats (G.red x)
  rw [G.hi hx] at h
  have p := G.low_walks x
  rw [if_neg hx, G.eight] at p
  unfold g b a at *
  omega

theorem hits (x) (S : Finset (Fin 44)) (hn : x ∉ S) :
    ∑ y ∈ G.red x, (G.red y ∩ S).card ≤ S.card := by
  have h := G.second x S
  rw [if_neg hn, if_neg hn] at h
  omega

theorem low_positive {x} (hx : x ∈ G.low) : 1 ≤ G.a x := by
  by_contra! h
  obtain ⟨_, hb, hi, he⟩ := G.low_stats hx
  obtain ⟨_, _⟩ := G.low_bound hx
  rw [G.eight, if_neg (by omega)] at he
  have : G.b x ≠ 1 := fun e => by have := hi e; omega
  have qx : (G.Q x \ G.low).card = 0 := by omega
  have hn : x ∉ G.double := fun d => (G.double_mem.mp d).1 hx
  have hl := sum_le_sum (s := G.red x) (f := fun _ => 1) (g := G.b) fun y ry => by
    have ly : y ∉ G.low := fun l => by have := G.low_neighbor ry l; omega
    have wy : y ∉ G.W := fun w => by
      have : 0 < G.w x := card_pos.mpr ⟨y, mem_inter.mpr ⟨ry, w⟩⟩
      omega
    obtain ⟨z, mz, dz⟩ := G.saturated hx qx ry ly wy
    exact card_pos.mpr ⟨z, mem_inter.mpr ⟨(mem_inter.mp mz).1, dz⟩⟩
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, G.mem_low.mp hx] at hl
  have : (∑ y ∈ G.red x, G.b y) ≤ G.double.card := G.hits _ _ hn
  have := G.coarse
  have := G.eight
  omega

theorem double_low {x y} (dx : x ∈ G.double) (ry : y ∈ G.red x) (ly : y ∈ G.low) :
    G.a y = 1 := by
  have : 1 ≤ G.b y := card_pos.mpr ⟨x, mem_inter.mpr ⟨G.symm.mp ry, dx⟩⟩
  exact (G.low_stats ly).2.2.1 (le_antisymm (G.low_stats ly).2.1 this)

theorem double_eq {x} (dx : x ∈ G.double) :
    (G.D x ∩ G.low).card + G.b x = 1 + G.g x := by
  have h := G.at_high (G.double_mem.mp dx).1
  rw [sum_const_nat (fun _ hy => G.double_low dx (mem_inter.mp hy).1
    (mem_inter.mp hy).2), mul_one] at h
  unfold a at h
  omega

theorem good_double {x} (hx : x ∈ G.good) : ∃ y ∈ G.M x, y ∈ G.double := by
  obtain ⟨_, y, my, ly, h⟩ := G.good_neighbors hx
  rw [G.eight] at h
  exact ⟨y, my, G.double_mem.mpr ⟨ly, by omega⟩⟩

theorem double_good {x} (dx : x ∈ G.double) : G.g x ≤ 1 := by
  obtain ⟨hx, ax⟩ := G.double_mem.mp dx
  have sub : G.red x ∩ G.good ⊆ G.M x := by
    intro y hy
    obtain ⟨ry, gy⟩ := mem_inter.mp hy
    apply G.symM.mp
    by_contra hn
    obtain ⟨ly, ay⟩ := G.good_mem.mp gy
    have := G.m_high ly
    have := G.wa (G.forcedW ly (by omega) (G.symm.mp ry) hn hx)
    omega
  have le : G.g x ≤ (G.M x).card := card_le_card sub
  by_contra! h
  have := G.m_high hx
  have q : G.Q x = ∅ := card_eq_zero.mp (by omega)
  have e : (G.D x ∩ G.low).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨dz, lz⟩ := mem_inter.mp hz
    by_cases rz : z ∈ G.red x
    · have h1 := G.single (mem_inter.mpr ⟨rz, dz⟩) lz
      unfold a at ax
      rw [h1, card_singleton] at ax
      omega
    exact notMem_empty z (q ▸ (mem_sdiff.mpr ⟨dz, rz⟩ : z ∈ G.Q x))
  have sub' : G.red x ∩ G.double ⊆ G.double.erase x :=
    fun z hz => mem_erase.mpr ⟨G.red_ne (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩
  have hl : G.b x ≤ (G.double.erase x).card := card_le_card sub'
  have : G.g x ≤ G.good.card := card_le_card inter_subset_right
  rw [card_erase_of_mem dx] at hl
  have := G.double_eq dx
  have := G.totals
  have := G.coarse
  have := G.eight
  omega

theorem R_bound : G.R ≤ 12 := by
  have hl := sum_le_sum (s := G.good) (f := fun _ => 1) (g := G.b) fun x hx => by
    obtain ⟨y, my, dy⟩ := G.good_double hx
    exact card_pos.mpr ⟨y, mem_inter.mpr ⟨(mem_inter.mp my).1, dy⟩⟩
  have hu := sum_le_sum (s := G.double) (f := G.g) (g := fun _ => 1)
    fun _ hx => G.double_good hx
  unfold b at hl
  unfold g at hu
  rw [G.exchange] at hl
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at hl hu
  have := G.totals
  have := G.eight
  omega

def cluster (x) := insert x (G.red x ∩ G.low)

theorem cluster_mem {x z} (hx : x ∈ G.low) (hz : z ∈ G.cluster x) :
    z ∈ G.low ∧ G.a z = G.a x ∧ G.cluster z ⊆ G.cluster x := by
  rcases mem_insert.mp hz with rfl | h
  · exact ⟨hx, rfl, Subset.refl _⟩
  obtain ⟨rz, lz⟩ := mem_inter.mp h
  refine ⟨lz, G.same_low hx lz rz, ?_⟩
  intro t ht
  rcases mem_insert.mp ht with rfl | k
  · exact hz
  obtain ⟨rt, lt⟩ := mem_inter.mp k
  by_cases ne : x = t
  · exact mem_insert.mpr (.inl ne.symm)
  exact mem_insert.mpr (.inr (mem_inter.mpr ⟨G.low_adjacent rfl hx lt ne rz
    (G.symm.mp rt), lt⟩))

theorem cluster_card (x) : (G.cluster x).card = G.a x + 1 := by
  unfold cluster a
  rw [card_insert_of_notMem (by simp [G.loopless])]

/-- Components on the low vertices are cliques of size at most three.
The bound on the degree sum excludes two triangles, and parity excludes one. -/
theorem low_one {x} (hx : x ∈ G.low) : G.a x = 1 := by
  let T := G.low.filter fun y => G.a y = 2
  have hc : G.R = G.low.card + T.card := by
    have e := sum_congr (s₁ := G.low) (s₂ := G.low) (f := G.a)
      (g := fun y => 1 + if G.a y = 2 then 1 else 0) rfl fun y hy => by
        have := G.low_positive hy
        have := G.at_most_two rfl y
        split <;> omega
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, sum_boole,
      Nat.cast_id] at e
    exact e
  obtain ⟨k, hk⟩ := G.even_sum G.low
  change G.R = k + k at hk
  have := G.eight
  have := G.R_bound
  have sub (y) (ly : y ∈ G.low) (ay : G.a y = 2) : G.cluster y ⊆ T := by
    intro z hz
    obtain ⟨lz, az, _⟩ := G.cluster_mem ly hz
    exact mem_filter.mpr ⟨lz, az.trans ay⟩
  by_contra h
  have ax : G.a x = 2 := by have := G.low_positive hx; have := G.at_most_two rfl x; omega
  have sz := G.cluster_card x
  have := card_le_card (sub _ hx ax)
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (T \ G.cluster x).card by
    rw [card_sdiff_of_subset (sub _ hx ax)]; omega)
  obtain ⟨ty, ny⟩ := mem_sdiff.mp hy
  obtain ⟨ly, ay⟩ := mem_filter.mp ty
  have dis : Disjoint (G.cluster x) (G.cluster y) := by
    apply disjoint_left.mpr
    intro z zx zy
    apply ny
    apply (G.cluster_mem hx zx).2.2
    rcases mem_insert.mp zy with rfl | h
    · exact mem_insert_self _ _
    exact mem_insert.mpr (.inr (mem_inter.mpr ⟨G.symm.mp (mem_inter.mp h).1, ly⟩))
  have hm := card_le_card (union_subset (sub _ hx ax) (sub _ ly ay))
  rw [card_union_of_disjoint dis, G.cluster_card y] at hm
  omega

theorem counts : G.good.card = 0 ∧ G.double.card = 4 ∧ G.R = 8 := by
  have r : G.R = 8 := by
    unfold R
    rw [sum_const_nat (fun _ hx => G.low_one hx), G.eight]
  have := G.totals
  have := G.coarse
  have := G.eight
  omega

theorem low_double {x} (hx : x ∈ G.low) : G.b x = 1 := by
  have h := (G.totals).2.1
  rw [G.counts.2.1] at h
  exact (sum_eq_sum_iff_of_le (s := G.low) (f := G.b) (g := fun _ => 1)
    (fun _ hy => (G.low_stats hy).2.1)).mp (by
      rw [h, sum_const, nsmul_eq_mul, Nat.cast_id, G.eight]; decide) x hx

theorem high_a {x} (hx : x ∉ G.low) : G.a x = 1 ∨ G.a x = 2 := by
  have nz : G.a x ≠ 0 := by
    intro h
    have := card_pos.mpr (show G.good.Nonempty from ⟨x, G.good_mem.mpr ⟨hx, h⟩⟩)
    have := G.counts
    omega
  have := G.at_most_two rfl x
  omega

theorem high_def {x} (hx : x ∉ G.low) :
    (G.D x ∩ G.low).card + G.b x = 1 := by
  have h := G.at_high hx
  rw [sum_const_nat (fun _ hy => G.low_one (mem_inter.mp hy).2), mul_one] at h
  have : G.g x ≤ G.good.card := card_le_card inter_subset_right
  have := G.counts
  unfold a at h
  omega

theorem W_no_double {x y} (wx : x ∈ G.W) (ry : y ∈ G.red x) (dy : y ∈ G.double) :
    False := by
  obtain ⟨hx, i, hi⟩ := G.wh.mp wx
  have h := G.high_def hx
  have : 0 < G.b x := card_pos.mpr ⟨y, mem_inter.mpr ⟨ry, dy⟩⟩
  have := card_pos.mpr (show (G.D x ∩ G.low).Nonempty from
    ⟨i, mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hi).1).2, (mem_inter.mp hi).2⟩⟩)
  omega

theorem one_M {x} (hx : x ∉ G.low) : (G.M x).card = 1 := by
  have hm := G.m_high hx
  have := G.at_most_two rfl x
  by_contra hn
  have dx := G.double_mem.mpr ⟨hx, show G.a x = 2 by omega⟩
  have sub : G.red x \ G.low ⊆ G.M x := by
    intro y hy
    obtain ⟨ry, ly⟩ := mem_sdiff.mp hy
    by_contra ny
    exact G.W_no_double (G.forcedW hx (by omega) ry ny ly) (G.symm.mp ry) dx
  have := card_le_card sub
  have := card_sdiff_add_card_inter (G.red x) G.low
  have := G.hi hx
  unfold a at *
  omega

theorem low_omissions {x} (hx : x ∈ G.low) :
    (G.D x \ G.low).card = 2 ∧ (G.w x = 0 ∨ G.w x = 2) := by
  have h := (G.low_stats hx).2.2.2
  rw [G.eight, G.low_one hx, G.low_double hx, if_neg (by decide : (1 : ℕ) ≠ 2)] at h
  have e : (G.D x \ G.low).card = 2 := by omega
  have sub : G.M x \ G.low = G.M x := by
    apply sdiff_eq_self_of_disjoint
    apply disjoint_left.mpr
    intro y my ly
    obtain ⟨ry, dy⟩ := mem_inter.mp my
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (G.red x ∩ G.double).card from
      show 0 < G.b x by rw [G.low_double hx]; decide)
    obtain ⟨rz, dz⟩ := mem_inter.mp hz
    obtain ⟨t, ht⟩ := card_pos.mp (show 0 < ((G.red z ∩ G.low).erase x).card by
      rw [card_erase_of_mem (mem_inter.mpr ⟨G.symm.mp rz, hx⟩)]
      have := (G.double_mem.mp dz).2
      unfold a at this
      omega)
    obtain ⟨ne, ht⟩ := mem_erase.mp ht
    obtain ⟨rt, lt⟩ := mem_inter.mp ht
    have tx := G.low_adjacent rfl hx lt ne.symm rz (G.symm.mp rt)
    have ty : t = y := card_le_one.mp (G.low_one hx).le t (mem_inter.mpr ⟨tx, lt⟩)
      y (mem_inter.mpr ⟨ry, ly⟩)
    exact G.no_common dy rz (G.symm.mp (ty ▸ rt))
  have hm : G.w x = (G.M x).card := by unfold w; rw [G.low_W hx, sub]
  obtain ⟨k, hk⟩ := G.m_parity x
  rw [G.mem_low.mp hx] at hk
  have := G.low_bound hx
  omega

theorem count_partners (P : Fin 44 → Finset (Fin 44)) (sym : ∀ {x y}, y ∈ P x ↔ x ∈ P y)
    (S T : Finset (Fin 44)) (cap : ∀ z ∈ T, (P z ∩ S).card ≤ 1)
    (hit : ∀ y ∈ S, ∃ z ∈ P y, z ∈ T) : S.card ≤ T.card := by
  have h := sum_le_sum (s := S) (f := fun _ => 1) (g := fun y => (P y ∩ T).card)
    fun y hy => by
      obtain ⟨z, mz, tz⟩ := hit y hy
      exact card_pos.mpr ⟨z, mem_inter.mpr ⟨mz, tz⟩⟩
  have he : ∑ y ∈ S, (P y ∩ T).card = ∑ z ∈ T, (P z ∩ S).card := by
    have count (x) (U : Finset (Fin 44)) :
        (P x ∩ U).card = ∑ y ∈ U, if y ∈ P x then 1 else 0 := by
      rw [sum_boole, filter_mem_eq_inter, inter_comm, Nat.cast_id]
    simp_rw [count]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun y _ => if_congr sym rfl rfl
  have u := sum_le_sum (s := T) (f := fun z => (P z ∩ S).card)
    (g := fun _ => 1) cap
  rw [he, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at h
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at u
  exact h.trans u

theorem partners (S T : Finset (Fin 44)) (hiT : ∀ z ∈ T, z ∉ G.low)
    (hit : ∀ y ∈ S, ∃ z ∈ G.M y, z ∈ T) : S.card ≤ T.card :=
  count_partners G.M G.symM S T (fun z hz =>
    (card_le_card inter_subset_left).trans (G.one_M (hiT z hz)).le) hit

def outside (x) := (G.red x \ G.low) \ G.W

theorem outside_count (x) :
    (G.outside x).card + G.w x + G.a x = (G.red x).card := by
  have h := card_sdiff_add_card_inter (G.red x \ G.low) G.W
  have he : (G.red x \ G.low) ∩ G.W = G.red x ∩ G.W := by
    ext z
    simp only [mem_sdiff, mem_inter]
    exact ⟨fun p => ⟨p.1.1, p.2⟩, fun p => ⟨⟨p.1, (G.wh.mp p.2).1⟩, p.2⟩⟩
  rw [he] at h
  unfold outside w a
  rw [h, card_sdiff_add_card_inter]

theorem W_bound : G.W.card ≤ 2 := by
  let T := G.low.filter fun x => G.w x = 2
  have e : G.W.card = 2 * T.card := by
    have h := sum_congr (s₁ := G.low) (s₂ := G.low) (f := G.w)
      (g := fun x => if G.w x = 2 then 2 else 0) rfl fun x hx => by
        have := (G.low_omissions hx).2
        split <;> omega
    rw [G.totals.2.2.1, ← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] at h
    exact h
  have sat (x) (hx : x ∈ T) : (G.outside x).card = 3 ∧
      ∀ z ∈ G.outside x, ∃ t ∈ G.M z, t ∈ G.double := by
    obtain ⟨lx, wx⟩ := mem_filter.mp hx
    have := G.low_bound lx
    have := G.low_omissions lx
    have := G.low_one lx
    have := G.mem_low.mp lx
    have := G.outside_count x
    refine ⟨by omega, fun z hz => ?_⟩
    obtain ⟨hz, nz⟩ := mem_sdiff.mp hz
    exact G.saturated lx (by omega) (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2 nz
  suffices T.card ≤ 1 by omega
  by_contra! h
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp h
  have hu := G.partners (G.outside x ∪ G.outside y) G.double
    (fun _ dz => (G.double_mem.mp dz).1) fun z hz =>
      (mem_union.mp hz).elim ((sat x hx).2 z) ((sat y hy).2 z)
  have hc := card_union_add_card_inter (G.outside x) (G.outside y)
  have sub (t) : G.outside t ⊆ G.red t := sdiff_subset.trans sdiff_subset
  have := (card_le_card (inter_subset_inter (sub x) (sub y))).trans (G.c4 ne)
  have := (sat x hx).1
  have := (sat y hy).1
  have := G.counts
  omega

def side (x) := (G.red x \ G.low) \ G.M x

theorem side_large {x} (hx : x ∉ G.low) (nx : x ∉ G.double) :
    5 ≤ (G.side x).card := by
  have h := card_sdiff_add_card_inter (G.red x \ G.low) (G.M x)
  have := card_sdiff_add_card_inter (G.red x) G.low
  have := (card_le_card (inter_subset_right (s₁ := G.red x \ G.low) (s₂ := G.M x))).trans
    (G.one_M hx).le
  have := G.hi hx
  have ax : G.a x = 1 := (G.high_a hx).resolve_right (fun e => nx (G.double_mem.mpr ⟨hx, e⟩))
  unfold a at ax
  unfold side
  omega

theorem side_hits {i x} (li : i ∈ G.low) (dx : x ∈ G.D i \ G.low)
    (nx : x ∉ G.W ∪ G.double) (y) (hy : y ∈ G.side x) (wy : y ∉ G.W) :
    ∃ z ∈ G.M y, z ∈ G.red i \ G.low := by
  obtain ⟨dx, lx⟩ := mem_sdiff.mp dx
  obtain ⟨hy, my⟩ := mem_sdiff.mp hy
  obtain ⟨ry, ly⟩ := mem_sdiff.mp hy
  obtain ⟨z, mz, lz⟩ := G.high_mate ly wy
  have ax : G.a x = 1 := (G.high_a lx).resolve_right
    (fun e => nx (mem_union.mpr (.inr (G.double_mem.mpr ⟨lx, e⟩))))
  have qx : G.Q x = {i} := by
    have di := G.symD.mp dx
    have ni : i ∉ G.red x := fun ri => nx (mem_union.mpr (.inl
      (G.wh.mpr ⟨lx, i, mem_inter.mpr ⟨mem_inter.mpr ⟨ri, di⟩, li⟩⟩)))
    have qi : i ∈ G.Q x := mem_sdiff.mpr ⟨di, ni⟩
    have := G.m_high lx
    exact eq_singleton_iff_unique_mem.mpr ⟨qi, fun t ht =>
      card_le_one.mp (show (G.Q x).card ≤ 1 by omega) t ht i qi⟩
  have h := G.transport ry my mz
  rw [G.hi lx, G.hi lz, qx] at h
  obtain ⟨t, ht⟩ := card_pos.mp (show 0 < ({i} ∩ G.red z).card by omega)
  obtain ⟨it, rt⟩ := mem_inter.mp ht
  exact ⟨z, mz, mem_sdiff.mpr ⟨G.symm.mp ((mem_singleton.mp it) ▸ rt), lz⟩⟩

/-- Two single low-neighbor vertices missing the same low vertex would require
at least nine neighbors between them, with at most seven available. -/
theorem low_hit {i} (li : i ∈ G.low) : ∃ z ∈ G.D i, z ∈ G.W ∪ G.double := by
  by_contra! h
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (show 1 < (G.D i \ G.low).card by
    rw [(G.low_omissions li).1]; decide)
  have nx := h x (mem_sdiff.mp hx).1
  have ny := h y (mem_sdiff.mp hy).1
  have hu := G.partners ((G.side x ∪ G.side y) \ G.W) (G.red i \ G.low)
    (fun _ hz => (mem_sdiff.mp hz).2) fun z hz => by
      obtain ⟨hz, nz⟩ := mem_sdiff.mp hz
      rcases mem_union.mp hz with p | p
      · exact G.side_hits li hx nx z p nz
      exact G.side_hits li hy ny z p nz
  have s (t) : G.side t ⊆ G.red t := sdiff_subset.trans sdiff_subset
  have := (card_le_card (inter_subset_inter (s x) (s y))).trans (G.c4 ne)
  have := G.side_large (mem_sdiff.mp hx).2 (fun d => nx (mem_union.mpr (.inr d)))
  have := G.side_large (mem_sdiff.mp hy).2 (fun d => ny (mem_union.mpr (.inr d)))
  have := card_union_add_card_inter (G.side x) (G.side y)
  have := card_sdiff_add_card_inter (G.side x ∪ G.side y) G.W
  have := (card_le_card (inter_subset_right (s₁ := G.side x ∪ G.side y) (s₂ := G.W))).trans
    G.W_bound
  have := card_sdiff_add_card_inter (G.red i) G.low
  have ha := G.low_one li
  unfold a at ha
  have := G.mem_low.mp li
  omega

end C4BookGraph

theorem r_c4_b31_le_44 (G : C4BookGraph 44 31) : False := by
  have h := C4BookGraph.count_partners G.D G.symD G.low (G.W ∪ G.double)
    (fun z hz => by
      have lz : z ∉ G.low := (mem_union.mp hz).elim (fun w => (G.wh.mp w).1)
        (fun d => (G.double_mem.mp d).1)
      have := G.high_def lz
      omega) (fun _ hx => G.low_hit hx)
  have := card_union_le G.W G.double
  have := G.W_bound
  have := G.counts
  have := G.eight
  omega

theorem r_c4_b31_eq_44 : IsLeast {k : ℕ | IsEmpty (C4BookGraph k 31)} 44 :=
  C4BookGraph.least_order r_c4_b31_ge_44 r_c4_b31_le_44

/- A fifth-moment argument for quadrilateral-free regular graphs.
For the spectral method see the proof of R(C₄, K₁,₃₉) = 46, §7b.
A shift of the constant eigenvalue allows one odd polynomial to treat the
whole spectrum. Its two inequalities are polynomial identities on [-3,3]. -/
namespace BookSpectrum
open Finset Matrix Unitary

noncomputable section

abbrev V := Fin 46
abbrev Mat := Matrix V V ℝ

def entry (S : V → Finset V) : Mat :=
  Matrix.of fun i j => if j ∈ S i then 1 else 0

def J : Mat := Matrix.of fun _ _ => 1

def c : ℝ := (7 - Real.sqrt 3) / 46

variable (F : C4BookGraph 46 32)

def A := entry F.red
def E := entry F.D
def B := A F - c • J

theorem entry_mul (S T : V → Finset V) (sym : ∀ {i j}, j ∈ T i ↔ i ∈ T j) (i j) :
    (entry S * entry T) i j = ((S i ∩ T j).card : ℝ) := by
  rw [Matrix.mul_apply, ← filter_mem_eq_inter, ← sum_boole, ← sum_filter]
  simp only [entry, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  simp [@sym j]

theorem row_mul (S : V → Finset V) (X : Mat) (i j) :
    (entry S * X) i j = ∑ k ∈ S i, X k j := by
  rw [Matrix.mul_apply]
  simp only [entry, Matrix.of_apply, ite_mul, one_mul, zero_mul, ← sum_filter,
    filter_mem_eq_inter, univ_inter]

theorem entry_J (S : V → Finset V) (sym : ∀ {i j}, j ∈ S i ↔ i ∈ S j)
    (d : ℝ) (hd : ∀ i, ((S i).card : ℝ) = d) :
    entry S * J = d • J ∧ J * entry S = d • J := by
  constructor
  · ext i j
    rw [row_mul]
    simp [J, hd]
  ext i j
  rw [Matrix.mul_apply]
  simp only [J, entry, Matrix.of_apply, one_mul, Matrix.smul_apply, smul_eq_mul, mul_one]
  conv_lhs =>
    enter [2, k]
    rw [if_congr (sym (i := k) (j := j)) rfl rfl]
  rw [sum_boole, filter_mem_eq_inter, univ_inter, hd]

theorem d_three (x) : (F.D x).card = 3 := by
  have := F.splitD x
  have := F.matching46 x
  omega

theorem squareA : A F * A F = (6 : ℝ) • (1 : Mat) - E F + J := by
  ext i j
  unfold A
  rw [entry_mul _ _ F.symm]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    E, entry, J, Matrix.of_apply, smul_eq_mul, F.memD]
  by_cases ne : i = j
  · simp [ne, F.regular46]
    norm_num
  have p := F.c4 ne
  rw [inter_comm (F.red j), if_neg ne]
  have h : (F.red i ∩ F.red j).card = 0 ∨ (F.red i ∩ F.red j).card = 1 := by omega
  rcases h with h | h <;> norm_num [h, Ne.symm ne]

theorem J_square : J * J = (46 : ℝ) • J := by
  ext i j
  simp [Matrix.mul_apply, J, V]

theorem AJ : A F * J = (7 : ℝ) • J ∧ J * A F = (7 : ℝ) • J :=
  entry_J _ F.symm 7 (fun i => by rw [F.regular46]; norm_num)

theorem JE : J * E F = (3 : ℝ) • J :=
  (entry_J _ F.symD 3 (fun i => by rw [d_three]; norm_num)).2

/-- Translating the constant eigenvector from seven to the square root of
three makes the square a scalar matrix minus the cubic defect matrix. -/
theorem squareB : B F * B F = (6 : ℝ) • (1 : Mat) - E F := by
  unfold B
  rw [sub_mul, mul_sub, mul_sub, squareA, Matrix.mul_smul, (AJ F).1,
    Matrix.smul_mul, (AJ F).2, Matrix.smul_mul, Matrix.mul_smul, J_square]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c]
  linear_combination (J i j / 46) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

theorem hermitian : (B F).IsHermitian := by
  ext i j
  simp only [B, A, entry, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.of_apply,
    J, Matrix.smul_apply, smul_eq_mul, star_trivial]
  rw [if_congr F.symm rfl rfl]

theorem support (i : V) :
    -3 ≤ 6 - (hermitian F).eigenvalues i ^ 2 ∧
      6 - (hermitian F).eigenvalues i ^ 2 ≤ 3 := by
  let v : V → ℝ := ((hermitian F).eigenvectorBasis i).ofLp
  have hv : v ≠ 0 := by
    intro h
    apply (hermitian F).eigenvectorBasis.orthonormal.ne_zero i
    exact WithLp.ofLp_injective 2 h
  have ev : Module.End.HasEigenvector (Matrix.toLin' (B F * B F))
      ((hermitian F).eigenvalues i ^ 2) v := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv⟩
    rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
    unfold v
    rw [(hermitian F).mulVec_eigenvectorBasis, Matrix.mulVec_smul,
      (hermitian F).mulVec_eigenvectorBasis, smul_smul, pow_two]
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball (Module.End.hasEigenvalue_of_hasEigenvector ev)
  have dn : k ∉ F.D k := fun h => (F.memD.mp h).1 rfl
  have off : ∀ j ∈ univ.erase k, ‖(B F * B F) k j‖ = if j ∈ F.D k then (1 : ℝ) else 0 := by
    intro j hj
    have ne := (mem_erase.mp hj).1
    rw [squareB]
    simp [ne.symm, E, entry, apply_ite norm]
  have sub : F.D k ⊆ univ.erase k := fun z hz => mem_erase.mpr ⟨(F.memD.mp hz).1, mem_univ _⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sum_congr rfl off, sum_boole,
    filter_mem_eq_inter, inter_eq_right.mpr sub, d_three, squareB] at hk
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    E, entry, Matrix.of_apply, if_neg dn, sub_zero, abs_le] at hk
  norm_num at hk
  constructor <;> linarith

theorem traceJ : J.trace = 46 := by simp [Matrix.trace, J, V]

theorem traceA : (A F).trace = 0 := by
  simp [Matrix.trace, A, entry, F.loopless]

theorem traceAE : (A F * E F).trace = 46 := by
  have h (x) : (A F * E F) x x = 1 := by
    unfold A E
    rw [entry_mul _ _ F.symD]
    change ((F.M x).card : ℝ) = 1
    rw [(F.matching46 x).1, Nat.cast_one]
  simp [Matrix.trace, h, V]

theorem defect_edges (i) :
    ∑ y ∈ F.D i, (F.red y ∩ F.D i).card ≤ 2 := by
  have free {y z} (dy : y ∈ F.D i) (dz : z ∈ F.D i) (rz : z ∈ F.red y) :
      y ∈ F.Q i := by
    exact mem_sdiff.mpr ⟨dy, fun ry => F.no_common dz ry (F.symm.mp rz)⟩
  have bound := sum_le_sum (s := F.D i) (f := fun y => (F.red y ∩ F.D i).card)
    (g := fun y => if y ∈ F.Q i then 1 else 0) fun y hy => by
      split
      · rename_i qy
        have sub : F.red y ∩ F.D i ⊆ (F.Q i).erase y := fun z hz =>
          mem_erase.mpr ⟨F.red_ne (mem_inter.mp hz).1, free (mem_inter.mp hz).2 hy
            (F.symm.mp (mem_inter.mp hz).1)⟩
        have h := card_le_card sub
        rwa [card_erase_of_mem qy, (F.matching46 i).2] at h
      · rename_i ny
        by_contra! h
        obtain ⟨z, hz⟩ := card_pos.mp h
        exact ny (free hy (mem_inter.mp hz).2 (mem_inter.mp hz).1)
  rw [sum_boole, Nat.cast_id, filter_mem_eq_inter,
    inter_eq_right.mpr (show F.Q i ⊆ F.D i from sdiff_subset), (F.matching46 i).2] at bound
  exact bound

theorem traceAEE :
    0 ≤ (A F * E F * E F).trace ∧ (A F * E F * E F).trace ≤ 92 := by
  have val (i) : (E F * (A F * E F)) i i =
      ((∑ y ∈ F.D i, (F.red y ∩ F.D i).card : ℕ) : ℝ) := by
    unfold E A
    rw [row_mul, Nat.cast_sum]
    exact sum_congr rfl fun y _ => entry_mul _ _ F.symD y i
  rw [Matrix.trace_mul_cycle, Matrix.mul_assoc, Matrix.trace]
  simp only [Matrix.diag_apply, val]
  constructor
  · exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h := sum_le_sum (s := (univ : Finset V))
    (f := fun i => ((∑ y ∈ F.D i, (F.red y ∩ F.D i).card : ℕ) : ℝ))
    (g := fun _ => 2) fun i _ => by exact_mod_cast defect_edges F i
  norm_num [V] at h ⊢
  exact h

def moment (X Y : Mat) : ℝ :=
  339 * X.trace + 32 * (X * Y).trace + 4 * (X * Y * Y).trace

theorem moment_bounds :
    -1058 < moment (B F) (E F) ∧ moment (B F) (E F) < -598 := by
  unfold moment B
  rw [sub_mul, sub_mul, Matrix.smul_mul, JE, Matrix.smul_mul, Matrix.smul_mul, JE]
  simp only [Matrix.trace_sub, Matrix.trace_smul, traceJ, traceA, traceAE, smul_eq_mul, c]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hn := Real.sqrt_nonneg (3 : ℝ)
  have lo : (17 : ℝ)/10 ≤ Real.sqrt 3 := by nlinarith
  have hi : Real.sqrt 3 ≤ 9/5 := by nlinarith
  obtain ⟨hl, hu⟩ := traceAEE F
  constructor <;> linarith

def p (x : ℝ) : ℝ :=
  339*x + 32*(x*(6-x^2)) + 4*(x*(6-x^2)*(6-x^2))

theorem sum_p : moment (B F) (E F) = ∑ i, p ((hermitian F).eigenvalues i) := by
  let U := (hermitian F).eigenvectorUnitary
  let φ := conjStarAlgAut ℝ Mat (star U)
  have inv (X : Mat) : (φ X).trace = X.trace := by
    unfold φ
    rw [conjStarAlgAut_star_apply, Matrix.trace_mul_cycle, U.property.2, one_mul]
  have lhs : φ (B F) = Matrix.diagonal (hermitian F).eigenvalues := by
    simpa [φ, U, Function.comp_def] using (hermitian F).conjStarAlgAut_star_eigenvectorUnitary
  have rhs : φ (E F) = Matrix.diagonal (fun i => 6 - (hermitian F).eigenvalues i ^ 2) := by
    have e : E F = (6 : ℝ) • (1 : Mat) - B F * B F := by rw [squareB, sub_sub_cancel]
    rw [e, map_sub, map_smul, map_mul, lhs, map_one, ← Matrix.diagonal_one,
      ← Matrix.diagonal_smul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub]
    simp [pow_two]
  unfold moment p
  rw [← inv (B F), ← inv (B F * E F), ← inv (B F * E F * E F)]
  simp only [map_mul, lhs, rhs, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    sum_add_distrib, mul_sum]

/-- On the two spectral intervals an odd polynomial has absolute value between
815 and 841. Both bounds follow from factorizations in the defect eigenvalue. -/
theorem p_square (x : ℝ) (h : -3 ≤ 6 - x^2 ∧ 6 - x^2 ≤ 3) :
    815^2 ≤ p x ^ 2 ∧ p x ^ 2 ≤ 841^2 := by
  let d := 6 - x^2
  have lo : 0 ≤ d + 3 := by unfold d; linarith
  have hi : 0 ≤ 3 - d := by unfold d; linarith
  have e : p x ^ 2 = (6-d) * (339 + 32*d + 4*d^2)^2 := by unfold d p; ring
  rw [e]
  constructor
  · have h₁ := mul_nonneg hi (show 0 ≤ 16*d^2*(d+13/2)^2 + 1938*(d+2)^2 +
        210*d^2 + 249 by positivity)
    linarith only [h₁]
  have h₂ := mul_nonneg (sq_nonneg (d - 3/2)) (show 0 ≤
      252 + (d+3)*(1972 + 64*(d+3) + 16*(d+3)^2) by positivity)
  linarith only [h₂]

theorem sign_count (f : V → ℝ)
    (bounds : ∀ i, 815^2 ≤ f i ^ 2 ∧ f i ^ 2 ≤ 841^2)
    (lo : -1058 < ∑ i, f i) (hi : ∑ i, f i < -598) : False := by
  let S := univ.filter fun i => 0 ≤ f i
  have lower := sum_le_sum (s := univ) (f := fun i =>
    (if 0 ≤ f i then (1656 : ℝ) else 0) - 841) (g := f) fun i _ => by
      obtain ⟨hl, hu⟩ := bounds i
      split <;> nlinarith
  have upper := sum_le_sum (s := univ) (f := f) (g := fun i =>
    (if 0 ≤ f i then (1656 : ℝ) else 0) - 815) fun i _ => by
      obtain ⟨hl, hu⟩ := bounds i
      split <;> nlinarith
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ] at lower upper
  simp only [nsmul_eq_mul, V, Fintype.card_fin, Nat.cast_ofNat] at lower upper
  have h1 : (22 : ℝ) < S.card := by unfold S; linarith
  have h2 : (S.card : ℝ) < 23 := by unfold S; linarith
  have : 22 < S.card := by exact_mod_cast h1
  have : S.card < 23 := by exact_mod_cast h2
  omega

end
end BookSpectrum

open BookSpectrum in
theorem r_c4_b32_le_46 (F : C4BookGraph 46 32) : False := by
  have h := moment_bounds F
  rw [sum_p] at h
  exact sign_count _ (fun i => p_square _ (support F i)) h.1 h.2

theorem r_c4_b32_window :
    IsLeast {k : ℕ | IsEmpty (C4BookGraph k 32)} 45 ∨
    IsLeast {k : ℕ | IsEmpty (C4BookGraph k 32)} 46 := by
  by_cases h : Nonempty (C4BookGraph 45 32)
  · exact Or.inr (C4BookGraph.least_order h r_c4_b32_le_46)
  exact Or.inl (C4BookGraph.least_order r_c4_b32_ge_45 (fun F => h ⟨F⟩))

#print axioms C4BookGraph.degree_floor
#print axioms C4BookGraph.regular46
#print axioms C4BookGraph.equivalent46
#print axioms C4BookGraph.memD
#print axioms C4BookGraph.symD
#print axioms C4BookGraph.symM
#print axioms C4BookGraph.no_common
#print axioms C4BookGraph.red_ne
#print axioms C4BookGraph.splitD
#print axioms C4BookGraph.second
#print axioms C4BookGraph.m_parity
#print axioms C4BookGraph.transport
#print axioms C4BookGraph.missing_count
#print axioms C4BookGraph.matching46
#print axioms C4BookGraph.high_degree
#print axioms C4BookGraph.profile45
#print axioms C4BookGraph.hi
#print axioms C4BookGraph.miss
#print axioms C4BookGraph.m_high
#print axioms C4BookGraph.low_walks
#print axioms C4BookGraph.good_mem
#print axioms C4BookGraph.double_mem
#print axioms C4BookGraph.wh
#print axioms C4BookGraph.low_neighbor
#print axioms C4BookGraph.single
#print axioms C4BookGraph.wa
#print axioms C4BookGraph.high_mate
#print axioms C4BookGraph.forcedW
#print axioms C4BookGraph.stats
#print axioms C4BookGraph.totals
#print axioms C4BookGraph.same_low
#print axioms C4BookGraph.low_stats
#print axioms C4BookGraph.low_W
#print axioms C4BookGraph.low_bound
#print axioms C4BookGraph.coarse
#print axioms C4BookGraph.good_neighbors
#print axioms C4BookGraph.saturated
#print axioms C4BookGraph.good_pairs
#print axioms C4BookGraph.six_bounds
#print axioms C4BookGraph.six_impossible
#print axioms C4BookGraph.eight
#print axioms C4BookGraph.at_high
#print axioms C4BookGraph.hits
#print axioms C4BookGraph.low_positive
#print axioms C4BookGraph.double_low
#print axioms C4BookGraph.double_eq
#print axioms C4BookGraph.good_double
#print axioms C4BookGraph.double_good
#print axioms C4BookGraph.R_bound
#print axioms C4BookGraph.cluster_mem
#print axioms C4BookGraph.cluster_card
#print axioms C4BookGraph.low_one
#print axioms C4BookGraph.counts
#print axioms C4BookGraph.low_double
#print axioms C4BookGraph.high_a
#print axioms C4BookGraph.high_def
#print axioms C4BookGraph.W_no_double
#print axioms C4BookGraph.one_M
#print axioms C4BookGraph.low_omissions
#print axioms C4BookGraph.count_partners
#print axioms C4BookGraph.partners
#print axioms C4BookGraph.outside_count
#print axioms C4BookGraph.W_bound
#print axioms C4BookGraph.side_large
#print axioms C4BookGraph.side_hits
#print axioms C4BookGraph.low_hit
#print axioms r_c4_b31_le_44
#print axioms r_c4_b31_eq_44
#print axioms BookSpectrum.entry_mul
#print axioms BookSpectrum.row_mul
#print axioms BookSpectrum.entry_J
#print axioms BookSpectrum.d_three
#print axioms BookSpectrum.squareA
#print axioms BookSpectrum.J_square
#print axioms BookSpectrum.AJ
#print axioms BookSpectrum.JE
#print axioms BookSpectrum.squareB
#print axioms BookSpectrum.hermitian
#print axioms BookSpectrum.support
#print axioms BookSpectrum.traceJ
#print axioms BookSpectrum.traceA
#print axioms BookSpectrum.traceAE
#print axioms BookSpectrum.defect_edges
#print axioms BookSpectrum.traceAEE
#print axioms BookSpectrum.moment_bounds
#print axioms BookSpectrum.sum_p
#print axioms BookSpectrum.p_square
#print axioms BookSpectrum.sign_count
#print axioms r_c4_b32_le_46
#print axioms r_c4_b32_window
