import C4Book31_32
import C4Book29_30

open Finset

/-! # Quadrilaterals and books with 21, 32 or 33 pages

The two upper bounds use the degree of the induced graph on a blue
neighborhood. At order 47 parity suffices. At order 33 the graph of
missing two-step endpoints is 2-regular. Counting its shared edges with
the red graph gives a trace bound that excludes this order.

At order 32 the regular case instead has a single missing partner per
vertex. Two incompatible bounds on a cut eliminate this case. -/

namespace C4BookGraph

variable {N n : ℕ} (G : C4BookGraph N n)

/-- Minimum degrees from the induced graph on the blue neighbors of a vertex. -/
theorem degree_bound (x : Fin N) :
    (N = 47 ∧ n = 33 → 7 ≤ (G.red x).card) ∧
    (N = 46 ∧ n = 33 → 6 ≤ (G.red x).card) ∧
    (N = 33 ∧ n = 21 → 6 ≤ (G.red x).card) ∧
    (N = 32 ∧ n = 21 → 5 ≤ (G.red x).card) := by
  by_contra h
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
  by_cases hn : n = 21
  · have hl := sum_le_sum (s := G.red y ∩ S) (f := fun _ => if S.card ≤ 30 then 6 else 7)
      (g := fun z => (G.red z ∩ S).card) fun z hz => by
        have := d z (mem_inter.mp hz).2
        split <;> omega
    rw [sum_const, nsmul_eq_mul, Nat.cast_id] at hl
    have := d y hy
    split at hl <;> omega
  have hl := sum_le_sum (s := G.red y ∩ S) (f := fun _ => if S.card ≤ 42 then 7 else 8)
    (g := fun z => (G.red z ∩ S).card) fun z hz => by
      have := d z (mem_inter.mp hz).2
      split <;> omega
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at hl
  have := d y hy
  split at hl <;> omega

theorem regular47 (F : C4BookGraph 47 33) (x) : (F.red x).card = 7 := by
  have lo (y) := (F.degree_bound y).1 ⟨rfl, rfl⟩
  have h := F.walks (mem_univ x) (Subset.refl (F.red x))
  simp only [inter_univ, card_univ, Fintype.card_fin] at h
  have hl := sum_le_sum (s := F.red x) (f := fun _ => 7) (g := fun y => (F.red y).card)
    fun y _ => lo y
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at hl
  have := lo x
  omega

theorem regular33 (F : C4BookGraph 33 21) (x) : (F.red x).card = 6 := by
  have lo (y) := (F.degree_bound y).2.2.1 ⟨rfl, rfl⟩
  have h := F.walks (mem_univ x) (Subset.refl (F.red x))
  simp only [inter_univ, card_univ, Fintype.card_fin] at h
  have hl := sum_le_sum (s := F.red x) (f := fun _ => 6) (g := fun y => (F.red y).card)
    fun y _ => lo y
  rw [sum_const, nsmul_eq_mul, Nat.cast_id] at hl
  have := lo x
  omega

end C4BookGraph

theorem r_c4_b33_le_47 (F : C4BookGraph 47 33) : False := by
  obtain ⟨k, hk⟩ := F.even_sum univ
  simp only [inter_univ, F.regular47, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hk
  omega

theorem r_c4_b33_window :
    IsLeast {k : ℕ | IsEmpty (C4BookGraph k 33)} 46 ∨
    IsLeast {k : ℕ | IsEmpty (C4BookGraph k 33)} 47 := by
  by_cases h : Nonempty (C4BookGraph 46 33)
  · exact Or.inr (C4BookGraph.least_order h r_c4_b33_le_47)
  exact Or.inl (C4BookGraph.least_order r_c4_b33_ge_46 (fun F => h ⟨F⟩))

namespace Polarity

def checkRows (N edges : ℕ) (rows : List ℕ) : Bool :=
  let r := fun i => rows.getD i 0
  let V := List.range N
  ((V.map fun i => weight N (r i)).sum == 2 * edges) &&
    V.all fun i => !(r i).testBit i && decide (5 ≤ weight N (r i)) &&
      V.all fun j =>
        let t := r i &&& r j
        ((r i).testBit j == (r j).testBit i) && (i == j || (t &&& (t - 1)) == 0)

theorem realizeFive {N n e : ℕ} {rows : List ℕ} (hN : N = n + 10) (h : checkRows N e rows) :
    ∃ G : C4BookGraph N n, G.red = neighbors N rows ∧ ∑ i, (G.red i).card = 2 * e := by
  simp only [checkRows, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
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
  have minDeg (i : Fin N) : 5 ≤ (R i).card := (degree rows i).symm ▸ (good i i.isLt).1.2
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

/-- The normalized points of PG(2,5) in lexicographic order, with
incidence given by xc + za = 2yb and the diagonal removed. -/
def rows21 : List ℕ :=
  [0x3e, 0x7c1, 0x3e00001, 0xf801, 0x7c000001, 0x1f0001, 0x4210802, 0x42108402,
   0x21084202, 0x10842102, 0x8421082, 0x20502048, 0x10280408, 0xa040a08, 0x5028108,
   0x40814088, 0x8888060, 0x4444420, 0x40222220, 0x22011120, 0x110008a0, 0x41041044,
   0x20820c04, 0x10418204, 0x8304104, 0x4082084, 0x12024050, 0x1012410, 0x4901210,
   0x40480910, 0x20248090]

theorem witness21 :
    ∃ G : C4BookGraph 31 21, G.red = neighbors 31 rows21 ∧ ∑ i, (G.red i).card = 2 * 90 :=
  realizeFive rfl (by decide +kernel)

end Polarity

theorem r_c4_b21_ge_32 : Nonempty (C4BookGraph 31 21) :=
  Polarity.witness21.nonempty

namespace C4BookGraph

variable {N n : ℕ} (G : C4BookGraph N n)

/-- Count oriented triangles by the position of their least vertex. -/
theorem triangle_sum :
    ∃ k : ℕ, (∑ x, (G.red x).card) = (∑ x, (G.M x).card) + 3*k := by
  let t (i j k : Fin N) : ℕ := if j ∈ G.red i ∧ k ∈ G.red j ∧ i ∈ G.red k then 1 else 0
  let u (i j k : Fin N) : ℕ := if i < j ∧ i < k then t i j k else 0
  refine ⟨∑ i, ∑ j, ∑ k, u i j k, ?_⟩
  have rot (i j k) : t i j k = u i j k + u j k i + u k i j := by
    by_cases h : j ∈ G.red i ∧ k ∈ G.red j ∧ i ∈ G.red k
    · obtain ⟨a,b,c⟩ := h
      have := G.red_ne a
      have := G.red_ne b
      have := G.red_ne c
      simp only [u, t, a, b, c, and_self, if_true]
      split_ifs <;> omega
    have h' : ¬(k ∈ G.red j ∧ i ∈ G.red k ∧ j ∈ G.red i) := by tauto
    have h'' : ¬(i ∈ G.red k ∧ j ∈ G.red i ∧ k ∈ G.red j) := by tauto
    simp [u, t, h, h', h'']
  have cyc (f : Fin N → Fin N → Fin N → ℕ) :
      ∑ i, ∑ j, ∑ k, f j k i = ∑ i, ∑ j, ∑ k, f i j k := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have total : (∑ i, ∑ j, ∑ k, t i j k) = 3 * ∑ i, ∑ j, ∑ k, u i j k := by
    simp_rw [rot, sum_add_distrib]
    rw [cyc (fun i j k => u j k i), cyc u]
    omega
  rw [← total, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h := G.second i (G.red i)
  rw [if_neg (G.loopless i), if_neg (G.loopless i), inter_comm (G.D i)] at h
  have count : (∑ j, ∑ k, t i j k) = ∑ j ∈ G.red i, (G.red j ∩ G.red i).card := by
    rw [← sum_filter_of_ne (s := univ) (p := fun j => j ∈ G.red i)
      (f := fun j => ∑ k, t i j k) (fun j _ hj => by by_contra hn; simp [t, hn] at hj),
      filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun j hj => ?_
    simp only [t, hj, true_and, G.symm (x := _) (y := i), sum_boole, Nat.cast_id]
    congr 1
    ext
    simp
  rw [count]
  unfold M
  omega

variable (F : C4BookGraph 33 21)

theorem two_missing (x) : (F.D x).card = 2 := by
  have h := F.missing_count x
  rw [sum_const_nat (fun y _ => F.regular33 y), F.regular33] at h
  omega

/-- At these vertices both missing pairs are edges. -/
def core := univ.filter fun x => (F.M x).card = 2

def hitsCore (x) := (F.red x ∩ F.core).card

theorem core_iff {x} : x ∈ F.core ↔ (F.M x).card = 2 := by simp [core]

theorem m_eq (x) : (F.M x).card = if x ∈ F.core then 2 else 0 := by
  have := F.splitD x
  have := F.two_missing x
  obtain ⟨k, hk⟩ := F.m_parity x
  rw [F.regular33] at hk
  simp only [F.core_iff]
  split <;> omega

theorem core_congr : ∃ k, 198 = 2 * F.core.card + 3 * k := by
  obtain ⟨k,h⟩ := F.triangle_sum
  simp only [F.m_eq, F.regular33, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simp only [Nat.cast_id] at h
  exact ⟨k, by omega⟩

theorem core_red {x} (hx : x ∈ F.core) :
    F.red x ∩ F.core = F.M x ∧ F.D x = F.M x := by
  have q := F.splitD x
  rw [F.core_iff.mp hx, F.two_missing] at q
  have hq : (F.Q x).card = 0 := by omega
  refine ⟨?_, (eq_of_subset_of_card_le (show F.M x ⊆ F.D x from inter_subset_right)
    (by rw [F.two_missing, F.core_iff.mp hx])).symm⟩
  ext y
  constructor
  · rintro h
    obtain ⟨ry, sy⟩ := mem_inter.mp h
    by_contra ny
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (F.M y).card by rw [F.core_iff.mp sy]; decide)
    have h := F.transport ry ny hz
    rw [F.regular33, F.regular33, card_eq_zero.mp hq, empty_inter, card_empty] at h
    omega
  · intro h
    refine mem_inter.mpr ⟨(mem_inter.mp h).1, ?_⟩
    have u := card_pos.mpr (show (F.M y).Nonempty from ⟨x, F.symM.mp h⟩)
    rw [F.m_eq] at u
    split at u <;> simp_all only [lt_self_iff_false]

theorem core_hits {x} (hx : x ∈ F.core) : F.hitsCore x = 2 := by
  rw [hitsCore, (F.core_red hx).1, F.core_iff.mp hx]

theorem core_defect (x) :
    F.D x ∩ F.core = if x ∈ F.core then F.D x else ∅ := by
  have sub {u v} (hu : u ∈ F.core) (hv : v ∈ F.D u) : v ∈ F.core := by
    rw [(F.core_red hu).2, ← (F.core_red hu).1] at hv
    exact (mem_inter.mp hv).2
  split
  · rename_i h; exact inter_eq_left.mpr fun _ => sub h
  · rename_i h
    exact eq_empty_iff_forall_notMem.mpr fun _ hz =>
      h (sub (mem_inter.mp hz).2 (F.symD.mp (mem_inter.mp hz).1))

theorem core_second (x) :
    ∑ y ∈ F.red x, F.hitsCore y = F.core.card + if x ∈ F.core then 3 else 0 := by
  have h := F.second x F.core
  rw [F.core_defect, F.regular33] at h
  unfold hitsCore
  split <;> rename_i hx <;> simp [hx, F.two_missing] at h <;> omega

theorem core_cap (x) : F.hitsCore x ≤ 3 := by
  by_cases hx : x ∈ F.core
  · rw [F.core_hits hx]; decide
  let S := F.red x ∩ F.core
  let T := F.red x \ F.core
  have lo := sum_le_sum (s := S) (f := fun _ => 1)
    (g := fun y => (F.red y ∩ T).card) fun y hy => by
      obtain ⟨ry, sy⟩ := mem_inter.mp hy
      have nd : y ∉ F.D x := by
        intro h
        have := card_pos.mpr (show (F.M x).Nonempty from ⟨y, mem_inter.mpr ⟨ry, h⟩⟩)
        rw [F.m_eq, if_neg hx] at this
        omega
      obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (F.red y ∩ F.red x).card by
        rw [F.memD] at nd
        have := F.red_ne ry
        omega)
      obtain ⟨zy,zx⟩ := mem_inter.mp hz
      exact card_pos.mpr ⟨z, mem_inter.mpr ⟨zy, mem_sdiff.mpr ⟨zx, fun sz =>
        F.no_common (mem_inter.mp ((F.core_red sy).1 ▸
          (mem_inter.mpr ⟨zy,sz⟩ : z ∈ F.red y ∩ F.core) : z ∈ F.M y)).2
            (F.symm.mp ry) (F.symm.mp zx)⟩⟩⟩
  have hi := sum_le_sum (s := T) (f := fun y => (F.red y ∩ S).card)
    (g := fun _ => 1) fun y hy =>
      (card_le_card (inter_subset_inter (Subset.refl _) (show S ⊆ F.red x from
        inter_subset_left))).trans (F.c4 (F.red_ne (mem_sdiff.mp hy).1))
  rw [F.exchange] at lo
  have eq : T.card + S.card = 6 := (card_sdiff_add_card_inter _ _).trans (F.regular33 x)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at lo hi
  change S.card ≤ 3
  omega

theorem core_upper : F.core.card ≤ 13 := by
  by_contra! h
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < F.core.card by omega)
  have s := sum_le_sum (s := F.red x) (f := fun y => F.hitsCore y +
      if y ∈ F.core then 1 else 0) (g := fun _ => 3) fun y _ => by
      split
      · rename_i hy; rw [F.core_hits hy]
      exact F.core_cap y
  rw [sum_add_distrib, F.core_second, if_pos hx, sum_const, sum_boole, filter_mem_eq_inter,
    F.regular33, nsmul_eq_mul, Nat.cast_id, Nat.cast_id] at s
  have := F.core_hits hx
  unfold hitsCore at this
  omega

def zeros := univ.filter fun x => F.hitsCore x = 0

theorem zero_mem {x} : x ∈ F.zeros ↔ F.hitsCore x = 0 := by simp [zeros]

theorem zero_out {x} (hx : x ∈ F.zeros) : x ∉ F.core := by
  intro h
  have := F.core_hits h
  have := F.zero_mem.mp hx
  omega

/-- A vertex avoiding the core has both its missing partners in the same class. -/
theorem zero_closed {x} (hx : x ∈ F.zeros) : insert x (F.D x) ⊆ F.zeros := by
  intro z hz
  rcases mem_insert.mp hz with rfl | dz
  · exact hx
  apply F.zero_mem.mpr
  by_contra! h
  obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨ry, sy⟩ := mem_inter.mp hy
  have dis : F.red x ∩ F.core = ∅ := card_eq_zero.mp (F.zero_mem.mp hx)
  have void : F.D y ∩ F.red x = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun w hw => ?_
    have dm := (mem_inter.mp hw).1
    rw [(F.core_red sy).2, ← (F.core_red sy).1] at dm
    exact notMem_empty w (dis ▸ (mem_inter.mpr ⟨(mem_inter.mp hw).2,
      (mem_inter.mp dm).2⟩ : w ∈ F.red x ∩ F.core))
  have a := F.second x (F.red y)
  have b := F.second y (F.red x)
  rw [F.exchange, F.regular33, F.regular33] at a
  rw [void, card_empty, F.regular33, F.regular33] at b
  have : 0 < (F.D x ∩ F.red y).card :=
    card_pos.mpr ⟨z,mem_inter.mpr ⟨dz, F.symm.mp ry⟩⟩
  have e := F.symm (x := y) (y := x)
  simp only [e] at a
  omega

theorem twelve_sums (hs : F.core.card = 12) :
    (∑ x ∈ F.coreᶜ, F.hitsCore x) = 48 ∧
    (∑ x ∈ F.coreᶜ, F.hitsCore x * F.hitsCore x) = 132 := by
  have h : (∑ x, F.hitsCore x) = 72 := by
    unfold hitsCore
    rw [F.exchange]
    simp [F.regular33, hs]
  have k : (∑ x, F.hitsCore x * F.hitsCore x) = 180 := by
    calc
      _ = ∑ x, ∑ _y ∈ F.red x ∩ F.core, F.hitsCore x := by
        simp only [sum_const, nsmul_eq_mul, Nat.cast_id, hitsCore]
      _ = ∑ y ∈ F.core, ∑ x ∈ F.red y, F.hitsCore x := sum_comm' fun x y => by
        simp only [mem_univ, true_and, mem_inter, F.symm (x := x) (y := y)]
      _ = 180 := by
        rw [sum_const_nat (m := 15) (fun y hy => by rw [F.core_second, if_pos hy, hs]), hs]
  rw [← sum_add_sum_compl F.core, sum_const_nat (fun x hx => F.core_hits hx), hs] at h
  rw [← sum_add_sum_compl F.core, sum_const_nat (m := 4) (fun x hx => by
    rw [F.core_hits hx]), hs] at k
  omega

theorem three_zeros (hs : F.core.card = 12) : F.zeros.card = 3 := by
  obtain ⟨h,k⟩ := F.twelve_sums hs
  have nc := card_add_card_compl F.core
  rw [Fintype.card_fin] at nc
  have lo : 0 < F.zeros.card := by
    by_contra! hn
    have q := sum_le_sum (s := F.coreᶜ) (f := fun x => F.hitsCore x * F.hitsCore x + 3)
      (g := fun x => F.hitsCore x * 4) fun x _ => by
        have h0 : F.hitsCore x ≠ 0 := fun hx =>
          (not_lt.mpr hn) (card_pos.mpr ⟨x,F.zero_mem.mpr hx⟩)
        have := F.core_cap x
        interval_cases F.hitsCore x <;> first | decide | contradiction
    rw [sum_add_distrib, ← sum_mul, h, k, sum_const, nsmul_eq_mul, Nat.cast_id] at q
    omega
  obtain ⟨x, hx⟩ := card_pos.mp lo
  have l := card_le_card (F.zero_closed hx)
  rw [card_insert_of_notMem (fun hz => (F.memD.mp hz).1 rfl), F.two_missing] at l
  have q := sum_le_sum (s := F.coreᶜ) (f := fun y =>
      F.hitsCore y * 5 + if y ∈ F.zeros then 6 else 0)
    (g := fun y => F.hitsCore y * F.hitsCore y + 6) fun y _ => by
      have := F.core_cap y
      simp only [F.zero_mem]
      interval_cases F.hitsCore y <;> decide
  have sub : F.zeros ⊆ F.coreᶜ := fun _ hz => mem_compl.mpr (F.zero_out hz)
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, h, k, ← sum_filter, filter_mem_eq_inter,
    inter_eq_right.mpr sub, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    Nat.cast_id, Nat.cast_id] at q
  omega

theorem zero_pair (hs : F.core.card = 12) {x y} (hx : x ∈ F.zeros)
    (hy : y ∈ F.zeros) (ne : y ≠ x) : y ∈ F.D x := by
  have eq := eq_of_subset_of_card_le (F.zero_closed hx) (by
    rw [F.three_zeros hs, card_insert_of_notMem (fun hz => (F.memD.mp hz).1 rfl),
      F.two_missing])
  rw [← eq] at hy
  exact (mem_insert.mp hy).resolve_left ne

theorem cover (hs : F.core.card = 12) {x} (hx : x ∉ F.core) (nz : x ∉ F.zeros) :
    (F.red x ∩ F.zeros).card = 1 := by
  have ub (y) : (F.red y ∩ F.zeros).card ≤ if y ∈ F.core ∪ F.zeros then 0 else 1 := by
    split
    · rename_i h
      by_contra! p
      obtain ⟨z,hz⟩ := card_pos.mp p
      obtain ⟨rz,zz⟩ := mem_inter.mp hz
      rcases mem_union.mp h with sy | zy
      · have : 0 < F.hitsCore z := card_pos.mpr ⟨y, mem_inter.mpr ⟨F.symm.mp rz, sy⟩⟩
        rw [F.zero_mem.mp zz] at this
        omega
      have : 0 < (F.M y).card :=
        card_pos.mpr ⟨z,mem_inter.mpr ⟨rz, F.zero_pair hs zy zz (F.red_ne rz)⟩⟩
      rw [F.m_eq, if_neg (F.zero_out zy)] at this
      omega
    refine card_le_one.mpr fun u hu v hv => ?_
    by_contra ne
    exact F.no_common (F.zero_pair hs (mem_inter.mp hv).2 (mem_inter.mp hu).2 ne)
      (F.symm.mp (mem_inter.mp hv).1) (F.symm.mp (mem_inter.mp hu).1)
  have nx : x ∉ F.core ∪ F.zeros := by simp [hx,nz]
  have h := ub x
  rw [if_neg nx] at h
  by_contra ne
  have lt := sum_lt_sum (s := univ) (f := fun y => (F.red y ∩ F.zeros).card)
    (g := fun y => if y ∈ F.core ∪ F.zeros then 0 else 1) (fun y _ => ub y)
      ⟨x, mem_univ _, by rw [if_neg nx]; omega⟩
  have dis : Disjoint F.core F.zeros := disjoint_left.mpr fun _ hy hz => F.zero_out hz hy
  rw [F.exchange, sum_const_nat (m := 6) (fun y _ => by rw [inter_univ, F.regular33]),
    sum_ite, sum_const, sum_const, filter_mem_eq_inter, univ_inter,
    filter_notMem_eq_sdiff, card_sdiff_of_subset (subset_univ _),
    card_union_of_disjoint dis, F.three_zeros hs, hs] at lt
  norm_num at lt

theorem three_neighbor (hs : F.core.card = 12) {x y} (hx : F.hitsCore x = 3)
    (ry : y ∈ F.red x) (sy : y ∉ F.core) (ny : y ∉ F.zeros) : F.hitsCore y = 3 := by
  have sx : x ∉ F.core := fun h => by have := F.core_hits h; omega
  have nx : x ∉ F.zeros := fun h => by have := F.zero_mem.mp h; omega
  let w (z) := F.hitsCore z + (if z ∈ F.core then 1 else 0) +
    if z ∈ F.zeros then 3 else 0
  have ub (z) : w z ≤ 3 := by
    by_cases hz : z ∈ F.zeros
    · simp [w,hz,F.zero_out hz,F.zero_mem.mp hz]
    by_cases sz : z ∈ F.core
    · simp [w,hz,sz,F.core_hits sz]
    simpa [w,hz,sz] using F.core_cap z
  by_contra ne
  have lt := sum_lt_sum (s := F.red x) (f := w) (g := fun _ => 3)
    (fun z _ => ub z) ⟨y,ry,by simp [w,sy,ny]; have := F.core_cap y; omega⟩
  unfold w at lt
  rw [sum_add_distrib, sum_add_distrib, F.core_second, if_neg sx, hs, sum_boole,
    filter_mem_eq_inter, ← sum_filter, filter_mem_eq_inter, sum_const, sum_const,
    F.cover hs sx nx, F.regular33] at lt
  unfold hitsCore at hx
  norm_num [hx] at lt

/-- In a core of size twelve, all eighteen vertices outside the core and
the three zeros must see three core vertices. This would give 54 incidences
where the core supplies only 48. -/
theorem core_nine : F.core.card ≤ 9 := by
  by_contra! h
  obtain ⟨k,hk⟩ := F.core_congr
  have := F.core_upper
  have hs : F.core.card = 12 := by omega
  have all (x) (hx : x ∈ F.coreᶜ) :
      F.hitsCore x = if x ∈ F.zeros then 0 else 3 := by
    split
    · exact F.zero_mem.mp (by assumption)
    rename_i nx
    have sx := mem_compl.mp hx
    by_contra ne
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (F.red x ∩ F.zeros).card by
      rw [F.cover hs sx nx]; decide)
    have lt := sum_lt_sum (s := F.red x) (f := F.hitsCore) (g := fun _ => 2)
      (fun y ry => by
        have := F.core_cap y
        by_contra! hy
        exact ne (F.three_neighbor hs (by omega : F.hitsCore y = 3) (F.symm.mp ry) sx nx))
      ⟨z,(mem_inter.mp hz).1,by rw [F.zero_mem.mp (mem_inter.mp hz).2]; decide⟩
    rw [F.core_second, if_neg sx, hs, sum_const, F.regular33] at lt
    norm_num at lt
  have eq := (F.twelve_sums hs).1
  have sub : F.zeros ⊆ F.coreᶜ := fun _ hz => mem_compl.mpr (F.zero_out hz)
  rw [sum_congr rfl all, sum_ite, sum_const, sum_const, filter_notMem_eq_sdiff,
    card_sdiff_of_subset sub, F.three_zeros hs, card_compl, hs] at eq
  norm_num at eq

end C4BookGraph

namespace BookSix
open Finset Matrix Unitary

noncomputable section

abbrev V := Fin 33
abbrev Mat := Matrix V V ℝ

def entry (S : V → Finset V) : Mat :=
  Matrix.of fun i j => if j ∈ S i then 1 else 0

def J : Mat := Matrix.of fun _ _ => 1

def c : ℝ := (6 - Real.sqrt 3) / 33

variable (F : C4BookGraph 33 21)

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

theorem squareA : A F * A F = (5 : ℝ) • (1 : Mat) - E F + J := by
  ext i j
  unfold A
  rw [entry_mul _ _ F.symm]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    E, entry, J, Matrix.of_apply, smul_eq_mul, F.memD]
  by_cases ne : i = j
  · simp [ne, F.regular33]
    norm_num
  have p := F.c4 ne
  rw [inter_comm (F.red j), if_neg ne]
  have h : (F.red i ∩ F.red j).card = 0 ∨ (F.red i ∩ F.red j).card = 1 := by omega
  rcases h with h | h <;> norm_num [h, Ne.symm ne]

theorem J_square : J * J = (33 : ℝ) • J := by
  ext i j
  simp [Matrix.mul_apply, J, V]

theorem AJ : A F * J = (6 : ℝ) • J ∧ J * A F = (6 : ℝ) • J :=
  entry_J _ F.symm 6 (fun i => by rw [F.regular33]; norm_num)

theorem JE : J * E F = (2 : ℝ) • J :=
  (entry_J _ F.symD 2 (fun i => by rw [F.two_missing]; norm_num)).2

/-- Translating the constant eigenvector from six to the square root of
three makes the square a scalar matrix minus the adjacency matrix of the missing pairs. -/
theorem squareB : B F * B F = (5 : ℝ) • (1 : Mat) - E F := by
  unfold B
  rw [sub_mul, mul_sub, mul_sub, squareA, Matrix.mul_smul, (AJ F).1,
    Matrix.smul_mul, (AJ F).2, Matrix.smul_mul, Matrix.mul_smul, J_square]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, c]
  linear_combination (J i j / 33) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

theorem hermitian : (B F).IsHermitian := by
  ext i j
  simp only [B, A, entry, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.of_apply,
    J, Matrix.smul_apply, smul_eq_mul, star_trivial]
  rw [if_congr F.symm rfl rfl]

theorem support (i : V) :
    -2 ≤ 5 - (hermitian F).eigenvalues i ^ 2 ∧
      5 - (hermitian F).eigenvalues i ^ 2 ≤ 2 := by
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
    filter_mem_eq_inter, inter_eq_right.mpr sub, F.two_missing, squareB] at hk
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    E, entry, Matrix.of_apply, if_neg dn, sub_zero, abs_le] at hk
  norm_num at hk
  constructor <;> linarith

theorem traceJ : J.trace = 33 := by simp [Matrix.trace, J, V]

theorem traceA : (A F).trace = 0 := by
  simp [Matrix.trace, A, entry, F.loopless]

theorem traceAE : (A F * E F).trace = 2 * F.core.card := by
  have h (x) : (A F * E F) x x = if x ∈ F.core then 2 else 0 := by
    unfold A E
    rw [entry_mul _ _ F.symD]
    change ((F.M x).card : ℝ) = _
    rw [F.m_eq]
    split <;> norm_num
  simp only [Matrix.trace, Matrix.diag_apply, h, ← sum_filter, filter_mem_eq_inter,
    univ_inter, sum_const, nsmul_eq_mul, mul_comm]

theorem defect_edges (i) :
    ∑ y ∈ F.D i, (F.red y ∩ F.D i).card ≤ if i ∈ F.core then 0 else 2 := by
  split
  · rename_i hi
    have empty (y) (hy : y ∈ F.D i) : F.red y ∩ F.D i = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
      have dz := (mem_inter.mp hz).2
      rw [(F.core_red hi).2] at dz
      exact F.no_common hy (mem_inter.mp dz).1 (mem_inter.mp hz).1
    rw [sum_eq_zero (fun y hy => by rw [empty y hy]; rfl)]
  have b := sum_le_sum (s := F.D i) (f := fun y => (F.red y ∩ F.D i).card)
    (g := fun _ => 1) fun y hy => by
      have sub : F.red y ∩ F.D i ⊆ (F.D i).erase y := fun z hz =>
        mem_erase.mpr ⟨F.red_ne (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩
      have h := card_le_card sub
      rwa [card_erase_of_mem hy, F.two_missing] at h
  simpa [F.two_missing] using b

theorem traceAEE :
    0 ≤ (A F * E F * E F).trace ∧ (A F * E F * E F).trace ≤ 2 * (33 - F.core.card) := by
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
    (g := fun i => if i ∈ F.core then 0 else 2) fun i _ => by
      have := defect_edges F i
      split_ifs at * <;> exact_mod_cast this
  have hs := F.core_nine
  rw [sum_ite, sum_const, sum_const, filter_notMem_eq_sdiff,
    card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h
  simp only [nsmul_eq_mul, mul_zero, zero_add, Nat.cast_sub (by omega : F.core.card ≤ 33),
    Nat.cast_ofNat] at h
  linarith

def moment (X Y : Mat) : ℝ :=
  415 * X.trace + 45 * (X * Y).trace + 7 * (X * Y * Y).trace

theorem moment_bounds :
    -2589 < moment (B F) (E F) ∧ moment (B F) (E F) < -1127 := by
  unfold moment B
  rw [sub_mul, sub_mul, Matrix.smul_mul, JE, Matrix.smul_mul, Matrix.smul_mul, JE]
  simp only [Matrix.trace_sub, Matrix.trace_smul, traceJ, traceA, traceAE, smul_eq_mul, c]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hn := Real.sqrt_nonneg (3 : ℝ)
  have lo : (17 : ℝ)/10 ≤ Real.sqrt 3 := by nlinarith
  have hi : Real.sqrt 3 ≤ 1733/1000 := by nlinarith
  obtain ⟨hl, hu⟩ := traceAEE F
  have hc : (F.core.card : ℝ) ≤ 9 := by exact_mod_cast F.core_nine
  have hz : (0 : ℝ) ≤ F.core.card := Nat.cast_nonneg _
  constructor <;> linarith

def p (x : ℝ) : ℝ :=
  415*x + 45*(x*(5-x^2)) + 7*(x*(5-x^2)*(5-x^2))

theorem sum_p : moment (B F) (E F) = ∑ i, p ((hermitian F).eigenvalues i) := by
  let U := (hermitian F).eigenvectorUnitary
  let φ := conjStarAlgAut ℝ Mat (star U)
  have inv (X : Mat) : (φ X).trace = X.trace := by
    unfold φ
    rw [conjStarAlgAut_star_apply, Matrix.trace_mul_cycle, U.property.2, one_mul]
  have lhs : φ (B F) = Matrix.diagonal (hermitian F).eigenvalues := by
    simpa [φ, U, Function.comp_def] using (hermitian F).conjStarAlgAut_star_eigenvectorUnitary
  have rhs : φ (E F) = Matrix.diagonal (fun i => 5 - (hermitian F).eigenvalues i ^ 2) := by
    have e : E F = (5 : ℝ) • (1 : Mat) - B F * B F := by rw [squareB, sub_sub_cancel]
    rw [e, map_sub, map_smul, map_mul, lhs, map_one, ← Matrix.diagonal_one,
      ← Matrix.diagonal_smul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub]
    simp [pow_two]
  unfold moment p
  rw [← inv (B F), ← inv (B F * E F), ← inv (B F * E F * E F)]
  simp only [map_mul, lhs, rhs, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    sum_add_distrib, mul_sum]

/-- On the two spectral intervals the polynomial has almost constant
absolute value. The bounds follow by completing squares in the variable d. -/
theorem p_square (x : ℝ) (h : -2 ≤ 5 - x^2 ∧ 5 - x^2 ≤ 2) :
    923^2 ≤ p x ^ 2 ∧ p x ^ 2 ≤ 935^2 := by
  let d := 5 - x^2
  have lo : 0 ≤ d + 2 := by unfold d; linarith
  have hi : 0 ≤ 2 - d := by unfold d; linarith
  have e : p x ^ 2 = (5-d) * (415 + 45*d + 7*d^2)^2 := by unfold d p; ring
  rw [e]
  constructor
  · have h₁ := mul_nonneg hi (show 0 ≤ 49*(d+1)^4 + 287*(d+2)*(d+1)^2 +
        1349*(d+1)^2 + 2860*((d+1)-1/10)^2 + 702/5 by positivity)
    linarith only [h₁]
  have h₂ := mul_nonneg lo (show 0 ≤ 49*(d-1)^4 + 483*(d+2)*(d-1)^2 +
      745*(d-1)^2 + 3072*((d-1)-1/8)^2 + 221 by positivity)
  linarith only [h₂, hi]

theorem sign_count (f : V → ℝ)
    (bounds : ∀ i, 923^2 ≤ f i ^ 2 ∧ f i ^ 2 ≤ 935^2)
    (lo : -2589 < ∑ i, f i) (hi : ∑ i, f i < -1127) : False := by
  let S := univ.filter fun i => 0 ≤ f i
  have lower := sum_le_sum (s := univ) (f := fun i =>
    (if 0 ≤ f i then (1858 : ℝ) else 0) - 935) (g := f) fun i _ => by
      obtain ⟨hl, hu⟩ := bounds i
      split <;> nlinarith
  have upper := sum_le_sum (s := univ) (f := f) (g := fun i =>
    (if 0 ≤ f i then (1858 : ℝ) else 0) - 923) fun i _ => by
      obtain ⟨hl, hu⟩ := bounds i
      split <;> nlinarith
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ] at lower upper
  simp only [nsmul_eq_mul, V, Fintype.card_fin, Nat.cast_ofNat] at lower upper
  have h1 : (15 : ℝ) < S.card := by unfold S; linarith
  have h2 : (S.card : ℝ) < 16 := by unfold S; linarith
  have : 15 < S.card := by exact_mod_cast h1
  have : S.card < 16 := by exact_mod_cast h2
  omega

end
end BookSix

open BookSix in
theorem r_c4_b21_le_33 (F : C4BookGraph 33 21) : False := by
  have h := moment_bounds F
  rw [sum_p] at h
  exact sign_count _ (fun i => p_square _ (support F i)) h.1 h.2

theorem r_c4_b21_window :
    IsLeast {k : ℕ | IsEmpty (C4BookGraph k 21)} 32 ∨
    IsLeast {k : ℕ | IsEmpty (C4BookGraph k 21)} 33 := by
  by_cases h : Nonempty (C4BookGraph 32 21)
  · exact Or.inr (C4BookGraph.least_order h r_c4_b21_le_33)
  exact Or.inl (C4BookGraph.least_order r_c4_b21_ge_32 (fun F => h ⟨F⟩))

namespace C4BookGraph

theorem high46 (G : C4BookGraph 46 33) {x} (hx : x ∉ G.low) : (G.red x).card = 7 := by
  have lo (y) := (G.degree_bound y).2.1 ⟨rfl,rfl⟩
  have hw := G.walks (mem_univ x) (Subset.refl (G.red x))
  simp only [inter_univ, card_univ, Fintype.card_fin] at hw
  have h := sum_le_sum (s := G.red x) (f := fun _ => 7)
    (g := fun y => (G.red y).card + if y ∈ G.low then 1 else 0) fun y _ => by
      have := lo y
      split <;> rename_i h <;> rw [G.mem_low] at h <;> omega
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, sum_add_distrib, sum_boole,
    filter_mem_eq_inter] at h
  have ha := G.at_most_two rfl x
  unfold a at ha
  have := lo x
  rw [G.mem_low] at hx
  omega

theorem profile46 (F : C4BookGraph 46 33) :
    (∀ x, (F.red x).card = 6 ∨ (F.red x).card = 7) ∧
    F.low.card ∈ ({2, 4, 6, 8} : Finset ℕ) ∧
    (∑ x, (F.red x).card) + F.low.card = 322 := by
  have high {x} (hx : x ∉ F.low) := F.high46 hx
  have hf := F.few_low rfl
  obtain ⟨k, hk⟩ := F.even_sum univ
  simp only [inter_univ] at hk
  have part := card_add_card_compl F.low
  rw [Fintype.card_fin] at part
  have hs : (∑ x, (F.red x).card) + F.low.card = 322 := by
    rw [← sum_add_sum_compl F.low, sum_const_nat (fun _ hx => F.mem_low.mp hx),
      sum_const_nat (fun _ hx => high (mem_compl.mp hx))]
    omega
  have pos : F.low.card ≠ 0 := by
    intro hz
    have d (x) := high (x := x) (by rw [card_eq_zero.mp hz]; simp)
    exact r_c4_b32_le_46 ((C4BookGraph.equivalent46.mpr
      ⟨F.red, F.loopless, fun _ _ => F.symm, fun _ _ => F.c4, d⟩).some)
  refine ⟨fun x => or_iff_not_imp_left.mpr (fun h => high (mt F.mem_low.mp h)), ?_, hs⟩
  simp only [mem_insert, mem_singleton]
  omega

variable (G : C4BookGraph 32 21)

def five := univ.filter fun x => (G.red x).card = 5
def nFive (x) := (G.red x ∩ G.five).card

theorem mem_five {x} : x ∈ G.five ↔ (G.red x).card = 5 := by simp [five]

theorem five_adjacent {x y z : Fin 32} (hx : x ∈ G.five) (hy : y ∈ G.five)
    (hne : x ≠ y) (hzx : z ∈ G.red x) (hzy : z ∈ G.red y) : y ∈ G.red x := by
  by_contra h
  have := G.book hne h
  have := G.mem_five.mp hx
  have := G.mem_five.mp hy
  have := card_union_add_card_inter (G.red x) (G.red y)
  have := card_pos.mpr (show (G.red x ∩ G.red y).Nonempty from
    ⟨z, mem_inter.mpr ⟨hzx, hzy⟩⟩)
  omega

theorem two_fives (x : Fin 32) : G.nFive x ≤ 2 := by
  unfold nFive
  by_contra! h
  obtain ⟨y, hy, z, hz, w, hw, hyz, hyw, hzw⟩ := two_lt_card.mp h
  obtain ⟨ry, ly⟩ := mem_inter.mp hy
  obtain ⟨rz, lz⟩ := mem_inter.mp hz
  obtain ⟨rw, lw⟩ := mem_inter.mp hw
  have hxy : x ≠ y := by rintro rfl; exact G.loopless x ry
  exact hzw (card_le_one.mp (G.c4 hxy) z
    (mem_inter.mpr ⟨rz, G.five_adjacent ly lz hyz (G.symm.mp ry) (G.symm.mp rz)⟩) w
    (mem_inter.mpr ⟨rw, G.five_adjacent ly lw hyw (G.symm.mp ry) (G.symm.mp rw)⟩))

theorem six32 {x} (hx : x ∉ G.five) : (G.red x).card = 6 := by
  have lo (y) := (G.degree_bound y).2.2.2 ⟨rfl,rfl⟩
  have hw := G.walks (mem_univ x) (Subset.refl (G.red x))
  simp only [inter_univ, card_univ, Fintype.card_fin] at hw
  have h := sum_le_sum (s := G.red x) (f := fun _ => 6)
    (g := fun y => (G.red y).card + if y ∈ G.five then 1 else 0) fun y _ => by
      have := lo y
      split <;> rename_i h <;> rw [G.mem_five] at h <;> omega
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, sum_add_distrib, sum_boole,
    filter_mem_eq_inter] at h
  have ha := G.two_fives x
  unfold nFive at ha
  have := lo x
  rw [G.mem_five] at hx
  omega

theorem around_five {x} (hx : x ∈ G.five) :
    ∑ y ∈ G.red x, G.nFive y ≤ 5 + G.nFive x := by
  unfold nFive
  rw [G.exchange, ← sum_erase_add _ _ hx, inter_self, G.mem_five.mp hx]
  have h := sum_le_sum (s := G.five.erase x)
    (f := fun z => (G.red z ∩ G.red x).card) (g := fun z => if z ∈ G.red x then 1 else 0)
    fun z hz => by
      obtain ⟨hne, hz⟩ := mem_erase.mp hz
      split
      · exact G.c4 hne
      · rename_i hn
        by_contra! h
        obtain ⟨w, hw⟩ := card_pos.mp h
        exact hn (G.five_adjacent hx hz hne.symm (mem_inter.mp hw).2 (mem_inter.mp hw).1)
  rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_comm] at h
  have := card_le_card (inter_subset_inter (Subset.refl (G.red x)) (erase_subset x G.five))
  omega

theorem five_incidences : ∑ y, G.nFive y = G.five.card * 5 := by
  unfold nFive
  rw [G.exchange]
  simp only [inter_univ]
  exact sum_const_nat fun _ hx => G.mem_five.mp hx

/-- Count ordered pairs of low neighbors, with repetitions, by their center
and then by their first vertex. -/
theorem few_fives : G.five.card ≤ 7 := by
  have hsq : ∑ y, G.nFive y * G.nFive y = ∑ x ∈ G.five, ∑ y ∈ G.red x, G.nFive y := by
    calc
      _ = ∑ y, ∑ _x ∈ G.red y ∩ G.five, G.nFive y := by
        simp only [sum_const, nsmul_eq_mul, Nat.cast_id, nFive]
      _ = _ := sum_comm' fun y x => by
        simp only [mem_univ, true_and, mem_inter, G.symm (x := y) (y := x)]
  have hu := sum_le_sum (s := G.five) (f := fun x => ∑ y ∈ G.red x, G.nFive y)
    (g := fun _ => 7) fun x hx =>
      (G.around_five hx).trans (Nat.add_le_add_left (G.two_fives x) 5)
  have hl := sum_le_sum (s := univ) (f := fun y => G.nFive y * 3)
    (g := fun y => G.nFive y * G.nFive y + 2) fun y _ => by
      have ha := G.two_fives y
      have : G.nFive y = 0 ∨ G.nFive y = 1 ∨ G.nFive y = 2 := by omega
      rcases this with h | h | h <;> simp [h]
  rw [← sum_mul, G.five_incidences, sum_add_distrib, hsq] at hl
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, card_univ, Fintype.card_fin] at hu hl
  by_contra! h
  have he : G.five.card = 8 := by omega
  have full (x) (hx : x ∈ G.five) : G.nFive x = 2 := by
    have e := sum_eq_sum_iff_of_le (s := G.five)
      (f := fun z => ∑ y ∈ G.red z, G.nFive y) (g := fun _ => 7)
      (fun z hz => (G.around_five hz).trans (Nat.add_le_add_left (G.two_fives z) 5))
    have v := e.mp (by rw [sum_const, nsmul_eq_mul, Nat.cast_id]; omega) x hx
    have := G.around_five hx
    have := G.two_fives x
    omega
  let C (x) := insert x (G.red x ∩ G.five)
  have size (x) (hx : x ∈ G.five) : (C x).card = 3 := by
    unfold C
    rw [card_insert_of_notMem (by simp [G.loopless])]
    exact congrArg (· + 1) (full x hx)
  have sub (x) (hx : x ∈ G.five) : C x ⊆ G.five :=
    insert_subset hx inter_subset_right
  have eq {x y} (hx : x ∈ G.five) (hy : y ∈ C x) : C y = C x := by
    have ly := sub x hx hy
    refine eq_of_subset_of_card_le ?_ (by rw [size _ hx, size _ ly])
    rcases mem_insert.mp hy with rfl | hy
    · exact Subset.refl _
    refine insert_subset (mem_insert_of_mem hy) (fun z hz => ?_)
    by_cases ne : x = z
    · simp [C, ne]
    exact mem_insert_of_mem (mem_inter.mpr ⟨G.five_adjacent hx (mem_inter.mp hz).2
      ne (mem_inter.mp hy).1 (G.symm.mp (mem_inter.mp hz).1), (mem_inter.mp hz).2⟩)
  let T := G.five.image C
  have part : T.biUnion id = G.five := by
    ext x
    constructor
    · intro hx
      obtain ⟨s,hs,hx⟩ := mem_biUnion.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
      exact sub y hy hx
    exact fun hx => mem_biUnion.mpr ⟨C x, mem_image_of_mem C hx, mem_insert_self _ _⟩
  have dis : (T : Set (Finset (Fin 32))).PairwiseDisjoint id := by
    intro s hs t ht ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact disjoint_left.mpr fun _ u v => ne ((eq hx u).symm.trans (eq hy v))
  have p := card_biUnion dis
  rw [part, sum_const_nat (m := 3) (fun s hs => by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact size x hx)] at p
  omega

theorem miss32 {x} (hx : x ∉ G.five) : (G.D x).card = 1 + G.nFive x := by
  have h := G.missing_count x
  have e := sum_congr (s₁ := G.red x) (s₂ := G.red x) (f := fun _ => 6)
    (g := fun y => (G.red y).card + if y ∈ G.five then 1 else 0) rfl fun y _ => by
      split
      · rename_i hy; rw [G.mem_five.mp hy]
      · rename_i hy; rw [G.six32 hy]
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, sum_add_distrib, sum_boole,
    filter_mem_eq_inter, G.six32 hx] at e
  rw [G.six32 hx] at h
  unfold nFive
  omega

theorem single_five {x} : (G.M x ∩ G.five).card ≤ 1 := by
  refine card_le_one.mpr fun y hy z hz => ?_
  obtain ⟨my,ly⟩ := mem_inter.mp hy
  obtain ⟨mz,lz⟩ := mem_inter.mp hz
  obtain ⟨ry,dy⟩ := mem_inter.mp my
  have rz := (mem_inter.mp mz).1
  by_contra ne
  exact G.no_common dy rz (G.five_adjacent ly lz ne (G.symm.mp ry) (G.symm.mp rz))

/-- If both edges outside triangles at a vertex of degree six lead to vertices
of degree six, each of its neighbors has a neighbor of degree five. -/
theorem two_mates {x y} (hx : x ∉ G.five) (hm : (G.M x).card = 2)
    (h0 : (G.M x ∩ G.five).card = 0) (ry : y ∈ G.red x) : 1 ≤ G.nFive y := by
  by_contra! hn
  have ly : y ∉ G.five := by
    intro ly
    have hr : 1 ≤ G.nFive y := by
      by_contra! h
      have d := G.splitD x
      have e := G.miss32 hx
      have hh : y ∉ G.M x := fun hy => by
        have := card_pos.mpr (show (G.M x ∩ G.five).Nonempty from
          ⟨y,mem_inter.mpr ⟨hy,ly⟩⟩)
        omega
      have he : G.red x ∩ G.five = {y} := by
        refine eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨ry,ly⟩, ?_⟩
        intro z hz
        by_contra ne
        obtain ⟨rz,lz⟩ := mem_inter.mp hz
        have : 0 < G.nFive y := card_pos.mpr ⟨z,mem_inter.mpr
          ⟨G.five_adjacent ly lz (Ne.symm ne) (G.symm.mp ry) (G.symm.mp rz),lz⟩⟩
        omega
      have q : (G.Q x).card = 0 := by unfold nFive at e; rw [he,card_singleton] at e; omega
      obtain ⟨k,hk⟩ := G.m_parity y
      rw [G.mem_five.mp ly] at hk
      obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (G.M y).card by omega)
      have lw : w ∉ G.five := fun lw => by
        have : 0 < G.nFive y := card_pos.mpr ⟨w,mem_inter.mpr ⟨(mem_inter.mp hw).1,lw⟩⟩
        omega
      have p := G.transport ry hh hw
      rw [card_eq_zero.mp q, empty_inter, card_empty, G.six32 hx, G.six32 lw] at p
      omega
    omega
  have d := G.miss32 ly
  have m := G.splitD y
  obtain ⟨k,hk⟩ := G.m_parity y
  rw [G.six32 ly] at hk
  have ny : x ∉ G.M y := fun h => by have := card_pos.mpr ⟨x,h⟩; omega
  obtain ⟨p,hp⟩ := card_eq_one.mp (show (G.Q y).card = 1 by omega)
  have sub : G.M x ⊆ G.red p ∩ G.red x := by
    intro z hz
    have lz : z ∉ G.five := fun lz => by
      have := card_pos.mpr (show (G.M x ∩ G.five).Nonempty from ⟨z,mem_inter.mpr ⟨hz,lz⟩⟩)
      omega
    have tr := G.transport (G.symm.mp ry) ny hz
    rw [G.six32 ly,G.six32 lz,hp] at tr
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ({p} ∩ G.red z).card by omega)
    rw [mem_inter,mem_singleton] at hu
    exact mem_inter.mpr ⟨G.symm.mp (hu.1 ▸ hu.2), (mem_inter.mp hz).1⟩
  have ne : p ≠ x := by
    have h : p ∈ G.Q y := by rw [hp]; simp
    exact fun e => (mem_sdiff.mp h).2 (e.symm ▸ G.symm.mp ry)
  have := (card_le_card sub).trans (G.c4 ne)
  omega

theorem six_m_count (small : G.five.card ≤ 4) {x} (hx : x ∉ G.five) :
    (G.M x).card = 2 * (G.M x ∩ G.five).card := by
  obtain ⟨k,hk⟩ := G.m_parity x
  rw [G.six32 hx] at hk
  have := G.miss32 hx
  have := G.two_fives x
  have := G.splitD x
  have := G.single_five (x := x)
  have := card_le_card (inter_subset_left (s₁ := G.M x) (s₂ := G.five))
  by_contra ne
  have e : (G.M x).card = 2 := by omega
  have z : (G.M x ∩ G.five).card = 0 := by omega
  have s := sum_le_sum (s := G.red x) (f := fun _ => 1) (g := G.nFive)
    fun _ hy => G.two_mates hx e z hy
  rw [sum_const, G.six32 hx, nsmul_eq_mul, Nat.cast_id] at s
  have h := G.second x G.five
  rw [if_neg hx, if_neg hx] at h
  unfold nFive at s
  omega

theorem degree_sum32 : (∑ x, (G.red x).card) + G.five.card = 192 := by
  have part := card_add_card_compl G.five
  rw [Fintype.card_fin] at part
  rw [← sum_add_sum_compl G.five, sum_const_nat (fun _ hx => G.mem_five.mp hx),
    sum_const_nat (fun _ hx => G.six32 (mem_compl.mp hx))]
  omega

/-- Count the edges outside triangles in both directions. -/
theorem small_fives (small : G.five.card ≤ 4) :
    ∃ k : ℕ, G.five.card + (∑ x ∈ G.five, (G.M x ∩ G.five).card) + 3*k = 192 := by
  obtain ⟨k,hk⟩ := G.triangle_sum
  let w := ∑ x ∈ G.fiveᶜ, (G.M x ∩ G.five).card
  have e : (∑ x ∈ G.five, (G.M x ∩ G.fiveᶜ).card) = w := by
    have count (x) (S : Finset (Fin 32)) :
        (G.M x ∩ S).card = ∑ y ∈ S, if y ∈ G.M x then 1 else 0 := by
      rw [sum_boole, filter_mem_eq_inter, inter_comm, Nat.cast_id]
    unfold w
    simp_rw [count]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => if_congr G.symM rfl rfl
  have low : (∑ x ∈ G.five, (G.M x).card) =
      (∑ x ∈ G.five, (G.M x ∩ G.five).card) + w := by
    rw [← e, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sdiff_eq_inter_compl, add_comm, card_sdiff_add_card_inter]
  have hi : (∑ x ∈ G.fiveᶜ, (G.M x).card) = 2 * w := by
    unfold w
    rw [mul_sum]
    exact sum_congr rfl fun _ hx => G.six_m_count small (mem_compl.mp hx)
  rw [← sum_add_sum_compl G.five (fun x => (G.M x).card), low, hi] at hk
  have := G.degree_sum32
  exact ⟨k+w, by omega⟩

theorem even_M (S : Finset (Fin 32)) :
    ∃ k : ℕ, ∑ y ∈ S, (G.M y ∩ S).card = k + k := by
  let f (x y : Fin 32) : ℕ := if y ∈ G.M x ∧ x < y then 1 else 0
  refine ⟨∑ x ∈ S, ∑ y ∈ S, f x y, ?_⟩
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib, inter_comm, ← filter_mem_eq_inter, ← Nat.cast_id (S.filter fun y => y ∈ G.M x).card,
      ← sum_boole]
  refine sum_congr rfl fun y _ => ?_
  unfold f
  rcases lt_trichotomy x y with h | h | h
  · simp [h, not_lt_of_ge h.le]
  · subst y; simp [M,G.loopless]
  · simp [h, not_lt_of_ge h.le, G.symM (x := y) (z := x)]

end C4BookGraph

namespace SixRegular

abbrev V := Fin 32
abbrev Graph := C4BookGraph 32 21

variable (G : Graph) (h : ∀ x, (G.red x).card = 6)
include h

theorem single (x) : ∃ y, G.D x = {y} := by
  have t := G.missing_count x
  rw [sum_const_nat (fun y _ => h y), h x] at t
  exact card_eq_one.mp (by omega)

noncomputable def p (x) := (single G h x).choose

theorem defect (x) : G.D x = {p G h x} := (single G h x).choose_spec

theorem partner (x) : p G h x ∈ G.D x := by rw [defect G h]; simp

theorem inv (x) : p G h (p G h x) = x := by
  have t := G.symD.mp (partner G h x)
  rw [defect G h, mem_singleton] at t
  exact t.symm

theorem noEdge (x) : p G h x ∉ G.red x := by
  have ht := G.splitD x
  rw [defect G h, card_singleton] at ht
  obtain ⟨k,hk⟩ := G.m_parity x
  rw [h] at hk
  intro r
  have u := card_pos.mpr (show (G.M x).Nonempty from
    ⟨_,mem_inter.mpr ⟨r,partner G h x⟩⟩)
  omega

theorem move (x y) : p G h x ∈ G.red y ↔ x ∈ G.red (p G h y) := by
  have a := G.second x (G.red y)
  have b := G.second y (G.red x)
  rw [G.exchange, h, h, defect G h] at a
  rw [h, h, defect G h] at b
  simp only [G.symm (x := y) (y := x)] at a
  have e : ({p G h x} ∩ G.red y).card = ({p G h y} ∩ G.red x).card := by omega
  have pos := congrArg (fun n : ℕ => 0 < n) e
  simpa [card_pos, Finset.Nonempty, G.symm (x := p G h y) (y := x)] using pos

theorem auto (x y) : p G h x ∈ G.red (p G h y) ↔ x ∈ G.red y := by
  rw [move, inv]

theorem common {x y : V} (ne : y ≠ x) (np : y ≠ p G h x) :
    (G.red y ∩ G.red x).card = 1 := by
  have hn : y ∉ G.D x := by rw [defect G h]; simp [np]
  rw [G.memD] at hn
  have := G.c4 ne
  have nz : (G.red y ∩ G.red x).card ≠ 0 := fun h0 => hn ⟨ne,h0⟩
  omega

theorem tri {x y : V} (r : y ∈ G.red x) : (G.red y ∩ G.red x).card = 1 :=
  common G h (G.red_ne r) (fun e => noEdge G h x (e ▸ r))

/-- The two matchings on a neighborhood come from ordinary adjacency and
adjacency to the partner. -/
theorem matchAt {x y : V} (r : y ∈ G.red x) :
    (G.red (p G h y) ∩ G.red x).card = 1 := by
  apply common G h
  · intro e
    have e' := congrArg (p G h) e
    rw [inv] at e'
    exact noEdge G h x (e' ▸ r)
  intro e
  have e' := congrArg (p G h) e
  rw [inv, inv] at e'
  exact G.red_ne r e'

omit h in
theorem unique {x y u v : V} (ne : x ≠ y) (a : u ∈ G.red x) (b : u ∈ G.red y)
    (c : v ∈ G.red x) (d : v ∈ G.red y) : u = v :=
  card_le_one.mp (G.c4 ne) _ (mem_inter.mpr ⟨a,b⟩) _ (mem_inter.mpr ⟨c,d⟩)

theorem triple (x : V) :
    ∃ S ⊆ G.red x, S.card = 3 ∧ ∀ u ∈ S, ∀ v ∈ S, v ∉ G.red u ∧ v ∉ G.red (p G h u) := by
  obtain ⟨a,ra⟩ := card_pos.mp (show 0 < (G.red x).card by rw [h]; decide)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (G.red a ∩ G.red x).card by rw [tri G h ra]; decide)
  obtain ⟨ba,rb⟩ := mem_inter.mp hb
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (G.red (p G h a) ∩ G.red x).card by
    rw [matchAt G h ra]; decide)
  obtain ⟨ca,rc⟩ := mem_inter.mp hc
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (G.red c ∩ G.red x).card by rw [tri G h rc]; decide)
  obtain ⟨dc,rd⟩ := mem_inter.mp hd
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (G.red (p G h b) ∩ G.red x).card by
    rw [matchAt G h rb]; decide)
  obtain ⟨eb,re⟩ := mem_inter.mp he
  have pa {u} (ru : u ∈ G.red x) : p G h u ≠ x := by
    intro e
    exact noEdge G h u (e.symm ▸ G.symm.mp ru)
  have rev {u v} (r : v ∈ G.red (p G h u)) : u ∈ G.red (p G h v) :=
    (move G h u v).mp (G.symm.mp r)
  have cb : c ≠ b := fun e => G.no_common (partner G h a) ba (e ▸ ca)
  have da : d ≠ a := fun e =>
    G.no_common (partner G h a) (G.symm.mp (e ▸ dc : a ∈ G.red c)) ca
  have ea : e ≠ a := fun z => G.no_common (partner G h a) ba (rev (z ▸ eb : a ∈ G.red (p G h b)))
  have db : d ≠ b := by
    intro eq
    have u := unique G (G.red_ne rb) (G.symm.mp ba) ra
      (G.symm.mp (eq ▸ dc : b ∈ G.red c)) rc
    exact noEdge G h a (G.symm.mp (u.symm ▸ ca : a ∈ G.red (p G h a)))
  have ec : e ≠ c := by
    intro eq
    exact G.red_ne ba (unique G (pa rc)
      (rev (eq ▸ eb : c ∈ G.red (p G h b))) rb (rev ca) ra)
  have de : d ≠ e := by
    intro eq
    have r : p G h b ∈ G.red d := G.symm.mp (eq.symm ▸ eb : d ∈ G.red (p G h b))
    have z := unique G (show p G h a ≠ d from fun z =>
      G.no_common (partner G h a) (G.symm.mp ra) (z.symm ▸ G.symm.mp rd))
      ((auto G h b a).mpr ba) r ca (G.symm.mp dc)
    exact G.no_common (partner G h b) (G.symm.mp rb) (z.symm ▸ G.symm.mp rc)
  have ad : d ∉ G.red a := fun r => db (unique G (G.red_ne ra) r rd ba rb)
  have apd : d ∉ G.red (p G h a) := fun r =>
    G.red_ne dc (unique G (pa ra) r rd ca rc)
  have ae : e ∉ G.red a := fun r => noEdge G h b
    (G.symm.mp ((unique G (G.red_ne ra) r re ba rb) ▸ eb : b ∈ G.red (p G h b)))
  have ape : e ∉ G.red (p G h a) := fun r => ec (unique G (pa ra) r re ca rc)
  have ed : e ∉ G.red d := fun r => ec (unique G (G.red_ne rd) r re (G.symm.mp dc) rc)
  have epd : e ∉ G.red (p G h d) := fun r => db (unique G (pa re) (rev r) rd (rev eb) rb)
  refine ⟨{a,d,e}, by simp [insert_subset_iff,ra,rd,re], by simp [Ne.symm da, Ne.symm ea, de], ?_⟩
  have diag (u) : u ∉ G.red (p G h u) := mt G.symm.mp (noEdge G h u)
  have flip {u v} (n : v ∉ G.red (p G h u)) : u ∉ G.red (p G h v) := mt rev n
  intro u hu v hv
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact ⟨G.loopless _, diag _⟩ | exact ⟨by assumption, by assumption⟩ |
      exact ⟨mt G.symm.mp (by assumption), flip (by assumption)⟩

theorem oneAt {x y : V} (ry : y ∈ G.red x ∪ G.red (p G h x)) :
    (G.red y ∩ G.red x).card = 1 ∧ (G.red y ∩ G.red (p G h x)).card = 1 := by
  rcases mem_union.mp ry with r | r
  · exact ⟨tri G h r, common G h (fun e => noEdge G h x (e ▸ r))
      (by rw [inv]; exact G.red_ne r)⟩
  refine ⟨common G h ?_ (G.red_ne r), tri G h r⟩
  intro e
  exact noEdge G h x (G.symm.mp (e ▸ r : x ∈ G.red (p G h x)))

omit h in
theorem spread (B A S : Finset V) (size : B.card = 6) (sa : A.card = 3)
    (ss : S.card = 3) (sub : A ⊆ B)
    (one : ∀ y ∈ S, (G.red y ∩ B).card = 1)
    (bound : ∀ y ∈ B, (G.red y ∩ S).card ≤ 1)
    (avoid : ∀ y ∈ A, ∀ z ∈ S, z ∉ G.red y) :
    ∀ y ∈ B, (G.red y ∩ S).card = if y ∈ A then 0 else 1 := by
  have le (y) (hy : y ∈ B) :
      (G.red y ∩ S).card ≤ if y ∈ A then 0 else 1 := by
    split
    · rename_i ha
      rw [show G.red y ∩ S = ∅ from eq_empty_iff_forall_notMem.mpr fun z hz =>
        avoid y ha z (mem_inter.mp hz).2 (mem_inter.mp hz).1, card_empty]
    exact bound y hy
  apply (sum_eq_sum_iff_of_le le).mp
  rw [G.exchange, sum_const_nat one, sum_ite, sum_const, sum_const,
    filter_notMem_eq_sdiff, card_sdiff_of_subset sub, size, sa, ss]
  simp

/-- A set of six with one neighbor at each vertex of the two neighborhoods,
and with no missing pair inside it. -/
theorem hexad (x : V) :
    ∃ U : Finset V, U.card = 6 ∧ U ⊆ G.red x ∪ G.red (p G h x) ∧
    (∀ y ∈ U, p G h y ∉ U) ∧ (G.red x ∩ U).card = 3 ∧
    (G.red (p G h x) ∩ U).card = 3 ∧
    ∀ y ∈ G.red x ∪ G.red (p G h x), (G.red y ∩ U).card = 1 := by
  obtain ⟨S,sub,ss,avoid⟩ := triple G h x
  let T := S.image (p G h)
  let N := G.red x
  let P := G.red (p G h x)
  have st : T.card = 3 :=
    (card_image_of_injective S (show Function.Injective (p G h) from
      Function.LeftInverse.injective (inv G h))).trans ss
  have tp : T ⊆ P := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact (auto G h y x).mpr (sub hy)
  have dis : Disjoint N P := disjoint_left.mpr fun _ => G.no_common (partner G h x)
  have cap (y) (hy : y ∈ N ∪ P) :
      (G.red y ∩ S).card ≤ 1 ∧ (G.red y ∩ T).card ≤ 1 :=
    ⟨(card_le_card (inter_subset_inter (Subset.refl _) sub)).trans (oneAt G h hy).1.le,
      (card_le_card (inter_subset_inter (Subset.refl _) tp)).trans (oneAt G h hy).2.le⟩
  have same (y) (hy : y ∈ N ∪ P) : (G.red y ∩ S).card = (G.red y ∩ T).card := by
    rcases mem_union.mp hy with hn | hp
    · have a := spread G N S S (h x) ss ss sub
        (fun z hz => (oneAt G h (mem_union_left P (sub hz))).1)
        (fun z hz => (cap z (mem_union_left P hz)).1)
        (fun u hu v hv => (avoid u hu v hv).1) y hn
      have b := spread G N S T (h x) ss st sub
        (fun z hz => (oneAt G h (mem_union_right N (tp hz))).1)
        (fun z hz => (cap z (mem_union_left P hz)).2) (by
          intro u hu v hv
          obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
          exact mt G.symm.mp (avoid w hw u hu).2) y hn
      exact a.trans b.symm
    have a := spread G P T S (h _) st ss tp
      (fun z hz => (oneAt G h (mem_union_left P (sub hz))).2)
      (fun z hz => (cap z (mem_union_right N hz)).1) (by
        intro u hu v hv
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
        exact (avoid w hw v hv).2) y hp
    have b := spread G P T T (h _) st st tp
      (fun z hz => (oneAt G h (mem_union_right N (tp hz))).2)
      (fun z hz => (cap z (mem_union_right N hz)).2) (by
        intro u hu v hv
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
        exact mt (auto G h z w).mp (avoid w hw z hz).1) y hp
    exact a.trans b.symm
  have sp : Disjoint S P := dis.mono_left sub
  have d : Disjoint S (P \ T) := sp.mono_right sdiff_subset
  have sc : (P \ T).card = 3 := by rw [card_sdiff_of_subset tp, st, h]
  refine ⟨S ∪ (P \ T), by rw [card_union_of_disjoint d, ss, sc],
    union_subset_union sub sdiff_subset, ?_, ?_, ?_, ?_⟩
  · intro y hy r
    rcases mem_union.mp hy with s | u
    · rcases mem_union.mp r with a | b
      · exact disjoint_left.mp sp a (tp (mem_image_of_mem _ s))
      exact (mem_sdiff.mp b).2 (mem_image_of_mem _ s)
    obtain ⟨py,nt⟩ := mem_sdiff.mp u
    rcases mem_union.mp r with a | b
    · exact nt (mem_image.mpr ⟨_,a,inv G h y⟩)
    have t : p G h y ∈ N := (move G h y x).mpr py
    exact disjoint_left.mp dis t (mem_sdiff.mp b).1
  · change (N ∩ _).card = _
    rw [inter_union_distrib_left, inter_eq_right.mpr sub,
      disjoint_iff_inter_eq_empty.mp (dis.mono_right (show P \ T ⊆ P from sdiff_subset)),
      union_empty, ss]
  · change (P ∩ _).card = _
    rw [inter_union_distrib_left, disjoint_iff_inter_eq_empty.mp sp.symm,
      inter_eq_right.mpr sdiff_subset, empty_union, sc]
  intro y hy
  have eq : G.red y ∩ (P \ T) = (G.red y ∩ P) \ (G.red y ∩ T) := by
    ext; simp; tauto
  rw [inter_union_distrib_left, card_union_of_disjoint
    (d.mono inter_subset_right inter_subset_right), same y hy, eq,
    card_sdiff_of_subset (inter_subset_inter (Subset.refl _) tp)]
  have l := (cap y hy).2
  have h1 : (G.red y ∩ P).card = 1 := (oneAt G h hy).2
  omega

omit h in
theorem total (S : Finset V) :
    (∑ x, (G.red x ∩ S).card ^ 2) = ∑ y ∈ S, ∑ x ∈ G.red y, (G.red x ∩ S).card := by
  calc
    _ = ∑ x, ∑ _y ∈ G.red x ∩ S, (G.red x ∩ S).card := by
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, sq]
    _ = _ := sum_comm' fun x y => by
      simp only [mem_univ, true_and, mem_inter, G.symm (x := x) (y := y)]

/-- The six vertices of U have at least nine vertices with no neighbor
in U. Each of these has at most two neighbors in that same class.
Taking both classes together gives at least 30 + 36 crossing edges. -/
theorem largeCut : ∃ S : Finset V, 66 ≤ ∑ y ∈ S, (G.red y ∩ Sᶜ).card := by
  let x : V := 0
  let t := p G h x
  let B := G.red x ∪ G.red t
  obtain ⟨U,sz,sub,anti,ux,ut,ub⟩ := hexad G h x
  let d (y) := (G.red y ∩ U).card
  let Z := univ.filter fun y => d y = 0
  have zm (y) : y ∈ Z ↔ d y = 0 := by simp [Z]
  have zne {y} (hy : y ∈ Z) : y ≠ x ∧ y ≠ t := by
    have := (zm y).mp hy
    exact ⟨fun e => by rw [e] at this; unfold d at this; omega,
      fun e => by rw [e] at this; unfold d t at this; omega⟩
  have cap (y) (n : y ≠ x) (m : y ≠ t) : d y ≤ 2 := by
    have le := card_le_card (inter_subset_inter (Subset.refl (G.red y)) sub)
    rw [inter_union_distrib_left] at le
    exact le.trans ((card_union_le _ _).trans (Nat.add_le_add (G.c4 n) (G.c4 m)))
  have count : (∑ y, d y) = 36 := by
    unfold d
    rw [G.exchange]
    simp [h,sz]
  have squares : (∑ y, d y ^ 2) = 66 := by
    unfold d
    rw [total, sum_const_nat (m := 11), sz]
    intro y hy
    have q := G.second y U
    rw [defect G h, disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr
      (anti y hy)), card_empty, if_pos hy, if_pos hy, sz, h] at q
    omega
  have zcard : 9 ≤ Z.card := by
    have e := sum_le_sum (s := univ) (f := fun y => d y ^ 2 + 2)
      (g := fun y => d y * 3 + (if y ∈ Z then 2 else 0) +
        (if y = x then 2 else 0) + if y = t then 2 else 0) fun y _ => by
        have hx : d x = 3 := ux
        have ht : d t = 3 := ut
        by_cases n : y = x
        · rw [n,hx]; split_ifs <;> omega
        by_cases m : y = t
        · rw [m,ht]; split_ifs <;> omega
        have := cap y n m
        simp only [if_neg n,if_neg m,zm]
        interval_cases d y <;> decide
    simp only [sum_add_distrib, squares, ← sum_mul, count, sum_ite_eq', mem_univ, if_true,
      ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, Nat.cast_id,
      card_univ, Fintype.card_fin] at e
    omega
  have zb {y} (hy : y ∈ Z) : y ∉ B := fun hb => by
    have h1 : d y = 1 := ub y hb
    have := (zm y).mp hy
    omega
  have inner (y) (hy : y ∈ Z) : (G.red y ∩ Z).card ≤ 2 := by
    obtain ⟨n,m⟩ := zne hy
    have q := G.second y U
    have nu : y ∉ U := fun hu => zb hy (sub hu)
    have np : p G h y ∉ U := by
      intro hp
      apply zb hy
      rcases mem_union.mp (sub hp) with a | b
      · exact mem_union_right _ ((move G h y x).mp a)
      exact mem_union_left _ ((auto G h y x).mp b)
    rw [defect G h, disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr np),
      card_empty, if_neg nu, if_neg nu, sz] at q
    have e := sum_le_sum (s := G.red y) (f := fun z => d z +
      (if z ∈ Z then 2 else 0) + if z ∈ G.red x then 1 else 0) (g := fun _ => 2)
      fun z rz => by
        by_cases a : z ∈ G.red x
        · have u : d z = 1 := ub _ (mem_union_left _ a)
          simp [zm,a,u]
        have ne : z ≠ x := fun e => zb hy (mem_union_left _ (G.symm.mp (e ▸ rz : x ∈ G.red y)))
        have nt : z ≠ t := fun e => zb hy (mem_union_right _ (G.symm.mp (e ▸ rz : t ∈ G.red y)))
        have := cap z ne nt
        simp only [if_neg a,zm]
        split <;> omega
    rw [sum_add_distrib, sum_add_distrib, sum_boole, filter_mem_eq_inter, common G h n m,
      ← sum_filter, filter_mem_eq_inter, sum_const, sum_const, h, nsmul_eq_mul, nsmul_eq_mul] at e
    simp only [Nat.cast_id,d] at e
    omega
  have dis : Disjoint U Z := disjoint_left.mpr fun _ hu hz => zb hz (sub hu)
  have no (u) (hu : u ∈ U) (z) (hz : z ∈ Z) : u ∉ G.red z := by
    intro ru
    have hp : 0 < d z := card_pos.mpr ⟨u,mem_inter.mpr ⟨ru,hu⟩⟩
    rw [(zm z).mp hz] at hp
    omega
  refine ⟨U ∪ Z, ?_⟩
  rw [sum_union dis]
  have bound (y) : (G.red y ∩ U).card + (G.red y ∩ Z).card +
      (G.red y ∩ (U ∪ Z)ᶜ).card = 6 := by
    rw [← card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right),
      ← inter_union_distrib_left, ← sdiff_eq_inter_compl, add_comm, card_sdiff_add_card_inter, h]
  have a := sum_le_sum (s := U) (f := fun _ => 5) (g := fun y => (G.red y ∩ (U ∪ Z)ᶜ).card)
    fun y hy => by
      have q := bound y
      rw [ub y (sub hy), disjoint_iff_inter_eq_empty.mp (show Disjoint (G.red y) Z from
        disjoint_left.mpr fun z rz hz => no y hy z hz (G.symm.mp rz)),card_empty] at q
      omega
  have b := sum_le_sum (s := Z) (f := fun _ => 4) (g := fun y => (G.red y ∩ (U ∪ Z)ᶜ).card)
    fun y hy => by
      have q := bound y
      have := inner y hy
      have e : (G.red y ∩ U).card = 0 := (zm y).mp hy
      omega
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id,sz] at a b
  exact le_trans (by omega : 66 ≤ 30 + Z.card * 4) (Nat.add_le_add a b)

/-- Each triangle crossing a cut has an internal edge. As each edge
belongs to exactly one triangle, at most two thirds of the edges cross. -/
theorem smallCut (S : Finset V) : (∑ y ∈ S, (G.red y ∩ Sᶜ).card) ≤ 64 := by
  let f (S T : Finset V) :=
    ∑ y ∈ S, ∑ z ∈ G.red y ∩ T, (G.red z ∩ (G.red y ∩ S)).card
  have bound (S T : Finset V) : f S T ≤ ∑ y ∈ S, (G.red y ∩ S).card := by
    refine sum_le_sum fun y _ => ?_
    rw [G.exchange]
    have q := sum_le_sum (s := G.red y ∩ S)
      (f := fun z => (G.red z ∩ (G.red y ∩ T)).card) (g := fun _ => 1)
      fun z hz => (card_le_card (inter_subset_inter (Subset.refl _) inter_subset_left)).trans
        (G.c4 (G.red_ne (mem_inter.mp hz).1))
    simpa using q
  have cross : (∑ y ∈ S, (G.red y ∩ Sᶜ).card) = f S Sᶜ + f Sᶜ S := by
    have flip : f Sᶜ S =
        ∑ y ∈ S, ∑ z ∈ G.red y ∩ Sᶜ, (G.red y ∩ (G.red z ∩ Sᶜ)).card := by
      unfold f
      exact sum_comm' fun z y => by
        simp only [mem_inter, G.symm (x := z) (y := y)]
        tauto
    rw [flip]
    unfold f
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_add_distrib]
    conv_lhs => rw [← mul_one (G.red y ∩ Sᶜ).card]
    symm
    apply sum_const_nat
    intro z hz
    rw [← inter_assoc, ← inter_assoc, inter_comm (G.red y) (G.red z),
      ← sdiff_eq_inter_compl, add_comm, card_sdiff_add_card_inter]
    exact tri G h (mem_inter.mp hz).1
  have total (T : Finset V) :
      (∑ y ∈ T, (G.red y ∩ T).card) + (∑ y ∈ T, (G.red y ∩ Tᶜ).card) = T.card * 6 := by
    rw [← sum_add_distrib]
    apply sum_const_nat
    intro y _
    rw [← sdiff_eq_inter_compl, add_comm, card_sdiff_add_card_inter,h]
  have a := total S
  have b := total Sᶜ
  rw [compl_compl, G.exchange S Sᶜ] at b
  have c := card_add_card_compl S
  rw [Fintype.card_fin] at c
  linarith only [a, b, c, cross, bound S Sᶜ, bound Sᶜ S]

theorem impossible : False := by
  obtain ⟨S,hs⟩ := largeCut G h
  have := smallCut G h S
  omega

end SixRegular

theorem C4BookGraph.profile32 (G : C4BookGraph 32 21) :
    (∀ x, (G.red x).card = 5 ∨ (G.red x).card = 6) ∧
    (G.five.card = 4 ∨ G.five.card = 6) ∧
    (∑ x, (G.red x).card) + G.five.card = 192 ∧
    (G.five.card = 4 → (∑ x ∈ G.five, (G.M x ∩ G.five).card) = 2) := by
  have hf := G.few_fives
  obtain ⟨k,hk⟩ := G.even_sum univ
  simp only [inter_univ] at hk
  have hs := G.degree_sum32
  have cap := sum_le_sum (s := G.five) (f := fun x => (G.M x ∩ G.five).card)
    (g := fun _ => 1) fun _ _ => G.single_five
  rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at cap
  refine ⟨fun x => or_iff_not_imp_left.mpr (fun h => G.six32 (mt G.mem_five.mp h)),
    ?_, hs, ?_⟩
  · have nz : G.five.card ≠ 0 := fun z => SixRegular.impossible G
      (fun x => G.six32 (by rw [card_eq_zero.mp z]; simp))
    by_cases small : G.five.card ≤ 4
    · obtain ⟨_,h⟩ := G.small_fives small
      obtain ⟨_,e⟩ := G.even_M G.five
      omega
    omega
  intro h4
  obtain ⟨_,h⟩ := G.small_fives h4.le
  omega

namespace Order45

abbrev V := Fin 45
abbrev Graph := C4BookGraph 45 32

variable (G : Graph) {i : V} (one : G.low = {i})
include one

theorem deg (x) (hx : x ≠ i) : (G.red x).card = 7 :=
  G.high_degree rfl (by decide) (by simp [one,hx])

theorem sum45 (x) :
    (G.D x).card + 6 * (G.red x).card = 44 + if i ∈ G.red x then 1 else 0 := by
  have h := G.missing_count x
  have e := sum_congr (s₁ := G.red x) (s₂ := G.red x) (f := fun _ => 7)
    (g := fun y => (G.red y).card + if y = i then 1 else 0) rfl fun y _ => by
      split
      · rename_i hy; rw [hy, G.mem_low.mp (by simp [one] : i ∈ G.low)]
      · rename_i hy; rw [deg G one y hy]
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, sum_add_distrib, sum_ite_eq'] at e
  omega

theorem oneMate (x) (hx : x ≠ i) : (G.M x).card = 1 := by
  have a := sum45 G one x
  obtain ⟨k,hk⟩ := G.m_parity x
  have d := deg G one x hx
  have s := G.splitD x
  by_contra ne
  have r : i ∈ G.red x := by split at a <;> first | assumption | omega
  have q : (G.Q x).card = 0 := by rw [if_pos r] at a; omega
  have c : 1 < (G.red x \ G.M x).card := by
    rw [card_sdiff_of_subset (show G.M x ⊆ G.red x from inter_subset_left), d]
    rw [if_pos r] at a
    omega
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((G.red x \ G.M x).erase i).card by
    have := pred_card_le_card_erase (s := G.red x \ G.M x) (a := i)
    omega)
  obtain ⟨ny,hy⟩ := mem_erase.mp hy
  obtain ⟨ry,my⟩ := mem_sdiff.mp hy
  obtain ⟨j,hj⟩ := G.m_parity y
  rw [deg G one y ny] at hj
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (G.M y).card by omega)
  have nz : z ≠ i := fun e => G.no_common (mem_inter.mp hz).2
    (G.symm.mp ry) (G.symm.mp (e.symm ▸ r))
  have b := G.transport ry my hz
  rw [d, deg G one z nz, card_eq_zero.mp q, empty_inter, card_empty] at b
  omega

noncomputable def mate (x : V) : V :=
  if hx : x = i then i else (card_eq_one.mp (oneMate G one x hx)).choose

theorem mate_mem {x} (hx : x ≠ i) : mate G one x ∈ G.M x := by
  rw [mate, dif_neg hx]
  exact singleton_subset_iff.mp
    (card_eq_one.mp (oneMate G one x hx)).choose_spec.ge

/-- All six triangular neighbors of a missed vertex have distinct mates
in the neighborhood of the vertex of degree six. -/
theorem covers {x} (hx : x ∈ G.Q i) :
    (G.red x \ G.M x).image (mate G one) = G.red i := by
  obtain ⟨dx,nx⟩ := mem_sdiff.mp hx
  have hi := (G.memD.mp dx).1
  have n (y) (hy : y ∈ G.red x \ G.M x) : y ≠ i :=
    fun e => nx (G.symm.mp (e ▸ (mem_sdiff.mp hy).1 : i ∈ G.red x))
  have q : G.Q x = {i} := by
    have s := G.splitD x
    have a := sum45 G one x
    rw [if_neg (mt G.symm.mp nx), deg G one x hi] at a
    rw [oneMate G one x hi] at s
    exact eq_of_subset_of_card_le (singleton_subset_iff.mpr
      (show i ∈ G.Q x from mem_sdiff.mpr ⟨G.symD.mp dx,mt G.symm.mp nx⟩))
      (by rw [card_singleton]; omega) |>.symm
  have nz (y) (hy : y ∈ G.red x \ G.M x) : mate G one y ≠ i :=
    fun e => G.no_common dx
      (G.symm.mp (e ▸ (mem_inter.mp (mate_mem G one (n y hy))).1 : i ∈ G.red y))
      (mem_sdiff.mp hy).1
  have inj : Set.InjOn (mate G one) ↑(G.red x \ G.M x) := by
    intro y hy z hz eq
    exact card_le_one.mp (oneMate G one _ (nz y hy)).le y
      (G.symM.mp (mate_mem G one (n y hy))) z
      (eq.symm ▸ G.symM.mp (mate_mem G one (n z hz)))
  refine eq_of_subset_of_card_le ?_ ?_
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    have b := G.transport (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2 (mate_mem G one (n y hy))
    rw [deg G one _ hi, deg G one _ (nz y hy), q] at b
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ({i} ∩ G.red (mate G one y)).card by omega)
    rw [mem_inter,mem_singleton] at hw
    exact G.symm.mp (hw.1 ▸ hw.2)
  rw [card_image_of_injOn inj, card_sdiff_of_subset
    (show G.M x ⊆ G.red x from inter_subset_left), deg G one x hi, oneMate G one x hi,
    G.mem_low.mp (by simp [one] : i ∈ G.low)]

theorem impossible : False := by
  have d := G.mem_low.mp (show i ∈ G.low by simp [one])
  have q := G.splitD i
  have l := sum45 G one i
  have b := card_le_card (show G.M i ⊆ G.red i from inter_subset_left)
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (G.Q i).card by omega)
  have sub : G.red x \ G.M x ⊆ G.red x ∩ G.red y := by
    intro z hz
    have eq := (covers G one hx).trans (covers G one hy).symm
    obtain ⟨w,hw,ew⟩ := mem_image.mp (eq ▸ (mem_image_of_mem (mate G one) hz))
    have n {u v} (hu : u ∈ G.Q i) (hv : v ∈ G.red u \ G.M u) : v ≠ i :=
      fun e => (mem_sdiff.mp hu).2 (G.symm.mp (e ▸ (mem_sdiff.mp hv).1 : i ∈ G.red u))
    have nz : mate G one z ≠ i := G.red_ne (x := i) (by
      rw [← covers G one hx]; exact mem_image_of_mem _ hz)
    have wz := card_le_one.mp (oneMate G one _ nz).le w
      (ew ▸ G.symM.mp (mate_mem G one (n hy hw))) z (G.symM.mp (mate_mem G one (n hx hz)))
    exact mem_inter.mpr ⟨(mem_sdiff.mp hz).1, wz ▸ (mem_sdiff.mp hw).1⟩
  have a := (card_le_card sub).trans (G.c4 ne)
  have xi := (G.memD.mp (mem_sdiff.mp hx).1).1
  rw [card_sdiff_of_subset (show G.M x ⊆ G.red x from inter_subset_left),
    deg G one x xi, oneMate G one x xi] at a
  omega

end Order45

theorem C4BookGraph.fewer45 (G : C4BookGraph 45 32) :
    G.low.card ∈ ({3,5,7,9} : Finset ℕ) := by
  have h := G.profile45.2.1
  simp only [mem_insert, mem_singleton] at h ⊢
  exact h.resolve_left fun he => (card_eq_one.mp he).elim fun _ e => Order45.impossible G e

namespace C4BookGraph

/-- Adjoining a vertex on the lower degree class preserves the exclusion of
quadrilaterals if the old neighborhoods meet that class at most once. -/
theorem complete_regular {N n m d : ℕ} (G : C4BookGraph N n) (L : Finset (Fin N))
    (size : L.card = d) (gap : N + 1 = m + 2*d)
    (degree : ∀ x, (G.red x).card + (if x ∈ L then 1 else 0) = d)
    (thin : ∀ x, (G.red x ∩ L).card ≤ 1) :
    Nonempty (C4BookGraph (N+1) m) := by
  let f : Fin N ↪ Fin (N+1) := ⟨Fin.succ, Fin.succ_injective N⟩
  let R : Fin (N+1) → Finset (Fin (N+1)) := Fin.cases (L.map f) fun x =>
    if x ∈ L then insert 0 ((G.red x).map f) else (G.red x).map f
  have zero (x : Fin N) : 0 ∈ R x.succ ↔ x ∈ L := by
    by_cases h : x ∈ L <;> simp [R,h,mem_map,f]
  have first (x : Fin N) : x.succ ∈ R 0 ↔ x ∈ L := by simp [R,f]
  have old (x y : Fin N) : y.succ ∈ R x.succ ↔ y ∈ G.red x := by
    by_cases h : x ∈ L <;> simp [R,h,f]
  have irr (x) : x ∉ R x := by
    cases x using Fin.cases with
    | zero => simp [R,mem_map,f]
    | succ x => exact mt (old x x).mp (G.loopless x)
  have sym {x y} : y ∈ R x ↔ x ∈ R y := by
    cases x using Fin.cases <;> cases y using Fin.cases <;> simp only [zero,first,old]
    exact G.symm
  have deg (x) : (R x).card = d := by
    cases x using Fin.cases with
    | zero => simpa [R] using size
    | succ x =>
      have e := degree x
      by_cases h : x ∈ L
      · simp only [if_pos h] at e
        simpa [R,h,card_insert_of_notMem,mem_map,f] using e
      simpa [R,h] using (show (G.red x).card = d by rw [if_neg h] at e; omega)
  have cross (x : Fin N) : (R 0 ∩ R x.succ).card ≤ 1 := by
    refine card_le_one.mpr fun u hu v hv => ?_
    cases u using Fin.cases with
    | zero => exact (irr 0 (mem_inter.mp hu).1).elim
    | succ u =>
      cases v using Fin.cases with
      | zero => exact (irr 0 (mem_inter.mp hv).1).elim
      | succ v =>
        simp only [mem_inter, first, old] at hu hv
        exact congrArg Fin.succ (card_le_one.mp (thin x) u (mem_inter.mpr hu.symm) v
          (mem_inter.mpr hv.symm))
  have cap {x y} (ne : x ≠ y) : (R x ∩ R y).card ≤ 1 := by
    cases x using Fin.cases with
    | zero =>
      cases y using Fin.cases with
      | zero => exact (ne rfl).elim
      | succ y => exact cross y
    | succ x =>
      cases y using Fin.cases with
      | zero => rw [inter_comm]; exact cross x
      | succ y =>
        have xy : x ≠ y := fun e => ne (congrArg Fin.succ e)
        by_cases h : 0 ∈ R x.succ ∩ R y.succ
        · simp only [mem_inter,zero] at h
          have only (z) (hz : z ∈ R x.succ ∩ R y.succ) : z = 0 := by
            cases z using Fin.cases with
            | zero => rfl
            | succ z =>
              simp only [mem_inter,old] at hz
              exact (xy (card_le_one.mp (thin z) x (mem_inter.mpr ⟨G.symm.mp hz.1,h.1⟩)
                y (mem_inter.mpr ⟨G.symm.mp hz.2,h.2⟩))).elim
          exact card_le_one.mpr fun u hu v hv => (only u hu).trans (only v hv).symm
        refine card_le_one.mpr fun u hu v hv => ?_
        cases u using Fin.cases with
        | zero => exact (h hu).elim
        | succ u =>
          cases v using Fin.cases with
          | zero => exact (h hv).elim
          | succ v =>
            simp only [mem_inter, old] at hu hv
            exact congrArg Fin.succ (card_le_one.mp (G.c4 xy) u (mem_inter.mpr hu) v
              (mem_inter.mpr hv))
  refine ⟨⟨R,irr,sym,cap,?_⟩⟩
  intro x y ne hn
  apply (pages_iff irr sym ne hn).mpr
  have := cap ne
  have e := card_union_add_card_inter (R x) (R y)
  rw [deg,deg] at e
  omega

theorem six_collision (G : C4BookGraph 32 21) (hs : G.five.card = 6) :
    ∃ x, G.nFive x = 2 := by
  by_contra! h
  have thin (x) : G.nFive x ≤ 1 := by have := G.two_fives x; have := h x; omega
  obtain ⟨F⟩ := G.complete_regular G.five hs (by decide : 32 + 1 = 21 + 2*6)
    (fun x => by
      split
      · rename_i hx; rw [G.mem_five.mp hx]
      · rename_i hx; rw [G.six32 hx]) thin
  exact r_c4_b21_le_33 F

theorem seven_collision (G : C4BookGraph 45 32) (hs : G.low.card = 7) :
    ∃ x, G.a x = 2 := by
  by_contra! h
  have thin (x) : G.a x ≤ 1 := by have := G.at_most_two rfl x; have := h x; omega
  obtain ⟨F⟩ := G.complete_regular G.low hs (by decide : 45 + 1 = 32 + 2*7)
    (fun x => by
      split
      · rename_i hx; rw [G.mem_low.mp hx]
      · rename_i hx; rw [G.high_degree rfl (by decide) hx]) thin
  exact r_c4_b32_le_46 F

end C4BookGraph

#print axioms C4BookGraph.degree_bound
#print axioms C4BookGraph.regular47
#print axioms C4BookGraph.regular33
#print axioms r_c4_b33_le_47
#print axioms r_c4_b33_window
#print axioms Polarity.realizeFive
#print axioms Polarity.witness21
#print axioms r_c4_b21_ge_32
#print axioms C4BookGraph.triangle_sum
#print axioms C4BookGraph.two_missing
#print axioms C4BookGraph.core_iff
#print axioms C4BookGraph.m_eq
#print axioms C4BookGraph.core_congr
#print axioms C4BookGraph.core_red
#print axioms C4BookGraph.core_hits
#print axioms C4BookGraph.core_defect
#print axioms C4BookGraph.core_second
#print axioms C4BookGraph.core_cap
#print axioms C4BookGraph.core_upper
#print axioms C4BookGraph.zero_mem
#print axioms C4BookGraph.zero_out
#print axioms C4BookGraph.zero_closed
#print axioms C4BookGraph.twelve_sums
#print axioms C4BookGraph.three_zeros
#print axioms C4BookGraph.zero_pair
#print axioms C4BookGraph.cover
#print axioms C4BookGraph.three_neighbor
#print axioms C4BookGraph.core_nine
#print axioms BookSix.entry_mul
#print axioms BookSix.row_mul
#print axioms BookSix.entry_J
#print axioms BookSix.squareA
#print axioms BookSix.J_square
#print axioms BookSix.AJ
#print axioms BookSix.JE
#print axioms BookSix.squareB
#print axioms BookSix.hermitian
#print axioms BookSix.support
#print axioms BookSix.traceJ
#print axioms BookSix.traceA
#print axioms BookSix.traceAE
#print axioms BookSix.defect_edges
#print axioms BookSix.traceAEE
#print axioms BookSix.moment_bounds
#print axioms BookSix.sum_p
#print axioms BookSix.p_square
#print axioms BookSix.sign_count
#print axioms r_c4_b21_le_33
#print axioms r_c4_b21_window
#print axioms C4BookGraph.high46
#print axioms C4BookGraph.profile46
#print axioms C4BookGraph.mem_five
#print axioms C4BookGraph.five_adjacent
#print axioms C4BookGraph.two_fives
#print axioms C4BookGraph.six32
#print axioms C4BookGraph.around_five
#print axioms C4BookGraph.five_incidences
#print axioms C4BookGraph.few_fives
#print axioms C4BookGraph.miss32
#print axioms C4BookGraph.single_five
#print axioms C4BookGraph.two_mates
#print axioms C4BookGraph.six_m_count
#print axioms C4BookGraph.degree_sum32
#print axioms C4BookGraph.small_fives
#print axioms C4BookGraph.even_M
#print axioms SixRegular.single
#print axioms SixRegular.defect
#print axioms SixRegular.partner
#print axioms SixRegular.inv
#print axioms SixRegular.noEdge
#print axioms SixRegular.move
#print axioms SixRegular.auto
#print axioms SixRegular.common
#print axioms SixRegular.tri
#print axioms SixRegular.matchAt
#print axioms SixRegular.unique
#print axioms SixRegular.triple
#print axioms SixRegular.oneAt
#print axioms SixRegular.spread
#print axioms SixRegular.hexad
#print axioms SixRegular.total
#print axioms SixRegular.largeCut
#print axioms SixRegular.smallCut
#print axioms SixRegular.impossible
#print axioms C4BookGraph.profile32
#print axioms Order45.deg
#print axioms Order45.sum45
#print axioms Order45.oneMate
#print axioms Order45.mate_mem
#print axioms Order45.covers
#print axioms Order45.impossible
#print axioms C4BookGraph.fewer45
#print axioms C4BookGraph.complete_regular
#print axioms C4BookGraph.six_collision
#print axioms C4BookGraph.seven_collision
