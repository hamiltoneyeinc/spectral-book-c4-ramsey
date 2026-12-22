import UniversalRamsey

open Finset
namespace UniversalCompass.BookGraph

variable {N m n : ℕ}

-- Count both orientations of every pair, with the diagonal removed.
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

private theorem red_pos (hm : Even m) (G : BookGraph N m n) (z : Fin N)
    (hd : Odd (G.deg z)) : 1 ≤ ∑ v, G.A z v * G.E z v := by
  have h := Int.odd_iff.mp (red_odd hm G z hd)
  have hn : 0 ≤ ∑ v, G.A z v * G.E z v := by
    apply sum_nonneg
    intro v _
    rcases G.zero_one z v with e | e <;> simp [e, G.E_nonneg]
  omega

private theorem w_pos (hm : Even m) (G : BookGraph N m n) (z : Fin N)
    (hd : Odd (G.deg z)) : 1 ≤ G.w z := by
  refine (red_pos hm G z hd).trans (sum_le_sum ?_)
  intro v _
  rcases G.zero_one z v with e | e <;> simp [e, G.E_nonneg]

private theorem gap6_constants (G : BookGraph (4*m + 13) m (m + 6)) :
    let p : ℤ := 2*m + 5
    G.bC p = m + 4 ∧ G.aC p = 5 ∧ G.hC p = m + 1 ∧ G.cC p = 3 ∧ G.LC p = -3 := by
  dsimp [cC, LC, aC, hC, bC]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem even_gap6_red_deficit_parity_w_ge_2 (hm : Even m)
    (G : BookGraph (4*m + 13) m (m + 6)) (z : Fin (4*m + 13))
    (hz : G.deg z = 2*(m : ℤ) + 5) : 2 ≤ G.w z := by
  have hp := w_pos hm G z (Int.odd_iff.mpr (by omega))
  have he := Int.even_iff.mp (even_sym G.A G.symm G.loopless)
  change (∑ v, G.deg v) % 2 = 0 at he
  have hr := G.compass_row (2*m + 5) z
  have hx : G.x (2*m + 5) z = 0 := sub_eq_zero.mpr hz
  rw [(gap6_constants G).2.2.2.1, hx, T] at hr
  simp only [x, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_zero, zero_pow (by decide : 2 ≠ 0)] at hr
  have ho := Int.odd_iff.mp ((show Odd (↑(4*m + 13) : ℤ) from Int.odd_iff.mpr (by omega)).mul
    (show Odd (2*(m : ℤ) + 5) from Int.odd_iff.mpr (by omega)))
  omega

theorem even_gap6_three_class_unconditional (hm : Even m)
    (G : BookGraph (4*m + 13) m (m + 6))
    (h3c : ∀ v, G.x (2*m + 5) v = -1 ∨ G.x (2*m + 5) v = 0 ∨ G.x (2*m + 5) v = 1)
    (hlow_ex : ∃ u, G.x (2*m + 5) u = -1) (hhigh_ex : ∃ v, G.x (2*m + 5) v = 1) :
    False :=
  G.even_gap6_three_class_impossible h3c
    (fun z hz => even_gap6_red_deficit_parity_w_ge_2 hm G z (sub_eq_zero.mp hz))
    hlow_ex hhigh_ex

theorem gap5_even_m_W_ge_Q (hm : Even m) (G : BookGraph (4*m + 11) m (m + 5))
    (h3 : ∀ v, G.x (2*m + 4) v ∈ ({-1, 0, 1} : Finset ℤ)) :
    G.W = 2*(4*(m : ℤ) + 11) + G.T (2*m + 4) - 3*G.Q (2*m + 4) ∧
    G.Q (2*m + 4) ≤ G.W := by
  constructor
  · rw [G.compass_global (2*m + 4)]
    unfold cC LC hC aC bC
    push_cast
    ring
  · apply sum_le_sum
    intro v _
    have h := h3 v
    simp only [mem_insert, mem_singleton] at h
    rcases h with e | e | e
    · rw [e, neg_one_sq]
      exact w_pos hm G v (Int.odd_iff.mpr (by unfold x at e; omega))
    · rw [e, zero_pow (by decide : 2 ≠ 0)]
      exact G.w_nonneg v
    · rw [e, one_pow]
      exact w_pos hm G v (Int.odd_iff.mpr (by unfold x at e; omega))

theorem b410_max_deg_ge_11 (G : BookGraph 28 4 10) : ∃ u, 11 ≤ G.deg u := by
  by_contra! h
  have ht : G.T 10 ≤ 0 := sum_nonpos fun v _ => by unfold x; specialize h v; omega
  have hq : 0 ≤ G.Q 10 := sum_nonneg fun v _ => sq_nonneg _
  have hw : 0 ≤ G.W := sum_nonneg fun v _ => G.w_nonneg v
  have hc := G.compass_global 10
  norm_num [cC, LC, aC, hC, bC] at hc
  omega

section TwoClasses

variable (G : BookGraph (4*m + 13) m (m + 6))

local notation "V" => Fin (4*m + 13)
local notation "p" => (2*(m : ℤ) + 5)
local notation "L" => (univ.filter fun v => G.x p v = -1)
local notation "Z" => (univ.filter fun v => G.x p v = 0)

private theorem two_data (h2 : ∀ v, G.x p v = -1 ∨ G.x p v = 0) :
    G.T p = -((L).card : ℤ) ∧ G.Q p = (L).card ∧
    ∀ v, G.S p v = -(∑ i ∈ L, G.A v i) ∧ G.U p v = ∑ i ∈ L, G.A v i ∧
      G.R p v = -(∑ i ∈ L, G.E v i) := by
  have hx (v) : G.x p v = if G.x p v = -1 then (-1 : ℤ) else 0 := by
    rcases h2 v with e | e <;> simp [e]
  have hs (v) : G.x p v ^ 2 = if G.x p v = -1 then (1 : ℤ) else 0 := by
    rcases h2 v with e | e <;> simp [e]
  constructor
  · rw [T, ← sum_boole, ← sum_neg_distrib]
    apply sum_congr rfl
    intro v _
    rcases h2 v with e | e <;> simp [e]
  constructor
  · rw [Q, ← sum_boole]
    exact sum_congr rfl fun v _ => hs v
  intro v
  have aux (f : V → ℤ) : ∑ i, f i * G.x p i = -(∑ i ∈ L, f i) := by
    rw [sum_filter, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    conv_lhs => rw [hx i]
    split <;> simp
  refine ⟨aux _, ?_, aux _⟩
  rw [U, sum_filter]
  apply sum_congr rfl
  intro i _
  rw [hs]
  split <;> simp

private theorem low_normal_comm (i z : V) (hi : G.x p i = -1) (hz : G.x p z = 0) :
    ∑ k, G.A i k * G.E k z = (∑ k, G.E i k * G.A k z) +
      G.S p i - G.S p z + 3*G.A i z - 2 + G.E i z := by
  obtain ⟨hb, ha, hh, _⟩ := gap6_constants G
  have hn : i ≠ z := by rintro rfl; omega
  have h := G.commutator_eq p i z
  rw [sum_sub_distrib, G.A2_eq p, hi, hz, if_neg hn, hb, ha, hh] at h
  linarith only [h]

-- The blocks are restrictions of A and E. The identity term in F(K+I) is E i z.
theorem even_gap6_w15_normal_row_and_commutator
    (h2 : ∀ v, G.x p v = -1 ∨ G.x p v = 0) (t : ℤ) (ha : ((L).card : ℤ) = 2*t + 1) :
    let l := fun v => ∑ i ∈ L, G.A v i
    let g := fun z => l z - t
    let e := fun z => ∑ i ∈ L, G.E z i
    (∀ z ∈ Z, (∑ y ∈ Z, G.A z y * g y) + (∑ i ∈ L, G.A z i * l i) =
      m + 3 + t + (t - 4)*(t + g z) - e z) ∧
    (∀ i ∈ L, ∀ z ∈ Z, (∑ j ∈ L, G.A i j * G.E j z) + (∑ y ∈ Z, G.A i y * G.E y z) =
      (∑ j ∈ L, G.E i j * G.A j z) - l i + 3*G.A i z + g z + (t - 2) +
      ((∑ y ∈ Z, G.E i y * G.A y z) + G.E i z)) ∧
    (∀ i ∈ L, ∀ j ∈ L, (∑ k ∈ L, (G.A i k * G.E k j - G.E i k * G.A k j)) +
      (∑ z ∈ Z, (G.A i z * G.E z j - G.E i z * G.A z j)) = l j - l i) := by
  intro l g e
  have part (f : V → ℤ) : (∑ i ∈ L, f i) + (∑ z ∈ Z, f z) = ∑ v, f v := by
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    rcases h2 v with h | h <;> simp [h]
  obtain ⟨ht, hq, hv⟩ := two_data G h2
  have hs (i) : G.S p i = -l i := (hv i).1
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hx := (mem_filter.mp hz).2
    have hd : G.deg z = p := sub_eq_zero.mp hx
    have hd' := part (G.A z)
    change l z + _ = G.deg z at hd'
    rw [hd] at hd'
    have h := G.A2x_identity p z
    obtain ⟨hb, hac, _⟩ := gap6_constants G
    rw [hx, ht, hq, ha, hb, hac, (hv z).2.1, (hv z).2.2, ← part] at h
    change _ = _ - l z - -e z at h
    simp only [hs, mul_neg, sum_neg_distrib] at h
    simp only [g, mul_sub, sum_sub_distrib, ← sum_mul]
    linear_combination -h - t * hd'
  · intro i hi z hz
    have h := low_normal_comm G i z (mem_filter.mp hi).2 (mem_filter.mp hz).2
    rw [← part, ← part (fun k => G.E i k * G.A k z), hs, hs] at h
    dsimp [g]
    linarith only [h]
  · intro i hi j hj
    have h := G.commutator_eq p i j
    rw [(mem_filter.mp hi).2, (mem_filter.mp hj).2, hs, hs, ← part] at h
    linarith only [h]

end TwoClasses

private theorem sum_one (s : Finset (Fin N)) : ∑ _ ∈ s, (1 : ℤ) = s.card := by simp

private theorem omit_diag (s : Finset (Fin N)) (i : Fin N) (hi : i ∈ s) (f : Fin N → ℤ) :
    (∑ j ∈ s, if i = j then 0 else f j) = (∑ j ∈ s, f j) - f i := by
  rw [← (sum_ite_eq s i f).trans (if_pos hi), ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  split <;> simp

-- Second factorial moment, counting ordered pairs in s by their common rows.
private theorem moment (s rows : Finset (Fin N)) (M : Fin N → Fin N → ℤ)
    (f : Fin N → ℤ) (hf : ∀ z ∈ rows, f z = ∑ i ∈ s, M i z)
    (hb : ∀ i ∈ s, ∀ z ∈ rows, M i z * M i z = M i z) :
    ∑ z ∈ rows, f z * (f z - 1) =
      ∑ i ∈ s, ∑ j ∈ s, if i = j then 0 else ∑ z ∈ rows, M i z * M j z := by
  have row (z) (hz : z ∈ rows) : f z * (f z - 1) =
      ∑ i ∈ s, ∑ j ∈ s, if i = j then 0 else M i z * M j z := by
    conv_lhs => lhs; rw [hf z hz]
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [omit_diag s i hi, mul_sub, mul_one, hf z hz, mul_sum, hb i hi z hz]
  rw [sum_congr rfl row, sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases h : i = j <;> simp [h]

section Singleton

variable (G : BookGraph (4*m + 13) m (m + 6))

local notation "V" => Fin (4*m + 13)
local notation "p" => (2*(m : ℤ) + 5)

-- A normal vertex outside the red neighborhood has at least one red deficit.
-- Its deficit at the low vertex therefore cannot exhaust its row of weight two.
private theorem single_bounds (hm : Even m) (u z : V)
    (hz : G.deg z = p) (hw : G.w z = 2 + 2*G.A u z)
    (f : ℤ) (hf : 0 ≤ f) (hc : ∑ k, G.A u k * G.E k z = f + 4*G.A u z - 2 + G.E u z) :
    (G.E u z = 0 ∨ G.E u z = 1) ∧ f ≥ 2 - 4*G.A u z - G.E u z ∧
    f ≤ 4 - 2*G.A u z - 2*G.E u z := by
  have hpos := G.E_nonneg u z
  have nz : 0 ≤ ∑ k, G.A u k * G.E k z := by
    apply sum_nonneg
    intro k _
    rcases G.zero_one u k with h | h <;> simp [h, G.E_nonneg]
  have sub (a : V) (ha : G.A a u = 0) :
      (∑ k, G.A a k * G.E k z) + G.E u z ≤ G.w z := by
    rw [← (sum_ite_eq univ u (fun k => G.E k z)).trans (if_pos (mem_univ _)),
      ← sum_add_distrib]
    apply sum_le_sum
    intro k _
    rw [G.E_symm z k]
    by_cases h : u = k
    · subst k; simp [ha]
    rcases G.zero_one a k with e | e <;> simp [h, e, G.E_nonneg]
  have ht := sub u (G.loopless u)
  have he : G.E u z ≤ 1 := by
    rcases G.zero_one u z with h | h
    · have h' := sub z ((G.symm z u).trans h)
      have hr := red_pos hm G z (Int.odd_iff.mpr (by omega))
      conv_rhs at hr => arg 2; ext k; rw [G.E_symm z k]
      omega
    · omega
  exact ⟨by omega, by omega, by omega⟩

private theorem single_upper (c b f : ℤ) (hc : c = 0 ∨ c = 1) (hb : b = 0 ∨ b = 1)
    (hl : 2 - 4*c - b ≤ f) (hu : f ≤ 4 - 2*c - 2*b) (hn : 0 ≤ f) :
    f*(f-1) ≤ 5*f - 4*(c*f) - 8 + 8*c + 3*b - 3*(c*b) := by
  rcases hc with rfl | rfl
  · rcases hb with rfl | rfl
    · nlinarith only [mul_nonneg (show 0 ≤ f-2 by omega) (show 0 ≤ 4-f by omega)]
    · nlinarith only [mul_nonneg (show 0 ≤ f-1 by omega) (show 0 ≤ 4-f by omega)]
  · nlinarith only [mul_nonneg hn (show 0 ≤ 2-f by omega)]

private theorem support_bound (u : V) (s : Finset V) (f : V → ℤ) (q : ℤ)
    (hs : (s.card : ℤ) = 4) (hq : ∑ i ∈ s, G.A u i = q) (he : Even q)
    (hf : ∀ i, f i = ∑ j ∈ s, G.A j i)
    (hzero : ∀ i ∈ s, G.A u i = 1 → f i = 0)
    (hbase : q = 0 → ∀ i ∈ s, G.A u i = 0 → f i ≤ 1) :
    (q = 0 ∨ q = 2 ∨ q = 4) ∧ ∀ i ∈ s, f i ≤ 1 - G.A u i := by
  have hn : 0 ≤ ∑ i ∈ s, G.A u i := sum_nonneg fun i _ => by have := G.zero_one u i; omega
  have hle : (∑ i ∈ s, G.A u i) ≤ ∑ _ ∈ s, (1 : ℤ) :=
    sum_le_sum fun i _ => by have := G.zero_one u i; omega
  rw [sum_one] at hle
  have := Int.even_iff.mp he
  refine ⟨by omega, ?_⟩
  intro i hi
  rcases G.zero_one u i with e | e
  · by_cases h : q = 0
    · have := hbase h i hi e
      omega
    have hu : ∑ j ∈ s, G.A j i ≤ ∑ j ∈ s, (1 - G.A u j - if i = j then 1 else 0) := by
      apply sum_le_sum
      intro j hj
      by_cases hij : i = j
      · subst j; simp [G.loopless, e]
      rw [if_neg hij]
      rcases G.zero_one u j with ej | ej
      · have := G.zero_one j i
        omega
      have hh : G.A i j ≤ ∑ k ∈ s, G.A k j :=
        single_le_sum (f := fun k => G.A k j)
          (fun k _ => by have := G.zero_one k j; omega) hi
      rw [← hf, hzero j hj ej, G.symm i j] at hh
      omega
    rw [← hf, sum_sub_distrib, sum_sub_distrib, sum_one, hq, sum_ite_eq, if_pos hi] at hu
    omega
  · rw [e, hzero i hi e]; omega

private theorem support_lower (u : V) (s : Finset V) (f : V → ℤ) (q : ℤ)
    (hs : (s.card : ℤ) = 4) (hq : ∑ i ∈ s, G.A u i = q) (hu : u ∉ s)
    (hf : ∀ i, f i = ∑ j ∈ s, G.A j i)
    (hz : ∀ i ∈ s, G.x p i = 0 ∧ G.E u i = 1 ∧ G.w i = 2 + 2*G.A u i)
    (hle : ∀ i ∈ s, f i ≤ 1 - G.A u i) :
    12*(m : ℤ) + 24 + 3*q ≤ ∑ z, f z * (f z - 1) := by
  rw [moment s univ G.A f (fun z _ => hf z) (fun i _ z _ => G.A_sq i z)]
  have row (i) (hi : i ∈ s) :
      3*(m : ℤ) + 6 + 3*G.A u i ≤
        ∑ j ∈ s, if i = j then 0 else ∑ z, G.A i z * G.A j z := by
    obtain ⟨hx, hb, hw⟩ := hz i hi
    have he : (∑ j ∈ s, G.E i j) + G.E i u ≤ G.w i := by
      rw [add_comm, ← sum_insert hu]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => G.E_nonneg i j
    rw [G.E_symm i u, hb, hw] at he
    have hh := hle i hi
    rw [hf] at hh
    have hrow : (∑ j ∈ s, if i = j then 0 else ∑ z, G.A i z * G.A j z) =
        ∑ j ∈ s, if i = j then 0 else (m + 4 - 5*G.A j i - G.E i j : ℤ) := by
      apply sum_congr rfl
      intro j hj
      split
      · rfl
      next h =>
        simp_rw [G.symm j]
        change G.A2 i j = _
        rw [G.A2_eq p, hx, (hz j hj).1, if_neg h, (gap6_constants G).1,
          (gap6_constants G).2.1]
        ring
    rw [hrow, omit_diag s i hi, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
      sum_const, nsmul_eq_mul, hs, G.loopless, show G.E i i = 0 by simp [E]]
    omega
  have h := sum_le_sum row
  rw [sum_add_distrib, ← mul_sum, hq, sum_const, nsmul_eq_mul, hs] at h
  omega

theorem even_gap6_a1_impossible (hm : Even m) (hm8 : 8 ≤ m)
    (G : BookGraph (4*m + 13) m (m + 6))
    (h2 : ∀ v, G.x p v = -1 ∨ G.x p v = 0)
    (ha1 : (univ.filter fun v => G.x p v = -1).card = 1) : False := by
  obtain ⟨u, hlu⟩ := card_eq_one.mp ha1
  have xu : G.x p u = -1 := (mem_filter.mp (hlu ▸ mem_singleton_self u :
    u ∈ univ.filter fun v => G.x p v = -1)).2
  let Z := univ.erase u
  have xz (z) (hz : z ∈ Z) : G.x p z = 0 := by
    rcases h2 z with h | h
    · have he : z ∈ univ.filter (fun v => G.x p v = -1) := mem_filter.mpr ⟨mem_univ z, h⟩
      rw [hlu, mem_singleton] at he
      exact ((mem_erase.mp hz).1 he).elim
    · exact h
  obtain ⟨ht, _, hv⟩ := two_data G h2
  rw [hlu, card_singleton] at ht
  have hS (i) : G.S p i = -G.A u i := by
    rw [(hv i).1, hlu, sum_singleton, G.symm]
  have hw (i) : G.w i = 3 + -↑(1 : ℕ) + -3 * G.x p i - G.x p i ^ 2 - 2 * -G.A u i := by
    rw [G.compass_row p, (gap6_constants G).2.2.2.1, (gap6_constants G).2.2.2.2, ht, hS]
  have wu := hw u
  norm_num [xu, G.loopless] at wu
  have wz (z) (hz : z ∈ Z) : G.w z = 2 + 2*G.A u z := by
    rw [hw, xz z hz]; ring
  let f := fun z => ∑ k, G.E u k * G.A k z
  have fnn (z) : 0 ≤ f z := by
    apply sum_nonneg
    intro k _
    rcases G.zero_one k z with h | h <;> simp [h, G.E_nonneg]
  have bounds (z) (hz : z ∈ Z) := single_bounds G hm u z (sub_eq_zero.mp (xz z hz))
    (wz z hz) (f z) (fnn z) (by
      rw [low_normal_comm G u z xu (xz z hz), hS, hS, G.loopless]
      unfold f; ring)
  let s := univ.filter fun i => G.E u i = 1
  have eu : G.E u u = 0 := by simp [E]
  have uz : u ∉ s := by simp [s, eu]
  have sz (i) (hi : i ∈ s) : i ∈ Z := mem_erase.mpr ⟨by rintro rfl; contradiction, mem_univ _⟩
  have hb (i) : G.E u i = 0 ∨ G.E u i = 1 := by
    by_cases h : i = u
    · exact .inl (h ▸ eu)
    exact (bounds i (mem_erase.mpr ⟨h, mem_univ _⟩)).1
  have weight (a : V → ℤ) : ∑ i, G.E u i * a i = ∑ i ∈ s, a i := by
    unfold s; rw [sum_filter]
    apply sum_congr rfl
    intro i _
    rcases hb i with h | h <;> simp [h]
  have hf (z) : f z = ∑ j ∈ s, G.A j z := weight _
  have hs : (s.card : ℤ) = 4 := by
    rw [← sum_one, ← weight]
    simpa [w] using wu
  let q := ∑ i ∈ s, G.A u i
  have fq : f u = q := by rw [hf]; simp only [q, G.symm _ u]
  have du : G.deg u = 2*(m : ℤ) + 4 := by unfold x at xu; omega
  have qe : Even q := by
    have he := Int.even_iff.mp (red_parity G u)
    have hq : (∑ i, G.A u i * G.E u i) = q := by
      simp_rw [mul_comm (G.A u _)]
      exact weight _
    have hd := Int.even_iff.mp ((show Even (G.deg u) from Int.even_iff.mpr (by omega)).mul_right
      ((m : ℤ) - 1))
    rw [hq] at he
    exact Int.even_iff.mpr (by omega)
  have hc : (Z.card : ℤ) = 4*m + 12 := by simp [Z, card_erase_of_mem]
  have sumZ (a : V → ℤ) : ∑ z ∈ Z, a z = (∑ z, a z) - a u :=
    eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ u))
  have sc : ∑ z ∈ Z, G.A u z = 2*(m : ℤ) + 4 := by rw [sumZ, G.loopless, sub_zero]; exact du
  have sb : ∑ z ∈ Z, G.E u z = 4 := by rw [sumZ, eu, sub_zero]; exact wu
  have sqb : ∑ z ∈ Z, G.A u z * G.E u z = q := by
    rw [sumZ, eu, mul_zero, sub_zero]
    simp_rw [mul_comm (G.A u _)]
    exact weight _
  have sf : ∑ z ∈ Z, f z = 8*(m : ℤ) + 20 - q := by
    rw [sumZ, fq]
    simp_rw [hf]
    rw [sum_comm]
    have hd (i) (hi : i ∈ s) : ∑ z, G.A i z = p := sub_eq_zero.mp (xz i (sz i hi))
    rw [sum_congr rfl hd, sum_const, nsmul_eq_mul, hs]
    ring
  have scf : ∑ z ∈ Z, G.A u z * f z = 4*(m : ℤ) + 8 - 4*q := by
    rw [sumZ, G.loopless, zero_mul, sub_zero]
    simp_rw [hf, mul_sum]
    rw [sum_comm]
    have row (i) (hi : i ∈ s) : ∑ z, G.A u z * G.A i z = m + 2 - 4*G.A u i := by
      simp_rw [G.symm i]
      change G.A2 u i = _
      rw [G.A2_eq p, xu, xz i (sz i hi), (gap6_constants G).1, (gap6_constants G).2.1,
        if_neg (mem_erase.mp (sz i hi)).1.symm, (mem_filter.mp hi).2]
      ring
    rw [sum_congr rfl row, sum_sub_distrib, sum_const, nsmul_eq_mul, hs, ← mul_sum]
    unfold q; ring
  have upper : ∑ z, f z*(f z-1) ≤ 8*(m : ℤ) + 16 + 8*q + q*(q-1) := by
    have h := sum_le_sum fun z hz => single_upper _ _ _ (G.zero_one u z)
      (bounds z hz).1 (bounds z hz).2.1 (bounds z hz).2.2 (fnn z)
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sf, scf, sc, sb, sqb,
      sum_const, nsmul_eq_mul, hc] at h
    rw [← sum_erase_add _ _ (mem_univ u), fq]
    change (∑ z ∈ Z, _) + _ ≤ _
    linarith only [h]
  have base (hq : q = 0) (i) (hi : i ∈ s) (hci : G.A u i = 0) : f i ≤ 1 := by
    let d := fun z => f z - G.A u z*f z - 2 + 2*G.A u z + G.E u z - G.A u z*G.E u z
    have nn (z) (hz : z ∈ Z) : 0 ≤ d z := by
      have h := (bounds z hz).2.1
      rcases G.zero_one u z with e | e <;> simp [d, e] at h ⊢; omega
    have h := single_le_sum nn (sz i hi)
    have tot : ∑ z ∈ Z, d z = 0 := by
      simp only [d, sum_sub_distrib, sum_add_distrib, ← mul_sum, sf, scf, sc, sb, sqb,
        sum_const, nsmul_eq_mul, hc, hq]
      ring
    rw [tot] at h
    simp [d, hci, (mem_filter.mp hi).2] at h
    omega
  have zero (i) (hi : i ∈ s) (hci : G.A u i = 1) : f i = 0 := by
    have h := (bounds i (sz i hi)).2.2
    rw [hci, (mem_filter.mp hi).2] at h
    have := fnn i
    omega
  obtain ⟨casesQ, bound⟩ := support_bound G u s f q hs rfl qe hf zero base
  have lower := support_lower G u s f q hs rfl uz hf (fun i hi =>
    ⟨xz i (sz i hi), (mem_filter.mp hi).2, wz i (sz i hi)⟩) bound
  rcases casesQ with h | h | h <;> rw [h] at lower upper <;> omega

end Singleton

section Neighborhoods

variable (G : BookGraph N m n)

def redSide (u : Fin N) := univ.filter fun i => G.A u i = 1

def blueSide (u : Fin N) := univ.filter fun i => i ≠ u ∧ G.A u i = 0

def toSet (s : Finset (Fin N)) (i : Fin N) := ∑ k ∈ s, G.A i k

def commonIn (s : Finset (Fin N)) (i j : Fin N) := ∑ k ∈ s, G.A i k * G.A j k

-- For i,j on the red side, neither endpoint occurs in this sum.
def blueIn (s : Finset (Fin N)) (i j : Fin N) := ∑ k ∈ s, (1-G.A i k)*(1-G.A j k)

private theorem side_sum (u : Fin N) (f : Fin N → ℤ) :
    (∑ i ∈ G.redSide u, f i) + (∑ i ∈ G.blueSide u, f i) + f u = ∑ i, f i := by
  unfold redSide blueSide
  rw [sum_filter, sum_filter, ← (sum_ite_eq' univ u f).trans (if_pos (mem_univ _)),
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : i = u
  · subst i; simp [G.loopless]
  rcases G.zero_one u i with e | e <;> simp [h, e]

private theorem red_card (u : Fin N) : ((G.redSide u).card : ℤ) = G.deg u := by
  unfold redSide deg
  rw [← sum_boole]
  apply sum_congr rfl
  intro i _
  rcases G.zero_one u i with e | e <;> simp [e]

private theorem blue_card (u : Fin N) : ((G.blueSide u).card : ℤ) = N - 1 - G.deg u := by
  have h := side_sum G u (fun _ => 1)
  simp only [sum_one, red_card, card_univ, Fintype.card_fin] at h
  omega

private theorem side_deg (u i : Fin N) :
    G.toSet (G.redSide u) i + G.toSet (G.blueSide u) i + G.A u i = G.deg i := by
  rw [G.symm u i]
  exact side_sum G u (G.A i)

private theorem side_common (u i j : Fin N) :
    G.commonIn (G.redSide u) i j + G.commonIn (G.blueSide u) i j + G.A u i * G.A u j =
      G.A2 i j := by
  rw [G.symm u i, G.symm u j]
  unfold commonIn A2
  rw [side_sum]
  exact sum_congr rfl fun k _ => by rw [G.symm j k]

private theorem to_red (u i : Fin N) : G.toSet (G.redSide u) i = G.A2 u i := by
  unfold toSet redSide A2
  rw [sum_filter]
  apply sum_congr rfl
  intro k _
  rw [G.symm k i]
  rcases G.zero_one u k with e | e <;> simp [e]

private theorem blue_expand (s : Finset (Fin N)) (i j : Fin N) :
    G.blueIn s i j = s.card - G.toSet s i - G.toSet s j + G.commonIn s i j := by
  unfold blueIn toSet commonIn
  rw [← sum_one, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

private theorem blue_cap (i j : Fin N) (hne : i ≠ j) (h : G.A i j = 0) :
    G.A2 i j ≤ G.deg i + G.deg j - N + n + 1 := by
  have he := G.E_nonneg i j
  rw [E, if_neg hne, if_neg (by omega)] at he
  omega

private theorem external_min (u z : Fin N) (hz : z ∈ G.blueSide u) :
    N - 1 - G.deg u - n ≤ G.toSet (G.blueSide u) z := by
  obtain ⟨hne, ha⟩ := (mem_filter.mp hz).2
  have h := side_deg G u z
  rw [to_red] at h
  have := blue_cap G u z hne.symm ha
  omega

theorem w17b_config_lp_sound (u : Fin N) (hmax : ∀ v, G.deg v ≤ G.deg u) :
    let r := G.deg u
    let b := (N : ℤ) - 1 - r
    let H := G.redSide u
    let B := G.blueSide u
    (∀ z ∈ B, G.toSet H z ≤ r ∧ G.toSet H z ≤ r - (b - n)) ∧
    (∀ i ∈ H, G.toSet B i ≤ r - 1 - G.toSet H i) ∧
    (∀ i ∈ H, ∀ j ∈ H, G.A i j = 1 →
      G.commonIn B i j ≤ m - 2 - G.commonIn H i j) ∧
    (∀ i ∈ H, ∀ j ∈ H, i ≠ j → G.A i j = 0 →
      G.blueIn B i j ≤ n - 1 - ((r - 2) - G.toSet H i - G.toSet H j + G.commonIn H i j)) := by
  intro r b H B
  have red (i) (hi : i ∈ H) : G.A u i = 1 := (mem_filter.mp hi).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    have d := side_deg G u z
    have e := (mem_filter.mp hz).2.2
    have h := external_min G u z hz
    have h0 : 0 ≤ G.toSet B z :=
      sum_nonneg fun k _ => by have := G.zero_one z k; omega
    specialize hmax z
    unfold r b H B at *
    omega
  · intro i hi
    have := side_deg G u i
    have := red i hi
    specialize hmax i
    unfold H B r
    omega
  · intro i hi j hj h
    have hn : i ≠ j := by rintro rfl; simp [G.loopless] at h
    have hb : G.A2 i j ≤ m - 1 := G.red_book i j hn h
    have hc := side_common G u i j
    rw [red i hi, red j hj] at hc
    unfold H B
    omega
  · intro i hi j hj hn h
    have hc := side_common G u i j
    rw [red i hi, red j hj] at hc
    have di := side_deg G u i
    have dj := side_deg G u j
    rw [red i hi] at di
    rw [red j hj] at dj
    have hb := blue_cap G i j hn h
    unfold H B r
    rw [blue_expand, blue_card]
    omega

end Neighborhoods

-- Sum a symmetric pair bound by charging each endpoint its own term.
private theorem pair_sum (s : Finset (Fin N)) (a : ℤ) (F : Fin N → Fin N → ℤ) :
    (∑ i ∈ s, ∑ j ∈ s, if i = j then 0 else a + F i j + F j i) =
    ∑ i ∈ s, ((s.card - 1 : ℤ)*a + 2*((∑ j ∈ s, F i j) - F i i)) := by
  have row (i) (hi : i ∈ s) :
      (∑ j ∈ s, if i = j then 0 else a + F i j + F j i) =
      (s.card - 1 : ℤ)*a + ((∑ j ∈ s, F i j) - F i i) +
        ((∑ j ∈ s, F j i) - F i i) := by
    rw [omit_diag s i hi, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
    ring
  rw [sum_congr rfl row]
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib]
  rw [sum_comm (f := fun i j => F j i)]
  ring

section Degree

variable (G : BookGraph 28 4 10) (u : Fin 28)
local notation "H" => (G.redSide u)
local notation "B" => (G.blueSide u)
local notation "r" => (G.deg u)
local notation "h" => (G.toSet H)
local notation "e" => (G.toSet B)
local notation "Y" => (fun z => r - h z)

private theorem local_charge (a b d : ℤ) (ha : a ≤ 3) (hb : b ≤ d - 1 - a) :
    2*((d-1)*a + a*(9-a-b)) - a*(a-1) + 6*b ≤ 6*(d-1) + 30 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb),
    mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 10-a by omega)]

private theorem excess_bound (hm : ∀ v, G.deg v ≤ r) :
    ∑ z ∈ B, (Y z - 3)*(Y z - 4) ≤
      r*(r-1)*(17-r) + 30*r + (12-6*r)*(27-r) := by
  obtain ⟨_, de, cr, cb⟩ := w17b_config_lp_sound G u hm
  let F := fun i j => h i + G.A i j * (9 - h i - e i)
  have pair (i) (hi : i ∈ H) (j) (hj : j ∈ H) (hn : i ≠ j) :
      G.blueIn B i j + G.commonIn H i j ≤ 11-r + F i j + F j i := by
    unfold F
    rw [G.symm j i]
    rcases G.zero_one i j with ha | ha
    · have := cb i hi j hj hn ha
      rw [ha]; norm_num at this ⊢; linarith
    · have := cr i hi j hj ha
      rw [ha, blue_expand, blue_card]
      norm_num at this ⊢
      linarith
  have hsum : (∑ i ∈ H, ∑ j ∈ H, if i = j then 0 else G.blueIn B i j) +
      (∑ i ∈ H, ∑ j ∈ H, if i = j then 0 else G.commonIn H i j) ≤
      ∑ i ∈ H, ∑ j ∈ H, if i = j then 0 else 11-r + F i j + F j i := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    split
    · simp
    next hn => exact pair i hi j hj hn
  have toH (z) : h z = ∑ i ∈ H, G.A i z :=
    sum_congr rfl fun i _ => G.symm z i
  have toB (z) (_ : z ∈ B) : Y z = ∑ i ∈ H, (1-G.A i z) := by
    rw [sum_sub_distrib, sum_one, red_card, ← toH]
  have mm := moment H B (fun i z => 1-G.A i z) Y toB (by
    intro i _ z _
    rcases G.zero_one i z with ha | ha <;> simp [ha])
  have mr := moment H H G.A h (fun z _ => toH z) (fun i _ z _ => G.A_sq i z)
  unfold blueIn commonIn at hsum
  rw [← mm, ← mr, pair_sum, red_card] at hsum
  have charge (i) (hi : i ∈ H) :
      (r-1)*(11-r) + 2*((∑ j ∈ H, F i j) - F i i) - h i*(h i-1) + 6*e i ≤
      (r-1)*(17-r) + 30 := by
    have hui : G.A u i = 1 := (mem_filter.mp hi).2
    have hn : u ≠ i := by rintro rfl; simp [G.loopless] at hui
    have ha : h i ≤ 3 := by rw [to_red]; exact G.red_book u i hn hui
    have hf : (∑ j ∈ H, F i j) = r*h i + h i*(9-h i-e i) := by
      unfold F
      rw [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul, red_card]
      rfl
    rw [hf, show F i i = h i by simp [F, G.loopless]]
    linarith only [local_charge _ _ _ ha (de i hi)]
  have he := sum_le_sum charge
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, red_card] at he
  have sy : ∑ z ∈ B, Y z = (27-r)*r - ∑ i ∈ H, e i := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, blue_card]
    simp_rw [toH]
    rw [sum_comm]
    norm_num [toSet]
  have fact (z) : (Y z - 3)*(Y z - 4) = Y z*(Y z-1) - 6*Y z + 12 := by ring
  simp_rw [fact]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sy, sum_const, nsmul_eq_mul, blue_card]
  norm_num
  linarith only [hsum, he]

private theorem excess_nonneg (y : ℤ) : 0 ≤ (y-3)*(y-4) := by
  by_cases hy : y ≤ 3
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  exact mul_nonneg (by omega) (by omega)

private theorem external_pair (z w : Fin 28) (ha : G.A z w = 1) :
    r - 3 ≤ Y z + Y w := by
  have hn : z ≠ w := by rintro rfl; simp [G.loopless] at ha
  have hh : G.commonIn H z w ≤ G.A2 z w := by
    unfold commonIn A2
    simp_rw [G.symm w]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro k _ _
    exact mul_nonneg (by have := G.zero_one z k; omega) (by have := G.zero_one k w; omega)
  have hc : G.A2 z w ≤ 3 := G.red_book z w hn ha
  have hb : 0 ≤ G.blueIn H z w :=
    sum_nonneg fun k _ => mul_nonneg (by have := G.zero_one z k; omega)
      (by have := G.zero_one w k; omega)
  rw [blue_expand, red_card] at hb
  dsimp only
  omega

private theorem excess_at14 (hr : r = 14) :
    30 < ∑ z ∈ B, (Y z - 3)*(Y z - 4) := by
  have bc := blue_card G u
  norm_num [hr] at bc
  have ext (z) (hz : z ∈ B) : 3 ≤ ∑ w ∈ B, G.A z w := by
    have t := external_min G u z hz
    norm_num [hr] at t
    exact t
  by_cases small : ∃ z ∈ B, Y z ≤ 4
  · obtain ⟨z, hz, hy⟩ := small
    have row (w) (_ : w ∈ B) : 12*G.A z w ≤ (Y w-3)*(Y w-4) := by
      rcases G.zero_one z w with h0 | h1
      · rw [h0, mul_zero]; exact excess_nonneg _
      have hzw := external_pair G u z w h1
      have hw : 7 ≤ Y w := by omega
      rw [h1]
      nlinarith only [hw]
    have ht := sum_le_sum row
    rw [← mul_sum] at ht
    have := ext z hz
    omega
  push Not at small
  by_cases mid : ∃ z ∈ B, Y z = 5
  · obtain ⟨z, hz, hy⟩ := mid
    have row (w) (hw : w ∈ B) : 2 + 4*G.A z w ≤ (Y w-3)*(Y w-4) := by
      rcases G.zero_one z w with h0 | h1
      · rw [h0]; nlinarith only [show 5 ≤ Y w by dsimp only; have := small w hw; omega]
      have hzw := external_pair G u z w h1
      rw [h1]
      nlinarith only [show 6 ≤ Y w by omega]
    have ht := sum_le_sum row
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at ht
    have := ext z hz
    omega
  push Not at mid
  have row (w) (hw : w ∈ B) : 6 ≤ (Y w-3)*(Y w-4) := by
    have := small w hw
    have := mid w hw
    nlinarith only [show 6 ≤ Y w by dsimp only; omega]
  have ht := sum_le_sum row
  rw [sum_const, nsmul_eq_mul] at ht
  omega

end Degree

theorem b410_red_max_deg_le_13 (G : BookGraph 28 4 10) (v : Fin 28) : G.deg v ≤ 13 := by
  obtain ⟨u, _, hu⟩ := exists_max_image univ G.deg univ_nonempty
  have hm (i) := hu i (mem_univ i)
  refine (hm v).trans ?_
  have h := excess_bound G u hm
  by_contra! hbig
  by_cases hr : G.deg u = 14
  · have ht := excess_at14 G u hr
    rw [hr] at h ht
    omega
  have hn := sum_nonneg (s := G.blueSide u)
    (fun z _ => excess_nonneg (G.deg u - G.toSet (G.redSide u) z))
  have hd : 1 ≤ G.deg u - 14 := by omega
  have h3 := mul_nonneg (sq_nonneg (G.deg u - 14)) (show 0 ≤ G.deg u - 14 by omega)
  nlinarith only [hd, h3, hn.trans h, sq_nonneg (G.deg u - 14)]

section FourCycle

variable (G : BookGraph 25 m 15)
local notation "V" => Fin 25

private theorem A_nonneg (i j : V) : 0 ≤ G.A i j := by
  have := G.zero_one i j
  omega

private theorem codegree_cap
    (hc4 : ∀ i j k l, i ≠ k → j ≠ l → G.A i j = 1 → G.A j k = 1 →
      G.A k l = 1 → G.A l i = 1 → False) (i k : V) (hik : i ≠ k) : G.A2 i k ≤ 1 := by
  by_cases h : ∃ j, G.A i j = 1 ∧ G.A j k = 1
  · obtain ⟨j, a, b⟩ := h
    unfold A2
    rw [sum_eq_single_of_mem j (mem_univ _), a, b, mul_one]
    intro l _ hl
    have := hc4 i j k l hik hl.symm a b
    rw [G.symm l k, G.symm i l]
    rcases G.zero_one k l with c | c <;> rcases G.zero_one l i with d | d <;>
      simp [c, d] at *
  · unfold A2
    rw [sum_eq_zero]
    · omega
    intro j _
    rcases G.zero_one i j with a | a <;> rcases G.zero_one j k with b | b <;>
      simp [a, b]
    exact (h ⟨j, a, b⟩).elim

-- At most one non-returning walk of length two per other vertex.
private theorem walk_cap (cap : ∀ i j, i ≠ j → G.A2 i j ≤ 1) (u : V) :
    ∑ v, G.A u v * (G.deg v - 1) ≤ 24 := by
  have bound (j) (_ : j ∈ univ) :
      G.A2 u j ≤ 1 + if u = j then G.deg u - 1 else 0 := by
    split
    next h => subst j; rw [G.A2_diag]; omega
    next h => have := cap u j h; omega
  have h := sum_le_sum bound
  rw [sum_add_distrib, sum_one, sum_ite_eq_of_mem _ _ _ (mem_univ _), card_univ,
    Fintype.card_fin] at h
  have hs : ∑ j, G.A2 u j = ∑ v, G.A u v * G.deg v := by
    unfold A2 deg
    simp_rw [mul_sum]
    rw [sum_comm]
  rw [hs] at h
  simp only [mul_sub, mul_one, sum_sub_distrib]
  change _ - G.deg u ≤ 24
  omega

private theorem walk_floor (cap : ∀ i j, i ≠ j → G.A2 i j ≤ 1) (u : V) :
    4 ≤ G.deg u := by
  by_contra! h
  have bc := blue_card G u
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (G.blueSide u).card by omega)
  have ext (v) (hv : v ∈ G.blueSide u) : 6 ≤ G.toSet (G.blueSide u) v := by
    have := external_min G u v hv
    omega
  have hd (v) (hv : v ∈ G.blueSide u) : 6 ≤ G.deg v :=
    (ext v hv).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun i _ _ => A_nonneg G v i)
  have ht : (∑ v ∈ G.blueSide u, G.A z v * (G.deg v - 1)) ≤ 24 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_) (walk_cap G cap z)
    intro v _ _
    rcases G.zero_one z v with e | e
    · simp [e]
    have hn : G.A v z ≤ G.deg v := single_le_sum (f := G.A v)
      (fun i _ => A_nonneg G v i) (mem_univ z)
    rw [G.symm v z, e] at hn
    rw [e, one_mul]; omega
  have hl : (∑ v ∈ G.blueSide u, G.A z v * 5) ≤ 24 := by
    refine le_trans (sum_le_sum ?_) ht
    exact fun v hv => mul_le_mul_of_nonneg_left (by have := hd v hv; omega) (A_nonneg G z v)
  rw [← sum_mul] at hl
  change G.toSet (G.blueSide u) z * 5 ≤ 24 at hl
  have := ext z hz
  omega

private theorem swap_weight (s t : Finset V) (a : V → ℤ) :
    (∑ z ∈ s, ∑ i ∈ t, G.A z i * a i) = ∑ i ∈ t, G.toSet s i * a i := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  unfold toSet
  rw [sum_mul]
  exact sum_congr rfl fun z _ => by rw [G.symm z i]

variable (u : V)
local notation "H" => (G.redSide u)
local notation "B" => (G.blueSide u)
local notation "t" => (G.toSet H)
local notation "e" => (G.toSet B)

-- With degree four, t z marks the external vertices at distance two.
-- Bound how many marked neighbors an external vertex can have.
private theorem marked_neighbors (cap : ∀ i j, i ≠ j → G.A2 i j ≤ 1)
    (hu : G.deg u = 4) (z) (hz : z ∈ B) :
    (∑ w ∈ B, G.A z w * t w) ≤
      4 - 4*t z + ∑ i ∈ H, G.A z i * (5-G.deg i) := by
  obtain ⟨ne, az⟩ := (mem_filter.mp hz).2
  have ht : t z ≤ 1 := by rw [to_red]; exact cap u z ne.symm
  have nt : 0 ≤ t z := sum_nonneg fun i _ => A_nonneg G z i
  by_cases hz0 : t z = 0
  · have zero (i) (hi : i ∈ H) : G.A z i = 0 := by
      have h : G.A z i ≤ t z := single_le_sum (f := G.A z) (fun j _ => A_nonneg G z j) hi
      have := A_nonneg G z i
      omega
    have hzero : (∑ i ∈ H, G.A z i * (5-G.deg i)) = 0 :=
      sum_eq_zero fun i hi => by rw [zero i hi, zero_mul]
    rw [hzero, hz0, mul_zero, sub_zero, add_zero]
    change (∑ w ∈ B, G.A z w * ∑ i ∈ H, G.A w i) ≤ 4
    simp_rw [mul_sum]
    rw [sum_comm, ← hu, ← red_card G u, ← sum_one]
    apply sum_le_sum
    intro i hi
    have hn : z ≠ i := by rintro rfl; have := (mem_filter.mp hi).2; omega
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun w _ _ => mul_nonneg (A_nonneg G z w) (A_nonneg G w i)) (cap z i hn)
  have hz1 : t z = 1 := by omega
  have ext (w) (hw : w ∈ B) : 5 ≤ e w := by
    have := external_min G u w hw
    omega
  have walk := walk_cap G cap z
  rw [← side_sum G u, G.symm z u, az, zero_mul, add_zero] at walk
  have low (w) (hw : w ∈ B) : G.A z w * 4 + G.A z w * t w ≤ G.A z w * (G.deg w - 1) := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (A_nonneg G z w)
    have := side_deg G u w
    have := ext w hw
    have := A_nonneg G u w
    omega
  have h := sum_le_sum low
  rw [sum_add_distrib, ← sum_mul] at h
  have hh : (∑ i ∈ H, G.A z i * (G.deg i - 1)) + (∑ i ∈ H, G.A z i * (5-G.deg i)) =
      t z * 4 := by
    rw [← sum_add_distrib, toSet, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  change e z * 4 + _ ≤ _ at h
  have := ext z hz
  omega

private theorem four_upper (cap : ∀ i j, i ≠ j → G.A2 i j ≤ 1) (hu : G.deg u = 4) :
    ∑ i ∈ H, e i * (4 + G.deg i) ≤ 80 := by
  have ht := sum_le_sum (marked_neighbors G u cap hu)
  rw [swap_weight, sum_add_distrib, sum_sub_distrib, ← mul_sum, swap_weight, sum_const,
    nsmul_eq_mul, blue_card, hu] at ht
  have he : ∑ z ∈ B, t z = ∑ i ∈ H, e i := by
    simpa only [mul_one, toSet] using swap_weight G B H (fun _ => 1)
  have hl : (∑ z ∈ B, 5*t z) ≤ ∑ z ∈ B, e z*t z := by
    apply sum_le_sum
    intro z hz
    have := external_min G u z hz
    exact mul_le_mul_of_nonneg_right (by omega) (sum_nonneg fun i _ => A_nonneg G z i)
  rw [← mul_sum, he] at hl
  rw [he] at ht
  have iden : (∑ i ∈ H, e i * (4 + G.deg i)) + (∑ i ∈ H, e i * (5-G.deg i)) =
      9 * ∑ i ∈ H, e i := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  omega

-- At most two neighbors can also have degree four. They must be adjacent
-- to one another, and a neighbor has at most one edge inside H.
private theorem four_lower (cap : ∀ i j, i ≠ j → G.A2 i j ≤ 1) (hu : G.deg u = 4) :
    86 ≤ ∑ i ∈ H, e i * (4 + G.deg i) := by
  have hc := (red_card G u).trans hu
  have small (i) (hi : i ∈ H) : t i ≤ 1 := by
    have hui : G.A u i = 1 := (mem_filter.mp hi).2
    have hn : u ≠ i := by rintro rfl; simp [G.loopless] at hui
    rw [to_red]
    exact cap u i hn
  have cost (i) (hi : i ∈ H) :
      16 ≤ e i * (4 + G.deg i) ∧ (G.deg i ≠ 4 → 27 ≤ e i * (4 + G.deg i)) := by
    have h := side_deg G u i
    rw [(mem_filter.mp hi).2] at h
    have := small i hi
    have := walk_floor G cap i
    constructor
    · exact le_trans (show (16 : ℤ) ≤ 2*8 by decide)
        (mul_le_mul (by omega) (by omega) (by omega) (by omega))
    · intro hn
      exact le_trans (show (27 : ℤ) ≤ 3*9 by decide)
        (mul_le_mul (by omega) (by omega) (by omega) (by omega))
  by_cases low : ∃ j ∈ H, G.deg j = 4
  · obtain ⟨j, hj, dj⟩ := low
    have row (i) (hi : i ∈ H) :
        27 - 11*G.A j i - (if j = i then 11 else 0) ≤ e i * (4 + G.deg i) := by
      obtain ⟨weak, strong⟩ := cost i hi
      have := A_nonneg G j i
      split
      · omega
      next hn =>
        rcases G.zero_one j i with a | a
        · have hb := blue_cap G j i hn a
          have hnn : 0 ≤ G.A2 j i :=
            sum_nonneg fun k _ => mul_nonneg (A_nonneg G j k) (A_nonneg G k i)
          exact le_trans (by omega) (strong (by omega))
        · omega
    have hs := sum_le_sum row
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hc, ← mul_sum,
      sum_ite_eq_of_mem _ _ _ hj] at hs
    have ht : (∑ i ∈ H, G.A j i) ≤ 1 := small j hj
    omega
  push Not at low
  have hs := sum_le_sum fun i hi => (cost i hi).2 (low i hi)
  rw [sum_const, nsmul_eq_mul, hc] at hs
  omega

theorem c4_b15_order25_deg_5_or_6
    (hc4 : ∀ i j k l, i ≠ k → j ≠ l → G.A i j = 1 → G.A j k = 1 →
      G.A k l = 1 → G.A l i = 1 → False) :
    ∀ v, 5 ≤ G.deg v ∧ G.deg v ≤ 6 := by
  have cap := codegree_cap G hc4
  have floor (v) : 5 ≤ G.deg v := by
    have := walk_floor G cap v
    by_contra! h
    have hv : G.deg v = 4 := by omega
    have := four_upper G v cap hv
    have := four_lower G v cap hv
    omega
  intro v
  refine ⟨floor v, ?_⟩
  have h : (∑ i, G.A v i * 4) ≤ 24 := by
    refine le_trans (sum_le_sum ?_) (walk_cap G cap v)
    exact fun i _ => mul_le_mul_of_nonneg_left (by have := floor i; omega) (A_nonneg G v i)
  rw [← sum_mul] at h
  change G.deg v * 4 ≤ 24 at h
  omega

end FourCycle

#print axioms b410_max_deg_ge_11
#print axioms b410_red_max_deg_le_13
#print axioms w17b_config_lp_sound
#print axioms even_gap6_red_deficit_parity_w_ge_2
#print axioms even_gap6_three_class_unconditional
#print axioms even_gap6_w15_normal_row_and_commutator
#print axioms even_gap6_a1_impossible
#print axioms gap5_even_m_W_ge_Q
#print axioms c4_b15_order25_deg_5_or_6

end UniversalCompass.BookGraph
