import LeapsInBounds.Statements.BookRamsey
import LeapsInBounds.Proofs.Gap5ClosureEven

open Finset
open scoped Classical

namespace LeapsInBounds.Proofs.Gap5EvenLeapsAdapter

private noncomputable def ofSimpleGraph {N m n : ℕ} (G : SimpleGraph (Fin N))
    (hred : ¬ LeapsInBounds.BookRamsey.HasBook G m)
    (hblue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ n) :
    UniversalCompass.BookGraph N m n where
  A i j := if G.Adj i j then 1 else 0
  symm i j := by simp [G.adj_comm]
  loopless i := by simp
  zero_one i j := by by_cases h : G.Adj i j <;> simp [h]
  red_book i j _ hij := by
    have hadj : G.Adj i j := by by_contra h; simp [h] at hij
    let S : Finset (Fin N) := univ.filter (fun k => G.Adj i k ∧ G.Adj j k)
    have hsum : (∑ k : Fin N, (if G.Adj i k then (1 : ℤ) else 0) * (if G.Adj k j then 1 else 0)) = (S.card : ℤ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, sum_filter]
      apply sum_congr rfl
      intro k _
      by_cases h1 : G.Adj i k <;> by_cases h2 : G.Adj j k
      · simp [h1, h2, G.adj_comm]
      · simp [h1, h2, G.adj_comm]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [hsum]
    by_contra hlt
    have hge : m ≤ S.card := by omega
    obtain ⟨t, htS, htcard⟩ := Finset.exists_subset_card_eq hge
    exact hred ⟨i, j, hadj, t, htcard, fun w hw => (mem_filter.mp (htS hw)).2⟩
  blue_book i j hij h0 := by
    have hnadj : ¬ G.Adj i j := by intro h; simp [h] at h0
    let S : Finset (Fin N) := univ.filter (fun k => k ≠ i ∧ k ≠ j ∧ ¬ G.Adj i k ∧ ¬ G.Adj j k)
    have hsum : (∑ k : Fin N,
        if k ≠ i ∧ k ≠ j ∧ (if G.Adj i k then (1 : ℤ) else 0) = 0 ∧ (if G.Adj k j then (1 : ℤ) else 0) = 0
        then (1 : ℤ) else 0) = (S.card : ℤ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, sum_filter]
      apply sum_congr rfl
      intro k _
      by_cases h1 : G.Adj i k <;> by_cases h2 : G.Adj j k <;> by_cases hki : k = i <;> by_cases hkj : k = j <;>
        simp [h1, h2, hki, hkj, G.adj_comm]
    rw [hsum]
    by_contra hlt
    have hge : n ≤ S.card := by omega
    obtain ⟨t, htS, htcard⟩ := Finset.exists_subset_card_eq hge
    refine hblue ⟨i, j, ⟨hij, hnadj⟩, t, htcard, fun w hw => ?_⟩
    have hm := (mem_filter.mp (htS hw)).2
    exact ⟨⟨Ne.symm hm.1, hm.2.2.1⟩, ⟨Ne.symm hm.2.1, hm.2.2.2⟩⟩

theorem r_b8_b13_le_43 : LeapsInBounds.BookRamsey.UpperBound 8 13 43 := by
  intro G
  by_contra h
  push Not at h
  exact _root_.r_b8_b13_le_43 (ofSimpleGraph G h.1 h.2)

theorem r_b10_b15_le_51 : LeapsInBounds.BookRamsey.UpperBound 10 15 51 := by
  intro G
  by_contra h
  push Not at h
  exact _root_.r_b10_b15_le_51 (ofSimpleGraph G h.1 h.2)

end LeapsInBounds.Proofs.Gap5EvenLeapsAdapter
