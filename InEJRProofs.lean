module

public import Defs
public import CounterData

@[expose] public section

namespace DFPS2504

/-- The two witness committees `W` and `H` are distinct (`1 ∈ H \ W`). -/
theorem commW_ne_commH : commW ≠ commH := by
  intro h
  have h1 : (1 : Fin 26) ∈ commH := by decide
  rw [← h] at h1
  revert h1
  decide

private def candSupp (c : Fin 26) : Finset (Fin 84) :=
  Finset.univ.filter fun v : Fin 84 ↦ leftEnd v ≤ c.val ∧ c.val ≤ rightEnd v

private lemma candSupp_card_le_23 (c : Fin 26) : (candSupp c).card ≤ 23 := by
  revert c
  decide

private def bridgeGroups : Finset (Fin 15) :=
  {1, 3, 4, 5, 6, 8, 9, 10, 11, 13}

private def bridgeVoters : Finset (Fin 84) :=
  Finset.univ.filter fun v : Fin 84 ↦ voterGroup v ∈ bridgeGroups

private lemma bridgeVoters_card : bridgeVoters.card = 10 := by
  decide

private lemma groupBallot_commW_ge_one (g : Fin 15) :
    1 ≤ (groupBallot g ∩ commW).card := by
  revert g
  decide

private lemma groupBallot_commH_ge_one (g : Fin 15) :
    1 ≤ (groupBallot g ∩ commH).card := by
  revert g
  decide

private lemma groupBallot_commW_ge_two (g : Fin 15) (h : 2 ≤ (groupBallot g).card) :
    2 ≤ (groupBallot g ∩ commW).card := by
  revert g h
  decide

private lemma groupBallot_commH_ge_two (g : Fin 15) (h : 2 ≤ (groupBallot g).card) :
    2 ≤ (groupBallot g ∩ commH).card := by
  revert g h
  decide

private lemma groupBallot_commW_bridge_ge_three (g : Fin 15) (hg : g ∈ bridgeGroups) :
    3 ≤ (groupBallot g ∩ commW).card := by
  revert g hg
  decide

private lemma non_bridge_with_card_three_is_heavy (g : Fin 15)
    (hnb : g ∉ bridgeGroups) (hc3 : 3 ≤ (groupBallot g).card) :
    g = 2 ∨ g = 7 ∨ g = 12 := by
  revert g hnb hc3
  decide

private lemma groupBallot_commH_heavy_ge_three (g : Fin 15)
    (hg : g = 2 ∨ g = 7 ∨ g = 12) :
    3 ≤ (groupBallot g ∩ commH).card := by
  revert g hg
  decide

private lemma unique_heavy_group_of_cand (c : Fin 26) :
    ∃ g₀ : Fin 15, (g₀ = 2 ∨ g₀ = 7 ∨ g₀ = 12) ∧
      ∀ g : Fin 15, (g = 2 ∨ g = 7 ∨ g = 12) → c ∈ groupBallot g → g = g₀ := by
  revert c
  decide

private lemma heavy_groupVoters_card (g : Fin 15) (hg : g = 2 ∨ g = 7 ∨ g = 12) :
    (groupVoters g).card = 20 := by
  rcases hg with rfl | rfl | rfl <;> decide

private lemma commonApprovals_sub_ballot {N' : Finset (Fin 84)} {v : Fin 84} (hv : v ∈ N') :
    commonApprovals counterProfile N' ⊆ groupBallot (voterGroup v) := by
  intro c hc
  simp only [commonApprovals, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  rw [← counterProfile_eq_groupBallot v]
  exact hc v hv

private lemma cohesive_card_le_23 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {N' : Finset (Fin 84)}
    (hC : ℓ ≤ (commonApprovals counterProfile N').card) :
    N'.card ≤ 23 := by
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (le_trans hℓ hC))
  simp only [commonApprovals, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_counterProfile_iff] at hc₀
  have hsub : N' ⊆ candSupp c₀ := fun v hv ↦ by
    simp only [candSupp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hc₀ v hv
  exact le_trans (Finset.card_le_card hsub) (candSupp_card_le_23 c₀)

/-- Lemma 2a (`PROOF.md`, Section 4): `W` belongs to `InEJR counterProfile 12`. -/
theorem commW_inEJR : InEJR counterProfile 12 commW := by
  refine ⟨by unfold IsCommittee; decide, fun ℓ hℓ N' ⟨hL, hC⟩ ↦ ?_⟩
  unfold IsLarge at hL
  have hN23 : N'.card ≤ 23 := cohesive_card_le_23 hℓ hC
  have hℓ_cases : ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 := by omega
  have hNne : N'.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := hNne
  rcases hℓ_cases with rfl | rfl | rfl
  · refine ⟨v₀, hv₀, ?_⟩
    rw [counterProfile_eq_groupBallot v₀]
    exact groupBallot_commW_ge_one (voterGroup v₀)
  · refine ⟨v₀, hv₀, ?_⟩
    rw [counterProfile_eq_groupBallot v₀]
    have h2 : 2 ≤ (groupBallot (voterGroup v₀)).card :=
      le_trans hC (Finset.card_le_card (commonApprovals_sub_ballot hv₀))
    exact groupBallot_commW_ge_two (voterGroup v₀) h2
  · by_cases hbr : ∃ v ∈ N', v ∈ bridgeVoters
    · obtain ⟨v, hv, hvb⟩ := hbr
      simp only [bridgeVoters, Finset.mem_filter, Finset.mem_univ, true_and] at hvb
      refine ⟨v, hv, ?_⟩
      rw [counterProfile_eq_groupBallot v]
      exact groupBallot_commW_bridge_ge_three (voterGroup v) hvb
    · exfalso
      push Not at hbr
      obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < (commonApprovals counterProfile N').card)
      obtain ⟨g₀, hg₀_heavy, hg₀_uniq⟩ := unique_heavy_group_of_cand c₀
      have hsub : N' ⊆ groupVoters g₀ := by
        intro v hv
        have hnb_v : voterGroup v ∉ bridgeGroups := by
          intro hmem
          exact hbr v hv (by simp [bridgeVoters, hmem])
        have hc3 : 3 ≤ (groupBallot (voterGroup v)).card :=
          le_trans hC (Finset.card_le_card (commonApprovals_sub_ballot hv))
        have hheavy : voterGroup v = 2 ∨ voterGroup v = 7 ∨ voterGroup v = 12 :=
          non_bridge_with_card_three_is_heavy (voterGroup v) hnb_v hc3
        have hc₀_in : c₀ ∈ groupBallot (voterGroup v) :=
          commonApprovals_sub_ballot hv hc₀
        have heq : voterGroup v = g₀ := hg₀_uniq (voterGroup v) hheavy hc₀_in
        simp [groupVoters, heq]
      have hcard_le : N'.card ≤ 20 := by
        have h1 := Finset.card_le_card hsub
        rw [heavy_groupVoters_card g₀ hg₀_heavy] at h1
        exact h1
      omega

/-- Lemma 2b (`PROOF.md`, Section 4): `H` belongs to `InEJR counterProfile 12`. -/
theorem commH_inEJR : InEJR counterProfile 12 commH := by
  refine ⟨by unfold IsCommittee; decide, fun ℓ hℓ N' ⟨hL, hC⟩ ↦ ?_⟩
  unfold IsLarge at hL
  have hN23 : N'.card ≤ 23 := cohesive_card_le_23 hℓ hC
  have hℓ_cases : ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 := by omega
  have hNne : N'.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := hNne
  rcases hℓ_cases with rfl | rfl | rfl
  · refine ⟨v₀, hv₀, ?_⟩
    rw [counterProfile_eq_groupBallot v₀]
    exact groupBallot_commH_ge_one (voterGroup v₀)
  · refine ⟨v₀, hv₀, ?_⟩
    rw [counterProfile_eq_groupBallot v₀]
    have h2 : 2 ≤ (groupBallot (voterGroup v₀)).card :=
      le_trans hC (Finset.card_le_card (commonApprovals_sub_ballot hv₀))
    exact groupBallot_commH_ge_two (voterGroup v₀) h2
  · have hnot_sub : ¬ (N' ⊆ bridgeVoters) := by
      intro hsub
      have hle : N'.card ≤ bridgeVoters.card := Finset.card_le_card hsub
      rw [bridgeVoters_card] at hle
      omega
    obtain ⟨v, hv, hvnb⟩ := Finset.not_subset.mp hnot_sub
    have hnb_g : voterGroup v ∉ bridgeGroups := by
      intro hmem
      exact hvnb (by simp [bridgeVoters, hmem])
    have hc3 : 3 ≤ (groupBallot (voterGroup v)).card :=
      le_trans hC (Finset.card_le_card (commonApprovals_sub_ballot hv))
    have hheavy : voterGroup v = 2 ∨ voterGroup v = 7 ∨ voterGroup v = 12 :=
      non_bridge_with_card_three_is_heavy (voterGroup v) hnb_g hc3
    refine ⟨v, hv, ?_⟩
    rw [counterProfile_eq_groupBallot v]
    exact groupBallot_commH_heavy_ge_three (voterGroup v) hheavy

end DFPS2504

end
