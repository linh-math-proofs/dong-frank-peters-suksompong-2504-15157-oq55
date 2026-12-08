module

public import Defs
public import CounterData

@[expose] public section

namespace DFPS2504

private def votersOfGroups (gs : Finset (Fin 15)) : Finset (Fin 84) :=
  Finset.univ.filter fun v ↦ voterGroup v ∈ gs

private lemma eq_insert_sdiff_of_sdiff_singleton {α : Type*} [DecidableEq α]
    {W W' : Finset α} {d c : α} (hd : W \ W' = {d}) (hc : W' \ W = {c}) :
    W' = insert c (W \ {d}) := by
  have hd_mem : d ∈ W \ W' := by rw [hd]; exact Finset.mem_singleton_self d
  have hc_mem : c ∈ W' \ W := by rw [hc]; exact Finset.mem_singleton_self c
  rw [Finset.mem_sdiff] at hd_mem hc_mem
  ext x
  simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxW : x ∈ W
    · right
      exact ⟨hxW, fun hxd ↦ hd_mem.2 (hxd ▸ hx)⟩
    · left
      have hxc : x ∈ W' \ W := Finset.mem_sdiff.mpr ⟨hx, hxW⟩
      rwa [hc, Finset.mem_singleton] at hxc
  · rintro (rfl | ⟨hxW, hxd⟩)
    · exact hc_mem.1
    · by_contra hxW'
      have hxs : x ∈ W \ W' := Finset.mem_sdiff.mpr ⟨hxW, hxW'⟩
      rw [hd, Finset.mem_singleton] at hxs
      exact hxd hxs

private lemma violates_ejr_of_groups (U : Finset (Fin 26)) (ℓ : ℕ) (gs : Finset (Fin 15))
    (hℓ : 1 ≤ ℓ)
    (hlarge : ℓ * 84 ≤ 12 * (votersOfGroups gs).card)
    (hcoh : ℓ ≤ (Finset.univ.filter fun x : Fin 26 ↦ ∀ g ∈ gs, x ∈ groupBallot g).card)
    (hbad : ∀ g ∈ gs, (groupBallot g ∩ U).card < ℓ) :
    ¬ SatisfiesEJR counterProfile 12 U := by
  intro hejr
  have hsub : (Finset.univ.filter fun x : Fin 26 ↦ ∀ g ∈ gs, x ∈ groupBallot g) ⊆
      commonApprovals counterProfile (votersOfGroups gs) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, commonApprovals, votersOfGroups] at hx ⊢
    intro v hv
    rw [counterProfile_eq_groupBallot]
    exact hx (voterGroup v) hv
  have hcohesive : IsCohesive counterProfile 12 ℓ (votersOfGroups gs) :=
    ⟨hlarge, le_trans hcoh (Finset.card_le_card hsub)⟩
  obtain ⟨v, hv, hsat⟩ := hejr ℓ hℓ (votersOfGroups gs) hcohesive
  simp only [votersOfGroups, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  rw [counterProfile_eq_groupBallot] at hsat
  exact Nat.not_lt.mpr hsat (hbad (voterGroup v) hv)

private def leftEll (w : Fin 9) : ℕ :=
  match w.val with
  | 0 => 1
  | 1 => 3
  | 2 => 3
  | 3 => 2
  | 4 => 3
  | 5 => 3
  | 6 => 3
  | 7 => 3
  | _ => 2

private def leftGroups (w : Fin 9) : Finset (Fin 15) :=
  match w.val with
  | 0 => {0}
  | 1 => {2, 3}
  | 2 => {1, 2}
  | 3 => {2}
  | 4 => {5, 7}
  | 5 => {5, 6, 7}
  | 6 => {2, 4}
  | 7 => {7, 8}
  | _ => {7}

private def mirrorGroup (g : Fin 15) : Fin 15 :=
  ⟨14 - g.val, by omega⟩

private def witnessGroups (b : Bool) (w : Fin 9) : Finset (Fin 15) :=
  if b then (leftGroups w).image mirrorGroup else leftGroups w

private def leftWitnessIdx (dNat cNat : ℕ) : Fin 9 :=
  if dNat = 0 then 0
  else if dNat = 3 ∨ dNat = 4 then
    if cNat = 1 ∨ cNat = 2 then 1
    else if cNat = 5 ∨ cNat = 6 then 2
    else 3
  else if dNat = 8 then
    if cNat ≤ 7 then 4 else 1
  else if dNat = 9 then
    if cNat ≤ 7 then 5 else 6
  else
    if cNat = 10 ∨ cNat = 11 then 7
    else if cNat = 14 ∨ cNat = 15 then 5
    else 8

private lemma witnessGroups_cohesive (b : Bool) (w : Fin 9) :
    1 ≤ leftEll w ∧
    leftEll w * 84 ≤ 12 * (votersOfGroups (witnessGroups b w)).card ∧
    leftEll w ≤
      (Finset.univ.filter fun x : Fin 26 ↦ ∀ g ∈ witnessGroups b w, x ∈ groupBallot g).card := by
  revert b w
  decide

private lemma swap_neighbor_fails_witness :
    ∀ d ∈ commW, ∀ c : Fin 26, c ∉ commW →
      let b := decide (12 < d.val)
      let w := if b then leftWitnessIdx (25 - d.val) (25 - c.val) else leftWitnessIdx d.val c.val
      ∀ g ∈ witnessGroups b w, (groupBallot g ∩ insert c (commW \ {d})).card < leftEll w := by
  decide

/-- Lemma 3 (`PROOF.md`, Section 5): every single-swap neighbor `W'` of `commW` violates EJR on
`(counterProfile, 12)`. -/
theorem commW_isolated (W' : Finset (Fin 26))
    (hd : (commW \ W').card = 1) (hc : (W' \ commW).card = 1) :
    ¬ InEJR counterProfile 12 W' := by
  rintro ⟨-, hejr⟩
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hd
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hc
  have hd_mem : d ∈ commW \ W' := by rw [hd_eq]; exact Finset.mem_singleton_self d
  have hc_mem : c ∈ W' \ commW := by rw [hc_eq]; exact Finset.mem_singleton_self c
  rw [Finset.mem_sdiff] at hd_mem hc_mem
  have hW'_eq : W' = insert c (commW \ {d}) := eq_insert_sdiff_of_sdiff_singleton hd_eq hc_eq
  rw [hW'_eq] at hejr
  let b := decide (12 < d.val)
  let w := if b then leftWitnessIdx (25 - d.val) (25 - c.val) else leftWitnessIdx d.val c.val
  obtain ⟨h1, h2, h3⟩ := witnessGroups_cohesive b w
  have hbad := swap_neighbor_fails_witness d hd_mem.1 c hc_mem.2
  exact violates_ejr_of_groups (insert c (commW \ {d})) (leftEll w) (witnessGroups b w)
    h1 h2 h3 hbad hejr

/-- Theorem 4 (`PROOF.md`, Section 6): given `commW, commH ∈ InEJR counterProfile 12` with
`commW ≠ commH`, `InEJR counterProfile 12` is not swap-connected. -/
theorem not_swapConnected_of_isolated
    (hW : InEJR counterProfile 12 commW)
    (hH : InEJR counterProfile 12 commH)
    (hne : commW ≠ commH) :
    ¬ IsSwapConnected (InEJR counterProfile 12) := by
  intro hconn
  obtain ⟨t, P, hP0, hPt, hPS, hstep⟩ := hconn commW commH hW hH
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · exact hne (hP0.symm.trans hPt)
  · obtain ⟨hd1, hc1⟩ := hstep 0 htpos
    rw [hP0] at hd1 hc1
    exact commW_isolated (P 1) hd1 hc1 (hPS 1 (by omega))

end DFPS2504

end
