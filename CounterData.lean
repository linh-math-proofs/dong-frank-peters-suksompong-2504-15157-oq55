module

public import Defs

@[expose] public section

namespace DFPS2504

/-- Group index `G_0, ..., G_14` of voter `v : Fin 84` in the `(84, 26, 12)` counterexample profile
(`PROOF.md`, Section 2). -/
def voterGroup (v : Fin 84) : Fin 15 :=
  if v.val < 7 then 0
  else if v.val < 8 then 1
  else if v.val < 28 then 2
  else if v.val < 29 then 3
  else if v.val < 30 then 4
  else if v.val < 31 then 5
  else if v.val < 32 then 6
  else if v.val < 52 then 7
  else if v.val < 53 then 8
  else if v.val < 54 then 9
  else if v.val < 55 then 10
  else if v.val < 56 then 11
  else if v.val < 76 then 12
  else if v.val < 77 then 13
  else 14

/-- Left endpoint `a_g` of the candidate interval approved by voter group `g : Fin 15`. -/
def leftEndGroup (g : Fin 15) : ℕ :=
  match g.val with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 3
  | 4 => 4
  | 5 => 8
  | 6 => 9
  | 7 => 10
  | 8 => 12
  | 9 => 13
  | 10 => 16
  | 11 => 17
  | 12 => 19
  | 13 => 21
  | _ => 25

/-- Right endpoint `b_g` of the candidate interval approved by voter group `g : Fin 15`. -/
def rightEndGroup (g : Fin 15) : ℕ :=
  match g.val with
  | 0 => 0
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | 4 => 9
  | 5 => 12
  | 6 => 13
  | 7 => 15
  | 8 => 16
  | 9 => 17
  | 10 => 21
  | 11 => 22
  | 12 => 24
  | _ => 25

/-- Left endpoint of voter `v`'s approved candidate interval. -/
def leftEnd (v : Fin 84) : ℕ :=
  leftEndGroup (voterGroup v)

/-- Right endpoint of voter `v`'s approved candidate interval. -/
def rightEnd (v : Fin 84) : ℕ :=
  rightEndGroup (voterGroup v)

/-- Ballot `[a_g, b_g] ⊆ Fin 26` shared by all voters in group `g : Fin 15`. -/
def groupBallot (g : Fin 15) : Finset (Fin 26) :=
  Finset.univ.filter fun c ↦ leftEndGroup g ≤ c.val ∧ c.val ≤ rightEndGroup g

/-- The explicit `(n = 84, m = 26)` simultaneous `CI ∩ VI` counterexample profile (`PROOF.md`,
Section 2). -/
def counterProfile : ApprovalProfile 84 26 :=
  fun v ↦ Finset.univ.filter fun c ↦ leftEnd v ≤ c.val ∧ c.val ≤ rightEnd v

theorem counterProfile_eq_groupBallot (v : Fin 84) :
    counterProfile v = groupBallot (voterGroup v) := rfl

theorem mem_counterProfile_iff (v : Fin 84) (c : Fin 26) :
    c ∈ counterProfile v ↔ leftEnd v ≤ c.val ∧ c.val ≤ rightEnd v := by
  simp [counterProfile]

/-- Isolated EJR committee `W` of size `12` (`PROOF.md`, Section 2). -/
def commW : Finset (Fin 26) :=
  {0, 3, 4, 8, 9, 12, 13, 16, 17, 21, 22, 25}

/-- Second EJR committee `H ≠ W` of size `12` (`PROOF.md`, Section 2). -/
def commH : Finset (Fin 26) :=
  {0, 1, 5, 6, 10, 11, 14, 15, 19, 20, 24, 25}

/-- Voters belonging to group `g : Fin 15`. -/
def groupVoters (g : Fin 15) : Finset (Fin 84) :=
  Finset.univ.filter fun v ↦ voterGroup v = g

private lemma voterGroup_mono : Monotone voterGroup :=
  Fin.monotone_iff_le_succ.mpr (by decide)

private lemma leftEndGroup_mono : Monotone leftEndGroup :=
  Fin.monotone_iff_le_succ.mpr (by decide)

private lemma rightEndGroup_mono : Monotone rightEndGroup :=
  Fin.monotone_iff_le_succ.mpr (by decide)

theorem leftEnd_mono {u v : Fin 84} (huv : u ≤ v) : leftEnd u ≤ leftEnd v :=
  leftEndGroup_mono (voterGroup_mono huv)

theorem rightEnd_mono {u v : Fin 84} (huv : u ≤ v) : rightEnd u ≤ rightEnd v :=
  rightEndGroup_mono (voterGroup_mono huv)

/-- Lemma 1a (`PROOF.md`, Section 3): `counterProfile` belongs to the Candidate Interval (`CI`)
domain under the identity candidate order. -/
theorem counterProfile_isCI : IsCandidateInterval counterProfile := by
  refine ⟨Equiv.refl (Fin 26), fun v i r j hir hrj hi hj ↦ ?_⟩
  simp only [Equiv.refl_apply, mem_counterProfile_iff] at hi hj ⊢
  have h1 : i.val ≤ r.val := Fin.le_iff_val_le_val.mp hir
  have h2 : r.val ≤ j.val := Fin.le_iff_val_le_val.mp hrj
  omega

/-- Lemma 1b (`PROOF.md`, Section 3): `counterProfile` belongs to the Voter Interval (`VI`) domain
under the identity voter order. -/
theorem counterProfile_isVI : IsVoterInterval counterProfile := by
  refine ⟨Equiv.refl (Fin 84), fun c i r j hir hrj hi hj ↦ ?_⟩
  simp only [Equiv.refl_apply, mem_counterProfile_iff] at hi hj ⊢
  have hL : leftEnd r ≤ leftEnd j := leftEnd_mono hrj
  have hR : rightEnd i ≤ rightEnd r := rightEnd_mono hir
  omega

end DFPS2504

end
