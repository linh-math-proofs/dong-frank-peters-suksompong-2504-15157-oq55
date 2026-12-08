module

public import Defs
public import CounterData
public import InEJRProofs
public import IsolationProof

@[expose] public section

namespace DFPS2504

/-- Open truth value of `EJRConnectedOnCI` (`arXiv:2504.15157v1`, Open Question 5.5, CI domain):
resolved in the negative (`false`). -/
def answer_ci : Bool := false

/-- Open truth value of `EJRConnectedOnVI` (`arXiv:2504.15157v1`, Open Question 5.5, VI domain):
resolved in the negative (`false`). -/
def answer_vi : Bool := false

/-- `InEJR counterProfile 12` is disconnected (`commW` and `commH` are distinct EJR committees and
every single-swap neighbor of `commW` violates EJR). -/
theorem counterProfile_not_swapConnected :
    ¬ IsSwapConnected (InEJR counterProfile 12) :=
  not_swapConnected_of_isolated commW_inEJR commH_inEJR commW_ne_commH

/-- Main target: settle Open Question 5.5 of Dong, Frank, Peters, and Suksompong
(`arXiv:2504.15157v1`, Section 5, p. 18; Proc. AAAI-26, p. 16835) negatively across both the
Candidate Interval (`CI`) and Voter Interval (`VI`) domains. -/
theorem main_target :
    (if answer_ci then EJRConnectedOnCI else ¬ EJRConnectedOnCI) ∧
    (if answer_vi then EJRConnectedOnVI else ¬ EJRConnectedOnVI) := by
  dsimp [answer_ci, answer_vi]
  refine ⟨fun hci ↦ ?_, fun hvi ↦ ?_⟩
  · exact counterProfile_not_swapConnected
      (hci 84 26 12 counterProfile (by omega) (by omega) (by omega) counterProfile_isCI)
  · exact counterProfile_not_swapConnected
      (hvi 84 26 12 counterProfile (by omega) (by omega) (by omega) counterProfile_isVI)

end DFPS2504

end
