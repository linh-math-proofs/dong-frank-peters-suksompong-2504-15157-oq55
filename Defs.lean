module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Real.Basic

@[expose] public section

namespace DFPS2504

/-- An approval profile for `n` voters (`Fin n`) and `m` candidates (`Fin m`), assigning to each
voter `v` the finite set `A v ⊆ Fin m` of candidates she approves
(`arXiv:2504.15157v1`, Section 2, p. 2). -/
abbrev ApprovalProfile (n m : ℕ) : Type := Fin n → Finset (Fin m)

/-- A subset of candidates `W ⊆ Fin m` is a committee of target size `k` if `|W| = k`
(`arXiv:2504.15157v1`, Section 2, p. 2). -/
def IsCommittee {m : ℕ} (k : ℕ) (W : Finset (Fin m)) : Prop :=
  W.card = k

/-- The set of candidates in `Fin m` commonly approved by every voter in `N'`, i.e., `⋂_{v ∈ N'} A_v`
within `C` (`arXiv:2504.15157v1`, Section 2, p. 2). -/
def commonApprovals {n m : ℕ} (A : ApprovalProfile n m) (N' : Finset (Fin n)) :
    Finset (Fin m) :=
  Finset.univ.filter fun c ↦ ∀ v ∈ N', c ∈ A v

/-- A voter group `N' ⊆ Fin n` is `ℓ`-large for target committee size `k` if `|N'| ≥ ℓ · (n / k)`,
expressed exact-arithmetically as `ℓ * n ≤ k * |N'|` (`arXiv:2504.15157v1`, Section 2, p. 2). -/
def IsLarge {n : ℕ} (k ℓ : ℕ) (N' : Finset (Fin n)) : Prop :=
  ℓ * n ≤ k * N'.card

/-- A voter group `N' ⊆ Fin n` is `ℓ`-cohesive if it is `ℓ`-large and the voters in `N'` approve at
least `ℓ` candidates in common (`arXiv:2504.15157v1`, Section 2, p. 2). -/
def IsCohesive {n m : ℕ} (A : ApprovalProfile n m) (k ℓ : ℕ) (N' : Finset (Fin n)) : Prop :=
  IsLarge k ℓ N' ∧ ℓ ≤ (commonApprovals A N').card

/-- A (sub)committee `W ⊆ Fin m` satisfies Justified Representation (`JR`) for `(A, k)` if every
`1`-cohesive voter group `N'` contains a voter approving at least one candidate in `W`
(`arXiv:2504.15157v1`, Section 2, p. 2). -/
def SatisfiesJR {n m : ℕ} (A : ApprovalProfile n m) (k : ℕ) (W : Finset (Fin m)) : Prop :=
  ∀ N' : Finset (Fin n), IsCohesive A k 1 N' → ∃ v ∈ N', (A v ∩ W).Nonempty

/-- A (sub)committee `W ⊆ Fin m` satisfies Extended Justified Representation (`EJR`) for `(A, k)` if
for every positive integer `ℓ ≥ 1` and every `ℓ`-cohesive voter group `N'`, some voter `v ∈ N'`
approves at least `ℓ` candidates in `W` (`arXiv:2504.15157v1`, Section 2, pp. 2–3). -/
def SatisfiesEJR {n m : ℕ} (A : ApprovalProfile n m) (k : ℕ) (W : Finset (Fin m)) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ N' : Finset (Fin n), IsCohesive A k ℓ N' →
    ∃ v ∈ N', ℓ ≤ (A v ∩ W).card

/-- Membership in `EJR(A, k)`: `W` is a committee of size `k` satisfying `EJR`
(`arXiv:2504.15157v1`, Section 2, p. 3). -/
def InEJR {n m : ℕ} (A : ApprovalProfile n m) (k : ℕ) (W : Finset (Fin m)) : Prop :=
  IsCommittee k W ∧ SatisfiesEJR A k W

/-- Swap distance `d(W, W') = |W \ W'|` between two equal-size committees
(`arXiv:2504.15157v1`, Section 2, p. 4). -/
def swapDist {m : ℕ} (W W' : Finset (Fin m)) : ℕ :=
  (W \ W').card

/-- Two committees `W, W'` are connected by a reconfiguration path of `t` single-candidate swaps
inside a family `S` of committees (`arXiv:2504.15157v1`, Section 2, p. 4; `t = 0` is the trivial
1-term path `W_1 = W = W'`). -/
def ConnectedByPath {m : ℕ} (S : Finset (Fin m) → Prop)
    (W W' : Finset (Fin m)) (t : ℕ) : Prop :=
  ∃ P : ℕ → Finset (Fin m),
    P 0 = W ∧ P t = W' ∧
    (∀ i ≤ t, S (P i)) ∧
    ∀ i < t, (P i \ P (i + 1)).card = 1 ∧ (P (i + 1) \ P i).card = 1

/-- A family of committees `S` is connected if every pair `W, W'` in `S` is connected by a finite
sequence of single-candidate swaps in `S` (`arXiv:2504.15157v1`, Section 2, p. 4). -/
def IsSwapConnected {m : ℕ} (S : Finset (Fin m) → Prop) : Prop :=
  ∀ W W' : Finset (Fin m), S W → S W' → ∃ t : ℕ, ConnectedByPath S W W' t

/-- An approval profile `A` belongs to the Candidate Interval (`CI`) domain if there exists a linear
ordering `σ : Fin m ≃ Fin m` of the candidates under which every voter approves an interval of
consecutive candidates (`arXiv:2504.15157v1`, Section 5, p. 17; Elkind & Lackner 2015). -/
def IsCandidateInterval {n m : ℕ} (A : ApprovalProfile n m) : Prop :=
  ∃ σ : Fin m ≃ Fin m, ∀ (v : Fin n) (i r j : Fin m),
    i ≤ r → r ≤ j → σ i ∈ A v → σ j ∈ A v → σ r ∈ A v

/-- An approval profile `A` belongs to the Voter Interval (`VI`) domain if there exists a linear
ordering `τ : Fin n ≃ Fin n` of the voters under which every candidate's support forms an interval
of consecutive voters (`arXiv:2504.15157v1`, Section 5, p. 17; Elkind & Lackner 2015). -/
def IsVoterInterval {n m : ℕ} (A : ApprovalProfile n m) : Prop :=
  ∃ τ : Fin n ≃ Fin n, ∀ (c : Fin m) (i r j : Fin n),
    i ≤ r → r ≤ j → c ∈ A (τ i) → c ∈ A (τ j) → c ∈ A (τ r)

/-- Candidate-Interval (`CI`) part of Open Question 5.5 (`arXiv:2504.15157v1`, Section 5, p. 18;
Proc. AAAI-26, p. 16835): for every instance `(A, k)` with `n ≥ 1` voters, `1 ≤ k ≤ m` candidates,
and `A` in the CI domain, `EJR(A, k)` is connected. -/
def EJRConnectedOnCI : Prop :=
  ∀ (n m k : ℕ) (A : ApprovalProfile n m),
    0 < n → 0 < k → k ≤ m → IsCandidateInterval A → IsSwapConnected (InEJR A k)

/-- Voter-Interval (`VI`) part of Open Question 5.5 (`arXiv:2504.15157v1`, Section 5, p. 18;
Proc. AAAI-26, p. 16835): for every instance `(A, k)` with `n ≥ 1` voters, `1 ≤ k ≤ m` candidates,
and `A` in the VI domain, `EJR(A, k)` is connected. -/
def EJRConnectedOnVI : Prop :=
  ∀ (n m k : ℕ) (A : ApprovalProfile n m),
    0 < n → 0 < k → k ≤ m → IsVoterInterval A → IsSwapConnected (InEJR A k)

/-- Profile of Example 1 (`arXiv:2504.15157v1`, Section 2, p. 4): `n = 9`, `m = 6`, `k = 3`, with
`1 × {c_1}`, `2 × {c_1, c_2}`, `4 × {c_3, c_4, c_5}`, `2 × {c_3, c_4, c_6}`. -/
def ex1Profile (v : Fin 9) : Finset (Fin 6) :=
  if v.val = 0 then {0}
  else if v.val < 3 then {0, 1}
  else if v.val < 7 then {2, 3, 4}
  else {2, 3, 5}

/-- Unrestricted-domain profile (`n = 12`, `m = 15`, `k = 3`) in the spirit of Theorem 3.1 /
Corollary 3.2 (`arXiv:2504.15157v1`, Section 3, pp. 4–5): `3` weak candidates `{0, 1, 2}` covering
disjoint voter pairs in `{0..5}` and `12` strong candidates each approved by `1` voter in `{0..5}`
plus half of `{6..11}`, making `{0, 1, 2}` isolated in `EJR(A, 3)`. -/
def isolatedProfile (v : Fin 12) : Finset (Fin 15) :=
  Finset.univ.filter fun c ↦
    if c.val < 3 then v.val / 2 = c.val
    else
      let u := (c.val - 3) / 2
      let j := (c.val - 3) % 2
      v.val = u ∨ (if j = 0 then 6 ≤ v.val ∧ v.val < 9 else 9 ≤ v.val ∧ v.val < 12)

/-- Profile of Proposition 5.4 / Table 3 (`arXiv:2504.15157v1`, Section 5, p. 18): `n = 6`, `m = 7`,
`k = 3`, with `A_1 = A_2 = A_3 = {c_1..c_5}` and `A_4 = A_5 = A_6 = {c_3..c_7}`. -/
def prop54Profile (v : Fin 6) : Finset (Fin 7) :=
  if v.val < 3 then {0, 1, 2, 3, 4} else {2, 3, 4, 5, 6}

/-- Initial EJR committee `{c_1, c_2, c_3}` of Proposition 5.4 (`arXiv:2504.15157v1`, p. 18). -/
def prop54W1 : Finset (Fin 7) := {0, 1, 2}

/-- Target EJR committee `{c_3, c_6, c_7}` of Proposition 5.4 (`arXiv:2504.15157v1`, p. 18). -/
def prop54W2 : Finset (Fin 7) := {2, 5, 6}

/-- Classic `4 × 4` profile in `CI \ VI` (Elkind & Lackner 2015, Proposition 2): ballots `{0, 1}`,
`{1, 2}`, `{2, 3}`, and `{0, 1, 2, 3}`. -/
def ciOnlyProfile (v : Fin 4) : Finset (Fin 4) :=
  if v.val = 0 then {0, 1}
  else if v.val = 1 then {1, 2}
  else if v.val = 2 then {2, 3}
  else {0, 1, 2, 3}

/-- Transpose `4 × 4` profile in `VI \ CI` (Elkind & Lackner 2015, Proposition 2). -/
def viOnlyProfile (v : Fin 4) : Finset (Fin 4) :=
  Finset.univ.filter fun c ↦ v ∈ ciOnlyProfile c

end DFPS2504

end
