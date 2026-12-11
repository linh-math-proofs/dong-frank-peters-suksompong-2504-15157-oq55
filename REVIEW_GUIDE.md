# Review guide: EJR committees need not be connected on the CI and VI domains

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`NOTE.pdf`](NOTE.pdf).

- **Source problem:** [arXiv:2504.15157](https://arxiv.org/abs/2504.15157)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 238 | `8b99c19f379815299aaf6c6c6c77e214c5d18dacebbf212e10ac346e9fa5562d` |
| [`Defs.lean`](Defs.lean) | 148 | `f9bcbb7c910af184712761a94beb54649c421daafa4a75e69e5b1c60ad65d213` |
| [`comparator.json`](comparator.json) | 16 | `7a004f1205c084cf729e5d046af75672db86690d386eb95dc233d48ed2c8c9fc` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `DFPS2504.main_target`
- **Exported answer/definition(s):** `DFPS2504.answer_ci`, `DFPS2504.answer_vi`
- **Permitted axioms:** `propext, Classical.choice, Quot.sound`

### Verbatim `Challenge.lean`

```lean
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

/-- Sanity anchor 1 (definition hygiene): for `0 < n`, `0 < k`, and `1 ≤ ℓ`, `IsCohesive` is
equivalent to `N'` being nonempty, having real size `|N'| ≥ ℓ · (n / k)`, and admitting an `ℓ`-subset
`S ⊆ C` commonly approved by all voters in `N'`. -/
theorem sanity_cohesive_iff_real_subset {n m k ℓ : ℕ} (hn : 0 < n) (hk : 0 < k) (hℓ : 1 ≤ ℓ)
    (A : ApprovalProfile n m) (N' : Finset (Fin n)) :
    IsCohesive A k ℓ N' ↔
      N'.Nonempty ∧
      (ℓ : ℝ) * ((n : ℝ) / (k : ℝ)) ≤ (N'.card : ℝ) ∧
      ∃ S : Finset (Fin m), S.card = ℓ ∧ ∀ v ∈ N', S ⊆ A v := by
  sorry

/-- Sanity anchor 2 (interval definition hygiene, `arXiv:2504.15157v1`, Section 5, p. 17): the
betweenness definitions of `CI` and `VI` match the closed-interval `[i^*, j^*]` formulations. -/
theorem sanity_ci_vi_closed_interval_iff {n m : ℕ} (A : ApprovalProfile n m) :
    (IsCandidateInterval A ↔
      ∃ σ : Fin m ≃ Fin m, ∀ v : Fin n, ∃ iStar jStar : ℕ,
        ∀ j : Fin m, σ j ∈ A v ↔ iStar ≤ j.val + 1 ∧ j.val + 1 ≤ jStar) ∧
    (IsVoterInterval A ↔
      ∃ τ : Fin n ≃ Fin n, ∀ c : Fin m, ∃ iStar jStar : ℕ,
        ∀ i : Fin n, c ∈ A (τ i) ↔ iStar ≤ i.val + 1 ∧ i.val + 1 ≤ jStar) := by
  sorry

/-- Sanity anchor 3 (`Example 1`, Section 2, p. 4): in `ex1Profile` (`n = 9, k = 3`), `{c_1, c_3, c_4}`
satisfies EJR while `{c_2, c_5, c_6}` satisfies JR (`1`-EJR) yet violates EJR (`2`-cohesive last six
voters). -/
theorem sanity_example1 :
    InEJR ex1Profile 3 {0, 2, 3} ∧
    SatisfiesJR ex1Profile 3 {1, 4, 5} ∧
    ¬ InEJR ex1Profile 3 {1, 4, 5} := by
  sorry

/-- Sanity anchor 4 (`Corollary 3.2` non-vacuity of domain restriction): without `CI` or `VI`,
`EJR(A, k)` can be disconnected—in `isolatedProfile` (`n = 12, m = 15, k = 3`), `{0, 1, 2}` and
`{0, 3, 4}` both belong to `EJR(A, 3)`, yet `EJR(A, 3)` is disconnected. -/
theorem sanity_unrestricted_ejr_disconnected :
    InEJR isolatedProfile 3 {0, 1, 2} ∧
    InEJR isolatedProfile 3 {0, 3, 4} ∧
    ¬ IsSwapConnected (InEJR isolatedProfile 3) := by
  sorry

/-- Sanity anchor 5 (`Proposition 5.4`, Section 5, p. 18): `prop54Profile` lies in both `CI` and
`VI`, `prop54W1 = {c_1, c_2, c_3}` and `prop54W2 = {c_3, c_6, c_7}` are in `EJR(A, 3)` at swap
distance `2`, no EJR path of length `2` connects them, yet an EJR path of length `3` does. -/
theorem sanity_prop54_not_shortest_but_connected :
    IsCandidateInterval prop54Profile ∧
    IsVoterInterval prop54Profile ∧
    InEJR prop54Profile 3 prop54W1 ∧
    InEJR prop54Profile 3 prop54W2 ∧
    swapDist prop54W1 prop54W2 = 2 ∧
    ¬ ConnectedByPath (InEJR prop54Profile 3) prop54W1 prop54W2 2 ∧
    ConnectedByPath (InEJR prop54Profile 3) prop54W1 prop54W2 3 := by
  sorry

/-- Sanity anchor 6 (boundary size `k = 1`): for every election with `n ≥ 1` and `m ≥ 1`, `EJR(A, 1)`
is swap-connected. -/
theorem sanity_k_eq_one_connected {n m : ℕ} (hn : 0 < n) (hm : 1 ≤ m) (A : ApprovalProfile n m) :
    IsSwapConnected (InEJR A 1) := by
  sorry

/-- Sanity anchor 7 (boundary size `k = m`): for every election with `n ≥ 1` and `m ≥ 1`, `EJR(A, m)`
is swap-connected. -/
theorem sanity_k_eq_m_connected {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (A : ApprovalProfile n m) :
    IsSwapConnected (InEJR A m) := by
  sorry

/-- Sanity anchor 8 (`CI` and `VI` are incomparable, Elkind & Lackner 2015, Proposition 2):
`ciOnlyProfile` is in `CI \ VI` and `viOnlyProfile` is in `VI \ CI`. -/
theorem sanity_ci_vi_incomparable :
    (IsCandidateInterval ciOnlyProfile ∧ ¬ IsVoterInterval ciOnlyProfile) ∧
    (IsVoterInterval viOnlyProfile ∧ ¬ IsCandidateInterval viOnlyProfile) := by
  sorry

/-- Open truth value of `EJRConnectedOnCI` (`arXiv:2504.15157v1`, Open Question 5.5, CI domain):
`true` if `EJR(A, k)` is connected for every CI instance; `false` if some CI instance has a
disconnected `EJR(A, k)`. -/
def answer_ci : Bool := sorry

/-- Open truth value of `EJRConnectedOnVI` (`arXiv:2504.15157v1`, Open Question 5.5, VI domain):
`true` if `EJR(A, k)` is connected for every VI instance; `false` if some VI instance has a
disconnected `EJR(A, k)`. -/
def answer_vi : Bool := sorry

/-- Main target: settle Open Question 5.5 of Dong, Frank, Peters, and Suksompong
(`arXiv:2504.15157v1`, Section 5, p. 18; Proc. AAAI-26, p. 16835) across both the Candidate Interval
(`CI`) and Voter Interval (`VI`) domains according to `(answer_ci, answer_vi)`. -/
theorem main_target :
    (if answer_ci then EJRConnectedOnCI else ¬ EJRConnectedOnCI) ∧
    (if answer_vi then EJRConnectedOnVI else ¬ EJRConnectedOnVI) := by
  sorry

end DFPS2504

end
```

## 2. Dictionary to the paper and mechanization boundary

- **Formalized scope:** Complete, sorry-free Lean 4 formalization verified with Comparator using standard axioms (propext, Classical.choice, Quot.sound).
- **Statement divergences from source paper:** None.

## 3. Proof architecture and module map

Total Lean source: **6 modules** (**898 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 238 | `ApprovalProfile` (L14), `IsCommittee` (L18), `commonApprovals` (L23), `IsLarge` (L29), `IsCohesive` (L34), `SatisfiesJR` (L40), +27 more |
| [`CounterData.lean`](CounterData.lean) | 136 | `voterGroup` (L11), `leftEndGroup` (L29), `rightEndGroup` (L48), `leftEnd` (L66), `rightEnd` (L70), `groupBallot` (L74), +10 more |
| [`Defs.lean`](Defs.lean) | 148 | `ApprovalProfile` (L14), `IsCommittee` (L18), `commonApprovals` (L23), `IsLarge` (L29), `IsCohesive` (L34), `SatisfiesJR` (L40), +16 more |
| [`InEJRProofs.lean`](InEJRProofs.lean) | 181 | `commW_ne_commH` (L11), `commW_inEJR` (L100), `commH_inEJR` (L146) |
| [`IsolationProof.lean`](IsolationProof.lean) | 154 | `commW_isolated` (L119), `not_swapConnected_of_isolated` (L139) |
| [`Solution.lean`](Solution.lean) | 41 | `answer_ci` (L14), `answer_vi` (L18), `counterProfile_not_swapConnected` (L22), `main_target` (L29) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=6 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (Python 3 standard library only) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms DFPS2504.main_target'
```
