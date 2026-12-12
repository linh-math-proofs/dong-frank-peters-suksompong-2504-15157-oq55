# Disconnected Extended Justified Representation Committees on Interval Domains

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.24963007](https://doi.org/10.5281/zenodo.24963007)  
**Source Problem:** [arXiv:2504.15157](https://arxiv.org/abs/2504.15157)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

Dong, Frank, Peters, and Suksompong (AAAI 2026, Open Question 5.5) asked whether the single-swap reconfiguration graph of committees satisfying extended justified representation (EJR) is always connected on the candidate interval (CI) or voter interval (VI) domain. We answer this question in the negative for both domains simultaneously. Explicitly, we construct a palindromic approval election with 84 voters, 22 candidates, and committee size 12 that lies in Elkind and Lackner's strictly smaller dichotomous uniformly Euclidean domain (DUE ⊊ CI ∩ VI), together with two distinct EJR+ (hence EJR) committees W and H such that every single-swap neighbor of W violates EJR. Thus neither EJR(A, k) nor EJR+(A, k) is guaranteed to be connected on CI, VI, or DUE.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 6 Lean modules (898 lines total), including the 238-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (238 lines, SHA-256 `8b99c19f37981529…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `DFPS2504.answer_ci` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `DFPS2504.answer_vi` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `DFPS2504.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `DFPS2504.ApprovalProfile` | Approval profile A = (A_v)_{v in N} assigning each voter v in {0, ..., n-1} a ballot A_v subseteq C |
| `DFPS2504.IsCommittee` | Committee U subseteq C of target size |U| = k |
| `DFPS2504.commonApprovals` | Common approval set ⋂_{v in N'} A_v of a voter group N' subseteq N |
| `DFPS2504.IsLarge` | l-large voter group: |N'| >= l * (n / k), encoded as l * n <= k * |N'| |
| `DFPS2504.IsCohesive` | l-cohesive voter group: l-large and |⋂_{v in N'} A_v| >= l |
| `DFPS2504.SatisfiesEJR` | Extended justified representation (EJR): every l-cohesive group (l >= 1) contains a voter v with |A_v ∩ U| >= l |
| `DFPS2504.InEJR` | Membership U in EJR(A, k): committee of size k satisfying EJR |
| `DFPS2504.ConnectedByPath` | Single-swap reconfiguration path W = W_0, ..., W_t = W' inside S with d(W_i, W_{i+1}) = 1 |
| `DFPS2504.IsSwapConnected` | Connectedness of the single-swap reconfiguration graph of a committee family S |
| `DFPS2504.IsCandidateInterval` | Candidate interval (CI) domain: candidate ordering under which every ballot is an interval |
| `DFPS2504.IsVoterInterval` | Voter interval (VI) domain: voter ordering under which every candidate support N_c is an interval |
| `DFPS2504.EJRConnectedOnCI` | CI part of Open Question 5.5: EJR(A, k) is swap-connected for every CI election |
| `DFPS2504.EJRConnectedOnVI` | VI part of Open Question 5.5: EJR(A, k) is swap-connected for every VI election |
| `DFPS2504.counterProfile` | Explicit 84-voter, 26-candidate simultaneous CI ∩ VI counterexample profile (compressed to m = 22 in the Research Note) |
| `DFPS2504.commW` | Isolated size-12 EJR committee W (degree 0 in EJR(A, 12)) |
| `DFPS2504.commH` | Second distinct size-12 EJR committee H != W |
| `DFPS2504.counterProfile_isCI` | CI membership of counterProfile (Proposition 2, CI half) |
| `DFPS2504.counterProfile_isVI` | VI membership of counterProfile (Proposition 2, VI half) |
| `DFPS2504.commW_inEJR` | Admissibility W in EJR(A, 12) (Lemma 3 for W) |
| `DFPS2504.commH_inEJR` | Admissibility H in EJR(A, 12) (Lemma 3 for H) |
| `DFPS2504.commW_isolated` | Every single-swap neighbor W' of W violates EJR (Lemma 4) |
| `DFPS2504.answer_ci` | Boolean witness false (negative answer to Open Question 5.5 on CI) |
| `DFPS2504.answer_vi` | Boolean witness false (negative answer to Open Question 5.5 on VI) |
| `DFPS2504.main_target` | Simultaneous negative resolution of Open Question 5.5 on CI and VI (Theorem 1) |

**Scope:** Proves main_target with answer_ci := false and answer_vi := false, establishing ¬ EJRConnectedOnCI ∧ ¬ EJRConnectedOnVI across all n > 0, 0 < k <= m, and all CI or VI approval profiles A : Fin n -> Finset (Fin m), via the explicit palindromic (n = 84, m = 26, k = 12) counterexample counterProfile in CI ∩ VI with isolated EJR committee commW and distinct EJR committee commH. Independently verified via math-check using only standard Lean axioms (propext, Quot.sound, Classical.choice).

**Mechanization boundary:** The simultaneous negative resolution of Open Question 5.5 on both CI and VI (DFPS2504.main_target with answer_ci = false and answer_vi = false) is formally verified in Lean using only standard axioms across Defs.lean, CounterData.lean, InEJRProofs.lean, IsolationProof.lean, and Solution.lean via the explicit (n = 84, m = 26, k = 12) profile counterProfile, covering CI and VI membership under identity orderings, EJR admissibility of commW and commH, EJR failure of all 168 single-swap neighbors of commW, and disconnectedness of InEJR counterProfile 12. The compression to m = 22 (deleting four unrepresented candidates outside W ∪ H), the explicit radius-3 1D-Euclidean coordinates placing the profile in DUE ⊊ CI ∩ VI, and the strengthening to W, H in EJR+(A, 12) are proved analytically in prose in the Research Note.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=6 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `8b99c19f37981529…`, `Defs.lean` `f9bcbb7c910af184…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; Python 3 standard library only). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Standard library only (no third-party packages required).

```bash
git clone https://github.com/linh-math-proofs/dong-frank-peters-suksompong-2504-15157-oq55
cd dong-frank-peters-suksompong-2504-15157-oq55
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms DFPS2504.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`CounterData.lean`](CounterData.lean), [`InEJRProofs.lean`](InEJRProofs.lean), [`IsolationProof.lean`](IsolationProof.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_dong_frank_peters_suksompong_2504_15157_oq55,
  author       = {Linh V. H. Le},
  title        = {Disconnected Extended Justified Representation Committees on Interval Domains},
  year         = {2026},
  doi          = {10.5281/zenodo.24963007},
  url          = {https://doi.org/10.5281/zenodo.24963007}
}
```
