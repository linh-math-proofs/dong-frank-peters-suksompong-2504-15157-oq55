# EJR committees need not be connected on the CI and VI domains

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Source Problem:** [arXiv:2504.15157](https://arxiv.org/abs/2504.15157)  
**Read:** [Overview](proof-overview.pdf) · [Research Note](NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

Dong, Frank, Peters, and Suksompong (Reconfiguring Proportional Committees, AAAI 2026; arXiv:2504.15157) posed Open Question 5.5: are the EJR committees, under single-candidate exchanges, connected on the Candidate Interval (CI) domain or on the Voter Interval (VI) domain? We present an election with $n=84$ voters, $m=26$ candidates, and committee size $k=12$ on the $CI\capVI$ domain, with an EJR committee $W$ all of whose singl

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 6 Lean modules (898 lines total), including the 238-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (238 lines, SHA-256 `8b99c19f37981529…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `DFPS2504.answer_ci` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `DFPS2504.answer_vi` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `DFPS2504.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Scope:** Complete, sorry-free Lean 4 formalization verified with Comparator using standard axioms (propext, Classical.choice, Quot.sound).

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry`, axioms: `propext`, `Classical.choice`, `Quot.sound`). |
| Static anti-cheating scan | `files=6 violations=0` (comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, metaprogramming). |
| Frozen specification digests | `Challenge.lean` `8b99c19f37981529…`, `Defs.lean` `f9bcbb7c910af184…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Independent computational cross-check | [`scripts/verify_alt.py`](scripts/verify_alt.py) |

## How to verify

```bash
git clone https://github.com/linh-math-proofs/dong-frank-peters-suksompong-2504-15157-oq55
cd dong-frank-peters-suksompong-2504-15157-oq55
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`proof-overview.pdf`](proof-overview.pdf) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`NOTE.pdf`](NOTE.pdf) / [`NOTE.tex`](NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (AST-identical to `Challenge.lean`) |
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
  title        = {EJR committees need not be connected on the CI and VI domains},
  year         = {2026},
  url          = {https://github.com/linh-math-proofs/dong-frank-peters-suksompong-2504-15157-oq55}
}
```
