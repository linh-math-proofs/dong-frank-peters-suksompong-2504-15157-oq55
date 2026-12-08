# EJR committees need not be connected on the CI and VI domains

**Author:** Linh V. H. Le · [1-Page Proof Overview (PDF)](proof-overview.pdf) · [Full Note (PDF)](NOTE.pdf) ([`NOTE.tex`](NOTE.tex))

Dong, Frank, Peters, and Suksompong (Reconfiguring Proportional Committees, AAAI 2026; arXiv:2504.15157) posed Open Question 5.5: are the EJR committees, under single-candidate exchanges, connected on the Candidate Interval (CI) domain or on the Voter Interval (VI) domain? We present an election with $n=84$ voters, $m=26$ candidates, and committee size $k=12$ on the $\mathrm{CI}\cap\mathrm{VI}$ domain, with an EJR committee $W$ all of whose single-candidate exchange neighbors fail EJR, and another EJR committee $H\neq W$. The answer is negative for both domains. In addition to the self-contained proof below, the main theorem is machine-checked in Lean 4 using only standard axioms.

## Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.35.0`):

```bash
lake exe cache get
lake build
```

`Challenge.lean` states the problem; `Solution.lean` proves it with zero `sorry` using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Contact & License

Contact: `vhlinhle@gmail.com` · Licensed under [Apache-2.0](LICENSE).
