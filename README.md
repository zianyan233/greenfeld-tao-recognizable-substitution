# A recognizable substitution for a Greenfeld–Tao tiling

Yuanhongde Wang · December 2026 · Preprint

[Preprint (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Verification](verification/README.md) · [Zenodo archive](https://doi.org/10.5281/zenodo.25202308)

This preprint answers [Question 10.9 of Greenfeld and Tao](https://arxiv.org/pdf/2211.15847v3#page=48) affirmatively in the substitutive sense motivated by Labbé. It constructs one tiling by their actual tile whose free-lattice translation hull is mutually locally derivable with a primitive recognizable square-block substitution. Each recognized level groups whole copies of the original tile.

The construction does not dilate or dissect the original shape. It does not classify all tilings and does not address the preceding Q10.8. A separate example in the paper shows why the collared labels used by this construction are not redundant.

## Problem sources

- [Greenfeld–Tao author final v3, §10.6, Question 10.9 (PDF p. 48)](https://arxiv.org/pdf/2211.15847v3#page=48)
- [Annals of Mathematics 200(1), 301–363 (2024)](https://doi.org/10.4007/annals.2024.200.1.5)

## Verification

The full construction and the recognition argument are given in the preprint. Lean 4.33.1 checks the signed child-carry, finite-state and digit-update lemmas from explicit one-dimensional digit-law hypotheses. It does not formalize the source tiling gadgets, full hull argument, or physical recognizability. The standard-only axiom checks were repeated through a fresh import. The independent Python replay uses exact integer arithmetic and does not replace the proof.

```sh
lake exe cache get
lake build GTCarryCore GTCarryFinite
lake env lean -DwarningAsError=true lean/Verify.lean
python3 verification/check.py
```

Substantial AI assistance was used for the research, proof audits and preparation. The preprint has not undergone external journal peer review. See [CITATION.cff](CITATION.cff) and [LICENSE](LICENSE).
