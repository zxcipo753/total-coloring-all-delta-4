# Total coloring with three colors above the chromatic index

Qian Peng and Peiwei Wu, December 10, 2026.

[Read the preprint](total-coloring-all-delta-4.pdf) | [LaTeX source](manuscript/total-coloring-all-delta-4.tex) | [Finite verifier](verification/verify_total_coloring.py) | [Lean 4 formalization](lean/) | [Lean audit script](lean/check_lean.py)

For every finite simple graph of sufficiently large maximum degree $d$,
the total chromatic number satisfies $\chi''(G)\le\chi'(G)+3\le d+4$.
The bound is $d+3$ in Class 1. The degree threshold is absolute and
independent of the graph order.

For a prescribed proper edge coloring $\phi:E(G)\to[q]$, the incoming load
at $w$ counts the neighbors $v$ with $f(v)=\phi(vw)$. When $q\ge d+1$, a
proper vertex coloring $f:V(G)\to[q]$ with incoming load at most two
exists in each of the following settings.

| Hypothesis | Degree threshold |
| --- | --- |
| Every open neighborhood spans at most $(1-\epsilon)\binom{d}{2}$ edges, for fixed $\epsilon>0$. | $d\ge d_0(\epsilon)$ |
| The seed has $q\ge(1+\lambda)d$ colors, for fixed $\lambda>0$. | $d\ge d_0(\lambda)$ |

In the first setting, any optimal seed gives a total coloring in
$\chi'(G)+3$ colors by recoloring only the conflict edges. Their components
are trees or unicyclic graphs of maximum degree at most three.

For the unrestricted bound, the proof balances the exterior seed and applies
the ordinary prescribed-edge-palettes theorem to each dense core. The two
prescribed-seed results are independent of this input. Peng and Wu give a self-contained proof of the palette theorem.
[Chen, Folz, and Shan, Theorem 2.3](https://arxiv.org/abs/2611.32763v2) | [Peng and Wu, Theorem 1.2](https://doi.org/10.5281/zenodo.24989181)

## Reproduce the finite checks

Run from the repository root using Python 3.8 or later. The verifier uses
only the standard library and writes a deterministic JSON report.

```sh
OMP_NUM_THREADS=1 python3 -B verification/verify_total_coloring.py
```

The program checks rational inequalities and exponential enclosures for
the ordinary stages, enumerates the pilot on a star, and tests occupancy,
early menus, and the Class 1 conflict recoloring on finite examples.
The manuscript gives the probabilistic and graph-theoretic existence proofs.
[Verification summary](verification/summary.json)

## Reproduce the Lean 4 formalization

The `lean/` directory contains a complete end-to-end formalization in Lean 4.35.0
against pinned Mathlib (`56a005855ea17e0b0958f73ec801ae140b0a1679`): 70 source
files (`TCC4.lean` and 69 modules under `TCC4/`), 80,111 lines, proving Theorem 1,
Theorem 2(a)–(b), the Corollary, and Vizing's theorem in-house (including a
self-contained ordinary $\ell=3$ prescribed-edge-palettes proof). The top-level
specifications in `lean/TCC4/SpecGate.lean` bind directly to Mathlib's
`SimpleGraph`, `Sym2`, `edgeSet`, `maxDegree`, and `Nat.choose` with `rfl`
confirmations in `lean/TCC4/MainTheorem.lean`.

```sh
cd lean
lake --wfail build TCC4 TCC4.MainTheorem
python3 -B check_lean.py --fresh
```

Certified checks: zero warnings, zero `sorry`/`admit`/custom axioms/`native_decide`,
strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`), closed
`leanexport` bundle of 35,058 declarations (443,247,518 bytes, NDJSON SHA-256
`cc6e70493021ba55c4652270f986a11906b0f2c2183901ce7d4cd6a2ba9c49de`) accepted by
`leanchecker --from-export`, `leanchecker-paranoid --from-export`,
`lake env leanchecker --fresh TCC4.MainTheorem`, and `nanoda_bin` (36,688
declarations checked with no errors).

## Build and check the files

The manuscript uses Tectonic and its default TeX bundle. The fixed build
timestamp corresponds to the date on the title page.

```sh
shasum -a 256 -c SHA256SUMS.txt
SOURCE_DATE_EPOCH=1796860800 tectonic manuscript/total-coloring-all-delta-4.tex
cmp manuscript/total-coloring-all-delta-4.pdf total-coloring-all-delta-4.pdf
```

The root manifest covers the publication files and the release archive.
The manifest inside the archive covers its extracted contents. Both PDF
copies contain the same bytes.

## Authors and licenses

- Qian Peng, corresponding author, qianpeng@student.unimelb.edu.au. [ORCID](https://orcid.org/0009-0009-2486-2485)
- Peiwei Wu. [ORCID](https://orcid.org/0009-0008-3096-1669)

The manuscript, figure, LaTeX source, and documentation use CC BY 4.0.
The Python verifier, its JSON output, and the Lean 4 formalization use the MIT license.
[License text](LICENSE) | [Citation metadata](CITATION.cff)
