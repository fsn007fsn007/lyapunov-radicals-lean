# Reproducibility archive: "Lyapunov Trace Maximization Is Not Generally Solvable by Radicals"

Author: Fahad Alasmari, Independent researcher.
Version 1.0 (2026-12-19). DOI: [10.5281/zenodo.25402686](https://doi.org/10.5281/zenodo.25402686). Code: https://github.com/fsn007fsn007/lyapunov-radicals-lean

The paper is in `paper/` (`Alasmari_2026_Lyapunov_Radicals.pdf` and its LaTeX source).

## Main theorem

For `A = [[-5,2,1],[0,-4,1],[0,0,-3]]`, the maximum of `tr(P X)` over positive semidefinite `X` of
trace one, where `A P + P Aᵀ = -X`, exists and is not in the radical closure of ℚ in ℂ.
In Lean 4 / Mathlib (file `lean/G225/Final.lean`):

```lean
def valueSet : Set ℝ := {r | ∃ X : Matrix (Fin 3) (Fin 3) ℝ, X.PosSemidef ∧ X.trace = 1 ∧
  ∃ P : Matrix (Fin 3) (Fin 3) ℝ, Am * P + P * Amᵀ = -X ∧ r = (P * X).trace}

theorem lyapunov_trace_max_not_solvable_by_radicals :
    ∃ V : ℝ, IsGreatest valueSet V ∧ (V : ℂ) ∉ solvableByRad ℚ ℂ
```

(namespace `G225`). The value is `V = Λ/5040`, where `Λ` is a root of the irreducible degree-9
integer polynomial `f9` (`certificates/f9.txt`) whose Galois group is `S_9`.

## Contents

| Folder / file | What it is |
|---|---|
| `lean/` | The Lean 4 development (library `G225`): `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `G225.lean`, `BUILD_REPORT.md`, and `G225/*.lean`. |
| `lean/G225/Cert.lean` | Elimination certificate from Singular `lift`, checked by `linear_combination`. |
| `lean/G225/Gal1.lean`, `Gal2.lean` | Irreducibility of the monic rescaling `g`, factorizations mod 59 and 73, `Gal ≅ S_9`, `root_not_solvableByRad`. |
| `lean/G225/Opt.lean` | Lyapunov equation, positive definiteness (LDLᵀ), reduction to rank one, critical equations, `(Λ-210)·f9(Λ) = 0`. |
| `lean/G225/Final.lean` | Assembly of the main theorem. |
| `lean/G225/DedekindFrobenius.lean`, `KummerAndArtinSchreier.lean` | Third-party files (see Attribution). |
| `certificates/` | `sys.sing` (Singular input), `sing.out`, `sing.err` (Singular output and timing), `elim.txt` (elimination polynomial `(λ-210)·f9`), `cof1.txt`, `cof2.txt`, `cof3.txt` (cofactors), `f9.txt` (the value polynomial), `modp.json` (monic rescaling `g` and its factorizations mod 59 and 73), `galdata.json` (data used to generate `Gal1/Gal2`). |
| `certificates/CERT_*.txt` | Data for the **other** instance `A0 = [[-1,1/2,0],[0,-2,1/2],[1/2,0,-3]]` (paper, Remark on `A0`), not for the Lean instance: `CERT_phi.txt` (22607·F(vvᵀ)), `CERT_f9.txt` (its degree-9 polynomial), `CERT_dedekind.txt` (cycle types seen modulo primes < 600). These are SymPy results only and are not formalized. |
| `scripts/inst_tri/` | `pipe.py` (SymPy pipeline for the instance: Gram matrix, quartic `φ`, resultants, factor-type census), `pform.py`, `tri.pkl` (its output). |
| `scripts/cert/` | `export.py` (writes `sys.sing`, `f9.txt`, `eqs.pkl`), `chk.py` (checks the Singular certificate in SymPy), `modp.py` (monic rescaling and factorizations mod 59, 73), `genlean.py`, `gen_gal.py`, `gen_opt.py`, `gen_opt2.py` (generate Lean files), and the pickles `eqs.pkl`, `gram.pkl`, `sos.pkl`, `optdata.pkl`. |
| `ATTRIBUTION.md` | Credit and priority notes (copied from the project notes). |
| `LICENSE-APACHE`, `LICENSE-OURS.md` | Licenses, see below. |
| `SHA256SUMS` | SHA-256 of every file in this archive (verify with `sha256sum -c SHA256SUMS`). |

Pickles are Python pickle files: load them only if you trust this archive (verify the checksums first).

## Building the Lean proof

Tested with Lean 4.38.0-rc1 and Mathlib at commit `59eeb892afd065d2c2235b764388c2ea2f47e00b`
(tag `v4.38.0-rc1`); `lean-toolchain` and `lake-manifest.json` pin both.

```bash
# 1. install elan (Lean toolchain manager): https://github.com/leanprover/elan
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh

# 2. build
cd lean
lake exe cache get     # downloads the prebuilt Mathlib cache
lake build             # builds the G225 library
```

`elan` reads `lean-toolchain` and installs Lean 4.38.0-rc1 automatically.
Expected: about 41 s wall time and about 3.4 GB peak memory on a 32-core machine, with the Mathlib
cache (reference run: 41.2 s, 3.44 GB; see `lean/BUILD_REPORT.md`). Without the cache, building
Mathlib takes much longer.

## Checking the axioms

After `lake build`, from `lean/`, create a file `check_axioms.lean`:

```lean
import G225
#print axioms G225.lyapunov_trace_max_not_solvable_by_radicals
```

and run `lake env lean check_axioms.lean`.

Expected output: `[propext, Classical.choice, Quot.sound]`. The sources contain no `sorry`, `admit`,
`native_decide`, new `axiom`, or `maxHeartbeats` override.

## Re-running Singular and the SymPy checks

Singular (https://www.singular.uni-kl.de) recomputes the elimination ideal and the cofactors.
All commands run from the archive root, in a scratch directory `work/` so that the archived files are
not overwritten. The scripts expect the layout `cert/`, `inst_tri/`, `pod/` side by side
(`../inst_tri/tri.pkl`, `../pod/`, `../cert/f9.txt`):

```bash
mkdir -p work/cert work/inst_tri work/pod
cp scripts/inst_tri/* work/inst_tri/
cp scripts/cert/* work/cert/
cp certificates/{sys.sing,elim.txt,cof1.txt,cof2.txt,cof3.txt,f9.txt,modp.json,galdata.json} work/cert/
cd work/cert
Singular -q sys.sing   # prints the elimination polynomial, then term counts 275 286 200
                       # and degrees 16 16 14; rewrites elim.txt, cof1..3.txt
                       # (compare with ../../certificates/ and certificates/sing.out)
pip install sympy numpy scipy
python chk.py     # identity c1*e1 + c2*e2 + c3*e3 = elim, f9 divides elim, cofactor (lam-210)
python modp.py    # monic rescaling g, factor degrees mod 59 and 73 (rewrites modp.json)
```

`python ../inst_tri/pipe.py` re-derives the Gram matrix, the quartic and the factor-type census with
SymPy (it also runs a numerical optimizer and may take a few minutes). `export.py` regenerates
`sys.sing`, `f9.txt` and `eqs.pkl` from `tri.pkl`; `genlean.py`, `gen_gal.py`, `gen_opt.py` and
`gen_opt2.py` regenerate Lean sources and write into `../pod/`. Neither Singular nor the Python scripts
are trusted by the Lean proof: all certificates are re-checked by the Lean kernel.

## Attribution

- `lean/G225/DedekindFrobenius.lean` and `lean/G225/KummerAndArtinSchreier.lean` come from
  **cslib-frontier** (https://github.com/cslib-community/cslib-frontier) by Samuel Schlesinger, license Apache-2.0, commit
  `f94cbdcf742ad773666384ac98f30f0ee19763e7`. The original copyright headers are kept. In
  `DedekindFrobenius.lean` one variant theorem (`_of_separable`, replacing the discriminant
  hypothesis by separability, proof copied from the original) was added; per `lean/BUILD_REPORT.md`
  the other changes are limited to import paths.
- **Mathlib** (Apache-2.0) provides Rabin irreducibility certificates (`polynomial_irred`), Jordan's
  theorem and the Abel-Ruffini machinery (`solvableByRad`). The swap lemma in `Gal2.lean` is adapted
  from cslib's `Quintics.lean`.
- **Singular** (Decker, Greuel, Pfister, Schönemann) was used for the elimination and `lift`
  computations; SymPy for exact computer algebra.
- **Prior work and priority: accorneroluca (L. Accornero).** In a public comment of 12 December 2026
  (open-math-agents, https://github.com/accorneroluca/open-math-agents) he gave the first proof that the
  optimum is not expressible by radicals in general (matrix `[[-1,1,1],[0,-2,1],[0,0,-3]]`, degree 9,
  Galois group `S_9`, extension to all `n ≥ 3`), the convexity reduction to rank one, counterexamples
  showing that rank one is not always optimal, and exact formulas for quadratic minimal polynomial. The
  priority of the mathematical statement is his. What is new here is a different instance, its
  elimination certificate, and the complete kernel-checked Lean formalization. See `ATTRIBUTION.md`.
- Context: MathOverflow question 286696, https://mathoverflow.net/questions/286696.

## Licenses

- Files derived from cslib-frontier (and Mathlib-style headers): Apache License 2.0, text in `LICENSE-APACHE`.
- Our own code and data: MIT, see `LICENSE-OURS.md`.
- The paper: CC BY 4.0 (Zenodo metadata).

The AI-use disclosure is given in the paper and in the Zenodo record notes.
