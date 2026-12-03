# A Formally Verified Elementary Proof of Jordan-Curve Separation for Complements of Open Disk Unions on the 2-Sphere

[![Lean 4 Kernel CI](https://github.com/h1neolzr7f/sphere-disk-complement-jordan/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/sphere-disk-complement-jordan/actions/workflows/lean-verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24770666.svg)](https://doi.org/10.5281/zenodo.24770666)
[![License: CC BY 4.0 / MIT](https://img.shields.io/badge/License-CC%20BY%204.0%20%2F%20MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-v4.33.1-blueviolet.svg)](lean/lean-toolchain)

**Authors:** `litangking` ([ORCID 0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X), corresponding: `dinglitangking@gmail.com`), `yv bian` ([ORCID 0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264)), `hanhai bei` ([ORCID 0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X)), `freeman` ([ORCID 0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297)), `12gg` ([ORCID 0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703)), `YAN SANG` ([ORCID 0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572)), `JKLORI` ([ORCID 0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972))  
**Affiliation:** Litang Academic Club (理塘学术俱乐部)  
**Preprint PDF:** [`paper/main.pdf`](paper/main.pdf)   · **Statement Audit:** [`DEVIATIONS.md`](DEVIATIONS.md)  
**Problem Reference:** [MathOverflow Question 430056](https://mathoverflow.net/questions/430056) (posed by Leon Staresinic; Lean 4 statement `OMA.S_mo_430056.main` credited to Sudharsan Rajendiran; proof submitted as PR `#185781` in `lefttosolve2/open-math-agents`)

## Formal Statement (Third-Party Frozen)

From [`lean/OMAStatements/S_mo_430056.lean`](lean/OMAStatements/S_mo_430056.lean) (third-party frozen statement by `Sudharsan Rajendiran`; see [`DEVIATIONS.md`](DEVIATIONS.md)):

```lean
theorem main :
    ∀ (n : ℕ) (D : Fin n → Set S2), (∀ i, IsClosedDisk (D i)) →
      ∀ x y : S2, x ∉ (⋃ i, interior (D i)) → y ∉ (⋃ i, interior (D i)) →
        (connectedComponentIn (⋃ i, interior (D i))ᶜ x =
            connectedComponentIn (⋃ i, interior (D i))ᶜ y ↔
          ¬ ∃ C : Set S2, IsJordanCurve C ∧ C ⊆ (⋃ i, interior (D i)) ∧ Separates C x y) := by
  sorry
```

## Main Result

Let $S^2 \subset \mathbb{R}^3$ be the unit 2-sphere, let $D_1, \dots, D_n \subset S^2$ be closed topological disks, and let $U = \bigcup_{i=1}^n \operatorname{int}(D_i)$. For any two points $x, y \in S^2 \setminus U$, we give a completely elementary, formally verified proof in Lean 4 of the equivalence:

> $x$ and $y$ lie in the same connected component of $S^2 \setminus U$ **if and only if** $U$ contains no Jordan curve separating $x$ and $y$.

### Proof Architecture & Key Highlights
- **Stronger Generalization for Arbitrary Open Sets:** The proof never uses the hypothesis that $U$ is a finite union of open topological disks—it establishes the equivalence for **any** open subset $U \subseteq S^2$, avoiding Alexander duality, singular homology, and the full Jordan Curve Theorem.
- **Trivalent Staggered $2 \times 1$ Brick-Wall Boundary Cycle (`brick_wall_cycle_exists`):** After splitting the compact Hausdorff space $U^c = K_1 \sqcup K_2$ via Šura-Bura's theorem, stereographically projecting $S^2 \setminus \{y\} \simeq \mathbb{C}$, and rescaling so $\operatorname{dist}(F_1, F_2) \ge 10$ with $z_0 = 1 + \frac{1}{2}i \in F_1$, the directed boundary $\partial S$ of the finite brick neighborhood $S$ has every vertex of in-degree $=$ out-degree $\in \{0, 1\}$. Cycle decomposition yields a simple rectilinear grid cycle $L$ disjoint from $F_1 \cup F_2$ crossing the left horizontal ray $R_- = \{(t, \frac{1}{2}) : t < 1\}$ an odd number of times.
- **Piecewise-Linear Jordan Embedding & Argument-Sum Winding Number (`gridCycle_isJordanCurve`, `gridCycle_winding_separates`):** Parameterizing $L$ via `AddCircle` produces a continuous injection $\gamma_{\mathbb{C}} : \mathbb{S}^1 \to \mathbb{C}$, and the argument-sum winding function $w(z) = \lfloor W(z)/(2\pi) + \frac{1}{2} \rfloor \in \mathbb{Z}$ is locally constant on $\mathbb{C} \setminus \operatorname{trace}(L)$, vanishes outside a large ball (extending continuously by $0$ at $y \in S^2$), and satisfies $w(z_0) \equiv 1 \pmod 2$, separating $x$ from $y$ on $S^2$.
- **Kernel Hygiene:** 2,042 lines (106,432 bytes), 6 lemmas/theorems, 7 definitions, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`; SHA-256 `8aecc5273c224a7d5714ef31306417a83f5acc7f2d1acc5a4f7a2fd2ab0fef9c`.

## Independent Reproduction

```bash
# 1. Run static Lean hygiene audit, 16-case local brick-wall parity audit, and 6-config S^2 computational replay
python3 scripts/01_verify_independent.py lean/mo-430056.lean reports/verification_report.json


# 2. Recompile paper/main.pdf from LaTeX source (requires tectonic)
python3 scripts/04_build_paper.py paper/main.tex
```

### Lean 4 Kernel Verification

```bash
cd lean
lake exe cache get
lake build OMAStatements.S_mo_430056
lake env lean mo-430056.lean
```

## Scope & Methodology Disclosure

- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Statement Fidelity**: Exact match to MathOverflow #430056 for finite unions of closed topological disks on S^2.
- **AI Assistance & Trust Boundary**: Open-access Zenodo preprint (not yet peer-reviewed by a traditional journal). Proof exploration, Lean 4 formalization, and manuscript drafting involved AI-assisted workflows under human curation; mathematical correctness rests solely on the Lean 4.33.1 kernel check against the frozen third-party statement (`OMA.S_mo_430056.main`) running publicly in [`.github/workflows/lean-verify.yml`](.github/workflows/lean-verify.yml) and the independent Python replay script. See [`DEVIATIONS.md`](DEVIATIONS.md).

## Repository Layout

| Path | Description |
|---|---|
| `paper/main.pdf`, `paper/main.tex`, `paper/refs.bib` | Publication-grade preprint PDF & LaTeX/BibTeX source |
| `lean/mo-430056.lean`, `lean/OMAStatements/S_mo_430056.lean` | Self-contained Lean 4.33.1 proof (`OMA.solution`) & statement |
| `scripts/01_verify_independent.py` | Independent stdlib-only Python hygiene & computational geometry verifier |
| `scripts/02_audit_prior_art.py` | Primary-source Zenodo / arXiv / OpenAlex / Left-to-Solve auditor |
| `scripts/03_review_harness.py` | Automated Claim-Evidence, Traceability, & Zenodo-readiness harness |
| `scripts/04_build_paper.py` | Tectonic LaTeX build + log QA + PNG preview renderer |
| `scripts/05_publish_zenodo.py` | Zenodo REST API deposition & DOI publisher |
| `reports/` | Independent verification, prior-art, & review harness reports |
