# Statement Fidelity & Scope Audit (`DEVIATIONS.md`)

- **Problem ID**: `mo-430056`
- **Catalog Tier**: `formalization` (Substantial Formalization)
- **Original Source**: [https://mathoverflow.net/questions/430056](https://mathoverflow.net/questions/430056) (MathOverflow topology question (elementary mechanization avoiding algebraic topology))
- **Frozen Formal Statement**: [`lean/OMAStatements/S_mo_430056.lean`](lean/OMAStatements/S_mo_430056.lean)
- **Statement Author**: `Sudharsan Rajendiran` (third-party frozen statement in `lefttosolve2/open-math-agents`)
- **Target Declaration**: `OMA.S_mo_430056.main`
- **Verified Resolution**: `OMA.solution : type_of% @OMA.S_mo_430056.main` (`proof`)
- **Proof SHA-256**: `8aecc5273c224a7d5714ef31306417a83f5acc7f2d1acc5a4f7a2fd2ab0fef9c`

## Frozen Main Theorem (`lean/OMAStatements/S_mo_430056.lean`)

```lean
theorem main :
    ∀ (n : ℕ) (D : Fin n → Set S2), (∀ i, IsClosedDisk (D i)) →
      ∀ x y : S2, x ∉ (⋃ i, interior (D i)) → y ∉ (⋃ i, interior (D i)) →
        (connectedComponentIn (⋃ i, interior (D i))ᶜ x =
            connectedComponentIn (⋃ i, interior (D i))ᶜ y ↔
          ¬ ∃ C : Set S2, IsJordanCurve C ∧ C ⊆ (⋃ i, interior (D i)) ∧ Separates C x y) := by
  sorry
```

## Scope & Deviations from the Original Problem

- **Scope Audit**: Exact match to MathOverflow #430056 for finite unions of closed topological disks on S^2.
- **Proof Technique Summary**: Elementary Sura-Bura separation, stereographic brick-wall grid loop construction, and explicit winding numbers (2,042 lines).

## Verification & Methodology Disclosure

- **AI Assistance Disclosure**: Problem exploration, proof decomposition, Lean 4 formalization, and manuscript drafting were assisted by AI/LLM agents under human curation and verification.
- **Trust Boundary**: Mathematical validity does **not** rely on any LLM claim. The complete proof (`lean/mo-430056.lean`) is verified independently inside the `leanprover/lean4:v4.33.1` kernel against the frozen third-party statement `OMA.S_mo_430056.main` on GitHub-hosted Ubuntu runners (`.github/workflows/lean-verify.yml`), using strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.
