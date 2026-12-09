module

public import TCC4.SpecGate
public import TCC4.Contracts
public import TCC4.M1_VizingAndBlocks
public import TCC4.M2_ConcentrationAndPilot
public import TCC4.M3_OrdinaryStages
public import TCC4.M4_EarlyLLLAndReserve
public import TCC4.M5_LateAndCleanup
public import TCC4.M6_DensePalette

@[expose] public section

/-!
# Main Theorem Assembly (`SpecGate` ← `M1..M6`)

Wires together all six verified components (`M1_VizingAndBlocks`,
`M2_ConcentrationAndPilot`, `M3_OrdinaryStages`, `M4_EarlyLLLAndReserve`,
`M5_LateAndCleanup`, `M6_DensePalette`) to discharge every top-level
`TCC4.SpecGate` statement for arbitrary finite simple graphs `G : SimpleGraph V`
(`V : Type u`) with strictly standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

namespace TCC4

open TCC4.SpecGate

universe u

/-- **Theorem 1** (`Total coloring with three colors above the chromatic index`):
There is an absolute integer `d₀` such that every finite simple graph `G` with
`Δ(G) ≥ d₀` satisfies `χ''(G) ≤ χ'(G) + 3 ≤ Δ(G) + 4`, and in particular
`χ''(G) ≤ Δ(G) + 3` in Class 1 (`χ'(G) = Δ(G)`). -/
theorem total_coloring_theorem1 : TotalColoringStmt.{u} :=
  lift_totalColoring.{u}
    (theorem1_of_contracts
      TCC4.M1.m1_proof TCC4.M2.m2_proof TCC4.M3.m3_proof
      TCC4.M4.m4_proof TCC4.M5.m5_proof TCC4.M6.m6_proof)

/-- **Theorem 2(a)** (Prescribed seed with sparse neighborhoods). -/
theorem prescribed_seed_sparse : PrescribedSeedSparseStmt.{u} :=
  lift_prescribedSeedSparse.{u}
    (theorem2a_of_contracts
      TCC4.M1.m1_proof TCC4.M2.m2_proof TCC4.M3.m3_proof TCC4.M4.m4_proof)

/-- **Theorem 2(b)** (Prescribed seed with linear color surplus `q ≥ (1 + λ) Δ`). -/
theorem prescribed_seed_surplus : PrescribedSeedSurplusStmt.{u} :=
  lift_prescribedSeedSurplus.{u}
    (theorem2b_of_contracts
      TCC4.M1.m1_proof TCC4.M2.m2_proof TCC4.M3.m3_proof TCC4.M4.m4_proof)

/-- **Corollary to Theorem 2**: Under Theorem 2(a), every prescribed optimal
edge coloring extends to a `(χ'(G) + 3)`-total coloring by recoloring only
conflict edges, with conflict graph of maximum degree `≤ 3` and every component
a tree or unicyclic. -/
theorem prescribed_seed_corollary : PrescribedSeedCorollaryStmt.{u} :=
  lift_prescribedSeedCorollary.{u}
    (corollary2_of_contracts
      TCC4.M1.m1_proof TCC4.M2.m2_proof TCC4.M3.m3_proof
      TCC4.M4.m4_proof TCC4.M5.m5_proof)

/-- **Vizing's Edge-Coloring Theorem** on arbitrary `Fintype V`:
`χ'(G) ≤ Δ(G) + 1` for every finite simple graph `G`. -/
theorem vizing_theorem {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    chromaticIndex G ≤ G.maxDegree + 1 := by
  classical
  let N := Fintype.card V
  let G' := G.overFin (rfl : Fintype.card V = N)
  let iso := G.overFinIso (rfl : Fintype.card V = N)
  rw [chromaticIndex_eq_of_iso iso, iso.maxDegree_eq, chromaticIndex_le_iff]
  exact TCC4.M1.m1_proof.1 N G'

/-! ### Definitional `rfl` Spec-Gate Confirmations -/

/-- Definitional `rfl` check confirming that `total_coloring_theorem1` expands
directly to the un-wrapped Mathlib `SimpleGraph` statement of Theorem 1. -/
theorem spec_gate_rfl_theorem1 :
    TotalColoringStmt.{u} =
      (∃ d₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        d₀ ≤ G.maxDegree →
          totalChromaticNumber G ≤ chromaticIndex G + 3 ∧
          totalChromaticNumber G ≤ G.maxDegree + 4 ∧
          (chromaticIndex G = G.maxDegree → totalChromaticNumber G ≤ G.maxDegree + 3)) :=
  rfl

/-- Definitional `rfl` check for Theorem 2(a) (`PrescribedSeedSparseStmt`). -/
theorem spec_gate_rfl_seed_sparse :
    PrescribedSeedSparseStmt.{u} =
      (∀ ε : ℝ, 0 < ε →
        ∃ d₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          d₀ ≤ G.maxDegree →
          (∀ w : V, (neighborhoodEdgeCount G w : ℝ) ≤ (1 - ε) * ((G.maxDegree.choose 2 : ℕ) : ℝ)) →
          ∀ (q : ℕ) (φ : G.edgeSet → Fin q),
            G.maxDegree + 1 ≤ q →
            IsProperEdgeColoring G q φ →
            ∃ f : V → Fin q,
              IsProperVertexColoring G q f ∧ ∀ w : V, incomingLoad G φ f w ≤ 2) :=
  rfl

/-- Definitional `rfl` check for Theorem 2(b) (`PrescribedSeedSurplusStmt`). -/
theorem spec_gate_rfl_seed_surplus :
    PrescribedSeedSurplusStmt.{u} =
      (∀ lam : ℝ, 0 < lam →
        ∃ d₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          d₀ ≤ G.maxDegree →
          ∀ (q : ℕ) (φ : G.edgeSet → Fin q),
            (1 + lam) * (G.maxDegree : ℝ) ≤ (q : ℝ) →
            G.maxDegree + 1 ≤ q →
            IsProperEdgeColoring G q φ →
            ∃ f : V → Fin q,
              IsProperVertexColoring G q f ∧ ∀ w : V, incomingLoad G φ f w ≤ 2) :=
  rfl

/-- Definitional `rfl` check for the Corollary to Theorem 2 (`PrescribedSeedCorollaryStmt`). -/
theorem spec_gate_rfl_seed_corollary :
    PrescribedSeedCorollaryStmt.{u} =
      (∀ ε : ℝ, 0 < ε →
        ∃ d₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          d₀ ≤ G.maxDegree →
          (∀ w : V, (neighborhoodEdgeCount G w : ℝ) ≤ (1 - ε) * ((G.maxDegree.choose 2 : ℕ) : ℝ)) →
          ∀ (φ : G.edgeSet → Fin (chromaticIndex G)),
            IsProperEdgeColoring G (chromaticIndex G) φ →
            ∃ (fv : V → Fin (chromaticIndex G + 3))
              (fe : G.edgeSet → Fin (chromaticIndex G + 3)),
              IsTotalColoring G (chromaticIndex G + 3) fv fe ∧
              (∀ e : G.edgeSet,
                (∀ w ∈ (e : Sym2 V), fv w ≠ Fin.castLE (Nat.le_add_right _ 3) (φ e)) →
                  fe e = Fin.castLE (Nat.le_add_right _ 3) (φ e)) ∧
              (let φ' : G.edgeSet → Fin (chromaticIndex G + 3) :=
                  fun e => Fin.castLE (Nat.le_add_right _ 3) (φ e)
               let H := conflictGraph G φ' fv
               MaxDegreeLeThree H ∧
               EachComponentTreeOrUnicyclic H)) :=
  rfl

end TCC4
