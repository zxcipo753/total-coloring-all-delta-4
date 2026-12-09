module

public import TCC4.M3_OrdinaryStages.SingleStage.LLL

@[expose] public section

/-!
# `M3`: Ordinary Stages (`OrdinaryStageState s j → Nonempty (OrdinaryStageState s (j + 1))`)

Exports `TCC4.M3.m3_proof : TCC4.M3Stmt`, assembling:
- Lemma 5.1 discrete-to-Poisson clock enclosure (`TCC4.M3_OrdinaryStages.ClockEnclosure`),
- Finite threshold discretization and local concentration wrapper (`TCC4.M3_OrdinaryStages.DiscreteThreshold`),
- Lemma 5.2 frozen-list nibble (`TCC4.M3_OrdinaryStages.FrozenListNibble.*`),
- Single-stage setup, expectations, locality, tail bounds, and Stage-`j` Symmetric LLL
  (`TCC4.M3_OrdinaryStages.SingleStage.*`).
-/

namespace TCC4.M3

/-- Proof of the `M3` contract advancing an `OrdinaryStageState` from stage `j` to `j + 1`. -/
theorem m3_proof : TCC4.M3Stmt := m3_advance

end TCC4.M3
