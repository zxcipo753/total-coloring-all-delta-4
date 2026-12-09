module

public import TCC4.M2_ConcentrationAndPilot.EfronStein
public import TCC4.M2_ConcentrationAndPilot.ExpJointTail
public import TCC4.M2_ConcentrationAndPilot.StageLayout

@[expose] public section

/-!
# Module `M2`: Local Concentration, Exponential Joint Tails, and Stage-0 Pilot Layout

Exports the full contract witness `TCC4.M2.m2_proof : TCC4.M2Stmt` assembling:
- `efron_stein_local_concentration : TCC4.LocalConcentrationStmt` (Section 3, Lemma 3.1),
- `exp_joint_tail : TCC4.ExpJointTailStmt` (Section 3 exponential joint prefix and MGF bounds),
- `stage0_exists` (Section 4 equalized pilot, two-anchor savings, Lemma 4.1 decorrelation,
  Step-1 LLL, and Steps 2–4 layout yielding `Nonempty (OrdinaryStageState s 0)`).
-/

namespace TCC4.M2

theorem m2_proof : TCC4.M2Stmt :=
  ⟨efron_stein_local_concentration, exp_joint_tail, stage0_exists⟩

end TCC4.M2
