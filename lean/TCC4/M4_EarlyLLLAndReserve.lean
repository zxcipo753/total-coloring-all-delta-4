module

public import TCC4.Contracts
public import TCC4.M4_EarlyLLLAndReserve.EarlyPhase
public import TCC4.M4_EarlyLLLAndReserve.ReserveInduction

@[expose] public section

/-!
# Worker `M4` Contract Export: Early-Phase LLL and Reserve Counting Induction

Combines `early_phase_exists` (Section 6–7 early-row unrevealed `h_*`-menus, static small-cut
prefix, stagewise collision erasure, zero outgoing sends, and Symmetric LLL) with
`reserve_phase_exists` (Section 7 hereditary reserve counting induction
`Z(X) ≥ (r_q / 25) Z(X \ {v})` and `SiteColoringOutput` assembly) to export
`TCC4.M4.m4_proof : TCC4.M4Stmt`.
-/

namespace TCC4.M4

/-- Complete pure-kernel proof of the `M4` worker contract `TCC4.M4Stmt`. -/
theorem m4_proof : TCC4.M4Stmt := by
  intro hLoc hExp p
  obtain ⟨d₀_early, hd₀_early⟩ := early_phase_exists hLoc hExp p
  obtain ⟨d₀_res, hd₀_res⟩ := reserve_phase_exists hExp p
  refine ⟨max d₀_early d₀_res, fun s hd st => ?_⟩
  have hd_e : d₀_early ≤ s.d := le_trans (le_max_left _ _) hd
  have hd_r : d₀_res ≤ s.d := le_trans (le_max_right _ _) hd
  obtain ⟨eo⟩ := hd₀_early s hd_e st
  exact hd₀_res s hd_r st eo

end TCC4.M4
