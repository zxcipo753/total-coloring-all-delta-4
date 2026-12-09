module

public import TCC4.Contracts
public import TCC4.M6_DensePalette.ReservoirCompletion

@[expose] public section

/-!
# Worker `M6` (`DensePalette`): Prescribed Edge Palettes (`ℓ = 3`, Walk Density `1/5`)

Exports the pure-kernel proof `TCC4.M6.m6_proof : TCC4.M6Stmt`, completely self-contained
over `TCC4.Contracts`, `TCC4.ProbTools`, and Mathlib.
-/

namespace TCC4.M6

/-- Complete pure-kernel proof of the `M6` (`DensePalette`) contract `TCC4.M6Stmt`. -/
theorem m6_proof : TCC4.M6Stmt := m6_main

end TCC4.M6
