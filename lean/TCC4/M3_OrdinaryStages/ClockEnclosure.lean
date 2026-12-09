module

public import TCC4.Params
public import TCC4.ProbTools.Inequalities
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Finset.Interval
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Clock Enclosure (Lemma 5.1) and Section 5–6 Parameter Inequalities

This module proves:
1. Alternating Taylor bounds for `Real.exp (-x)` (`x ≥ 0`).
2. Exact recurrence and monotonicity properties of `benchState`, `pBench`, `uBench`, `QBench`.
3. **Lemma 5.1**: For every `p : TCC4Params` and every `j ≤ p.B`, `0.33 < p.pBench j`,
   the terminal clock `∑ k ∈ Finset.range p.B, p.uBench k` lies in `(1.60124, 1.60126)`,
   and `p.pBench p.B ∈ (0.3411, 0.3412)`.
4. Uniform parameter inequalities for Section 5 (frozen-list nibble, list size & color-degree
   margins, head hit/double-hit rates, overflow and prefix budgets).
-/

namespace TCC4.M3

open scoped BigOperators
open TCC4 TCC4.ProbTools

noncomputable section

/-! ### 1. Alternating Taylor Bounds for `exp (-x)` -/

/-- Partial Taylor sum `∑_{k < n} (-x)^k / k!` for `exp (-x)`. -/
def taylorExpNeg (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-x) ^ k / (k.factorial : ℝ)

lemma taylorExpNeg_zero (x : ℝ) : taylorExpNeg 0 x = 0 := by
  simp [taylorExpNeg]

lemma taylorExpNeg_succ_at_zero (n : ℕ) : taylorExpNeg (n + 1) 0 = 1 := by
  unfold taylorExpNeg
  rw [Finset.sum_range_succ']
  simp

lemma hasDerivAt_taylorExpNeg_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (taylorExpNeg (n + 1)) (-taylorExpNeg n x) x := by
  unfold taylorExpNeg
  have hsum :
      (fun y : ℝ => ∑ k ∈ Finset.range (n + 1), (-y) ^ k / (k.factorial : ℝ)) =
      fun y : ℝ => 1 + ∑ k ∈ Finset.range n, (-y) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    ext y
    rw [Finset.sum_range_succ']
    simp [add_comm]
  rw [hsum]
  have hterm : ∀ k ∈ Finset.range n,
      HasDerivAt (fun y : ℝ => (-y) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (-((-x) ^ k / (k.factorial : ℝ))) x := by
    intro k _
    have h1 : HasDerivAt (fun y : ℝ => (-y) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (-x) ^ k * (-1)) x := by
      simpa using (hasDerivAt_neg x).fun_pow (k + 1)
    have h2 := h1.div_const (((k + 1).factorial : ℕ) : ℝ)
    convert h2 using 1
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
    field_simp [hk1, hkf]
  have hfin := HasDerivAt.fun_sum hterm
  have h1 := (hasDerivAt_const x (1 : ℝ)).add hfin
  convert h1 using 1
  simp [Finset.sum_neg_distrib]

/-- Alternating Taylor enclosure for `Real.exp (-x)` on `x ≥ 0`:
for even `n`, `taylorExpNeg n x ≤ exp (-x)`; for odd `n`, `exp (-x) ≤ taylorExpNeg n x`. -/
lemma taylorExpNeg_alternating :
    ∀ (n : ℕ) (x : ℝ), 0 ≤ x →
      (Even n → taylorExpNeg n x ≤ Real.exp (-x)) ∧
      (Odd n → Real.exp (-x) ≤ taylorExpNeg n x)
  | 0 => fun x _ => by
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      rw [taylorExpNeg_zero]
      exact (Real.exp_pos (-x)).le
  | n + 1 => fun x hx => by
      have ih := taylorExpNeg_alternating n
      let d : ℝ → ℝ := fun y => taylorExpNeg (n + 1) y - Real.exp (-y)
      have hd_deriv : ∀ y, HasDerivAt d (-(taylorExpNeg n y - Real.exp (-y))) y := by
        intro y
        have h1 := hasDerivAt_taylorExpNeg_succ n y
        have h2 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-y)) y := by
          simpa using (hasDerivAt_neg y).exp
        have h3 := h1.sub h2
        convert h3 using 1
        ring
      have hd0 : d 0 = 0 := by
        simp [d, taylorExpNeg_succ_at_zero]
      constructor
      · intro heven
        have hodd : Odd n := by
          rcases heven with ⟨k, hk⟩
          refine ⟨k - 1, ?_⟩
          omega
        have hanti : AntitoneOn d (Set.Ici 0) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
            (fun y _ => (hd_deriv y).continuousAt.continuousWithinAt)
            (fun y _ => (hd_deriv y).hasDerivWithinAt)
            (fun y hy => by
              rw [interior_Ici] at hy
              have hle := (ih y (Set.mem_Ioi.1 hy).le).2 hodd
              linarith)
        have hdx := hanti (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
        rw [hd0] at hdx
        dsimp [d] at hdx
        linarith
      · intro hodd
        have heven : Even n := by
          rcases hodd with ⟨k, hk⟩
          exact ⟨k, by omega⟩
        have hmono : MonotoneOn d (Set.Ici 0) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
            (fun y _ => (hd_deriv y).continuousAt.continuousWithinAt)
            (fun y _ => (hd_deriv y).hasDerivWithinAt)
            (fun y hy => by
              rw [interior_Ici] at hy
              have hle := (ih y (Set.mem_Ioi.1 hy).le).1 heven
              linarith)
        have hdx := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
        rw [hd0] at hdx
        dsimp [d] at hdx
        linarith

lemma taylorExpNeg_le_exp {m : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    taylorExpNeg (2 * m) x ≤ Real.exp (-x) :=
  (taylorExpNeg_alternating (2 * m) x hx).1 ⟨m, by omega⟩

lemma exp_le_taylorExpNeg {m : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ taylorExpNeg (2 * m + 1) x :=
  (taylorExpNeg_alternating (2 * m + 1) x hx).2 ⟨m, rfl⟩

/-! ### 2. Continuous Poisson Benchmark Functions `P_pois` and `H₁` -/

def a₀ : ℝ := 1 - TCC4Params.π₁ * TCC4Params.γ
def a₁ : ℝ := TCC4Params.π₂ * (1 - TCC4Params.γ)

lemma a₀_eq : a₀ = (9944 : ℝ) / 10000 := by
  unfold a₀ TCC4Params.π₁ TCC4Params.γ; norm_num

lemma a₁_eq : a₁ = (4356 : ℝ) / 10000 := by
  unfold a₁ TCC4Params.π₂ TCC4Params.γ; norm_num

/-- Continuous Poisson nonfull probability `P(y) = e^{-y} (a₀ + a₁ y)`. -/
def P_pois (y : ℝ) : ℝ :=
  Real.exp (-y) * (a₀ + a₁ * y)

/-- Continuous Poisson integrated nonfull probability `H₁(y) = ∫₀^y P(t) dt`. -/
def H₁ (y : ℝ) : ℝ :=
  a₀ + a₁ - Real.exp (-y) * (a₀ + a₁ + a₁ * y)

lemma H₁_zero : H₁ 0 = 0 := by
  simp [H₁]

lemma hasDerivAt_P_pois (y : ℝ) :
    HasDerivAt P_pois (Real.exp (-y) * (a₁ - a₀ - a₁ * y)) y := by
  unfold P_pois
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-y)) y := by
    simpa using (hasDerivAt_neg y).exp
  have h2 : HasDerivAt (fun t : ℝ => a₀ + a₁ * t) a₁ y := by
    simpa using ((hasDerivAt_id y).const_mul a₁).const_add a₀
  have h3 := h1.mul h2
  convert h3 using 1
  ring

lemma hasDerivAt_H₁ (y : ℝ) : HasDerivAt H₁ (P_pois y) y := by
  unfold H₁ P_pois
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-y)) y := by
    simpa using (hasDerivAt_neg y).exp
  have h2 : HasDerivAt (fun t : ℝ => a₀ + a₁ + a₁ * t) a₁ y := by
    simpa using ((hasDerivAt_id y).const_mul a₁).const_add (a₀ + a₁)
  have h3 := (hasDerivAt_const y (a₀ + a₁)).sub (h1.mul h2)
  convert h3 using 1
  ring

lemma P_pois_deriv_bounds {y : ℝ} (hy : 0 ≤ y) :
    -1 ≤ Real.exp (-y) * (a₁ - a₀ - a₁ * y) ∧
    Real.exp (-y) * (a₁ - a₀ - a₁ * y) ≤ 0 := by
  have ha0 : a₀ = (9944 : ℝ) / 10000 := a₀_eq
  have ha1 : a₁ = (4356 : ℝ) / 10000 := a₁_eq
  have hexp_pos : 0 < Real.exp (-y) := Real.exp_pos _
  constructor
  · have hlin : a₀ - a₁ + a₁ * y ≤ Real.exp y := by
      have h1 : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
      rw [ha0, ha1]
      linarith
    have hmul : Real.exp (-y) * (a₀ - a₁ + a₁ * y) ≤ Real.exp (-y) * Real.exp y :=
      mul_le_mul_of_nonneg_left hlin hexp_pos.le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  · have hneg : a₁ - a₀ - a₁ * y ≤ 0 := by rw [ha0, ha1]; linarith
    exact mul_nonpos_of_nonneg_of_nonpos hexp_pos.le hneg

lemma P_pois_antitone : AntitoneOn P_pois (Set.Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun y _ => (hasDerivAt_P_pois y).continuousAt.continuousWithinAt)
    (fun y _ => (hasDerivAt_P_pois y).hasDerivWithinAt)
    (fun y hy => by
      rw [interior_Ici] at hy
      exact (P_pois_deriv_bounds (Set.mem_Ioi.1 hy).le).2)

lemma P_pois_lipschitz_lower {z t : ℝ} (hz : 0 ≤ z) (hzt : z ≤ t) :
    -(t - z) ≤ P_pois t - P_pois z := by
  let g : ℝ → ℝ := fun y => P_pois y + y
  have hg_deriv : ∀ y, HasDerivAt g (Real.exp (-y) * (a₁ - a₀ - a₁ * y) + 1) y := fun y =>
    (hasDerivAt_P_pois y).add (hasDerivAt_id y)
  have hg_mono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun y _ => (hg_deriv y).continuousAt.continuousWithinAt)
      (fun y _ => (hg_deriv y).hasDerivWithinAt)
      (fun y hy => by
        rw [interior_Ici] at hy
        linarith [(P_pois_deriv_bounds (Set.mem_Ioi.1 hy).le).1])
  have hle := hg_mono hz (hz.trans hzt) hzt
  dsimp [g] at hle
  linarith

lemma H₁_monotone : MonotoneOn H₁ (Set.Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun y _ => (hasDerivAt_H₁ y).continuousAt.continuousWithinAt)
    (fun y _ => (hasDerivAt_H₁ y).hasDerivWithinAt)
    (fun y hy => by
      rw [interior_Ici] at hy
      unfold P_pois
      rw [a₀_eq, a₁_eq]
      have hy0 : 0 ≤ y := (Set.mem_Ioi.1 hy).le
      positivity)

/-- Elementary trapezoid-style increment bound on `H₁` without Riemann integration:
`|H₁(z + u) - H₁(z) - P_pois(z) * u| ≤ u ^ 2 / 2` for `z ≥ 0, u ≥ 0`. -/
lemma H₁_increment_bound {z u : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u) :
    |(H₁ (z + u) - H₁ z) - P_pois z * u| ≤ u ^ 2 / 2 := by
  let fHi : ℝ → ℝ := fun t => H₁ t - H₁ z - P_pois z * (t - z)
  have hfHi_deriv : ∀ t, HasDerivAt fHi (P_pois t - P_pois z) t := by
    intro t
    have h1 := (hasDerivAt_H₁ t).sub (hasDerivAt_const t (H₁ z))
    have h2 : HasDerivAt (fun s : ℝ => P_pois z * (s - z)) (P_pois z) t := by
      simpa using ((hasDerivAt_id t).sub_const z).const_mul (P_pois z)
    have h3 := h1.sub h2
    convert h3 using 1
    ring
  have hfHi_anti : AntitoneOn fHi (Set.Ici z) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici z)
      (fun t _ => (hfHi_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hfHi_deriv t).hasDerivWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        have hle := P_pois_antitone hz (hz.trans (Set.mem_Ioi.1 ht).le) (Set.mem_Ioi.1 ht).le
        linarith)
  have hupper : H₁ (z + u) - H₁ z - P_pois z * u ≤ 0 := by
    have h := hfHi_anti (show z ∈ Set.Ici z from le_rfl)
      (show z + u ∈ Set.Ici z by simp [Set.mem_Ici, hu]) (by linarith)
    dsimp [fHi] at h
    linarith
  let fLo : ℝ → ℝ := fun t => H₁ t - H₁ z - P_pois z * (t - z) + (t - z) ^ 2 / 2
  have hfLo_deriv : ∀ t, HasDerivAt fLo (P_pois t - P_pois z + (t - z)) t := by
    intro t
    have hsq : HasDerivAt (fun s : ℝ => (s - z) ^ 2 / 2) (t - z) t := by
      have hsub : HasDerivAt (fun s : ℝ => s - z) 1 t := by
        simpa using (hasDerivAt_id t).sub_const z
      have hp := (hsub.pow 2).div_const 2
      convert hp using 1
      ring
    exact (hfHi_deriv t).add hsq
  have hfLo_mono : MonotoneOn fLo (Set.Ici z) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici z)
      (fun t _ => (hfLo_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hfLo_deriv t).hasDerivWithinAt)
      (fun t ht => by
        rw [interior_Ici] at ht
        have hlip := P_pois_lipschitz_lower hz (Set.mem_Ioi.1 ht).le
        linarith)
  have hlower : -(u ^ 2 / 2) ≤ H₁ (z + u) - H₁ z - P_pois z * u := by
    have h := hfLo_mono (show z ∈ Set.Ici z from le_rfl)
      (show z + u ∈ Set.Ici z by simp [Set.mem_Ici, hu]) (by linarith)
    dsimp [fLo] at h
    have hsimp : z + u - z = u := by ring
    rw [hsimp] at h
    simp only [sub_self, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero] at h
    linarith
  rw [abs_le]
  exact ⟨hlower, hupper.trans (by positivity)⟩

/-! ### 3. Discrete vs. Continuous Poisson Benchmark Comparison -/

/-- Continuous Poisson `(q0, q1)` state at clock `z`. -/
def poisState (z : ℝ) : ℝ × ℝ :=
  ((1 - TCC4Params.γ) * Real.exp (-z), (TCC4Params.γ + (1 - TCC4Params.γ) * z) * Real.exp (-z))

lemma poisState_zero : poisState 0 = (1 - TCC4Params.γ, TCC4Params.γ) := by
  simp [poisState]

lemma poisState_nonfull (z : ℝ) :
    (poisState z).1 + TCC4Params.π₂ * (poisState z).2 = P_pois z := by
  unfold poisState P_pois a₀ a₁ TCC4Params.π₁ TCC4Params.π₂
  ring

lemma poisState_sum_le_one {z : ℝ} (hz : 0 ≤ z) :
    (poisState z).1 + (poisState z).2 ≤ 1 := by
  unfold poisState
  have h1 : 1 - TCC4Params.γ + (TCC4Params.γ + (1 - TCC4Params.γ) * z) ≤ Real.exp z := by
    have hγ : 0 ≤ TCC4Params.γ := by unfold TCC4Params.γ; norm_num
    have hexp : z + 1 ≤ Real.exp z := Real.add_one_le_exp z
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-z)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

lemma poisState_nonneg {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ (poisState z).1 ∧ 0 ≤ (poisState z).2 := by
  unfold poisState TCC4Params.γ
  constructor <;> positivity

/-- Weighted `ℓ¹` norm `|δ0| + (1/2) |δ1|` that contracts under discrete transitions
and incurs at most `u^2` one-step Poisson discretization error. -/
def stateDist (r s : ℝ × ℝ) : ℝ :=
  |r.1 - s.1| + (1 / 2 : ℝ) * |r.2 - s.2|

/-- One discrete Bernoulli(`u`) step on `(q0, q1)`. -/
def discStep (u : ℝ) (r : ℝ × ℝ) : ℝ × ℝ :=
  (r.1 * (1 - u), r.2 * (1 - u) + r.1 * u)

lemma discStep_contraction {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (r s : ℝ × ℝ) :
    stateDist (discStep u r) (discStep u s) ≤ stateDist r s := by
  unfold stateDist discStep
  have h1u : 0 ≤ 1 - u := by linarith
  have h1 : |r.1 * (1 - u) - s.1 * (1 - u)| = (1 - u) * |r.1 - s.1| := by
    rw [show r.1 * (1 - u) - s.1 * (1 - u) = (1 - u) * (r.1 - s.1) by ring,
      abs_mul, abs_of_nonneg h1u]
  have h2 : |(r.2 * (1 - u) + r.1 * u) - (s.2 * (1 - u) + s.1 * u)| ≤
      (1 - u) * |r.2 - s.2| + u * |r.1 - s.1| := by
    calc
      |(r.2 * (1 - u) + r.1 * u) - (s.2 * (1 - u) + s.1 * u)|
          = |(1 - u) * (r.2 - s.2) + u * (r.1 - s.1)| := by ring_nf
      _ ≤ |(1 - u) * (r.2 - s.2)| + |u * (r.1 - s.1)| := abs_add_le _ _
      _ = (1 - u) * |r.2 - s.2| + u * |r.1 - s.1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1u, abs_of_nonneg hu0]
  have h3 : 0 ≤ |r.1 - s.1| := abs_nonneg _
  have h4 : 0 ≤ |r.2 - s.2| := abs_nonneg _
  nlinarith

lemma discStep_pois_error {z u : ℝ} (hz : 0 ≤ z) (hu0 : 0 ≤ u) :
    stateDist (discStep u (poisState z)) (poisState (z + u)) ≤ u ^ 2 := by
  have hr := poisState_nonneg hz
  have hsum := poisState_sum_le_one hz
  set r0 := (poisState z).1
  set r1 := (poisState z).2
  have hpois1 : (poisState (z + u)).1 = r0 * Real.exp (-u) := by
    dsimp [r0, poisState]
    rw [neg_add, Real.exp_add]
    ring
  have hpois2 : (poisState (z + u)).2 = r1 * Real.exp (-u) + r0 * u * Real.exp (-u) := by
    dsimp [r0, r1, poisState]
    rw [neg_add, Real.exp_add]
    ring
  have he1 : 0 ≤ Real.exp (-u) - (1 - u) := by
    linarith [Real.one_sub_le_exp_neg u]
  have he2 : Real.exp (-u) - (1 - u) ≤ u ^ 2 / 2 := by
    linarith [exp_neg_le_one_sub_add_half_sq hu0]
  have he3 : 0 ≤ 1 - Real.exp (-u) := by
    have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have he4 : 1 - Real.exp (-u) ≤ u := by
    linarith [Real.one_sub_le_exp_neg u]
  have hd1 : |(discStep u (poisState z)).1 - (poisState (z + u)).1| ≤ r0 * (u ^ 2 / 2) := by
    rw [hpois1]
    dsimp [discStep]
    rw [show r0 * (1 - u) - r0 * Real.exp (-u) = -(r0 * (Real.exp (-u) - (1 - u))) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg hr.1 he1)]
    exact mul_le_mul_of_nonneg_left he2 hr.1
  have hd2 : |(discStep u (poisState z)).2 - (poisState (z + u)).2| ≤
      r1 * (u ^ 2 / 2) + r0 * u ^ 2 := by
    rw [hpois2]
    dsimp [discStep]
    calc
      |r1 * (1 - u) + r0 * u - (r1 * Real.exp (-u) + r0 * u * Real.exp (-u))|
          = |-(r1 * (Real.exp (-u) - (1 - u))) + r0 * u * (1 - Real.exp (-u))| := by ring_nf
      _ ≤ |-(r1 * (Real.exp (-u) - (1 - u)))| + |r0 * u * (1 - Real.exp (-u))| := abs_add_le _ _
      _ = r1 * (Real.exp (-u) - (1 - u)) + r0 * u * (1 - Real.exp (-u)) := by
        rw [abs_neg, abs_of_nonneg (mul_nonneg hr.2 he1),
          abs_of_nonneg (mul_nonneg (mul_nonneg hr.1 hu0) he3)]
      _ ≤ r1 * (u ^ 2 / 2) + r0 * u * u := by
        exact add_le_add (mul_le_mul_of_nonneg_left he2 hr.2)
          (mul_le_mul_of_nonneg_left he4 (mul_nonneg hr.1 hu0))
      _ = r1 * (u ^ 2 / 2) + r0 * u ^ 2 := by ring
  unfold stateDist
  nlinarith [sq_nonneg u]

lemma abs_nonfull_diff_le_stateDist (r s : ℝ × ℝ) :
    |(r.1 + TCC4Params.π₂ * r.2) - (s.1 + TCC4Params.π₂ * s.2)| ≤ stateDist r s := by
  unfold stateDist TCC4Params.π₂
  have h1 : |(r.1 + (44 : ℝ) / 100 * r.2) - (s.1 + (44 : ℝ) / 100 * s.2)| =
      |(r.1 - s.1) + (44 : ℝ) / 100 * (r.2 - s.2)| := by ring_nf
  rw [h1]
  calc
    |(r.1 - s.1) + (44 : ℝ) / 100 * (r.2 - s.2)|
        ≤ |r.1 - s.1| + |(44 : ℝ) / 100 * (r.2 - s.2)| := abs_add_le _ _
    _ = |r.1 - s.1| + (44 : ℝ) / 100 * |r.2 - s.2| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (44 : ℝ) / 100)]
    _ ≤ |r.1 - s.1| + (1 / 2 : ℝ) * |r.2 - s.2| := by
      nlinarith [abs_nonneg (r.2 - s.2)]

/-! ### 4. Uniform Scaling Bounds on `TCC4Params` -/

lemma η_le (p : TCC4Params) : p.η ≤ (1 : ℝ) / (10 : ℝ) ^ 21 := by
  unfold TCC4Params.η TCC4Params.r
  have h := p.ε₀_le
  norm_num at h ⊢
  linarith

lemma min_η_σ_le (p : TCC4Params) : min p.η p.σ ≤ (1 : ℝ) / (10 : ℝ) ^ 21 :=
  (min_le_left _ _).trans (η_le p)

lemma B_ge_real (p : TCC4Params) : (25 : ℝ) * (10 : ℝ) ^ 33 ≤ (p.B : ℝ) := by
  have hceil : (10 : ℝ) ^ 8 * ((p.hstar : ℝ) ^ 2) / min p.η p.σ ≤ (p.B : ℝ) :=
    Nat.le_ceil _
  have hh : (500 : ℝ) ≤ (p.hstar : ℝ) := by exact_mod_cast p.hstar_ge_500
  have hm_pos : 0 < min p.η p.σ := lt_min p.η_pos p.σ_pos
  have hm_le : min p.η p.σ ≤ (1 : ℝ) / (10 : ℝ) ^ 21 := min_η_σ_le p
  have h1 : (10 : ℝ) ^ 8 * (500 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 8 * (p.hstar : ℝ) ^ 2 := by
    nlinarith
  have h2 : (10 : ℝ) ^ 8 * (500 : ℝ) ^ 2 / ((1 : ℝ) / (10 : ℝ) ^ 21) ≤
      (10 : ℝ) ^ 8 * (p.hstar : ℝ) ^ 2 / min p.η p.σ := by
    calc
      (10 : ℝ) ^ 8 * (500 : ℝ) ^ 2 / ((1 : ℝ) / (10 : ℝ) ^ 21)
          ≤ (10 : ℝ) ^ 8 * (p.hstar : ℝ) ^ 2 / ((1 : ℝ) / (10 : ℝ) ^ 21) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ (10 : ℝ) ^ 8 * (p.hstar : ℝ) ^ 2 / min p.η p.σ :=
        div_le_div_of_nonneg_left (by positivity) hm_pos hm_le
  have h3 : (25 : ℝ) * (10 : ℝ) ^ 33 ≤ (10 : ℝ) ^ 8 * (500 : ℝ) ^ 2 / ((1 : ℝ) / (10 : ℝ) ^ 21) := by
    norm_num
  exact h3.trans (h2.trans hceil)

lemma inv_B_le (p : TCC4Params) : (1 : ℝ) / (p.B : ℝ) ≤ (1 : ℝ) / (10 : ℝ) ^ 30 := by
  have hB : (10 : ℝ) ^ 30 ≤ (p.B : ℝ) := by linarith [B_ge_real p]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hB

lemma hstar_sq_div_B_le (p : TCC4Params) :
    ((p.hstar : ℝ) ^ 2) / (p.B : ℝ) ≤ min p.η p.σ / (10 : ℝ) ^ 8 := by
  have hceil : (10 : ℝ) ^ 8 * ((p.hstar : ℝ) ^ 2) / min p.η p.σ ≤ (p.B : ℝ) :=
    Nat.le_ceil _
  have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  have hm_pos : 0 < min p.η p.σ := lt_min p.η_pos p.σ_pos
  rw [div_le_iff₀ hB_pos]
  rw [div_le_iff₀ hm_pos] at hceil
  nlinarith

lemma B_mul_v₀_le (p : TCC4Params) :
    (p.B : ℝ) * p.v₀ ≤ min p.η p.σ / (10 : ℝ) ^ 8 := by
  have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  have hEq : (p.B : ℝ) * p.v₀ = ((p.hstar : ℝ) ^ 2) / (p.B : ℝ) := by
    unfold TCC4Params.v₀
    field_simp [hB_pos.ne']
  rw [hEq]
  exact hstar_sq_div_B_le p

/-! ### 5. Certified Rational Evaluations of `P_pois` and `H₁` -/

private lemma exp_neg_162_lo : (19789869 : ℝ) / 100000000 ≤ Real.exp (-(162 / 100 : ℝ)) := by
  have h := taylorExpNeg_le_exp (m := 8) (x := (162 : ℝ) / 100) (by norm_num)
  refine le_trans ?_ h
  unfold taylorExpNeg
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma exp_neg_162_hi : Real.exp (-(162 / 100 : ℝ)) ≤ (19789871 : ℝ) / 100000000 := by
  have h := exp_le_taylorExpNeg (m := 8) (x := (162 : ℝ) / 100) (by norm_num)
  refine le_trans h ?_
  unfold taylorExpNeg
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma exp_neg_163_lo : (19592957 : ℝ) / 100000000 ≤ Real.exp (-(163 / 100 : ℝ)) := by
  have h := taylorExpNeg_le_exp (m := 8) (x := (163 : ℝ) / 100) (by norm_num)
  refine le_trans ?_ h
  unfold taylorExpNeg
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma exp_neg_160124_lo :
    (20164632 : ℝ) / 100000000 ≤ Real.exp (-(160124 / 100000 : ℝ)) := by
  have h := taylorExpNeg_le_exp (m := 8) (x := (160124 : ℝ) / 100000) (by norm_num)
  refine le_trans ?_ h
  unfold taylorExpNeg
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma exp_neg_160124_hi :
    Real.exp (-(160124 / 100000 : ℝ)) ≤ (20164633 : ℝ) / 100000000 := by
  have h := exp_le_taylorExpNeg (m := 8) (x := (160124 : ℝ) / 100000) (by norm_num)
  refine le_trans h ?_
  unfold taylorExpNeg
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma exp_neg_160126_lo :
    (20164228 : ℝ) / 100000000 ≤ Real.exp (-(160126 / 100000 : ℝ)) := by
  have h := taylorExpNeg_le_exp (m := 8) (x := (160126 : ℝ) / 100000) (by norm_num)
  refine le_trans ?_ h
  unfold taylorExpNeg
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma exp_neg_160126_hi :
    Real.exp (-(160126 / 100000 : ℝ)) ≤ (20164229 : ℝ) / 100000000 := by
  have h := exp_le_taylorExpNeg (m := 8) (x := (160126 : ℝ) / 100000) (by norm_num)
  refine le_trans h ?_
  unfold taylorExpNeg
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma H₁_162_gt : TCC4Params.C + (1 : ℝ) / 1000 < H₁ ((162 : ℝ) / 100) := by
  unfold H₁ TCC4Params.C
  rw [a₀_eq, a₁_eq]
  linarith [exp_neg_162_hi]

lemma P_pois_163_gt : (33 : ℝ) / 100 + (1 : ℝ) / 1000 < P_pois ((163 : ℝ) / 100) := by
  unfold P_pois
  rw [a₀_eq, a₁_eq]
  linarith [exp_neg_163_lo]

lemma H₁_160124_lt : H₁ ((160124 : ℝ) / 100000) + (1 : ℝ) / 1000000 < TCC4Params.C := by
  unfold H₁ TCC4Params.C
  rw [a₀_eq, a₁_eq]
  linarith [exp_neg_160124_lo]

lemma H₁_160126_gt : TCC4Params.C + (1 : ℝ) / 1000000 < H₁ ((160126 : ℝ) / 100000) := by
  unfold H₁ TCC4Params.C
  rw [a₀_eq, a₁_eq]
  linarith [exp_neg_160126_hi]

lemma P_pois_160126_gt : (3411 : ℝ) / 10000 + (1 : ℝ) / 1000000 < P_pois ((160126 : ℝ) / 100000) := by
  unfold P_pois
  rw [a₀_eq, a₁_eq]
  linarith [exp_neg_160126_lo]

lemma P_pois_160124_lt : P_pois ((160124 : ℝ) / 100000) + (1 : ℝ) / 1000000 < (3412 : ℝ) / 10000 := by
  unfold P_pois
  rw [a₀_eq, a₁_eq]
  linarith [exp_neg_160124_hi]

/-! ### 6. Lemma 5.1: Discrete-to-Poisson Clock Enclosure -/

/-- Partial clock sum `z_j = ∑_{k < j} uBench p k`. -/
def clockSum (p : TCC4Params) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, p.uBench k

/-- Sum of squared benchmark steps `∑_{k < j} (uBench p k)^2`. -/
def clockSqSum (p : TCC4Params) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, (p.uBench k) ^ 2

lemma benchState_succ_eq (p : TCC4Params) (j : ℕ) :
    p.benchState (j + 1) = discStep (p.uBench j) (p.benchState j) := by
  rfl

/-- Main inductive bootstrap for Lemma 5.1 (`0 ≤ j ≤ p.B`). -/
theorem clock_bootstrap (p : TCC4Params) :
    ∀ j : ℕ, j ≤ p.B →
      (33 : ℝ) / 100 < p.pBench j ∧
      0 ≤ clockSum p j ∧
      clockSum p j < (162 : ℝ) / 100 ∧
      clockSqSum p j ≤ (j : ℝ) * ((304 : ℝ) / 100 / (p.B : ℝ)) ^ 2 ∧
      stateDist (p.benchState j) (poisState (clockSum p j)) ≤ clockSqSum p j ∧
      |H₁ (clockSum p j) - TCC4Params.C * (j : ℝ) / (p.B : ℝ)| ≤
        (1 / 2 : ℝ) * clockSqSum p j + clockSqSum p j * clockSum p j := by
  have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  have hinvB : (1 : ℝ) / (p.B : ℝ) ≤ (1 : ℝ) / (10 : ℝ) ^ 30 := inv_B_le p
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold TCC4Params.pBench TCC4Params.benchState TCC4Params.π₂ TCC4Params.γ
      norm_num
    · simp [clockSum]
    · simp [clockSum]
    · simp [clockSqSum]
    · simp [clockSum, clockSqSum, stateDist, TCC4Params.benchState, poisState]
    · simp [clockSum, clockSqSum, H₁_zero]
  | succ k ih =>
    intro hkB
    obtain ⟨hpk, hzk0, hzk162, hsqk, hdistk, hH1k⟩ := ih (Nat.le_of_succ_le hkB)
    have huk_pos : 0 < p.uBench k := by
      unfold TCC4Params.uBench TCC4Params.C
      positivity
    have huk_lt : p.uBench k < (304 : ℝ) / 100 / (p.B : ℝ) := by
      unfold TCC4Params.uBench TCC4Params.C
      rw [div_lt_div_iff₀ (mul_pos hB_pos (by linarith)) hB_pos]
      nlinarith
    have huk_le1 : p.uBench k ≤ 1 := by
      have : (304 : ℝ) / 100 / (p.B : ℝ) ≤ 1 := by
        rw [div_le_one hB_pos]
        linarith [B_ge_real p]
      linarith
    have hzk1_eq : clockSum p (k + 1) = clockSum p k + p.uBench k := by
      simp [clockSum, Finset.sum_range_succ]
    have hsq1_eq : clockSqSum p (k + 1) = clockSqSum p k + (p.uBench k) ^ 2 := by
      simp [clockSqSum, Finset.sum_range_succ]
    have hzk1_0 : 0 ≤ clockSum p (k + 1) := by linarith
    have hzk1_163 : clockSum p (k + 1) < (163 : ℝ) / 100 := by
      have hu_small : p.uBench k < (1 : ℝ) / 100 := by
        have h1 : (304 : ℝ) / 100 / (p.B : ℝ) = (304 : ℝ) / 100 * ((1 : ℝ) / (p.B : ℝ)) := by ring
        nlinarith
      linarith
    have hsq1_le : clockSqSum p (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * ((304 : ℝ) / 100 / (p.B : ℝ)) ^ 2 := by
      rw [hsq1_eq, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have hsq_u : (p.uBench k) ^ 2 ≤ ((304 : ℝ) / 100 / (p.B : ℝ)) ^ 2 := by
        nlinarith
      linarith
    have hsq1_lt_10B : clockSqSum p (k + 1) < (10 : ℝ) / (p.B : ℝ) := by
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (p.B : ℝ) := by exact_mod_cast hkB
      have h1 : ((k + 1 : ℕ) : ℝ) * ((304 : ℝ) / 100 / (p.B : ℝ)) ^ 2 ≤
          (p.B : ℝ) * ((304 : ℝ) / 100 / (p.B : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hk1_le (sq_nonneg _)
      have h2 : (p.B : ℝ) * ((304 : ℝ) / 100 / (p.B : ℝ)) ^ 2 =
          ((304 : ℝ) / 100) ^ 2 / (p.B : ℝ) := by
        field_simp [hB_pos.ne']
      have h3 : ((304 : ℝ) / 100) ^ 2 / (p.B : ℝ) < (10 : ℝ) / (p.B : ℝ) :=
        div_lt_div_of_pos_right (by norm_num) hB_pos
      linarith
    have hdist1 : stateDist (p.benchState (k + 1)) (poisState (clockSum p (k + 1))) ≤
        clockSqSum p (k + 1) := by
      rw [benchState_succ_eq, hzk1_eq, hsq1_eq]
      have htri : ∀ a b c : ℝ × ℝ, stateDist a c ≤ stateDist a b + stateDist b c := by
        intro a b c
        unfold stateDist
        have h1 : |a.1 - c.1| ≤ |a.1 - b.1| + |b.1 - c.1| := by
          simpa [sub_add_sub_cancel] using abs_add_le (a.1 - b.1) (b.1 - c.1)
        have h2 : |a.2 - c.2| ≤ |a.2 - b.2| + |b.2 - c.2| := by
          simpa [sub_add_sub_cancel] using abs_add_le (a.2 - b.2) (b.2 - c.2)
        linarith
      have hstep1 := discStep_contraction huk_pos.le huk_le1 (p.benchState k) (poisState (clockSum p k))
      have hstep2 := discStep_pois_error hzk0 huk_pos.le
      calc
        stateDist (discStep (p.uBench k) (p.benchState k)) (poisState (clockSum p k + p.uBench k))
            ≤ stateDist (discStep (p.uBench k) (p.benchState k))
                (discStep (p.uBench k) (poisState (clockSum p k))) +
              stateDist (discStep (p.uBench k) (poisState (clockSum p k)))
                (poisState (clockSum p k + p.uBench k)) := htri _ _ _
        _ ≤ stateDist (p.benchState k) (poisState (clockSum p k)) + (p.uBench k) ^ 2 :=
          add_le_add hstep1 hstep2
        _ ≤ clockSqSum p k + (p.uBench k) ^ 2 := by linarith
    have hpk_pois : |p.pBench k - P_pois (clockSum p k)| ≤ clockSqSum p k := by
      have h := abs_nonfull_diff_le_stateDist (p.benchState k) (poisState (clockSum p k))
      rw [poisState_nonfull] at h
      exact h.trans hdistk
    have hH1_step :
        |H₁ (clockSum p (k + 1)) - TCC4Params.C * ((k + 1 : ℕ) : ℝ) / (p.B : ℝ)| ≤
          (1 / 2 : ℝ) * clockSqSum p (k + 1) + clockSqSum p (k + 1) * clockSum p (k + 1) := by
      have hpu : p.pBench k * p.uBench k = TCC4Params.C / (p.B : ℝ) := by
        unfold TCC4Params.uBench
        have hp_ne : p.pBench k ≠ 0 := by linarith
        field_simp [hB_pos.ne', hp_ne]
      have hinc := H₁_increment_bound hzk0 huk_pos.le
      rw [← hzk1_eq] at hinc
      have hdecomp :
          H₁ (clockSum p (k + 1)) - TCC4Params.C * ((k + 1 : ℕ) : ℝ) / (p.B : ℝ) =
            (H₁ (clockSum p k) - TCC4Params.C * (k : ℝ) / (p.B : ℝ)) +
            ((H₁ (clockSum p (k + 1)) - H₁ (clockSum p k)) - P_pois (clockSum p k) * p.uBench k) +
            (P_pois (clockSum p k) - p.pBench k) * p.uBench k := by
        rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_div, ← hpu]
        ring
      have hsqk_nn : 0 ≤ clockSqSum p k :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc
        |H₁ (clockSum p (k + 1)) - TCC4Params.C * ((k + 1 : ℕ) : ℝ) / (p.B : ℝ)|
            ≤ |H₁ (clockSum p k) - TCC4Params.C * (k : ℝ) / (p.B : ℝ)| +
              |(H₁ (clockSum p (k + 1)) - H₁ (clockSum p k)) - P_pois (clockSum p k) * p.uBench k| +
              |(P_pois (clockSum p k) - p.pBench k) * p.uBench k| := by
          rw [hdecomp]
          exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
        _ ≤ ((1 / 2 : ℝ) * clockSqSum p k + clockSqSum p k * clockSum p k) +
              (p.uBench k) ^ 2 / 2 + clockSqSum p k * p.uBench k := by
          have h3 : |(P_pois (clockSum p k) - p.pBench k) * p.uBench k| ≤
              clockSqSum p k * p.uBench k := by
            rw [abs_mul, abs_sub_comm, abs_of_nonneg huk_pos.le]
            exact mul_le_mul_of_nonneg_right hpk_pois huk_pos.le
          linarith
        _ = (1 / 2 : ℝ) * (clockSqSum p k + (p.uBench k) ^ 2) +
              clockSqSum p k * (clockSum p k + p.uBench k) := by ring
        _ ≤ (1 / 2 : ℝ) * clockSqSum p (k + 1) + clockSqSum p (k + 1) * clockSum p (k + 1) := by
          rw [← hsq1_eq, ← hzk1_eq]
          have hsq_mono : clockSqSum p k ≤ clockSqSum p (k + 1) := by
            rw [hsq1_eq]; linarith [sq_nonneg (p.uBench k)]
          nlinarith
    have hH1_err25 : |H₁ (clockSum p (k + 1)) - TCC4Params.C * ((k + 1 : ℕ) : ℝ) / (p.B : ℝ)| <
        (25 : ℝ) / (p.B : ℝ) := by
      have hsq1_nn : 0 ≤ clockSqSum p (k + 1) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hmul : (1 / 2 : ℝ) * clockSqSum p (k + 1) + clockSqSum p (k + 1) * clockSum p (k + 1) ≤
          ((1 / 2 : ℝ) + (163 : ℝ) / 100) * clockSqSum p (k + 1) := by
        nlinarith
      have h25 : ((1 / 2 : ℝ) + (163 : ℝ) / 100) * ((10 : ℝ) / (p.B : ℝ)) < (25 : ℝ) / (p.B : ℝ) := by
        have : ((1 / 2 : ℝ) + (163 : ℝ) / 100) * 10 < 25 := by norm_num
        rw [show ((1 / 2 : ℝ) + (163 : ℝ) / 100) * ((10 : ℝ) / (p.B : ℝ)) =
          (((1 / 2 : ℝ) + (163 : ℝ) / 100) * 10) / (p.B : ℝ) by ring]
        exact div_lt_div_of_pos_right this hB_pos
      nlinarith
    have hzk1_162 : clockSum p (k + 1) < (162 : ℝ) / 100 := by
      by_contra hge
      push Not at hge
      have hH_ge : H₁ ((162 : ℝ) / 100) ≤ H₁ (clockSum p (k + 1)) :=
        H₁_monotone (by norm_num) hzk1_0 hge
      have hH_gt : TCC4Params.C + (1 : ℝ) / 1000 < H₁ (clockSum p (k + 1)) :=
        lt_of_lt_of_le H₁_162_gt hH_ge
      have hC_ge : TCC4Params.C * ((k + 1 : ℕ) : ℝ) / (p.B : ℝ) ≤ TCC4Params.C := by
        have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (p.B : ℝ) := by exact_mod_cast hkB
        rw [div_le_iff₀ hB_pos]
        have hC_nn : 0 ≤ TCC4Params.C := by unfold TCC4Params.C; norm_num
        nlinarith
      have h25_small : (25 : ℝ) / (p.B : ℝ) < (1 : ℝ) / 1000 := by
        have : (25 : ℝ) / (p.B : ℝ) = 25 * ((1 : ℝ) / (p.B : ℝ)) := by ring
        linarith
      have hupper := (abs_lt.1 hH1_err25).2
      linarith
    have hpk1_gt : (33 : ℝ) / 100 < p.pBench (k + 1) := by
      have hdiff := abs_nonfull_diff_le_stateDist (p.benchState (k + 1)) (poisState (clockSum p (k + 1)))
      rw [poisState_nonfull] at hdiff
      have hP_ge : P_pois ((163 : ℝ) / 100) ≤ P_pois (clockSum p (k + 1)) :=
        P_pois_antitone hzk1_0 (by norm_num) hzk1_163.le
      have h10_small : (10 : ℝ) / (p.B : ℝ) < (1 : ℝ) / 1000 := by
        have : (10 : ℝ) / (p.B : ℝ) = 10 * ((1 : ℝ) / (p.B : ℝ)) := by ring
        linarith
      have hlow := (abs_le.1 (hdiff.trans hdist1)).1
      change (33 : ℝ) / 100 < (p.benchState (k + 1)).1 + TCC4Params.π₂ * (p.benchState (k + 1)).2
      linarith [P_pois_163_gt]
    exact ⟨hpk1_gt, hzk1_0, hzk1_162, hsq1_le, hdist1, hH1_step⟩

/-- **Lemma 5.1 (part 1)**: For every `j ≤ p.B`, `0.33 < p.pBench j`. -/
theorem pBench_gt_33 (p : TCC4Params) {j : ℕ} (hj : j ≤ p.B) :
    (33 : ℝ) / 100 < p.pBench j :=
  (clock_bootstrap p j hj).1

/-- Stage rate bounds for every `j ≤ p.B`. -/
theorem uBench_bounds (p : TCC4Params) {j : ℕ} (hj : j ≤ p.B) :
    0 < p.uBench j ∧ p.uBench j < (304 : ℝ) / 100 / (p.B : ℝ) ∧ p.uBench j < 1 := by
  have hp := pBench_gt_33 p hj
  have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  have hu_pos : 0 < p.uBench j := by unfold TCC4Params.uBench TCC4Params.C; positivity
  have hu_lt : p.uBench j < (304 : ℝ) / 100 / (p.B : ℝ) := by
    unfold TCC4Params.uBench TCC4Params.C
    rw [div_lt_div_iff₀ (mul_pos hB_pos (by linarith)) hB_pos]
    nlinarith
  have hu_lt1 : p.uBench j < 1 := by
    have : (304 : ℝ) / 100 / (p.B : ℝ) < 1 := by
      rw [div_lt_one hB_pos]
      linarith [B_ge_real p]
    linarith
  exact ⟨hu_pos, hu_lt, hu_lt1⟩

/-- **Lemma 5.1 (part 2)**: Terminal clock sum lies in `(1.60124, 1.60126)`. -/
theorem clock_sum_enclosure (p : TCC4Params) :
    (160124 : ℝ) / 100000 < clockSum p p.B ∧ clockSum p p.B < (160126 : ℝ) / 100000 := by
  obtain ⟨_, hz0, hz162, hsq, _, hH1⟩ := clock_bootstrap p p.B le_rfl
  have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  have hinvB := inv_B_le p
  have hsq_lt : clockSqSum p p.B < (10 : ℝ) / (p.B : ℝ) := by
    have h1 : (p.B : ℝ) * ((304 : ℝ) / 100 / (p.B : ℝ)) ^ 2 = ((304 : ℝ) / 100) ^ 2 / (p.B : ℝ) := by
      field_simp [hB_pos.ne']
    have h2 : ((304 : ℝ) / 100) ^ 2 / (p.B : ℝ) < (10 : ℝ) / (p.B : ℝ) :=
      div_lt_div_of_pos_right (by norm_num) hB_pos
    linarith
  have hCB : TCC4Params.C * (p.B : ℝ) / (p.B : ℝ) = TCC4Params.C := by
    field_simp [hB_pos.ne']
  rw [hCB] at hH1
  have herr : |H₁ (clockSum p p.B) - TCC4Params.C| < (1 : ℝ) / 1000000 := by
    have hsq_nn : 0 ≤ clockSqSum p p.B := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : (1 / 2 : ℝ) * clockSqSum p p.B + clockSqSum p p.B * clockSum p p.B ≤
        (25 : ℝ) / (p.B : ℝ) := by
      have : ((1 / 2 : ℝ) + (162 : ℝ) / 100) * ((10 : ℝ) / (p.B : ℝ)) < (25 : ℝ) / (p.B : ℝ) := by
        rw [show ((1 / 2 : ℝ) + (162 : ℝ) / 100) * ((10 : ℝ) / (p.B : ℝ)) =
          (((1 / 2 : ℝ) + (162 : ℝ) / 100) * 10) / (p.B : ℝ) by ring]
        exact div_lt_div_of_pos_right (by norm_num) hB_pos
      nlinarith
    have h2 : (25 : ℝ) / (p.B : ℝ) < (1 : ℝ) / 1000000 := by
      have : (25 : ℝ) / (p.B : ℝ) = 25 * ((1 : ℝ) / (p.B : ℝ)) := by ring
      linarith
    linarith
  rcases abs_lt.1 herr with ⟨hlo, hhi⟩
  constructor
  · by_contra hle
    push Not at hle
    have := H₁_monotone hz0 (by norm_num) hle
    linarith [H₁_160124_lt]
  · by_contra hge
    push Not at hge
    have := H₁_monotone (by norm_num) hz0 hge
    linarith [H₁_160126_gt]

/-- **Lemma 5.1 (part 3)**: Terminal benchmark nonfull probability lies in `(0.3411, 0.3412)`. -/
theorem pBench_terminal_enclosure (p : TCC4Params) :
    (3411 : ℝ) / 10000 < p.pBench p.B ∧ p.pBench p.B < (3412 : ℝ) / 10000 := by
  obtain ⟨_, hz0, _, hsq, hdist, _⟩ := clock_bootstrap p p.B le_rfl
  obtain ⟨hz_lo, hz_hi⟩ := clock_sum_enclosure p
  have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  have hinvB := inv_B_le p
  have hsq_lt : clockSqSum p p.B < (1 : ℝ) / 1000000 := by
    have h1 : (p.B : ℝ) * ((304 : ℝ) / 100 / (p.B : ℝ)) ^ 2 = ((304 : ℝ) / 100) ^ 2 / (p.B : ℝ) := by
      field_simp [hB_pos.ne']
    have h2 : ((304 : ℝ) / 100) ^ 2 / (p.B : ℝ) < (10 : ℝ) / (p.B : ℝ) :=
      div_lt_div_of_pos_right (by norm_num) hB_pos
    have h3 : (10 : ℝ) / (p.B : ℝ) = 10 * ((1 : ℝ) / (p.B : ℝ)) := by ring
    linarith
  have hdiff := abs_nonfull_diff_le_stateDist (p.benchState p.B) (poisState (clockSum p p.B))
  rw [poisState_nonfull] at hdiff
  rcases abs_le.1 (hdiff.trans hdist) with ⟨hd_lo, hd_hi⟩
  have hP_lo : P_pois ((160126 : ℝ) / 100000) ≤ P_pois (clockSum p p.B) :=
    P_pois_antitone hz0 (by norm_num) hz_hi.le
  have hP_hi : P_pois (clockSum p p.B) ≤ P_pois ((160124 : ℝ) / 100000) :=
    P_pois_antitone (by norm_num) hz0 hz_lo.le
  constructor
  · change (3411 : ℝ) / 10000 < (p.benchState p.B).1 + TCC4Params.π₂ * (p.benchState p.B).2
    linarith [P_pois_160126_gt]
  · change (p.benchState p.B).1 + TCC4Params.π₂ * (p.benchState p.B).2 < (3412 : ℝ) / 10000
    linarith [P_pois_160124_lt]

/-! ### 7. Exact Recurrence Properties of `benchState` and `QBench` -/

lemma benchState_nonneg_and_sum_le_one (p : TCC4Params) :
    ∀ j : ℕ, j ≤ p.B →
      0 ≤ (p.benchState j).1 ∧ 0 ≤ (p.benchState j).2 ∧
      (p.benchState j).1 + (p.benchState j).2 ≤ 1 := by
  intro j
  induction j with
  | zero =>
    intro _
    unfold TCC4Params.benchState TCC4Params.γ
    norm_num
  | succ k ih =>
    intro hkB
    obtain ⟨h0, h1, hsum⟩ := ih (Nat.le_of_succ_le hkB)
    obtain ⟨hu0, _, hu1⟩ := uBench_bounds p (Nat.le_of_succ_le hkB)
    have h1u : 0 ≤ 1 - p.uBench k := by linarith
    change 0 ≤ (p.benchState k).1 * (1 - p.uBench k) ∧
      0 ≤ (p.benchState k).2 * (1 - p.uBench k) + (p.benchState k).1 * p.uBench k ∧
      (p.benchState k).1 * (1 - p.uBench k) +
        ((p.benchState k).2 * (1 - p.uBench k) + (p.benchState k).1 * p.uBench k) ≤ 1
    refine ⟨mul_nonneg h0 h1u, by nlinarith, ?_⟩
    nlinarith

lemma QBench_bounds (p : TCC4Params) {j : ℕ} (hj : j ≤ p.B) (l : ℕ) :
    0 ≤ p.QBench j l ∧ p.QBench j l ≤ 1 := by
  obtain ⟨h0, h1, hsum⟩ := benchState_nonneg_and_sum_le_one p j hj
  match l with
  | 0 => change 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1; norm_num
  | 1 =>
    change 0 ≤ 1 - (p.benchState j).1 ∧ 1 - (p.benchState j).1 ≤ 1
    constructor <;> linarith
  | l' + 2 =>
    change 0 ≤ 1 - (p.benchState j).1 - (p.benchState j).2 ∧
      1 - (p.benchState j).1 - (p.benchState j).2 ≤ 1
    constructor <;> linarith

lemma QBench_step (p : TCC4Params) (j : ℕ) {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 2) :
    p.QBench (j + 1) l =
      (1 - p.uBench j) * p.QBench j l + p.uBench j * p.QBench j (l - 1) := by
  have hl_cases : l = 1 ∨ l = 2 := by omega
  rcases hl_cases with rfl | rfl
  · change 1 - (p.benchState (j + 1)).1 =
      (1 - p.uBench j) * (1 - (p.benchState j).1) + p.uBench j * 1
    rw [benchState_succ_eq]
    dsimp [discStep]
    ring
  · change 1 - (p.benchState (j + 1)).1 - (p.benchState (j + 1)).2 =
      (1 - p.uBench j) * (1 - (p.benchState j).1 - (p.benchState j).2) +
        p.uBench j * (1 - (p.benchState j).1)
    rw [benchState_succ_eq]
    dsimp [discStep]
    ring

lemma pBench_eq_QBench (p : TCC4Params) (j : ℕ) :
    p.pBench j = TCC4Params.π₁ * (1 - p.QBench j 1) + TCC4Params.π₂ * (1 - p.QBench j 2) := by
  change (p.benchState j).1 + TCC4Params.π₂ * (p.benchState j).2 =
    TCC4Params.π₁ * (1 - (1 - (p.benchState j).1)) +
      TCC4Params.π₂ * (1 - (1 - (p.benchState j).1 - (p.benchState j).2))
  unfold TCC4Params.π₁ TCC4Params.π₂
  ring

/-! ### 8. Uniform Parameter Inequalities for Sections 5–6 -/

lemma exp_neg_1_lt_half : Real.exp (-1 : ℝ) < (1 : ℝ) / 2 := by
  have h := exp_le_taylorExpNeg (m := 3) (x := 1) (by norm_num)
  refine lt_of_le_of_lt h ?_
  unfold taylorExpNeg
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_neg_231_lt_tenth : Real.exp (-(231 / 100 : ℝ)) < (1 : ℝ) / 10 := by
  have h := exp_le_taylorExpNeg (m := 6) (x := (231 : ℝ) / 100) (by norm_num)
  refine lt_of_le_of_lt h ?_
  unfold taylorExpNeg
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma exp_1_lt_272 : Real.exp (1 : ℝ) < (272 : ℝ) / 100 := by
  have hlo : (3678 : ℝ) / 10000 < Real.exp (-1 : ℝ) := by
    have h := taylorExpNeg_le_exp (m := 4) (x := 1) (by norm_num)
    refine lt_of_lt_of_le ?_ h
    unfold taylorExpNeg
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [Real.exp_neg] at hlo
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [lt_inv_comm₀ (by norm_num) he_pos] at hlo
  linarith

lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := exp_neg_1_lt_half
  rw [Real.exp_neg] at h
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [inv_lt_comm₀ he_pos (by norm_num)] at h
  linarith

lemma log_ten_lt_231 : Real.log 10 < (231 : ℝ) / 100 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := exp_neg_231_lt_tenth
  rw [Real.exp_neg] at h
  have he_pos : 0 < Real.exp ((231 : ℝ) / 100) := Real.exp_pos _
  rw [inv_lt_comm₀ he_pos (by norm_num)] at h
  linarith

/-- Uniform joint cutoff: `ζ * log (2 / α) < 0.006` for every `p : TCC4Params`. -/
lemma ζ_mul_log_two_div_α_lt (p : TCC4Params) :
    p.ζ * Real.log (2 / p.α) < (6 : ℝ) / 1000 := by
  have hζ0 := p.hζ_pos
  have hζle := p.hζ_le
  have hα_eq : 2 / p.α = 2 * (10 : ℝ) ^ 24 * ((1 : ℝ) / 10000 / p.ζ) ^ 2 := by
    unfold TCC4Params.α TCC4Params.η TCC4Params.r TCC4Params.ε₀
    field_simp [hζ0.ne']
    ring
  rw [hα_eq]
  have hratio_pos : 0 < (1 : ℝ) / 10000 / p.ζ := by positivity
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
  have hlog_ratio : Real.log ((1 : ℝ) / 10000 / p.ζ) ≤ (1 : ℝ) / 10000 / p.ζ - 1 :=
    Real.log_le_sub_one_of_pos hratio_pos
  have h1 : Real.log 2 + (24 : ℕ) * Real.log 10 + (2 : ℕ) * Real.log ((1 : ℝ) / 10000 / p.ζ) <
      1 + 24 * ((231 : ℝ) / 100) + 2 * ((1 : ℝ) / 10000 / p.ζ - 1) := by
    push_cast
    linarith [log_two_lt_one, log_ten_lt_231]
  have h2 : p.ζ * (1 + 24 * ((231 : ℝ) / 100) + 2 * ((1 : ℝ) / 10000 / p.ζ - 1)) =
      p.ζ * ((5444 : ℝ) / 100) + (2 : ℝ) / 10000 := by
    field_simp [hζ0.ne']
    ring
  have h3 : p.ζ * ((5444 : ℝ) / 100) + (2 : ℝ) / 10000 < (6 : ℝ) / 1000 := by
    nlinarith
  nlinarith

lemma hstar_ge_049_div_ζ (p : TCC4Params) :
    (49 : ℝ) / 1000 / p.ζ ≤ (p.hstar : ℝ) := by
  have hζ0 := p.hζ_pos
  have hζle := p.hζ_le
  have hfl : (5 : ℝ) / 100 / p.ζ - 1 < (p.hstar : ℝ) :=
    Nat.sub_one_lt_floor ((5 : ℝ) / 100 / p.ζ)
  have h1 : (1 : ℝ) ≤ (1 : ℝ) / 1000 / p.ζ := by
    rw [le_div_iff₀ hζ0]
    linarith
  have h2 : (49 : ℝ) / 1000 / p.ζ = (5 : ℝ) / 100 / p.ζ - (1 : ℝ) / 1000 / p.ζ := by ring
  linarith

lemma hstar_le_05_div_ζ (p : TCC4Params) :
    (p.hstar : ℝ) ≤ (5 : ℝ) / 100 / p.ζ :=
  Nat.floor_le (by positivity [p.hζ_pos])

/-- `log (2 / α) / 0.32 < h_*` (so `A / L_j ≤ h_* / m_j` for all `L_j > 0.32 m_j`). -/
lemma log_two_div_α_lt_032_hstar (p : TCC4Params) :
    Real.log (2 / p.α) < (32 : ℝ) / 100 * (p.hstar : ℝ) := by
  have hζ0 := p.hζ_pos
  have h1 := ζ_mul_log_two_div_α_lt p
  have h2 := hstar_ge_049_div_ζ p
  have h3 : (32 : ℝ) / 100 * ((49 : ℝ) / 1000) > (6 : ℝ) / 1000 := by norm_num
  have h4 : p.ζ * ((32 : ℝ) / 100 * (p.hstar : ℝ)) ≥ (32 : ℝ) / 100 * ((49 : ℝ) / 1000) := by
    have : p.ζ * ((49 : ℝ) / 1000 / p.ζ) = (49 : ℝ) / 1000 := by field_simp [hζ0.ne']
    nlinarith
  nlinarith

lemma Dstar_sub_one_le (p : TCC4Params) :
    p.Dstar - 1 ≤ 2 * p.r := by
  unfold TCC4Params.Dstar
  have hr0 := p.r_pos
  have hr1 := p.r_lt_half
  have hpos : 0 < 1 - p.r := by linarith
  have hEq : (1 - p.r)⁻¹ - 1 = p.r / (1 - p.r) := by
    field_simp [hpos.ne']
    ring
  rw [hEq, div_le_iff₀ hpos]
  nlinarith

lemma Dstar_le_1001 (p : TCC4Params) : p.Dstar ≤ (1001 : ℝ) / 1000 := by
  have hr : p.r ≤ (1 : ℝ) / (10 : ℝ) ^ 18 := by
    unfold TCC4Params.r
    have := p.ε₀_le
    norm_num at this ⊢
    linarith
  linarith [Dstar_sub_one_le p]

/-- Exact Section 5 list-size lower factor: `(p_j - σ/4)(1 - g + σ) > 0.32`. -/
lemma list_factor_gt_032 (p : TCC4Params) {j : ℕ} (hj : j ≤ p.B) :
    (32 : ℝ) / 100 < (p.pBench j - p.σ / 4) * (1 - TCC4Params.g + p.σ) := by
  have hp := pBench_gt_33 p hj
  have hσ0 := p.σ_pos
  have hσle : p.σ ≤ (22 : ℝ) / 1000000 * ((1 : ℝ) / (10 : ℝ) ^ 10) := by
    unfold TCC4Params.σ
    nlinarith [p.ε₀_le]
  have hg : TCC4Params.g < (1 : ℝ) / 100 := by
    have := TCC4Params.g_lt_γ
    unfold TCC4Params.γ at this
    exact this
  nlinarith

/-- Strict margin `(p_j - σ/4)(1 - g + σ) - p_j (1 - g) * D_* > 0.05 * σ`. -/
lemma list_vs_coldeg_margin (p : TCC4Params) {j : ℕ} (hj : j ≤ p.B) :
    (5 : ℝ) / 100 * p.σ <
      (p.pBench j - p.σ / 4) * (1 - TCC4Params.g + p.σ) -
        p.pBench j * (1 - TCC4Params.g) * p.Dstar := by
  have hp := pBench_gt_33 p hj
  have hp_le : p.pBench j ≤ 1 := by
    obtain ⟨h0, h1, hsum⟩ := benchState_nonneg_and_sum_le_one p j hj
    unfold TCC4Params.pBench TCC4Params.π₂
    linarith
  have hσ0 := p.σ_pos
  have hσle : p.σ ≤ (22 : ℝ) / (10 : ℝ) ^ 16 := by
    unfold TCC4Params.σ
    have := p.ε₀_le
    norm_num at this ⊢
    linarith
  have hg0 := TCC4Params.g_pos
  have hg_lt : TCC4Params.g < (1 : ℝ) / 100 := by
    simpa [TCC4Params.γ] using TCC4Params.g_lt_γ
  have hD : p.Dstar - 1 ≤ (1 : ℝ) / 1000 * p.σ := by
    have h1 := Dstar_sub_one_le p
    have h2 : 2 * p.r ≤ (1 : ℝ) / 1000 * p.σ := by
      unfold TCC4Params.r TCC4Params.σ
      have := p.ε₀_pos
      nlinarith
    linarith
  have hident :
      (p.pBench j - p.σ / 4) * (1 - TCC4Params.g + p.σ) -
        p.pBench j * (1 - TCC4Params.g) * p.Dstar =
      p.σ * (p.pBench j - (1 - TCC4Params.g + p.σ) / 4) -
        p.pBench j * (1 - TCC4Params.g) * (p.Dstar - 1) := by ring
  rw [hident]
  have hterm1 : (7 : ℝ) / 100 * p.σ < p.σ * (p.pBench j - (1 - TCC4Params.g + p.σ) / 4) := by
    nlinarith
  have hterm2 : p.pBench j * (1 - TCC4Params.g) * (p.Dstar - 1) ≤ (1 : ℝ) / 1000 * p.σ := by
    have h1g : 0 ≤ 1 - TCC4Params.g := by linarith
    have hp1g : p.pBench j * (1 - TCC4Params.g) ≤ 1 := by nlinarith
    have hDnn : 0 ≤ p.Dstar - 1 := by linarith [p.Dstar_gt_one]
    nlinarith
  linarith

/-- Strict margin `(p_j - σ/4)(1 - g + σ) > p_j (1 - g)` (for head hit rate `< u_j`). -/
lemma list_gt_pBench_one_sub_g (p : TCC4Params) {j : ℕ} (hj : j ≤ p.B) :
    p.pBench j * (1 - TCC4Params.g) < (p.pBench j - p.σ / 4) * (1 - TCC4Params.g + p.σ) := by
  have hm := list_vs_coldeg_margin p hj
  have hp0 : 0 < p.pBench j := lt_trans (by norm_num) (pBench_gt_33 p hj)
  have hg : 0 < 1 - TCC4Params.g := by
    have := TCC4Params.g_lt_γ
    unfold TCC4Params.γ at this
    linarith
  have hD : 1 < p.Dstar := p.Dstar_gt_one
  have hσ0 := p.σ_pos
  have hmul : p.pBench j * (1 - TCC4Params.g) < p.pBench j * (1 - TCC4Params.g) * p.Dstar := by
    have hpos : 0 < p.pBench j * (1 - TCC4Params.g) := mul_pos hp0 hg
    nlinarith
  linarith

/-- Frozen-list nibble vacancy budget: with `T = ⌈16 / α^2⌉` and `δ = 1 / T`,
`α + δ + 3 * δ / α < 0.003 * η`. -/
lemma frozen_vacancy_budget (p : TCC4Params) :
    let T : ℕ := Nat.ceil (16 / p.α ^ 2)
    let δ : ℝ := 1 / (T : ℝ)
    p.α + δ + 3 * δ / p.α < (3 : ℝ) / 1000 * p.η := by
  intro T δ
  have hα0 := p.α_pos
  have hη0 := p.η_pos
  have hα_eq : p.α = p.η / 1000 := rfl
  have hT_ge : 16 / p.α ^ 2 ≤ (T : ℝ) := Nat.le_ceil _
  have hT_pos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by positivity) hT_ge
  have hδ_le : δ ≤ p.α ^ 2 / 16 := by
    dsimp [δ]
    rw [div_le_iff₀ hT_pos]
    have hmul := mul_le_mul_of_nonneg_left hT_ge (show (0 : ℝ) ≤ p.α ^ 2 / 16 by positivity)
    have hsimp : p.α ^ 2 / 16 * (16 / p.α ^ 2) = 1 := by field_simp [hα0.ne']
    linarith
  have h3δα : 3 * δ / p.α ≤ 3 * p.α / 16 := by
    rw [div_le_iff₀ hα0]
    have : 3 * p.α / 16 * p.α = 3 * (p.α ^ 2 / 16) := by ring
    linarith
  have hα_le1 : p.α ≤ 1 := by
    have := η_le p
    rw [hα_eq]
    norm_num at this ⊢
    linarith
  have hδ_le_α : δ ≤ p.α / 16 := by nlinarith
  rw [hα_eq] at hδ_le_α h3δα ⊢
  linarith

/-- Overflow erasure budget: `2 * h_*^2 / B < 0.003 * η`. -/
lemma overflow_budget_lt (p : TCC4Params) :
    2 * ((p.hstar : ℝ) ^ 2) / (p.B : ℝ) < (3 : ℝ) / 1000 * p.η := by
  have h1 := hstar_sq_div_B_le p
  have h2 : min p.η p.σ ≤ p.η := min_le_left _ _
  have hη0 := p.η_pos
  have h3 : 2 * ((p.hstar : ℝ) ^ 2) / (p.B : ℝ) = 2 * (((p.hstar : ℝ) ^ 2) / (p.B : ℝ)) := by ring
  linarith

/-- Small-cut prefix envelope: `e * (1.01 * D_* * K * h_*) / (28 * b) < 2 * ζ`
and `e * (1.01 * D_* * K * h_*) < b / 2`. -/
lemma prefix_envelope_bounds (p : TCC4Params) :
    Real.exp 1 * ((101 : ℝ) / 100 * p.Dstar * p.K * (p.hstar : ℝ)) / (28 * TCC4Params.b) < 2 * p.ζ ∧
    Real.exp 1 * ((101 : ℝ) / 100 * p.Dstar * p.K * (p.hstar : ℝ)) < TCC4Params.b / 2 := by
  have hζ0 := p.hζ_pos
  have hζle := p.hζ_le
  have hK := p.K_le_of_ζ
  have hD := Dstar_le_1001 p
  have hh := hstar_le_05_div_ζ p
  have he := exp_1_lt_272
  have hKh : p.K * (p.hstar : ℝ) ≤ (50001 : ℝ) / 1000000 * ((5 : ℝ) / 100) * p.ζ := by
    have hKnn : 0 ≤ p.K := p.K_pos.le
    have h1 : p.K * (p.hstar : ℝ) ≤ ((50001 : ℝ) / 1000000 * p.ζ ^ 2) * ((5 : ℝ) / 100 / p.ζ) :=
      mul_le_mul hK hh (Nat.cast_nonneg _) (by positivity)
    have h2 : ((50001 : ℝ) / 1000000 * p.ζ ^ 2) * ((5 : ℝ) / 100 / p.ζ) =
        (50001 : ℝ) / 1000000 * ((5 : ℝ) / 100) * p.ζ := by
      field_simp [hζ0.ne']
    linarith
  have hμ : (101 : ℝ) / 100 * p.Dstar * p.K * (p.hstar : ℝ) ≤ (26 : ℝ) / 10000 * p.ζ := by
    have hD1 : (101 : ℝ) / 100 * p.Dstar ≤ (102 : ℝ) / 100 := by linarith
    have hKh_nn : 0 ≤ p.K * (p.hstar : ℝ) := mul_nonneg p.K_pos.le (Nat.cast_nonneg _)
    have hstep1 : (101 : ℝ) / 100 * p.Dstar * (p.K * (p.hstar : ℝ)) ≤
        (102 : ℝ) / 100 * ((50001 : ℝ) / 1000000 * ((5 : ℝ) / 100) * p.ζ) := by
      nlinarith
    nlinarith
  have heμ : Real.exp 1 * ((101 : ℝ) / 100 * p.Dstar * p.K * (p.hstar : ℝ)) <
      (8 : ℝ) / 1000 * p.ζ := by
    have hμ_pos : 0 < (101 : ℝ) / 100 * p.Dstar * p.K * (p.hstar : ℝ) := by
      have := p.Dstar_pos; have := p.K_pos; have : (0 : ℝ) < (p.hstar : ℝ) := Nat.cast_pos.2 p.hstar_pos
      positivity
    nlinarith
  constructor
  · unfold TCC4Params.b
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 28 * ((2 : ℝ) / 10000))]
    nlinarith
  · unfold TCC4Params.b
    nlinarith

/-- Small-cut nontiny anchor prefix loss: `h_* * (2 * ζ)^28 / b < 0.001 * η`. -/
lemma prefix_anchor_loss_lt (p : TCC4Params) :
    (p.hstar : ℝ) * (2 * p.ζ) ^ 28 / TCC4Params.b < (1 : ℝ) / 1000 * p.η := by
  have hζ0 := p.hζ_pos
  have hζle := p.hζ_le
  have hh := hstar_le_05_div_ζ p
  have hpow : (2 * p.ζ) ^ 28 = (2 : ℝ) ^ 28 * p.ζ ^ 28 := by ring
  have hζ25 : p.ζ ^ 25 ≤ ((1 : ℝ) / 10000) ^ 25 :=
    pow_le_pow_left₀ hζ0.le hζle 25
  have h1 : (p.hstar : ℝ) * (2 * p.ζ) ^ 28 ≤
      ((5 : ℝ) / 100) * (2 : ℝ) ^ 28 * p.ζ ^ 25 * p.ζ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hh (pow_nonneg (by positivity : 0 ≤ 2 * p.ζ) 28)
    have hsimp : (5 : ℝ) / 100 / p.ζ * (2 * p.ζ) ^ 28 =
        ((5 : ℝ) / 100) * (2 : ℝ) ^ 28 * p.ζ ^ 25 * p.ζ ^ 2 := by
      rw [hpow]
      field_simp [hζ0.ne']
    linarith
  have hη_eq : (1 : ℝ) / 1000 * p.η = p.ζ ^ 2 / (10 : ℝ) ^ 16 := by
    unfold TCC4Params.η TCC4Params.r TCC4Params.ε₀
    ring
  rw [hη_eq]
  unfold TCC4Params.b
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < (2 : ℝ) / 10000)]
  have hnum : ((5 : ℝ) / 100) * (2 : ℝ) ^ 28 * ((1 : ℝ) / 10000) ^ 25 <
      (1 : ℝ) / (10 : ℝ) ^ 16 * ((2 : ℝ) / 10000) := by norm_num
  have hζ2_pos : 0 < p.ζ ^ 2 := sq_pos_of_pos hζ0
  nlinarith

end

end TCC4.M3

