module

public import TCC4.ProbTools.Basic
public import TCC4.ProbTools.Concentration
public import TCC4.ProbTools.Inequalities
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Bernstein–Lipschitz Concentration and Elementary Real Asymptotic Helpers (`Bernstein`)

Provides:
1. Elementary real inequalities (`exp_le_one_add_add_sq`, `exp_neg_sub_sq_le_one_sub`,
   `log_le_rpow_div`, `clog_two_le`, `rpow_eventually_le`).
2. Self-contained **Bernstein–Lipschitz inequality** on `constBernoulliProd p` (`ι → Bool`):
   if `f` depends on a coordinate set `S` and changes by at most `c` when flipping any single
   coordinate in `S`, then for `|t| * c ≤ 1`,
   `E[exp (t * (f - E[f]))] ≤ exp (S.card * p * c^2 * t^2)`,
   yielding exponential upper and lower tails.
-/

namespace TCC4.M6

open scoped BigOperators
open TCC4.ProbTools

/-! ### 1. Elementary Real & Asymptotic Inequalities -/

/-- For `|u| ≤ 1`, `exp u ≤ 1 + u + u ^ 2`. -/
lemma exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  rw [abs_le] at hu
  rcases le_total u 0 with hu0 | hu0
  · have h := exp_neg_le_one_sub_add_half_sq (show 0 ≤ -u by linarith)
    simp only [neg_neg, neg_sq] at h
    have hsq : 0 ≤ u ^ 2 := sq_nonneg u
    linarith
  · -- On `[0, 1]`, let `g(t) = 1 + t + t^2 - exp t`, `g'(t) = 1 + 2t - exp t`.
    -- `g'` is concave on `[0, 1]` because `exp` is convex, and `g'(0) = 0`, `g'(1) = 3 - exp 1 ≥ 0`.
    let g : ℝ → ℝ := fun t => 1 + t + t ^ 2 - Real.exp t
    let g' : ℝ → ℝ := fun t => 1 + 2 * t - Real.exp t
    have hg_deriv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
        HasDerivWithinAt g (g' t) (interior (Set.Icc (0 : ℝ) 1)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2) (1 + 2 * t) t := by
        have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
        have hb : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        exact ha.fun_add hb
      have h2 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
      exact (h1.fun_sub h2).hasDerivWithinAt
    have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
      intro t _
      refine ContinuousAt.continuousWithinAt ?_
      exact (((continuousAt_const.add continuousAt_id).add (continuousAt_id.pow 2)).sub
        Real.continuous_exp.continuousAt)
    have hg'_nn : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), 0 ≤ g' t := by
      intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have ht1 : t ≤ 1 := ht.2.le
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
        (show 0 ≤ 1 - t by linarith) ht0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      dsimp only [g']
      nlinarith
    have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hg_cont hg_deriv hg'_nn
    have h0le : g 0 ≤ g u := hg_mono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu.2⟩ hu0
    dsimp only [g] at h0le
    simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Real.exp_zero, sub_self] at h0le
    linarith

/-- For `0 ≤ u ≤ 1 / 4`, `exp (-u - u ^ 2) ≤ 1 - u`. -/
lemma exp_neg_sub_sq_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    Real.exp (-u - u ^ 2) ≤ 1 - u := by
  have h := exp_neg_le_one_sub_add_half_sq (show 0 ≤ u + u ^ 2 by positivity)
  have harg : -(u + u ^ 2) = -u - u ^ 2 := by ring
  rw [harg] at h
  have hpoly : (u + u ^ 2) ^ 2 / 2 - u ^ 2 = u ^ 2 * (u ^ 2 / 2 + u - 1 / 2) := by ring
  have hneg : u ^ 2 / 2 + u - 1 / 2 ≤ 0 := by nlinarith
  have hprod : u ^ 2 * (u ^ 2 / 2 + u - 1 / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) hneg
  linarith

/-- Elementary log-to-power bound: for `x > 0` and `δ > 0`, `log x ≤ x ^ δ / δ`. -/
lemma log_le_rpow_div {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have h1 : Real.log (x ^ δ) ≤ x ^ δ - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hδ]
  linarith

/-- For `n ≥ 2`, `2 ^ Nat.clog 2 n ≤ 2 * n`. -/
lemma pow_clog_two_le {n : ℕ} (hn : 2 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hpos : 1 ≤ Nat.clog 2 n := by
    by_contra h0
    have hz : Nat.clog 2 n = 0 := by omega
    have hle := Nat.le_pow_clog (b := 2) (by norm_num) n
    rw [hz] at hle
    omega
  have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
    conv_lhs => rw [show Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 by omega, pow_succ']
  omega

/-- For `n ≥ 2`, `(Nat.clog 2 n : ℝ) ≤ 2 * Real.log n + 1`. -/
lemma clog_two_le_two_log_add_one {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) + 1 := by
  have hlt : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hpos : 1 ≤ Nat.clog 2 n := by
    by_contra h0
    have hz : Nat.clog 2 n = 0 := by omega
    have hle := Nat.le_pow_clog (b := 2) (by norm_num) n
    rw [hz] at hle
    omega
  have hreal : ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < (n : ℝ) := by exact_mod_cast hlt
  have hlog := Real.log_lt_log (by positivity) hreal
  rw [Real.log_pow] at hlog
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have he : Real.exp (1 : ℝ) < 4 := by linarith [Real.exp_one_lt_d9]
    have h1 := Real.log_lt_log (Real.exp_pos 1) he
    rw [Real.log_exp, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hpos
  rw [hcast] at hlog
  have hnn : 0 ≤ (Nat.clog 2 n : ℝ) - 1 := by
    rw [← hcast]; exact Nat.cast_nonneg _
  nlinarith

/-- Explicit threshold: for `A ≥ 0` and `ε > 0`, there exists `m₀ : ℕ` such that
`A ≤ (m : ℝ) ^ ε` for all `m ≥ m₀`. -/
lemma exists_nat_le_rpow (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → A ≤ (m : ℝ) ^ ε := by
  let B : ℝ := max 1 A
  have hB1 : 1 ≤ B := le_max_left 1 A
  have hB_pos : 0 < B := by linarith
  refine ⟨⌈B ^ (1 / ε)⌉₊ + 1, fun m hm => ?_⟩
  have hm_ge : B ^ (1 / ε) ≤ (m : ℝ) := by
    have h1 : B ^ (1 / ε) ≤ (⌈B ^ (1 / ε)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈B ^ (1 / ε)⌉₊ : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show ⌈B ^ (1 / ε)⌉₊ ≤ m by omega)
    exact h1.trans h2
  have hrpow : (B ^ (1 / ε)) ^ ε ≤ (m : ℝ) ^ ε :=
    Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) hm_ge hε.le
  rw [← Real.rpow_mul hB_pos.le, one_div_mul_cancel hε.ne', Real.rpow_one] at hrpow
  exact (le_max_right 1 A).trans hrpow

/-- Explicit threshold for `A * m ^ (-ε) ≤ 1` (`ε > 0`). -/
lemma exists_nat_mul_rpow_neg_le_one (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 0 < m ∧ A * (m : ℝ) ^ (-ε) ≤ 1 := by
  obtain ⟨m₀, hm₀⟩ := exists_nat_le_rpow (max 0 A) hε
  refine ⟨max 1 m₀, fun m hm => ?_⟩
  have hm_pos : 0 < m := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  have h1 : A ≤ (m : ℝ) ^ ε := (le_max_right 0 A).trans (hm₀ m (le_trans (le_max_right 1 m₀) hm))
  refine ⟨hm_pos, ?_⟩
  rw [Real.rpow_neg hm_rpos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hm_rpos ε), one_mul]
  exact h1

/-- Explicit threshold: for `A ≥ 0`, `k : ℕ`, `c > 0`, `ε > 0`, there exists `m₀` such that
`A * (m : ℝ) ^ k * exp (-c * (m : ℝ) ^ ε) ≤ 1` for all `m ≥ m₀`. -/
lemma exists_nat_poly_mul_exp_neg_rpow_le (A : ℝ) (k : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → A * (m : ℝ) ^ k * Real.exp (-c * (m : ℝ) ^ ε) ≤ 1 := by
  -- Use `e^x ≥ x^N / N!` with `N = ⌈(k + 1) / ε⌉₊ + 1` so `N * ε ≥ k + 1`!
  let N : ℕ := ⌈((k + 1 : ℕ) : ℝ) / ε⌉₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hNε : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) * ε := by
    have h1 : ((k + 1 : ℕ) : ℝ) / ε ≤ (N : ℝ) := by
      have hceil : ((k + 1 : ℕ) : ℝ) / ε ≤ (⌈((k + 1 : ℕ) : ℝ) / ε⌉₊ : ℝ) := Nat.le_ceil _
      have hinc : (⌈((k + 1 : ℕ) : ℝ) / ε⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ _
      exact hceil.trans hinc
    exact (div_le_iff₀ hε).1 h1
  let B : ℝ := max 1 A * (N.factorial : ℝ) / c ^ N
  obtain ⟨m₁, hm₁⟩ := exists_nat_le_rpow B (show (0 : ℝ) < 1 by norm_num)
  refine ⟨max 1 m₁, fun m hm => ?_⟩
  have hm_pos : 0 < m := by omega
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hx_nn : 0 ≤ c * (m : ℝ) ^ ε := mul_nonneg hc.le (Real.rpow_nonneg hm_rpos.le _)
  have hexp_ge : (c * (m : ℝ) ^ ε) ^ N / (N.factorial : ℝ) ≤ Real.exp (c * (m : ℝ) ^ ε) := by
    have hmem : N ∈ Finset.range (N + 1) := Finset.mem_range.2 (Nat.lt_succ_self N)
    calc (c * (m : ℝ) ^ ε) ^ N / (N.factorial : ℝ)
        ≤ ∑ i ∈ Finset.range (N + 1), (c * (m : ℝ) ^ ε) ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (f := fun i => (c * (m : ℝ) ^ ε) ^ i / (i.factorial : ℝ))
            (fun i _ => by positivity) hmem
      _ ≤ Real.exp (c * (m : ℝ) ^ ε) := Real.sum_le_exp_of_nonneg hx_nn (N + 1)
  have hpow_ge : (m : ℝ) ^ (k + 1) ≤ ((m : ℝ) ^ ε) ^ N := by
    rw [← Real.rpow_natCast ((m : ℝ) ^ ε) N, ← Real.rpow_mul hm_rpos.le,
      ← Real.rpow_natCast (m : ℝ) (k + 1)]
    exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
  have hBm : B ≤ (m : ℝ) := by
    have := hm₁ m (le_trans (le_max_right 1 m₁) hm)
    simpa using this
  have hnum : max 1 A * (m : ℝ) ^ k ≤ (c * (m : ℝ) ^ ε) ^ N / (N.factorial : ℝ) := by
    rw [mul_pow, le_div_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos N))]
    have hBmul : max 1 A * (N.factorial : ℝ) ≤ (m : ℝ) * c ^ N := by
      have hcN : 0 < c ^ N := pow_pos hc N
      exact (div_le_iff₀ hcN).1 hBm
    calc max 1 A * (m : ℝ) ^ k * (N.factorial : ℝ)
        = (max 1 A * (N.factorial : ℝ)) * (m : ℝ) ^ k := by ring
      _ ≤ ((m : ℝ) * c ^ N) * (m : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hBmul (pow_nonneg hm_rpos.le k)
      _ = c ^ N * (m : ℝ) ^ (k + 1) := by rw [pow_succ']; ring
      _ ≤ c ^ N * ((m : ℝ) ^ ε) ^ N := mul_le_mul_of_nonneg_left hpow_ge (pow_nonneg hc.le N)
  have hle_exp : A * (m : ℝ) ^ k ≤ Real.exp (c * (m : ℝ) ^ ε) := by
    have hA : A * (m : ℝ) ^ k ≤ max 1 A * (m : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (le_max_right 1 A) (pow_nonneg hm_rpos.le k)
    exact hA.trans (hnum.trans hexp_ge)
  rw [show -c * (m : ℝ) ^ ε = -(c * (m : ℝ) ^ ε) by ring, Real.exp_neg]
  calc A * (m : ℝ) ^ k * (Real.exp (c * (m : ℝ) ^ ε))⁻¹
      ≤ Real.exp (c * (m : ℝ) ^ ε) * (Real.exp (c * (m : ℝ) ^ ε))⁻¹ :=
        mul_le_mul_of_nonneg_right hle_exp (inv_nonneg.2 (Real.exp_pos _).le)
    _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'

/-! ### 2. Bernstein–Lipschitz Inequality on `constBernoulliProd p` -/

/-- Single Bernoulli(`p`) MGF bound for a function `g : Bool → ℝ` with `|g true - g false| ≤ c`:
for `|t| * c ≤ 1`, `E[exp (t * (g b - E[g]))] ≤ exp (p * c^2 * t^2)`. -/
private lemma bernoulli_mgf_lipschitz {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : Bool → ℝ) {c t : ℝ} (_hc : 0 ≤ c) (hlip : |g true - g false| ≤ c) (ht : |t| * c ≤ 1) :
    (FinDist.bernoulli p hp0 hp1).expect
      (fun b => Real.exp (t * (g b - (FinDist.bernoulli p hp0 hp1).expect g))) ≤
      Real.exp (p * c ^ 2 * t ^ 2) := by
  let d : ℝ := g true - g false
  let u : ℝ := t * d
  have hu : |u| ≤ 1 := by
    calc |u| = |t| * |d| := abs_mul t d
      _ ≤ |t| * c := mul_le_mul_of_nonneg_left hlip (abs_nonneg t)
      _ ≤ 1 := ht
  have hexp_g : (FinDist.bernoulli p hp0 hp1).expect g = p * g true + (1 - p) * g false := by
    simp [FinDist.expect, FinDist.bernoulli]
  have htrue : t * (g true - (FinDist.bernoulli p hp0 hp1).expect g) = -p * u + u := by
    rw [hexp_g]; dsimp [u, d]; ring
  have hfalse : t * (g false - (FinDist.bernoulli p hp0 hp1).expect g) = -p * u := by
    rw [hexp_g]; dsimp [u, d]; ring
  have hlhs : (FinDist.bernoulli p hp0 hp1).expect
      (fun b => Real.exp (t * (g b - (FinDist.bernoulli p hp0 hp1).expect g))) =
      Real.exp (-p * u) * (1 - p + p * Real.exp u) := by
    have h1 : (FinDist.bernoulli p hp0 hp1).expect
        (fun b => Real.exp (t * (g b - (FinDist.bernoulli p hp0 hp1).expect g))) =
        p * Real.exp (t * (g true - (FinDist.bernoulli p hp0 hp1).expect g)) +
        (1 - p) * Real.exp (t * (g false - (FinDist.bernoulli p hp0 hp1).expect g)) := by
      simp [FinDist.expect]
    rw [h1, htrue, hfalse, Real.exp_add]
    ring
  rw [hlhs]
  have h1 : 1 - p + p * Real.exp u ≤ Real.exp (p * u + p * u ^ 2) := by
    calc 1 - p + p * Real.exp u
        ≤ 1 - p + p * (1 + u + u ^ 2) := by
          linarith [mul_le_mul_of_nonneg_left (exp_le_one_add_add_sq hu) hp0]
      _ = (p * u + p * u ^ 2) + 1 := by ring
      _ ≤ Real.exp (p * u + p * u ^ 2) := Real.add_one_le_exp _
  have h2 : Real.exp (-p * u) * (1 - p + p * Real.exp u) ≤ Real.exp (p * u ^ 2) := by
    calc Real.exp (-p * u) * (1 - p + p * Real.exp u)
        ≤ Real.exp (-p * u) * Real.exp (p * u + p * u ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (-p * u + (p * u + p * u ^ 2)) := (Real.exp_add _ _).symm
      _ = Real.exp (p * u ^ 2) := by congr 1; ring
  refine h2.trans (Real.exp_le_exp.2 ?_)
  have hd_sq : d ^ 2 ≤ c ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg d) hlip
    simpa [sq, sq_abs] using this
  have hsq : u ^ 2 ≤ c ^ 2 * t ^ 2 := by
    dsimp [u]
    calc (t * d) ^ 2 = d ^ 2 * t ^ 2 := by ring
      _ ≤ c ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right hd_sq (sq_nonneg t)
  calc p * u ^ 2 ≤ p * (c ^ 2 * t ^ 2) := mul_le_mul_of_nonneg_left hsq hp0
    _ = p * c ^ 2 * t ^ 2 := by ring

/-- Inductive MGF version of Bernstein–Lipschitz on `Fin n → Bool`. -/
private lemma bernstein_lipschitz_mgf_fin :
    ∀ (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
      (f : (Fin n → Bool) → ℝ) {c t : ℝ}, 0 ≤ c →
      (∀ (i : Fin n) (z : Fin n → Bool),
        |f (Function.update z i true) - f (Function.update z i false)| ≤ c) →
      |t| * c ≤ 1 →
      (constBernoulliProd p hp0 hp1).expect
        (fun z => Real.exp (t * (f z - (constBernoulliProd p hp0 hp1).expect f))) ≤
        Real.exp ((n : ℝ) * p * c ^ 2 * t ^ 2)
  | 0, p, hp0, hp1, f, c, t, _, _, _ => by
    have hconst : ∀ z : Fin 0 → Bool, f z = f Fin.elim0 := fun z => by
      congr 1; ext i; exact Fin.elim0 i
    have hexp : (constBernoulliProd p hp0 hp1).expect f = f Fin.elim0 := by
      have : f = fun _ => f Fin.elim0 := funext hconst
      rw [this, FinDist.expect_const]
    have h1 : (constBernoulliProd p hp0 hp1).expect
        (fun z => Real.exp (t * (f z - (constBernoulliProd p hp0 hp1).expect f))) = 1 := by
      have : (fun z => Real.exp (t * (f z - (constBernoulliProd p hp0 hp1).expect f))) =
          fun _ => (1 : ℝ) := by
        ext z; rw [hconst z, hexp, sub_self, mul_zero, Real.exp_zero]
      rw [this, FinDist.expect_const]
    rw [h1]; simp
  | n + 1, p, hp0, hp1, f, c, t, hc, hlip, ht => by
    let μ := constBernoulliProd (ι := Fin (n + 1)) p hp0 hp1
    let μ' := constBernoulliProd (ι := Fin n) p hp0 hp1
    let e_tail : (Fin n → Bool) ≃ ({i : Fin (n + 1) // i ≠ 0} → Bool) :=
      Equiv.piCongrLeft' (fun _ => Bool)
        { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
          invFun := fun j => j.1.pred j.2
          left_inv := fun i => Fin.pred_succ i
          right_inv := fun j => Subtype.ext (Fin.succ_pred j.1 j.2) }
    have hsplit : ∀ X : (Fin (n + 1) → Bool) → ℝ,
        μ.expect X = (FinDist.bernoulli p hp0 hp1).expect (fun b =>
          μ'.expect (fun y => X (Fin.cons b y))) := by
      intro X
      dsimp only [μ, μ', constBernoulliProd]
      rw [prodDist_expect_split_one _ (0 : Fin (n + 1))]
      unfold FinDist.expect
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      refine (Fintype.sum_equiv e_tail _ _ fun y => ?_).symm
      congr 1
      · simp only [prodDist_prob]
        refine Fintype.prod_equiv
          { toFun := fun i : Fin n => (⟨i.succ, Fin.succ_ne_zero i⟩ : {i : Fin (n + 1) // i ≠ 0})
            invFun := fun j => j.1.pred j.2
            left_inv := fun i => Fin.pred_succ i
            right_inv := fun j => Subtype.ext (Fin.succ_pred j.1 j.2) }
          _ _ fun i => ?_
        congr 1
      · refine congrArg X ?_
        ext k
        refine Fin.cases ?_ ?_ k
        · simp [insertCoord]
        · intro i
          simp only [insertCoord, Fin.succ_ne_zero, ↓reduceDIte, Fin.cons_succ]
          dsimp [e_tail]
          rw [Equiv.piCongrLeft'_apply]
          simp [Fin.pred_succ]
    let g : Bool → ℝ := fun b => μ'.expect (fun y => f (Fin.cons b y))
    have hEf : μ.expect f = (FinDist.bernoulli p hp0 hp1).expect g := hsplit f
    -- `g` is `c`-Lipschitz
    have hg_lip : |g true - g false| ≤ c := by
      have hdiff : g true - g false =
          μ'.expect (fun y => f (Fin.cons true y) - f (Fin.cons false y)) :=
        (μ'.expect_sub _ _).symm
      rw [hdiff]
      have hpoint : ∀ y : Fin n → Bool,
          |f (Fin.cons true y) - f (Fin.cons false y)| ≤ c := by
        intro y
        have h1 : (Fin.cons true y : Fin (n + 1) → Bool) =
            Function.update (Fin.cons false y : Fin (n + 1) → Bool) 0 true := by
          ext k; refine Fin.cases ?_ ?_ k <;> simp
        have h2 : (Fin.cons false y : Fin (n + 1) → Bool) =
            Function.update (Fin.cons false y : Fin (n + 1) → Bool) 0 false := by
          ext k; refine Fin.cases ?_ ?_ k <;> simp
        have hupd := hlip 0 (Fin.cons false y)
        rw [← h1, ← h2] at hupd
        exact hupd
      calc |μ'.expect (fun y => f (Fin.cons true y) - f (Fin.cons false y))|
          ≤ ∑ y : Fin n → Bool, |μ'.prob y * (f (Fin.cons true y) - f (Fin.cons false y))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y : Fin n → Bool, μ'.prob y * |f (Fin.cons true y) - f (Fin.cons false y)| := by
            refine Finset.sum_congr rfl fun y _ => by rw [abs_mul, abs_of_nonneg (μ'.nonneg y)]
        _ ≤ ∑ y : Fin n → Bool, μ'.prob y * c :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpoint y) (μ'.nonneg y)
        _ = c := by rw [← Finset.sum_mul, μ'.sum_eq_one, one_mul]
    -- Each slice `y ↦ f (Fin.cons b y)` is `c`-Lipschitz on `Fin n → Bool`
    have hslice_ih : ∀ b : Bool,
        μ'.expect (fun y => Real.exp (t * (f (Fin.cons b y) - g b))) ≤
          Real.exp ((n : ℝ) * p * c ^ 2 * t ^ 2) := by
      intro b
      refine bernstein_lipschitz_mgf_fin n hp0 hp1 (fun y => f (Fin.cons b y)) hc ?_ ht
      intro i y
      have h1 : (Fin.cons b (Function.update y i true) : Fin (n + 1) → Bool) =
          Function.update (Fin.cons b y : Fin (n + 1) → Bool) i.succ true := by
        ext k; refine Fin.cases ?_ ?_ k
        · simp [Function.update, (Fin.succ_ne_zero i).symm]
        · intro j; by_cases hj : j = i <;> simp [hj]
      have h2 : (Fin.cons b (Function.update y i false) : Fin (n + 1) → Bool) =
          Function.update (Fin.cons b y : Fin (n + 1) → Bool) i.succ false := by
        ext k; refine Fin.cases ?_ ?_ k
        · simp [Function.update, (Fin.succ_ne_zero i).symm]
        · intro j; by_cases hj : j = i <;> simp [hj]
      rw [h1, h2]
      exact hlip i.succ (Fin.cons b y)
    -- Combine via `hsplit` and `bernoulli_mgf_lipschitz`
    rw [hsplit, hEf]
    have hstep : ∀ b : Bool,
        μ'.expect (fun y => Real.exp (t * (f (Fin.cons b y) - (FinDist.bernoulli p hp0 hp1).expect g))) ≤
          Real.exp (t * (g b - (FinDist.bernoulli p hp0 hp1).expect g)) *
            Real.exp ((n : ℝ) * p * c ^ 2 * t ^ 2) := by
      intro b
      have hfac : (fun y => Real.exp (t * (f (Fin.cons b y) - (FinDist.bernoulli p hp0 hp1).expect g))) =
          fun y => Real.exp (t * (g b - (FinDist.bernoulli p hp0 hp1).expect g)) *
            Real.exp (t * (f (Fin.cons b y) - g b)) := by
        ext y
        rw [← Real.exp_add]
        congr 1; ring
      rw [hfac, μ'.expect_const_mul]
      exact mul_le_mul_of_nonneg_left (hslice_ih b) (Real.exp_pos _).le
    calc (FinDist.bernoulli p hp0 hp1).expect (fun b =>
            μ'.expect (fun y => Real.exp (t * (f (Fin.cons b y) - (FinDist.bernoulli p hp0 hp1).expect g))))
        ≤ (FinDist.bernoulli p hp0 hp1).expect (fun b =>
            Real.exp (t * (g b - (FinDist.bernoulli p hp0 hp1).expect g)) *
              Real.exp ((n : ℝ) * p * c ^ 2 * t ^ 2)) :=
          FinDist.expect_mono _ hstep
      _ = (FinDist.bernoulli p hp0 hp1).expect (fun b =>
            Real.exp (t * (g b - (FinDist.bernoulli p hp0 hp1).expect g))) *
            Real.exp ((n : ℝ) * p * c ^ 2 * t ^ 2) :=
          FinDist.expect_mul_const _ _ _
      _ ≤ Real.exp (p * c ^ 2 * t ^ 2) * Real.exp ((n : ℝ) * p * c ^ 2 * t ^ 2) :=
          mul_le_mul_of_nonneg_right (bernoulli_mgf_lipschitz hp0 hp1 g hc hg_lip ht) (Real.exp_pos _).le
      _ = Real.exp (((n + 1 : ℕ) : ℝ) * p * c ^ 2 * t ^ 2) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **Bernstein–Lipschitz MGF bound** on any finite product space `ι → Bool` for functions
depending on `S : Finset ι` that are `c`-Lipschitz on `S`. -/
theorem bernstein_lipschitz_mgf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ι) (f : (ι → Bool) → ℝ) {c t : ℝ} (hc : 0 ≤ c)
    (hdep : ProbTools.DependsOn f S)
    (hlip : ∀ i ∈ S, ∀ z : ι → Bool,
      |f (Function.update z i true) - f (Function.update z i false)| ≤ c)
    (ht : |t| * c ≤ 1) :
    (constBernoulliProd p hp0 hp1).expect
      (fun z => Real.exp (t * (f z - (constBernoulliProd p hp0 hp1).expect f))) ≤
      Real.exp ((S.card : ℝ) * p * c ^ 2 * t ^ 2) := by
  classical
  let e : {i // i ∈ S} ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let y₀ : {i // i ∉ S} → Bool := fun _ => false
  let g : (Fin S.card → Bool) → ℝ := fun u => f (combine S (fun i => u (e i)) y₀)
  let μ_S : FinDist ({i // i ∈ S} → Bool) := prodDist (fun _ => FinDist.bernoulli p hp0 hp1)
  let μ_fin : FinDist (Fin S.card → Bool) := constBernoulliProd p hp0 hp1
  let eqv : (Fin S.card → Bool) ≃ ({i // i ∈ S} → Bool) :=
    Equiv.piCongrLeft' (fun _ => Bool) e.symm
  have hprob_eqv : ∀ u : Fin S.card → Bool, μ_fin.prob u = μ_S.prob (fun i => u (e i)) := by
    intro u
    dsimp only [μ_fin, μ_S, constBernoulliProd, prodDist_prob]
    exact (Fintype.prod_equiv e (fun i => (FinDist.bernoulli p hp0 hp1).prob (u (e i)))
      (fun k => (FinDist.bernoulli p hp0 hp1).prob (u k)) (fun _ => rfl)).symm
  have hexp_eq : ∀ h : (ι → Bool) → ℝ, ProbTools.DependsOn h S →
      (constBernoulliProd p hp0 hp1).expect h =
        μ_fin.expect (fun u => h (combine S (fun i => u (e i)) y₀)) := by
    intro h hh
    unfold constBernoulliProd
    rw [prodDist_expect_eq_marginal (S := S) _ hh y₀]
    unfold FinDist.expect
    refine (Fintype.sum_equiv eqv.symm _ _ fun x => ?_)
    have hfun : (fun i : {i // i ∈ S} => eqv.symm x (e i)) = x := by
      ext i; dsimp [eqv]; rw [Equiv.piCongrLeft'_symm_apply]; simp
    have hpr : μ_S.prob x = μ_fin.prob (eqv.symm x) := by
      rw [hprob_eqv, hfun]
    dsimp only
    rw [hpr, hfun]
  have hEf : (constBernoulliProd p hp0 hp1).expect f = μ_fin.expect g := hexp_eq f hdep
  have hdep_exp : ProbTools.DependsOn
      (fun z => Real.exp (t * (f z - (constBernoulliProd p hp0 hp1).expect f))) S :=
    dependsOn_comp (fun x => Real.exp (t * (x - (constBernoulliProd p hp0 hp1).expect f))) hdep
  rw [hexp_eq _ hdep_exp, hEf]
  refine bernstein_lipschitz_mgf_fin S.card hp0 hp1 g hc ?_ ht
  intro k u
  let i₀ : {i // i ∈ S} := e.symm k
  let z₀ : ι → Bool := combine S (fun i => u (e i)) y₀
  have htrue : combine S (fun i => Function.update u k true (e i)) y₀ =
      Function.update z₀ i₀.1 true := by
    ext j
    by_cases hj : j = i₀.1
    · subst hj
      simp [z₀, combine, i₀.2, i₀]
    · by_cases hjS : j ∈ S
      · have hne : e ⟨j, hjS⟩ ≠ k := fun h => hj (by
          have := congrArg e.symm h
          simpa [i₀] using congrArg Subtype.val this)
        simp [z₀, combine, hjS, hj, hne]
      · simp [z₀, combine, hjS, hj]
  have hfalse : combine S (fun i => Function.update u k false (e i)) y₀ =
      Function.update z₀ i₀.1 false := by
    ext j
    by_cases hj : j = i₀.1
    · subst hj
      simp [z₀, combine, i₀.2, i₀]
    · by_cases hjS : j ∈ S
      · have hne : e ⟨j, hjS⟩ ≠ k := fun h => hj (by
          have := congrArg e.symm h
          simpa [i₀] using congrArg Subtype.val this)
        simp [z₀, combine, hjS, hj, hne]
      · simp [z₀, combine, hjS, hj]
  dsimp only [g]
  rw [htrue, hfalse]
  exact hlip i₀.1 i₀.2 z₀

/-- **Bernstein–Lipschitz Upper Tail** on `constBernoulliProd p`:
if `f` depends on `S` (`S.card ≤ N`), is `c`-Lipschitz on `S` (`0 < c`), and `0 < N * p`, then
`Pr[f - E[f] ≥ λ] ≤ exp (- min (λ^2 / (4 * N * p * c^2)) (λ / (2 * c)))`. -/
theorem bernstein_lipschitz_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ι) {N : ℝ} (hSN : (S.card : ℝ) ≤ N)
    (f : (ι → Bool) → ℝ) {c lam : ℝ} (hc : 0 < c) (hlam : 0 ≤ lam) (hNp : 0 < N * p)
    (hdep : ProbTools.DependsOn f S)
    (hlip : ∀ i ∈ S, ∀ z : ι → Bool,
      |f (Function.update z i true) - f (Function.update z i false)| ≤ c) :
    (constBernoulliProd p hp0 hp1).probOf
      {z | lam ≤ f z - (constBernoulliProd p hp0 hp1).expect f} ≤
      Real.exp (- min (lam ^ 2 / (4 * N * p * c ^ 2)) (lam / (2 * c))) := by
  let μ := constBernoulliProd (ι := ι) p hp0 hp1
  let v : ℝ := N * p * c ^ 2
  have hv_pos : 0 < v := mul_pos hNp (pow_pos hc 2)
  let t : ℝ := min (lam / (2 * v)) (1 / c)
  have ht_nn : 0 ≤ t := le_min (div_nonneg hlam (by positivity)) (div_nonneg zero_le_one hc.le)
  have htc : |t| * c ≤ 1 := by
    rw [abs_of_nonneg ht_nn]
    calc t * c ≤ (1 / c) * c := mul_le_mul_of_nonneg_right (min_le_right _ _) hc.le
      _ = 1 := one_div_mul_cancel hc.ne'
  have hmgf := bernstein_lipschitz_mgf hp0 hp1 S f hc.le hdep hlip htc
  have hmgf' : μ.expect (fun z => Real.exp (t * (f z - μ.expect f))) ≤ Real.exp (v * t ^ 2) := by
    refine hmgf.trans (Real.exp_le_exp.2 ?_)
    have : (S.card : ℝ) * p * c ^ 2 * t ^ 2 ≤ N * p * c ^ 2 * t ^ 2 := by
      have h1 : (S.card : ℝ) * p ≤ N * p := mul_le_mul_of_nonneg_right hSN hp0
      have h2 : 0 ≤ c ^ 2 * t ^ 2 := by positivity
      calc (S.card : ℝ) * p * c ^ 2 * t ^ 2 = ((S.card : ℝ) * p) * (c ^ 2 * t ^ 2) := by ring
        _ ≤ (N * p) * (c ^ 2 * t ^ 2) := mul_le_mul_of_nonneg_right h1 h2
        _ = N * p * c ^ 2 * t ^ 2 := by ring
    dsimp only [v]; linarith
  have hsub : {z | lam ≤ f z - μ.expect f} ⊆
      {z | Real.exp (t * lam) ≤ Real.exp (t * (f z - μ.expect f))} := fun z hz =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hz ht_nn)
  have hmarkov := probOf_ge_le_expect_div μ
    (fun z => Real.exp (t * (f z - μ.expect f))) (fun _ => (Real.exp_pos _).le)
    (Real.exp_pos (t * lam))
  have htail : μ.probOf {z | lam ≤ f z - μ.expect f} ≤ Real.exp (v * t ^ 2 - t * lam) := by
    calc μ.probOf {z | lam ≤ f z - μ.expect f}
        ≤ μ.expect (fun z => Real.exp (t * (f z - μ.expect f))) / Real.exp (t * lam) :=
          (μ.probOf_mono hsub).trans hmarkov
      _ ≤ Real.exp (v * t ^ 2) / Real.exp (t * lam) :=
          div_le_div_of_nonneg_right hmgf' (Real.exp_pos _).le
      _ = Real.exp (v * t ^ 2 - t * lam) := (Real.exp_sub _ _).symm
  refine htail.trans (Real.exp_le_exp.2 ?_)
  rcases le_total (lam / (2 * v)) (1 / c) with hle | hge
  · have ht_eq : t = lam / (2 * v) := min_eq_left hle
    rw [ht_eq]
    have hcalc : v * (lam / (2 * v)) ^ 2 - lam / (2 * v) * lam = - (lam ^ 2 / (4 * v)) := by
      field_simp [hv_pos.ne']; ring
    rw [hcalc]
    have hmin : min (lam ^ 2 / (4 * N * p * c ^ 2)) (lam / (2 * c)) ≤ lam ^ 2 / (4 * v) := by
      have : 4 * N * p * c ^ 2 = 4 * v := by dsimp [v]; ring
      rw [this]; exact min_le_left _ _
    linarith
  · have ht_eq : t = 1 / c := min_eq_right hge
    rw [ht_eq]
    have hvc : v / c ^ 2 ≤ lam / (2 * c) := by
      have h1 : 2 * v / c ≤ lam := by
        have h2v : 0 < 2 * v := by positivity
        have := (le_div_iff₀ h2v).1 hge
        calc 2 * v / c = 1 / c * (2 * v) := by ring
          _ ≤ lam := this
      calc v / c ^ 2 = (2 * v / c) / (2 * c) := by field_simp [hc.ne']
        _ ≤ lam / (2 * c) := div_le_div_of_nonneg_right h1 (by positivity)
    have hcalc : v * (1 / c) ^ 2 - (1 / c) * lam = v / c ^ 2 - lam / c := by
      field_simp [hc.ne']
    rw [hcalc]
    have hmin : min (lam ^ 2 / (4 * N * p * c ^ 2)) (lam / (2 * c)) ≤ lam / (2 * c) :=
      min_le_right _ _
    have : v / c ^ 2 - lam / c ≤ -(lam / (2 * c)) := by
      have : lam / c = 2 * (lam / (2 * c)) := by field_simp [hc.ne']
      linarith
    linarith

/-- **Bernstein–Lipschitz Lower Tail** on `constBernoulliProd p` (apply upper tail to `-f`). -/
theorem bernstein_lipschitz_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ι) {N : ℝ} (hSN : (S.card : ℝ) ≤ N)
    (f : (ι → Bool) → ℝ) {c lam : ℝ} (hc : 0 < c) (hlam : 0 ≤ lam) (hNp : 0 < N * p)
    (hdep : ProbTools.DependsOn f S)
    (hlip : ∀ i ∈ S, ∀ z : ι → Bool,
      |f (Function.update z i true) - f (Function.update z i false)| ≤ c) :
    (constBernoulliProd p hp0 hp1).probOf
      {z | lam ≤ (constBernoulliProd p hp0 hp1).expect f - f z} ≤
      Real.exp (- min (lam ^ 2 / (4 * N * p * c ^ 2)) (lam / (2 * c))) := by
  have hneg_dep : ProbTools.DependsOn (fun z => -f z) S := dependsOn_comp (fun x => -x) hdep
  have hneg_lip : ∀ i ∈ S, ∀ z : ι → Bool,
      |-f (Function.update z i true) - -f (Function.update z i false)| ≤ c := fun i hi z => by
    have : -f (Function.update z i true) - -f (Function.update z i false) =
        -(f (Function.update z i true) - f (Function.update z i false)) := by ring
    rw [this, abs_neg]
    exact hlip i hi z
  have hneg_exp : (constBernoulliProd p hp0 hp1).expect (fun z => -f z) =
      -(constBernoulliProd p hp0 hp1).expect f := by
    have : (fun z => -f z) = fun z => (-1 : ℝ) * f z := by ext z; ring
    rw [this, FinDist.expect_const_mul]; ring
  have hset : {z | lam ≤ (constBernoulliProd p hp0 hp1).expect f - f z} =
      {z | lam ≤ (-f z) - (constBernoulliProd p hp0 hp1).expect (fun z' => -f z')} := by
    ext z; rw [hneg_exp]; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [hset]
  exact bernstein_lipschitz_upper hp0 hp1 S hSN (fun z => -f z) hc hlam hNp hneg_dep hneg_lip

end TCC4.M6
