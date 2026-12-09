module

public import TCC4.Contracts
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Uniform Numerical and Asymptotic Bounds for `M4` (`EarlyLLLAndReserve`)

All parameter inequalities hold uniformly for every `p : TCC4Params` (`0 < p.ζ ≤ 10⁻⁴`),
together with elementary asymptotic thresholds (`∃ N₀, ∀ q ≥ N₀, ...`) used to fix `d₀`
in `M4Stmt`.
-/

namespace TCC4.M4

open scoped BigOperators
open TCC4

/-! ### 1. Uniform Parameter Bounds -/

lemma c₀_le (p : TCC4Params) : p.c₀ ≤ (6 : ℝ) / (10 : ℝ) ^ 10 := by
  unfold TCC4Params.c₀
  rw [TCC4Params.t_eq]
  have hε0 : 0 < p.ε₀ := p.ε₀_pos
  have hε1 : p.ε₀ ≤ (1 : ℝ) / (10 : ℝ) ^ 10 := p.ε₀_le
  have hsq : (p.ε₀ / ((1 : ℝ) / 10)) ^ 2 ≤ (1 : ℝ) / (10 : ℝ) ^ 18 := by
    have h1 : p.ε₀ / ((1 : ℝ) / 10) ≤ (1 : ℝ) / (10 : ℝ) ^ 9 := by
      norm_num at hε1 ⊢; linarith
    have h2 : 0 ≤ p.ε₀ / ((1 : ℝ) / 10) := by positivity
    nlinarith
  norm_num at hε1 hsq ⊢
  linarith

lemma t_e_pos (p : TCC4Params) : 0 < p.t_e := by
  unfold TCC4Params.t_e
  rw [TCC4Params.t_eq]
  linarith [p.c₀_pos]

lemma t_e_le (p : TCC4Params) : p.t_e ≤ (1 : ℝ) / 10 + (6 : ℝ) / (10 : ℝ) ^ 10 := by
  unfold TCC4Params.t_e
  rw [TCC4Params.t_eq]
  linarith [c₀_le p]

lemma K_le_const (p : TCC4Params) : p.K ≤ (6 : ℝ) / (10 : ℝ) ^ 10 := by
  have h1 := p.K_le_of_ζ
  have hz : p.ζ ^ 2 ≤ ((1 : ℝ) / 10000) ^ 2 := by nlinarith [p.hζ_pos, p.hζ_le]
  norm_num at hz ⊢
  nlinarith

lemma Ustar_ge (p : TCC4Params) : (9 : ℝ) / 10 ≤ p.Ustar := by
  unfold TCC4Params.Ustar TCC4Params.a
  have hε := p.ε₀_pos
  refine le_max_of_le_left ?_
  linarith [show (0 : ℝ) < p.ε₀ / ((9 : ℝ) / 10) by positivity]

lemma Ustar_le (p : TCC4Params) : p.Ustar ≤ (900001 : ℝ) / 1000000 := by
  unfold TCC4Params.Ustar TCC4Params.a
  apply max_le
  · have hε := p.ε₀_le
    norm_num at hε ⊢
    linarith
  · have hte := t_e_le p
    norm_num at hte ⊢
    linarith

lemma Ustar_pos (p : TCC4Params) : 0 < p.Ustar := by
  linarith [Ustar_ge p]

lemma Ustar_le_one (p : TCC4Params) : p.Ustar ≤ 1 := by
  linarith [Ustar_le p]

lemma D_e_pos (p : TCC4Params) : 0 < p.D_e := by
  unfold TCC4Params.D_e TCC4Params.ν
  rw [TCC4Params.θ_eq]
  linarith [t_e_pos p]

lemma D_e_le (p : TCC4Params) : p.D_e ≤ (200013 : ℝ) / 1000000 := by
  unfold TCC4Params.D_e TCC4Params.ν
  rw [TCC4Params.θ_eq]
  have hte := t_e_le p
  norm_num at hte ⊢
  linarith

lemma r_le (p : TCC4Params) : p.r ≤ (1 : ℝ) / (10 : ℝ) ^ 18 := by
  unfold TCC4Params.r
  have hε := p.ε₀_le
  norm_num at hε ⊢
  linarith

lemma η_le (p : TCC4Params) : p.η ≤ (1 : ℝ) / (10 : ℝ) ^ 21 := by
  unfold TCC4Params.η
  have hr := r_le p
  norm_num at hr ⊢
  linarith

lemma η_div_r (p : TCC4Params) : p.η / p.r = (1 : ℝ) / 1000 := by
  unfold TCC4Params.η
  have hr : p.r ≠ 0 := p.r_pos.ne'
  field_simp [hr]

lemma η_eq_ζ (p : TCC4Params) : p.η = p.ζ ^ 2 / (10 : ℝ) ^ 13 := by
  unfold TCC4Params.η TCC4Params.r TCC4Params.ε₀
  ring

lemma Dstar_le (p : TCC4Params) : p.Dstar ≤ (1000001 : ℝ) / 1000000 := by
  unfold TCC4Params.Dstar
  have hr := r_le p
  have hpos : (0 : ℝ) < 1 - p.r := by linarith [p.r_lt_half]
  rw [inv_le_comm₀ hpos (by norm_num)]
  norm_num at hr ⊢
  linarith

lemma hstar_le (p : TCC4Params) : (p.hstar : ℝ) ≤ (5 : ℝ) / 100 / p.ζ := by
  unfold TCC4Params.hstar
  exact Nat.floor_le (by positivity [p.hζ_pos])

lemma hstar_ge_div_25 (p : TCC4Params) : (1 : ℝ) / (25 * p.ζ) ≤ (p.hstar : ℝ) := by
  unfold TCC4Params.hstar
  have hlt : (5 : ℝ) / 100 / p.ζ - 1 < (Nat.floor ((5 : ℝ) / 100 / p.ζ) : ℝ) := by
    have := Nat.lt_floor_add_one ((5 : ℝ) / 100 / p.ζ)
    linarith
  have h1 : (1 : ℝ) / (25 * p.ζ) ≤ (5 : ℝ) / 100 / p.ζ - 1 := by
    have hpos := p.hζ_pos
    have hle := p.hζ_le
    have hsub : (5 : ℝ) / 100 / p.ζ - (1 : ℝ) / (25 * p.ζ) = (1 : ℝ) / (100 * p.ζ) := by
      field_simp [hpos.ne']
      ring
    have hge1 : (1 : ℝ) ≤ (1 : ℝ) / (100 * p.ζ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  linarith

lemma min_η_σ_eq (p : TCC4Params) : min p.η p.σ = p.η := by
  apply min_eq_left
  unfold TCC4Params.η TCC4Params.r TCC4Params.σ
  have hε := p.ε₀_pos
  linarith

lemma B_ge (p : TCC4Params) : (10 : ℝ) ^ 8 * ((p.hstar : ℝ) ^ 2) / p.η ≤ (p.B : ℝ) := by
  unfold TCC4Params.B
  rw [min_η_σ_eq]
  exact Nat.le_ceil _

/-! ### 2. Early-Phase Numerical Margins -/

lemma early_list_margin (p : TCC4Params) :
    (599985 : ℝ) / 1000000 ≤ 1 - p.r - 2 * p.t_e - p.D_e := by
  have hr := r_le p
  have hte := t_e_le p
  have hde := D_e_le p
  norm_num at hr hte hde ⊢
  linarith

lemma mainN_ge (p : TCC4Params) (q : ℕ) :
    (1 - p.r) * (q : ℝ) ≤ (p.mainN q : ℝ) := by
  unfold TCC4Params.mainN TCC4Params.rq
  have hfl : (Nat.floor (p.r * (q : ℝ)) : ℝ) ≤ p.r * (q : ℝ) :=
    Nat.floor_le (mul_nonneg p.r_pos.le (Nat.cast_nonneg q))
  have hle_q : Nat.floor (p.r * (q : ℝ)) ≤ q := by
    have h1 : (Nat.floor (p.r * (q : ℝ)) : ℝ) ≤ (q : ℝ) := by
      have hr := p.r_lt_half
      nlinarith [Nat.cast_nonneg (α := ℝ) q]
    exact_mod_cast h1
  rw [Nat.cast_sub hle_q]
  linarith

lemma mainN_le (p : TCC4Params) (q : ℕ) : (p.mainN q : ℝ) ≤ (q : ℝ) := by
  unfold TCC4Params.mainN
  exact_mod_cast Nat.sub_le q (p.rq q)

lemma rq_le_real (p : TCC4Params) (q : ℕ) : (p.rq q : ℝ) ≤ p.r * (q : ℝ) :=
  Nat.floor_le (mul_nonneg p.r_pos.le (Nat.cast_nonneg q))

lemma rq_ge_sub_one (p : TCC4Params) (q : ℕ) : p.r * (q : ℝ) - 1 < (p.rq q : ℝ) := by
  unfold TCC4Params.rq
  linarith [Nat.lt_floor_add_one (p.r * (q : ℝ))]

private lemma nat_pow_two_gt_mul_sq : ∀ m : ℕ, 110 ≤ m → (10 : ℕ) ^ 25 * m ^ 2 < 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hsq : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    have hmul : (10 : ℕ) ^ 25 * (k + 1) ^ 2 ≤ 2 * ((10 : ℕ) ^ 25 * k ^ 2) := by
      calc
        (10 : ℕ) ^ 25 * (k + 1) ^ 2 ≤ (10 : ℕ) ^ 25 * (2 * k ^ 2) :=
          Nat.mul_le_mul_left _ hsq
        _ = 2 * ((10 : ℕ) ^ 25 * k ^ 2) := by ring
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

lemma early_menu_fail_lt (p : TCC4Params) :
    ((1 : ℝ) - (59998 : ℝ) / 100000) ^ p.hstar < (1 : ℝ) / 1000 * p.η := by
  have hbase : ((1 : ℝ) - (59998 : ℝ) / 100000) ≤ (1 : ℝ) / 2 := by norm_num
  have hpow1 : ((1 : ℝ) - (59998 : ℝ) / 100000) ^ p.hstar ≤ ((1 : ℝ) / 2) ^ p.hstar :=
    pow_le_pow_left₀ (by norm_num) hbase p.hstar
  have hnat : ((10 : ℝ) ^ 25) * ((p.hstar : ℝ) ^ 2) < (2 : ℝ) ^ p.hstar := by
    exact_mod_cast nat_pow_two_gt_mul_sq p.hstar (le_trans (by decide : 110 ≤ 500) p.hstar_ge_500)
  have hζ_inv : (1 : ℝ) / p.ζ ≤ 25 * (p.hstar : ℝ) := by
    have h25 := hstar_ge_div_25 p
    have hpos := p.hζ_pos
    rw [div_le_iff₀ hpos]
    rw [div_le_iff₀ (by positivity)] at h25
    nlinarith
  have hinv_sq : ((1 : ℝ) / p.ζ) ^ 2 ≤ 625 * ((p.hstar : ℝ) ^ 2) := by
    have h0 : 0 ≤ (1 : ℝ) / p.ζ := by positivity [p.hζ_pos]
    nlinarith
  have hη_eq : (1 : ℝ) / 1000 * p.η = p.ζ ^ 2 / (10 : ℝ) ^ 16 := by
    rw [η_eq_ζ]; ring
  rw [hη_eq]
  have h2pow : ((1 : ℝ) / 2) ^ p.hstar < p.ζ ^ 2 / (10 : ℝ) ^ 16 := by
    rw [one_div, inv_pow, inv_lt_comm₀ (pow_pos (by norm_num) p.hstar) (by positivity [p.hζ_pos])]
    have hinv_eq : (p.ζ ^ 2 / (10 : ℝ) ^ 16)⁻¹ = (10 : ℝ) ^ 16 * ((1 : ℝ) / p.ζ) ^ 2 := by
      field_simp [p.hζ_pos.ne']
    rw [hinv_eq]
    have hh2 : (0 : ℝ) ≤ (p.hstar : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  exact lt_of_le_of_lt hpow1 h2pow

lemma early_collision_rate_lt (p : TCC4Params) :
    p.D_e / ((59998 : ℝ) / 100000) / (p.B : ℝ) < (1 : ℝ) / 10000 * p.η := by
  have hB := B_ge p
  have hh : (500 : ℝ) ≤ (p.hstar : ℝ) := by exact_mod_cast p.hstar_ge_500
  have hB_lo : (25 : ℝ) * (10 : ℝ) ^ 12 / p.η ≤ (p.B : ℝ) := by
    have h1 : (25 : ℝ) * (10 : ℝ) ^ 12 ≤ (10 : ℝ) ^ 8 * (p.hstar : ℝ) ^ 2 := by nlinarith
    exact (div_le_div_of_nonneg_right h1 p.η_pos.le).trans hB
  have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  have hde := D_e_le p
  rw [div_lt_iff₀ hB_pos]
  have hmul : (1 : ℝ) / 10000 * p.η * ((25 : ℝ) * (10 : ℝ) ^ 12 / p.η) ≤
      (1 : ℝ) / 10000 * p.η * (p.B : ℝ) :=
    mul_le_mul_of_nonneg_left hB_lo (by positivity [p.η_pos])
  have hsimp : (1 : ℝ) / 10000 * p.η * ((25 : ℝ) * (10 : ℝ) ^ 12 / p.η) = (25 : ℝ) * (10 : ℝ) ^ 8 := by
    field_simp [p.η_pos.ne']
    norm_num
  rw [hsimp] at hmul
  have hLHS : p.D_e / ((59998 : ℝ) / 100000) ≤ 1 := by
    rw [div_le_iff₀ (by norm_num)]
    linarith
  linarith

lemma exp_one_lt_272 : Real.exp 1 < (272 : ℝ) / 100 := by
  linarith [Real.exp_one_lt_d9]

lemma early_prefix_prod_le (p : TCC4Params) :
    (p.hstar : ℝ) * p.Dstar * p.K ≤ (26 : ℝ) / 10000 * p.ζ := by
  have hh := hstar_le p
  have hD := Dstar_le p
  have hK := p.K_le_of_ζ
  have hpos := p.hζ_pos
  have h1 : (p.hstar : ℝ) * p.K ≤ ((5 : ℝ) / 100 / p.ζ) * ((50001 : ℝ) / 1000000 * p.ζ ^ 2) :=
    mul_le_mul hh hK p.K_pos.le (by positivity)
  have h2 : ((5 : ℝ) / 100 / p.ζ) * ((50001 : ℝ) / 1000000 * p.ζ ^ 2) =
      (250005 : ℝ) / 100000000 * p.ζ := by
    field_simp [hpos.ne']
    ring
  rw [h2] at h1
  calc
    (p.hstar : ℝ) * p.Dstar * p.K = p.Dstar * ((p.hstar : ℝ) * p.K) := by ring
    _ ≤ ((1000001 : ℝ) / 1000000) * ((250005 : ℝ) / 100000000 * p.ζ) :=
      mul_le_mul hD h1 (mul_nonneg (Nat.cast_nonneg _) p.K_pos.le) (by norm_num)
    _ ≤ (26 : ℝ) / 10000 * p.ζ := by nlinarith

lemma early_prefix_ratio_lt (p : TCC4Params) :
    Real.exp 1 * ((p.hstar : ℝ) * p.Dstar * p.K) / (28 * TCC4Params.b) < 2 * p.ζ := by
  have hprod := early_prefix_prod_le p
  have he := exp_one_lt_272
  unfold TCC4Params.b
  have hpos := p.hζ_pos
  rw [div_lt_iff₀ (by norm_num)]
  have h1 : Real.exp 1 * ((p.hstar : ℝ) * p.Dstar * p.K) ≤
      ((272 : ℝ) / 100) * ((26 : ℝ) / 10000 * p.ζ) :=
    mul_le_mul he.le hprod (by positivity [p.Dstar_pos, p.K_pos]) (by norm_num)
  linarith

lemma early_prefix_tiny_ratio_lt (p : TCC4Params) :
    Real.exp 1 * ((p.hstar : ℝ) * p.Dstar * p.K) / TCC4Params.b < (1 : ℝ) / 2 := by
  have hprod := early_prefix_prod_le p
  have he := exp_one_lt_272
  have hζ := p.hζ_le
  unfold TCC4Params.b
  rw [div_lt_iff₀ (by norm_num)]
  have h1 : Real.exp 1 * ((p.hstar : ℝ) * p.Dstar * p.K) ≤
      ((272 : ℝ) / 100) * ((26 : ℝ) / 10000 * ((1 : ℝ) / 10000)) := by
    have h2 : (p.hstar : ℝ) * p.Dstar * p.K ≤ (26 : ℝ) / 10000 * ((1 : ℝ) / 10000) := by
      linarith
    exact mul_le_mul he.le h2 (by positivity [p.Dstar_pos, p.K_pos]) (by norm_num)
  norm_num at h1 ⊢
  linarith

lemma early_prefix_rpow_le (p : TCC4Params) {x : ℝ} (hx0 : 0 < x) (hxb : x ≤ TCC4Params.b) :
    (2 * p.ζ) ^ (28 * TCC4Params.b / x) ≤ (x / TCC4Params.b) * (2 * p.ζ) ^ 28 := by
  have hb_pos : (0 : ℝ) < TCC4Params.b := by unfold TCC4Params.b; norm_num
  have h2ζ_pos : 0 < 2 * p.ζ := by linarith [p.hζ_pos]
  have h2ζ_le : 2 * p.ζ ≤ (2 : ℝ) / 10000 := by linarith [p.hζ_le]
  let u : ℝ := TCC4Params.b / x
  have hu1 : 1 ≤ u := (one_le_div hx0).2 hxb
  have hexp_eq : 28 * TCC4Params.b / x = 28 + 28 * (u - 1) := by
    dsimp [u]; field_simp [hx0.ne']; ring
  rw [hexp_eq, Real.rpow_add h2ζ_pos]
  have h28_eq : (2 * p.ζ) ^ (28 : ℝ) = (2 * p.ζ) ^ (28 : ℕ) := by
    simp
  rw [h28_eq]
  have hpow_le : (2 * p.ζ) ^ (28 * (u - 1)) ≤ x / TCC4Params.b := by
    have hbase : (2 * p.ζ) ^ 28 ≤ Real.exp (-1) := by
      have h1 : (2 * p.ζ) ^ 28 ≤ ((2 : ℝ) / 10000) ^ 28 :=
        pow_le_pow_left₀ h2ζ_pos.le h2ζ_le 28
      have h2 : ((2 : ℝ) / 10000) ^ 28 ≤ (1 : ℝ) / 3 := by norm_num
      have h3 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) (by linarith [exp_one_lt_272])
      exact h1.trans (h2.trans h3)
    have hbase_pos : 0 < (2 * p.ζ) ^ 28 := pow_pos h2ζ_pos 28
    have hrew : (2 * p.ζ) ^ (28 * (u - 1)) = ((2 * p.ζ) ^ 28) ^ (u - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2ζ_pos.le]
      simp
    rw [hrew]
    calc
      ((2 * p.ζ) ^ 28) ^ (u - 1) ≤ (Real.exp (-1)) ^ (u - 1) :=
        Real.rpow_le_rpow hbase_pos.le hbase (sub_nonneg.2 hu1)
      _ = Real.exp (-(u - 1)) := by
        rw [← Real.exp_mul]; congr 1; ring
      _ ≤ u⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (u - 1)])
      _ = x / TCC4Params.b := by dsimp [u]; rw [inv_div]
  have h28_nn : 0 ≤ (2 * p.ζ) ^ 28 := pow_nonneg h2ζ_pos.le 28
  calc
    (2 * p.ζ) ^ 28 * (2 * p.ζ) ^ (28 * (u - 1))
        ≤ (2 * p.ζ) ^ 28 * (x / TCC4Params.b) :=
      mul_le_mul_of_nonneg_left hpow_le h28_nn
    _ = (x / TCC4Params.b) * (2 * p.ζ) ^ 28 := by ring

lemma early_prefix_anchor_lt (p : TCC4Params) :
    (p.hstar : ℝ) * (2 * p.ζ) ^ 28 / TCC4Params.b < (1 : ℝ) / 1000 * p.η := by
  have hh := hstar_le p
  have hpos := p.hζ_pos
  have hle := p.hζ_le
  have hη : (1 : ℝ) / 1000 * p.η = p.ζ ^ 2 / (10 : ℝ) ^ 16 := by
    rw [η_eq_ζ]; ring
  rw [hη]
  unfold TCC4Params.b
  have hpow25 : p.ζ ^ 25 ≤ ((1 : ℝ) / 10000) ^ 25 :=
    pow_le_pow_left₀ hpos.le hle 25
  have h1 : (p.hstar : ℝ) * (2 * p.ζ) ^ 28 / ((2 : ℝ) / 10000) ≤
      ((5 : ℝ) / 100 / p.ζ) * (2 * p.ζ) ^ 28 / ((2 : ℝ) / 10000) := by
    gcongr
  have h2 : ((5 : ℝ) / 100 / p.ζ) * (2 * p.ζ) ^ 28 / ((2 : ℝ) / 10000) =
      (250 * 2 ^ 28 * p.ζ ^ 25) * p.ζ ^ 2 := by
    field_simp [hpos.ne']
    ring
  rw [h2] at h1
  have h3 : (250 : ℝ) * 2 ^ 28 * p.ζ ^ 25 < (1 : ℝ) / (10 : ℝ) ^ 16 := by
    have h4 : (250 : ℝ) * 2 ^ 28 * ((1 : ℝ) / 10000) ^ 25 < (1 : ℝ) / (10 : ℝ) ^ 16 := by
      norm_num
    have h5 : (250 : ℝ) * 2 ^ 28 * p.ζ ^ 25 ≤ (250 : ℝ) * 2 ^ 28 * ((1 : ℝ) / 10000) ^ 25 :=
      mul_le_mul_of_nonneg_left hpow25 (by norm_num)
    linarith
  have hζ2 : 0 < p.ζ ^ 2 := sq_pos_of_pos hpos
  calc
    (p.hstar : ℝ) * (2 * p.ζ) ^ 28 / ((2 : ℝ) / 10000)
        ≤ (250 * 2 ^ 28 * p.ζ ^ 25) * p.ζ ^ 2 := h1
    _ < ((1 : ℝ) / (10 : ℝ) ^ 16) * p.ζ ^ 2 := mul_lt_mul_of_pos_right h3 hζ2
    _ = p.ζ ^ 2 / (10 : ℝ) ^ 16 := by ring

/-! ### 3. Large-Cut Bad-Column Convexity & Small-Cut Column Bounds -/

/-- Minimum ordered-pair contribution `g_F = 2 U_* (F - U_*)` of any bad main column. -/
noncomputable def gF (p : TCC4Params) : ℝ :=
  2 * p.Ustar * (TCC4Params.F - p.Ustar)

lemma gF_ge (p : TCC4Params) : (44 : ℝ) / 1000 ≤ gF p := by
  unfold gF TCC4Params.F
  have hlo := Ustar_ge p
  have hhi := Ustar_le p
  nlinarith

/-- Elementary convexity lower bound: if `0 ≤ w_i ≤ U` and `∑ w_i > F` with `U < F < 2 U`,
then `(∑ w_i)^2 - ∑ w_i^2 ≥ 2 U (F - U)`. -/
lemma bad_col_pair_lower_bound {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ)
    {U F : ℝ} (hU : 0 < U) (hUF : U < F) (hF2U : F < 2 * U)
    (hw0 : ∀ i ∈ S, 0 ≤ w i) (hwU : ∀ i ∈ S, w i ≤ U)
    (hsum : F < ∑ i ∈ S, w i) :
    2 * U * (F - U) ≤ (∑ i ∈ S, w i) ^ 2 - ∑ i ∈ S, (w i) ^ 2 := by
  have hF_pos : 0 < F := lt_trans hU hUF
  have hS_pos : 0 < ∑ i ∈ S, w i := lt_trans hF_pos hsum
  let α : ℝ := F / ∑ i ∈ S, w i
  have hα0 : 0 < α := div_pos hF_pos hS_pos
  have hα1 : α < 1 := (div_lt_one hS_pos).2 hsum
  let y : ι → ℝ := fun i => α * w i
  have hy0 : ∀ i ∈ S, 0 ≤ y i := fun i hi => mul_nonneg hα0.le (hw0 i hi)
  have hyU : ∀ i ∈ S, y i ≤ U := fun i hi => by
    dsimp [y]
    calc
      α * w i ≤ 1 * U := mul_le_mul hα1.le (hwU i hi) (hw0 i hi) zero_le_one
      _ = U := one_mul U
  have hysum : ∑ i ∈ S, y i = F := by
    dsimp [y, α]
    rw [← Finset.mul_sum]
    field_simp [hS_pos.ne']
  have hy_sq_le : ∑ i ∈ S, (y i) ^ 2 ≤ U ^ 2 + (F - U) ^ 2 := by
    by_cases hex : ∃ i₀ ∈ S, F - U < y i₀
    · rcases hex with ⟨i₀, hi₀, hgt⟩
      have hrest_sum : ∑ i ∈ S.erase i₀, y i = F - y i₀ := by
        have hadd := Finset.add_sum_erase S y hi₀
        linarith
      have hrest_sq : ∑ i ∈ S.erase i₀, (y i) ^ 2 ≤ (F - y i₀) ^ 2 := by
        have hle_each : ∀ i ∈ S.erase i₀, y i ≤ F - y i₀ := fun i hi => by
          rw [← hrest_sum]
          exact Finset.single_le_sum (fun j hj => hy0 j (Finset.mem_of_mem_erase hj)) hi
        calc
          ∑ i ∈ S.erase i₀, (y i) ^ 2 ≤ ∑ i ∈ S.erase i₀, (F - y i₀) * y i := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi0' := hy0 i (Finset.mem_of_mem_erase hi)
            have hi1' := hle_each i hi
            nlinarith
          _ = (F - y i₀) * ∑ i ∈ S.erase i₀, y i := (Finset.mul_sum _ _ _).symm
          _ = (F - y i₀) ^ 2 := by rw [hrest_sum]; ring
      have hsplit : ∑ i ∈ S, (y i) ^ 2 = (y i₀) ^ 2 + ∑ i ∈ S.erase i₀, (y i) ^ 2 :=
        (Finset.add_sum_erase S (fun i => (y i) ^ 2) hi₀).symm
      rw [hsplit]
      have hyi0_le : y i₀ ≤ U := hyU i₀ hi₀
      nlinarith
    · push Not at hex
      calc
        ∑ i ∈ S, (y i) ^ 2 ≤ ∑ i ∈ S, (F - U) * y i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi0' := hy0 i hi
          have hi1' := hex i hi
          nlinarith
        _ = (F - U) * ∑ i ∈ S, y i := (Finset.mul_sum _ _ _).symm
        _ = (F - U) * F := by rw [hysum]
        _ ≤ U ^ 2 + (F - U) ^ 2 := by nlinarith
  have hscaled :
      α ^ 2 * ((∑ i ∈ S, w i) ^ 2 - ∑ i ∈ S, (w i) ^ 2) =
        F ^ 2 - ∑ i ∈ S, (y i) ^ 2 := by
    have h1 : α ^ 2 * (∑ i ∈ S, w i) ^ 2 = F ^ 2 := by
      have : α * ∑ i ∈ S, w i = F := by dsimp [α]; field_simp [hS_pos.ne']
      rw [← mul_pow, this]
    have h2 : α ^ 2 * ∑ i ∈ S, (w i) ^ 2 = ∑ i ∈ S, (y i) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [y]; ring
    linarith
  have hdiff_nn : 0 ≤ (∑ i ∈ S, w i) ^ 2 - ∑ i ∈ S, (w i) ^ 2 := by
    have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα0
    have hpos_rhs : 0 ≤ F ^ 2 - ∑ i ∈ S, (y i) ^ 2 := by nlinarith
    nlinarith
  have hα2_le : α ^ 2 ≤ 1 := by nlinarith
  calc
    2 * U * (F - U) = F ^ 2 - (U ^ 2 + (F - U) ^ 2) := by ring
    _ ≤ F ^ 2 - ∑ i ∈ S, (y i) ^ 2 := by linarith
    _ = α ^ 2 * ((∑ i ∈ S, w i) ^ 2 - ∑ i ∈ S, (w i) ^ 2) := hscaled.symm
    _ ≤ 1 * ((∑ i ∈ S, w i) ^ 2 - ∑ i ∈ S, (w i) ^ 2) :=
      mul_le_mul_of_nonneg_right hα2_le hdiff_nn
    _ = (∑ i ∈ S, w i) ^ 2 - ∑ i ∈ S, (w i) ^ 2 := one_mul _

/-- Total large-cut pair-sum constant `J = 1.02 h_*^2 + 3 h_* + 9`. -/
noncomputable def Jconst (p : TCC4Params) : ℝ :=
  (102 : ℝ) / 100 * ((p.hstar : ℝ) ^ 2) + 3 * (p.hstar : ℝ) + 9

lemma Jconst_mul_K_le (p : TCC4Params) : Jconst p * p.K ≤ (2 : ℝ) / 10000 := by
  unfold Jconst
  have hh := hstar_le p
  have hpos := p.hζ_pos
  have hle := p.hζ_le
  have hK := p.K_le_of_ζ
  have hh2 : (p.hstar : ℝ) ^ 2 ≤ ((5 : ℝ) / 100 / p.ζ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2
  have hJ_ζ2 : ((102 : ℝ) / 100 * (p.hstar : ℝ) ^ 2 + 3 * (p.hstar : ℝ) + 9) * p.ζ ^ 2 ≤
      (26 : ℝ) / 10000 := by
    have h1 : (p.hstar : ℝ) ^ 2 * p.ζ ^ 2 ≤ (25 : ℝ) / 10000 := by
      have := mul_le_mul_of_nonneg_right hh2 (sq_nonneg p.ζ)
      have heq : ((5 : ℝ) / 100 / p.ζ) ^ 2 * p.ζ ^ 2 = (25 : ℝ) / 10000 := by
        field_simp [hpos.ne']; norm_num
      linarith
    have h2 : (p.hstar : ℝ) * p.ζ ^ 2 ≤ (5 : ℝ) / 1000000 := by
      have h2a : (p.hstar : ℝ) * p.ζ ≤ (5 : ℝ) / 100 := by
        have := mul_le_mul_of_nonneg_right hh hpos.le
        have heq : (5 : ℝ) / 100 / p.ζ * p.ζ = (5 : ℝ) / 100 := by field_simp [hpos.ne']
        linarith
      nlinarith
    have h3 : p.ζ ^ 2 ≤ (1 : ℝ) / (10 : ℝ) ^ 8 := by nlinarith
    norm_num at h1 h2 h3 ⊢
    nlinarith
  have hJ_nn : 0 ≤ (102 : ℝ) / 100 * (p.hstar : ℝ) ^ 2 + 3 * (p.hstar : ℝ) + 9 := by positivity
  calc
    ((102 : ℝ) / 100 * (p.hstar : ℝ) ^ 2 + 3 * (p.hstar : ℝ) + 9) * p.K
        ≤ ((102 : ℝ) / 100 * (p.hstar : ℝ) ^ 2 + 3 * (p.hstar : ℝ) + 9) *
            ((50001 : ℝ) / 1000000 * p.ζ ^ 2) :=
      mul_le_mul_of_nonneg_left hK hJ_nn
    _ = ((50001 : ℝ) / 1000000) *
          (((102 : ℝ) / 100 * (p.hstar : ℝ) ^ 2 + 3 * (p.hstar : ℝ) + 9) * p.ζ ^ 2) := by ring
    _ ≤ ((50001 : ℝ) / 1000000) * ((26 : ℝ) / 10000) :=
      mul_le_mul_of_nonneg_left hJ_ζ2 (by norm_num)
    _ ≤ (2 : ℝ) / 10000 := by norm_num

lemma large_cut_bad_col_margin (p : TCC4Params) :
    Jconst p * p.K / gF p + p.η / TCC4Params.F < (1 : ℝ) / 2 := by
  have hJK := Jconst_mul_K_le p
  have hgF := gF_ge p
  have hη := η_le p
  have hgF_pos : 0 < gF p := lt_of_lt_of_le (by norm_num) hgF
  have h1 : Jconst p * p.K / gF p ≤ ((2 : ℝ) / 10000) / ((44 : ℝ) / 1000) := by
    calc
      Jconst p * p.K / gF p ≤ ((2 : ℝ) / 10000) / gF p :=
        div_le_div_of_nonneg_right hJK hgF_pos.le
      _ ≤ ((2 : ℝ) / 10000) / ((44 : ℝ) / 1000) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hgF
  have h2 : p.η / TCC4Params.F ≤ (1 : ℝ) / (10 : ℝ) ^ 20 := by
    unfold TCC4Params.F
    rw [div_le_iff₀ (by norm_num)]
    norm_num at hη ⊢
    linarith
  norm_num at h1 h2 ⊢
  linarith

lemma small_cut_main_col_lt (p : TCC4Params) :
    p.Ustar + (18 : ℝ) / 1000 < TCC4Params.F := by
  unfold TCC4Params.F
  linarith [Ustar_le p]

lemma small_cut_res_col_lt (p : TCC4Params) :
    p.Ustar + 10000 * (p.η * TCC4Params.κ / p.r) + 12 * TCC4Params.b < TCC4Params.F := by
  have hdiv : p.η * TCC4Params.κ / p.r = TCC4Params.κ / 1000 := by
    have h1 := η_div_r p
    have hr : p.r ≠ 0 := p.r_pos.ne'
    calc
      p.η * TCC4Params.κ / p.r = (p.η / p.r) * TCC4Params.κ := by ring
      _ = (1 : ℝ) / 1000 * TCC4Params.κ := by rw [h1]
      _ = TCC4Params.κ / 1000 := by ring
  rw [hdiv]
  unfold TCC4Params.F TCC4Params.κ TCC4Params.b
  have hU := Ustar_le p
  norm_num at hU ⊢
  linarith

lemma cut_traffic_ord_margin (p : TCC4Params) :
    (4 : ℝ) / 3 * p.Dstar * p.K * (TCC4Params.γ + (p.hstar : ℝ)) + p.ζ / 4 <
      (4 : ℝ) / 10 * p.ζ := by
  have hprod := early_prefix_prod_le p
  have hD := Dstar_le p
  have hK := p.K_le_of_ζ
  have hpos := p.hζ_pos
  have hle := p.hζ_le
  have hγ : p.Dstar * p.K * TCC4Params.γ ≤ (1 : ℝ) / 100000 * p.ζ := by
    unfold TCC4Params.γ
    have hK_ζ : p.K ≤ (1 : ℝ) / 100000 * p.ζ := by
      have : (50001 : ℝ) / 1000000 * p.ζ ^ 2 ≤ (1 : ℝ) / 100000 * p.ζ := by nlinarith
      linarith
    have h1 : p.Dstar * p.K ≤ ((1000001 : ℝ) / 1000000) * ((1 : ℝ) / 100000 * p.ζ) :=
      mul_le_mul hD hK_ζ p.K_pos.le (by norm_num)
    linarith
  have hsum : p.Dstar * p.K * (TCC4Params.γ + (p.hstar : ℝ)) ≤ (27 : ℝ) / 10000 * p.ζ := by
    have : p.Dstar * p.K * (TCC4Params.γ + (p.hstar : ℝ)) =
        p.Dstar * p.K * TCC4Params.γ + (p.hstar : ℝ) * p.Dstar * p.K := by ring
    linarith
  linarith

/-! ### 4. Reserve Counting Induction Margins -/

lemma reserve_dyadic_base_lt : (25 : ℝ) * Real.exp 1 / 5000 < (14 : ℝ) / 1000 := by
  have he := exp_one_lt_272
  linarith

lemma reserve_dyadic_sum_lt :
    2 * ((25 : ℝ) * Real.exp 1 / 5000) ^ 5 / TCC4Params.b < (1 : ℝ) / 100000 := by
  have hb := reserve_dyadic_base_lt
  have h0 : 0 ≤ (25 : ℝ) * Real.exp 1 / 5000 := by positivity
  have hpow : ((25 : ℝ) * Real.exp 1 / 5000) ^ 5 ≤ ((14 : ℝ) / 1000) ^ 5 :=
    pow_le_pow_left₀ h0 hb.le 5
  unfold TCC4Params.b
  norm_num at hpow ⊢
  linarith

lemma reserve_extension_margin (p : TCC4Params) :
    (1 : ℝ) / 25 + (2 : ℝ) / 1000 + (9 : ℝ) / 10 + 50 * p.η +
      2 * ((25 : ℝ) * Real.exp 1 / 5000) ^ 5 / TCC4Params.b + (1 : ℝ) / 1000 < 1 := by
  have hη := η_le p
  have hdy := reserve_dyadic_sum_lt
  norm_num at hη hdy ⊢
  linarith

lemma reserve_send_mgf_margin (p : TCC4Params) :
    ((25 : ℝ) * ((1001 : ℝ) / 1000) * p.η) / 3 + p.ζ / 10 < p.ζ / 8 := by
  have hη : p.η ≤ p.ζ / (10 : ℝ) ^ 17 := by
    rw [η_eq_ζ]
    have hle := p.hζ_le
    have hpos := p.hζ_pos
    nlinarith
  have hpos := p.hζ_pos
  norm_num at hη ⊢
  linarith

lemma dyadic_tail_sum_le (M : ℕ) :
    ∑ j ∈ Finset.range M, ((5 + j : ℕ) : ℝ) / (2 : ℝ) ^ j ≤ 12 := by
  have hid : ∀ n : ℕ,
      ∑ j ∈ Finset.range n, ((5 + j : ℕ) : ℝ) / (2 : ℝ) ^ j =
        12 - ((12 + 2 * (n : ℝ)) / (2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      have h2k : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
      field_simp [h2k]
      ring
  rw [hid M]
  have hnn : 0 ≤ (12 + 2 * (M : ℝ)) / (2 : ℝ) ^ M := by positivity
  linarith

/-! ### 5. Elementary Asymptotic Threshold Helpers -/

lemma exists_log_ge (M : ℝ) : ∃ N₀ : ℕ, ∀ q : ℕ, N₀ ≤ q → M ≤ Real.log (q : ℝ) := by
  refine ⟨Nat.ceil (Real.exp M) + 1, fun q hq => ?_⟩
  have hexp_pos : 0 < Real.exp M := Real.exp_pos M
  have hq_ge : Real.exp M ≤ (q : ℝ) := by
    have h1 : Real.exp M ≤ (Nat.ceil (Real.exp M) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp M) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : Nat.ceil (Real.exp M) ≤ q)
    linarith
  have hlog := Real.log_le_log hexp_pos hq_ge
  rwa [Real.log_exp] at hlog

lemma pow_div_exp_le_factorial (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ k ≤ (k.factorial : ℝ) * Real.exp x := by
  have h1 : x ^ k / (k.factorial : ℝ) ≤ Real.exp x := by
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_self k)
    calc
      x ^ k / (k.factorial : ℝ)
          ≤ ∑ i ∈ Finset.range (k + 1), x ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i => x ^ i / (i.factorial : ℝ))
          (fun i _ => by positivity) hmem
      _ ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx (k + 1)
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos k)
  rw [div_le_iff₀ hfac] at h1
  linarith

lemma exists_pow_mul_exp_neg_lin_le (k : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ q : ℕ, N₀ ≤ q → ((q : ℝ) ^ k) * Real.exp (-c * (q : ℝ)) ≤ C := by
  let B : ℝ := ((k + 1).factorial : ℝ) / (c ^ (k + 1) * C)
  refine ⟨Nat.ceil B + 1, fun q hq => ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    have : 1 ≤ q := by omega
    exact_mod_cast this
  have hq_ge : B ≤ (q : ℝ) := by
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : (Nat.ceil B : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : Nat.ceil B ≤ q)
    linarith
  have hfac := pow_div_exp_le_factorial (k + 1) (mul_nonneg hc.le hq_pos.le)
  have hq_pow : c ^ (k + 1) * (q : ℝ) ^ (k + 1) ≤ ((k + 1).factorial : ℝ) * Real.exp (c * (q : ℝ)) := by
    rwa [mul_pow] at hfac
  have hB_mul : ((k + 1).factorial : ℝ) ≤ (q : ℝ) * (c ^ (k + 1) * C) := by
    dsimp [B] at hq_ge
    rwa [div_le_iff₀ (mul_pos (pow_pos hc (k + 1)) hC)] at hq_ge
  have hexp_pos : 0 < Real.exp (c * (q : ℝ)) := Real.exp_pos _
  have hneg : Real.exp (-c * (q : ℝ)) = (Real.exp (c * (q : ℝ)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hneg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
  have hcp : 0 < c ^ (k + 1) := pow_pos hc (k + 1)
  have hstep : c ^ (k + 1) * (q : ℝ) ^ (k + 1) ≤ c ^ (k + 1) * (q : ℝ) * (C * Real.exp (c * (q : ℝ))) := by
    calc
      c ^ (k + 1) * (q : ℝ) ^ (k + 1) ≤ ((k + 1).factorial : ℝ) * Real.exp (c * (q : ℝ)) := hq_pow
      _ ≤ ((q : ℝ) * (c ^ (k + 1) * C)) * Real.exp (c * (q : ℝ)) :=
        mul_le_mul_of_nonneg_right hB_mul hexp_pos.le
      _ = c ^ (k + 1) * (q : ℝ) * (C * Real.exp (c * (q : ℝ))) := by ring
  have hstep2 : (c ^ (k + 1) * (q : ℝ)) * (q : ℝ) ^ k ≤
      (c ^ (k + 1) * (q : ℝ)) * (C * Real.exp (c * (q : ℝ))) := by
    calc
      (c ^ (k + 1) * (q : ℝ)) * (q : ℝ) ^ k = c ^ (k + 1) * (q : ℝ) ^ (k + 1) := by
        rw [pow_succ]; ring
      _ ≤ c ^ (k + 1) * (q : ℝ) * (C * Real.exp (c * (q : ℝ))) := hstep
  exact le_of_mul_le_mul_left hstep2 (mul_pos hcp hq_pos)

lemma exists_log_pow_div_self_le (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ q : ℕ, N₀ ≤ q → (Real.log (q : ℝ)) ^ k / (q : ℝ) ≤ c := by
  let M : ℝ := ((k + 1).factorial : ℝ) / c
  obtain ⟨N₁, hN₁⟩ := exists_log_ge (max M 1)
  refine ⟨max N₁ 2, fun q hq => ?_⟩
  have hq1 : N₁ ≤ q := le_trans (le_max_left _ _) hq
  have hq2 : 2 ≤ q := le_trans (le_max_right _ _) hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hlog_ge : max M 1 ≤ Real.log (q : ℝ) := hN₁ q hq1
  have hlog_pos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hlog_ge)
  have hlog_M : M ≤ Real.log (q : ℝ) := le_trans (le_max_left _ _) hlog_ge
  have hfac := pow_div_exp_le_factorial (k + 1) hlog_pos.le
  rw [Real.exp_log hq_pos] at hfac
  have hM_mul : ((k + 1).factorial : ℝ) ≤ c * Real.log (q : ℝ) := by
    dsimp [M] at hlog_M
    rw [div_le_iff₀ hc] at hlog_M
    linarith
  rw [div_le_iff₀ hq_pos]
  have hstep : (Real.log (q : ℝ)) ^ k * Real.log (q : ℝ) ≤ (c * (q : ℝ)) * Real.log (q : ℝ) := by
    calc
      (Real.log (q : ℝ)) ^ k * Real.log (q : ℝ) = (Real.log (q : ℝ)) ^ (k + 1) := by
        rw [pow_succ]
      _ ≤ ((k + 1).factorial : ℝ) * (q : ℝ) := hfac
      _ ≤ (c * Real.log (q : ℝ)) * (q : ℝ) := mul_le_mul_of_nonneg_right hM_mul hq_pos.le
      _ = (c * (q : ℝ)) * Real.log (q : ℝ) := by ring
  exact le_of_mul_le_mul_right hstep hlog_pos

lemma exists_pow_mul_exp_neg_log_sq_le (k : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ q : ℕ, N₀ ≤ q →
      ((q : ℝ) ^ k) * Real.exp (-c * (Real.log (q : ℝ)) ^ 2) ≤ C := by
  let L₀ : ℝ := max (((k : ℝ) + 1) / c) (max (Real.log (1 / C)) 1)
  obtain ⟨N₁, hN₁⟩ := exists_log_ge L₀
  refine ⟨max N₁ 2, fun q hq => ?_⟩
  have hq1 : N₁ ≤ q := le_trans (le_max_left _ _) hq
  have hq2 : 2 ≤ q := le_trans (le_max_right _ _) hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hL := hN₁ q hq1
  have hL_k : ((k : ℝ) + 1) / c ≤ Real.log (q : ℝ) := le_trans (le_max_left _ _) hL
  have hL_C : Real.log (1 / C) ≤ Real.log (q : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_1 : 1 ≤ Real.log (q : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hpow_eq : ((q : ℝ) ^ k) = Real.exp ((k : ℝ) * Real.log (q : ℝ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hq_pos]
  rw [hpow_eq, ← Real.exp_add]
  have hC_eq : C = Real.exp (-Real.log (1 / C)) := by
    rw [Real.exp_neg, Real.exp_log (div_pos one_pos hC), one_div, inv_inv]
  rw [hC_eq]
  apply Real.exp_le_exp.2
  have hck : (k : ℝ) + 1 ≤ c * Real.log (q : ℝ) := by
    rwa [div_le_iff₀ hc, mul_comm] at hL_k
  have hquad : ((k : ℝ) + 1) * Real.log (q : ℝ) ≤ c * (Real.log (q : ℝ)) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hck (by linarith : 0 ≤ Real.log (q : ℝ))
    linarith [show c * Real.log (q : ℝ) * Real.log (q : ℝ) = c * (Real.log (q : ℝ)) ^ 2 by ring]
  linarith

lemma exists_rq_ge_99 (p : TCC4Params) :
    ∃ N₀ : ℕ, ∀ q : ℕ, N₀ ≤ q → (99 : ℝ) / 100 * p.r * (q : ℝ) ≤ (p.rq q : ℝ) := by
  refine ⟨Nat.ceil (100 / p.r) + 1, fun q hq => ?_⟩
  have h1 : 100 / p.r ≤ (q : ℝ) := by
    have ha : 100 / p.r ≤ (Nat.ceil (100 / p.r) : ℝ) := Nat.le_ceil _
    have hb : (Nat.ceil (100 / p.r) : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (100 / p.r) ≤ q)
    linarith
  have h2 : (1 : ℝ) ≤ (1 : ℝ) / 100 * p.r * (q : ℝ) := by
    rw [div_le_iff₀ p.r_pos] at h1
    linarith
  linarith [rq_ge_sub_one p q]

lemma binSize_pos_of_le (p : TCC4Params) {q : ℕ} (hq : p.B ≤ p.mainN q) (k : Fin p.B) :
    0 < binSize p q k := by
  unfold binSize colorBin binOf
  apply Finset.card_pos.2
  refine ⟨⟨k.1, lt_of_lt_of_le k.2 hq⟩, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  apply Fin.ext
  exact Nat.mod_eq_of_lt k.2

lemma sum_binSize_eq_mainN (p : TCC4Params) (q : ℕ) :
    ∑ k : Fin p.B, binSize p q k = p.mainN q := by
  unfold binSize colorBin
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (p.mainN q))))
    (t := (Finset.univ : Finset (Fin p.B))) (f := binOf p q) (fun _ _ => Finset.mem_univ _)
  simpa using h.symm

end TCC4.M4
