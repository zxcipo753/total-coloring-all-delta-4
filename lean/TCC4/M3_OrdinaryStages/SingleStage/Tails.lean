module

public import TCC4.M3_OrdinaryStages.SingleStage.Locality

@[expose] public section

/-!
# Single-Stage Concentration and Exponential Tail Bounds (`SingleStage/Tails`)

Proves the uniform tail threshold `TailLargeD p Cp d q` (and `exists_tailLargeD`) and
derives the uniform `≤ 1 / q^(2 * nibbleJ p + 13)` failure probability bound for all
six Stage-`j` bad-event families:
1. `prob_bad_tails_le` (two-sided occupancy `htails_W` & `htails_U`),
2. `prob_bad_unfin_weighted_le` (unfinished mass `hord_unfin_deg`, `hord_unfin_res_head`,
   `hord_unfin_block`),
3. `prob_bad_small_tiny_le` (small-cut tiny-weight cap via `ExpJointTailStmt.1`),
4. `prob_bad_large_col_le` (large-cut prospective column mass via `prob_badProspLargeCol_le`),
5. `prob_bad_large_prod_le` (large-cut `prodInc` concentration),
6. `prob_bad_cut_traffic_le` (cut-traffic MGF tail via `ExpJointTailStmt.2`).
-/

namespace TCC4.M3

open scoped BigOperators
open TCC4 TCC4.SpecGate TCC4.ProbTools

noncomputable section

/-! ### 1. Shared Concentration Exponent, Constants, and Uniform Asymptotic Bundle -/

/-- Fixed dyadic moment index `m` for `LocalConcentrationStmt`: `2^(m - 1) ≥ 2 J + 14`. -/
def concMom (p : TCC4Params) : ℕ := 2 * nibbleJ p + 15

/-- Uniform inverse-polynomial target exponent for every Stage-`j` bad event (`2 J + 13`). -/
def tailExp (p : TCC4Params) : ℕ := 2 * nibbleJ p + 13

/-- Uniform coefficient so `localMaxDeg s + 1 ≤ degCoef p * s.q`. -/
def degCoef (p : TCC4Params) : ℕ := Nat.ceil p.D_e + 7

/-- Uniform linear-weight coefficient covering `deg`, `res_head`, `block`, and `nb` (`≥ 2`). -/
def weightCoef (p : TCC4Params) : ℝ := max (p.D_e + 2) (p.K + 2)

/-- Unified on-event variance prefactor `C_A(p)`. -/
def tailCA (p : TCC4Params) : ℝ :=
  36 * (2 : ℝ) ^ (2 * nibbleJ p + 3) * weightCoef p + 10

/-- Unified on-event variance log exponent `K_A(p)`. -/
def tailKA (p : TCC4Params) : ℕ := 20 * nibbleJ p + 30

/-- Unified deterministic worst-case variance prefactor `C_M(p)`. -/
def tailCM (p : TCC4Params) : ℝ :=
  75 * (degCoef p : ℝ) ^ (nibbleJ p + 6) * (weightCoef p) ^ 4 + 10

/-- Unified deterministic worst-case variance polynomial exponent `K_M(p)`. -/
def tailKM (p : TCC4Params) : ℕ := nibbleJ p + 11

/-- Unified good-event union-bound prefactor `C_G(p)`. -/
def tailCG (p : TCC4Params) : ℝ :=
  4 * (degCoef p : ℝ) ^ (nibbleJ p + 5) + 10

/-- Unified good-event union-bound polynomial exponent `K_G(p)`. -/
def tailKG (p : TCC4Params) : ℕ := nibbleJ p + 7

lemma weightCoef_ge_two (p : TCC4Params) : (2 : ℝ) ≤ weightCoef p := by
  unfold weightCoef
  have := p.K_pos
  exact le_trans (by linarith) (le_max_right _ _)

lemma weightCoef_pos (p : TCC4Params) : 0 < weightCoef p :=
  lt_of_lt_of_le (by norm_num) (weightCoef_ge_two p)

lemma degCoef_pos (p : TCC4Params) : 0 < degCoef p := by
  unfold degCoef; omega

lemma localMaxDeg_add_one_le {p : TCC4Params} (s : SiteSetup p) :
    localMaxDeg s + 1 ≤ degCoef p * s.q := by
  have hq1 : 1 ≤ s.q := le_trans (Nat.succ_le_succ (Nat.zero_le s.d)) s.hq_lo
  have hceil : Nat.ceil (p.D_e * (s.q : ℝ)) ≤ Nat.ceil p.D_e * s.q := by
    have h1 : p.D_e * (s.q : ℝ) ≤ ((Nat.ceil p.D_e * s.q : ℕ) : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil p.D_e) (Nat.cast_nonneg _)
    exact Nat.ceil_le.2 h1
  unfold localMaxDeg degCoef
  nlinarith

lemma two_pow_concMom_sub_one_ge (p : TCC4Params) :
    tailExp p + 1 ≤ 2 ^ (concMom p - 1) := by
  unfold concMom tailExp
  rw [show 2 * nibbleJ p + 15 - 1 = 2 * nibbleJ p + 14 by omega]
  have h1 : 2 * nibbleJ p + 14 < 2 ^ (2 * nibbleJ p + 14) := Nat.lt_two_pow_self
  omega

/-- Bundled large-`(d, q)` hypotheses for all Stage-`j` tail bounds (with `Cp` from `hConc (concMom p)`). -/
structure TailLargeD (p : TCC4Params) (Cp : ℝ) (d q : ℕ) : Prop where
  hstage : StageLargeD p d q
  hlog_ge : max 5 (160 * p.K + 1) ≤ Real.log (q : ℝ)
  hq_div_log_ge1 : (1 : ℝ) ≤ (q : ℝ) / Real.log (q : ℝ)
  htwo_Cp_le_q : 2 * Cp ≤ (q : ℝ)
  hA_log_le : tailCA p * (Real.log (q : ℝ)) ^ (tailKA p + 2) ≤ (q : ℝ) ^ ((1 : ℝ) / 2)
  hM_exp_le :
    2 * Cp * (tailCM p) ^ (2 ^ concMom p) * tailCG p *
      ((q : ℝ) ^ (tailKM p * 2 ^ concMom p + tailKG p + tailExp p)) *
      Real.exp (- (Real.log (q : ℝ)) ^ 2) ≤ 1
  htiny_exp_le :
    ((q : ℝ) ^ tailExp p) * Real.exp (- (TCC4Params.b / 2) * (Real.log (q : ℝ)) ^ 2) ≤ 1
  hlarge_col_exp_le :
    ((q : ℝ) ^ tailExp p) * Real.exp (- (Real.log (q : ℝ)) ^ 2) ≤ 1
  hcut_exp_le :
    ((q : ℝ) ^ tailExp p) *
      Real.exp (- (p.ζ / (16 * ((1 + 2 * p.B : ℕ) : ℝ))) * (q : ℝ)) ≤ 1

/-- Uniform existence of `d₀(p)` guaranteeing `TailLargeD p Cp s.d s.q` for all `d₀ ≤ s.d`. -/
theorem exists_tailLargeD (p : TCC4Params) {Cp : ℝ} (hCp : 0 < Cp) :
    ∃ d₀ : ℕ, ∀ (s : SiteSetup p), d₀ ≤ s.d → TailLargeD p Cp s.d s.q := by
  obtain ⟨d₁, hd₁⟩ := exists_stageLargeD p
  have hCA_pos : 0 < tailCA p := by
    unfold tailCA; have := weightCoef_pos p; positivity
  have hCM_pos : 0 < tailCM p := by
    unfold tailCM; have := weightCoef_pos p; positivity
  have hCG_pos : 0 < tailCG p := by
    unfold tailCG; positivity
  obtain ⟨q_A, hq_A⟩ := exists_log_pow_le_rpow (tailKA p + 2) (ε := (1 : ℝ) / 2) (C := tailCA p)
    (by norm_num) hCA_pos
  obtain ⟨q_M, hq_M⟩ := exists_poly_mul_exp_neg_log_sq_le_one (a := 1)
    (C := 2 * Cp * (tailCM p) ^ (2 ^ concMom p) * tailCG p)
    (by norm_num) (by positivity) (tailKM p * 2 ^ concMom p + tailKG p + tailExp p)
  have hb2_pos : 0 < TCC4Params.b / 2 := by unfold TCC4Params.b; norm_num
  obtain ⟨q_tiny, hq_tiny⟩ := exists_poly_mul_exp_neg_log_sq_le_one (a := TCC4Params.b / 2)
    (C := 1) hb2_pos (by norm_num) (tailExp p)
  obtain ⟨q_lc, hq_lc⟩ := exists_poly_mul_exp_neg_log_sq_le_one (a := 1)
    (C := 1) (by norm_num) (by norm_num) (tailExp p)
  have ha_cut : 0 < p.ζ / (16 * ((1 + 2 * p.B : ℕ) : ℝ)) := by
    have := p.hζ_pos; have : (0 : ℝ) < ((1 + 2 * p.B : ℕ) : ℝ) := by positivity
    positivity
  obtain ⟨q_cut, hq_cut⟩ := exists_poly_mul_exp_neg_linear_le_one
    (a := p.ζ / (16 * ((1 + 2 * p.B : ℕ) : ℝ))) (C := 1) ha_cut (by norm_num) (tailExp p)
  let q_log : ℕ := Nat.ceil (Real.exp (max 5 (160 * p.K + 1))) + 10
  let q_Cp : ℕ := Nat.ceil (2 * Cp) + 10
  let d₀ : ℕ := max (max (max d₁ q_A) (max q_M q_tiny)) (max (max q_lc q_cut) (max q_log q_Cp))
  refine ⟨d₀, fun s hd => ?_⟩
  have hq_ge : d₀ ≤ s.q := le_trans hd (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self s.d) s.hq_lo))
  have hd1 : d₁ ≤ s.d := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hd))
  have hqA : q_A ≤ s.q := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hq_ge))
  have hqM : q_M ≤ s.q := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hq_ge))
  have hqtiny : q_tiny ≤ s.q := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hq_ge))
  have hqlc : q_lc ≤ s.q := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hq_ge))
  have hqcut : q_cut ≤ s.q := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hq_ge))
  have hqlog : q_log ≤ s.q := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hq_ge))
  have hqCp : q_Cp ≤ s.q := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hq_ge))
  have hstage := hd₁ s hd1
  have hq_pos : (0 : ℝ) < (s.q : ℝ) := by exact_mod_cast (by have := hstage.hq_ge3; omega : 0 < s.q)
  have hlog_ge : max 5 (160 * p.K + 1) ≤ Real.log (s.q : ℝ) := by
    have h1 : Real.exp (max 5 (160 * p.K + 1)) ≤ (s.q : ℝ) := by
      have hceil := Nat.le_ceil (Real.exp (max 5 (160 * p.K + 1)))
      have hle : Nat.ceil (Real.exp (max 5 (160 * p.K + 1))) ≤ s.q := by omega
      exact hceil.trans (Nat.cast_le.2 hle)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlog_pos : 0 < Real.log (s.q : ℝ) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hlog_ge)
  have hq_div_log_ge1 : (1 : ℝ) ≤ (s.q : ℝ) / Real.log (s.q : ℝ) := by
    rw [one_le_div hlog_pos]
    linarith [Real.log_le_sub_one_of_pos hq_pos]
  have htwo_Cp : 2 * Cp ≤ (s.q : ℝ) := by
    have h1 := Nat.le_ceil (2 * Cp)
    have h2 : Nat.ceil (2 * Cp) ≤ s.q := by omega
    exact h1.trans (Nat.cast_le.2 h2)
  refine ⟨hstage, hlog_ge, hq_div_log_ge1, htwo_Cp, hq_A s.q hqA, ?_, ?_, ?_, ?_⟩
  · simpa [neg_one_mul] using hq_M s.q hqM
  · simpa using hq_tiny s.q hqtiny
  · simpa [neg_one_mul] using hq_lc s.q hqlc
  · simpa using hq_cut s.q hqcut

/-- Master algebraic reduction from `local_concentration_tail_on_support` output to `1 / q^(tailExp p)`. -/
lemma conc_tail_le_inv_pow {p : TCC4Params} {Cp : ℝ} (hCp : 0 < Cp) {d q : ℕ}
    (ht : TailLargeD p Cp d q) {A M pGc : ℝ}
    (hA0 : 0 ≤ A) (hM0 : 0 ≤ M) (hpGc0 : 0 ≤ pGc)
    (hA_le : A ≤ tailCA p * (q : ℝ) * (Real.log (q : ℝ)) ^ (tailKA p))
    (hM_le : M ≤ tailCM p * (q : ℝ) ^ (tailKM p))
    (hpGc_le : pGc ≤ tailCG p * (q : ℝ) ^ (tailKG p) * Real.exp (- (Real.log (q : ℝ)) ^ 10)) :
    Cp * (A ^ (2 ^ concMom p) + M ^ (2 ^ concMom p) * pGc) /
        ((q : ℝ) / Real.log (q : ℝ)) ^ (2 ^ (concMom p + 1)) ≤
      1 / (q : ℝ) ^ (tailExp p) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by have := ht.hstage.hq_ge3; omega : 0 < q)
  have hlog5 : (5 : ℝ) ≤ Real.log (q : ℝ) := (le_max_left _ _).trans ht.hlog_ge
  have hlog_pos : 0 < Real.log (q : ℝ) := by linarith
  let t : ℝ := (q : ℝ) / Real.log (q : ℝ)
  have ht_ge1 : (1 : ℝ) ≤ t := ht.hq_div_log_ge1
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) ht_ge1
  let m : ℕ := concMom p
  -- Term 1: `Cp * A^(2^m) / t^(2^(m+1)) ≤ (1/2) / q^(tailExp p)`.
  have hterm1 : Cp * A ^ (2 ^ m) / t ^ (2 ^ (m + 1)) ≤ (1 / 2 : ℝ) * (1 / (q : ℝ) ^ (tailExp p)) := by
    have hpow_t : t ^ (2 ^ (m + 1)) = (t ^ 2) ^ (2 ^ m) := by
      rw [← pow_mul, pow_succ']
    have hA_div : A / t ^ 2 ≤ ((q : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
      have h1 : A / t ^ 2 ≤ tailCA p * (Real.log (q : ℝ)) ^ (tailKA p + 2) / (q : ℝ) := by
        have hstep := div_le_div_of_nonneg_right hA_le (sq_nonneg t)
        have hsimp : tailCA p * (q : ℝ) * (Real.log (q : ℝ)) ^ (tailKA p) / t ^ 2 =
            tailCA p * (Real.log (q : ℝ)) ^ (tailKA p + 2) / (q : ℝ) := by
          dsimp [t]; rw [pow_add]; field_simp [hq_pos.ne', hlog_pos.ne']
        linarith
      have h2 : tailCA p * (Real.log (q : ℝ)) ^ (tailKA p + 2) / (q : ℝ) ≤
          (q : ℝ) ^ ((1 : ℝ) / 2) / (q : ℝ) :=
        div_le_div_of_nonneg_right ht.hA_log_le hq_pos.le
      have h3 : (q : ℝ) ^ ((1 : ℝ) / 2) / (q : ℝ) = ((q : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
        have hsq : (q : ℝ) ^ ((1 : ℝ) / 2) * (q : ℝ) ^ ((1 : ℝ) / 2) = (q : ℝ) := by
          rw [← Real.rpow_add hq_pos]; norm_num
        have hpos_r : 0 < (q : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hq_pos _
        rw [← one_div ((q : ℝ) ^ ((1 : ℝ) / 2)), div_eq_div_iff hq_pos.ne' hpos_r.ne', one_mul]
        exact hsq
      linarith
    have hpow_A : (A / t ^ 2) ^ (2 ^ m) ≤ 1 / (q : ℝ) ^ (2 ^ (m - 1)) := by
      have h1 := pow_le_pow_left₀ (div_nonneg hA0 (sq_nonneg t)) hA_div (2 ^ m)
      have hm_eq : 2 ^ m = 2 * 2 ^ (m - 1) := by
        dsimp [m, concMom]; exact pow_succ' 2 (2 * nibbleJ p + 14)
      have h2 : ((q : ℝ) ^ ((1 : ℝ) / 2))⁻¹ ^ (2 ^ m) = 1 / (q : ℝ) ^ (2 ^ (m - 1)) := by
        rw [hm_eq, pow_mul, inv_pow, ← Real.rpow_natCast ((q : ℝ) ^ ((1 : ℝ) / 2)) 2,
          ← Real.rpow_mul hq_pos.le]
        have hex : ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 := by norm_num
        rw [hex, Real.rpow_one, inv_pow, one_div]
      exact h1.trans_eq h2
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by have := ht.hstage.hq_ge3; omega : 1 ≤ q)
    have hpow_q : (q : ℝ) ^ (tailExp p + 1) ≤ (q : ℝ) ^ (2 ^ (m - 1)) :=
      pow_le_pow_right₀ hq_ge1 (two_pow_concMom_sub_one_ge p)
    have hCp_div : Cp / (q : ℝ) ^ (2 ^ (m - 1)) ≤ (1 / 2 : ℝ) * (1 / (q : ℝ) ^ (tailExp p)) := by
      have h1a : Cp / (q : ℝ) ^ (2 ^ (m - 1)) ≤ ((q : ℝ) / 2) / (q : ℝ) ^ (2 ^ (m - 1)) :=
        div_le_div_of_nonneg_right (by linarith [ht.htwo_Cp_le_q]) (by positivity)
      have h1b : ((q : ℝ) / 2) / (q : ℝ) ^ (2 ^ (m - 1)) ≤ ((q : ℝ) / 2) / (q : ℝ) ^ (tailExp p + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_q
      have h2 : ((q : ℝ) / 2) / (q : ℝ) ^ (tailExp p + 1) = (1 / 2 : ℝ) * (1 / (q : ℝ) ^ (tailExp p)) := by
        rw [pow_succ]; field_simp [hq_pos.ne']
      linarith
    calc
      Cp * A ^ (2 ^ m) / t ^ (2 ^ (m + 1))
          = Cp * (A / t ^ 2) ^ (2 ^ m) := by rw [hpow_t, mul_div_assoc, ← div_pow]
      _ ≤ Cp * (1 / (q : ℝ) ^ (2 ^ (m - 1))) := mul_le_mul_of_nonneg_left hpow_A hCp.le
      _ = Cp / (q : ℝ) ^ (2 ^ (m - 1)) := by ring
      _ ≤ (1 / 2 : ℝ) * (1 / (q : ℝ) ^ (tailExp p)) := hCp_div
  -- Term 2: `Cp * M^(2^m) * pGc / t^(2^(m+1)) ≤ (1/2) / q^(tailExp p)`.
  have hterm2 : Cp * (M ^ (2 ^ m) * pGc) / t ^ (2 ^ (m + 1)) ≤ (1 / 2 : ℝ) * (1 / (q : ℝ) ^ (tailExp p)) := by
    have htpow_ge1 : (1 : ℝ) ≤ t ^ (2 ^ (m + 1)) := one_le_pow₀ ht_ge1
    have hlog10_ge2 : (Real.log (q : ℝ)) ^ 2 ≤ (Real.log (q : ℝ)) ^ 10 :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hexp_le : Real.exp (- (Real.log (q : ℝ)) ^ 10) ≤ Real.exp (- (Real.log (q : ℝ)) ^ 2) :=
      Real.exp_le_exp.2 (by linarith)
    have hM_pow : M ^ (2 ^ m) ≤ (tailCM p) ^ (2 ^ m) * (q : ℝ) ^ (tailKM p * 2 ^ m) := by
      have h1 := pow_le_pow_left₀ hM0 hM_le (2 ^ m)
      rw [mul_pow, ← pow_mul] at h1
      exact h1
    have hpGc_le2 : pGc ≤ tailCG p * (q : ℝ) ^ (tailKG p) * Real.exp (- (Real.log (q : ℝ)) ^ 2) :=
      hpGc_le.trans (mul_le_mul_of_nonneg_left hexp_le (by unfold tailCG; positivity))
    have hprod_le :
        Cp * (M ^ (2 ^ m) * pGc) ≤
          (1 / 2 : ℝ) * (2 * Cp * (tailCM p) ^ (2 ^ m) * tailCG p *
            ((q : ℝ) ^ (tailKM p * 2 ^ m + tailKG p + tailExp p)) *
            Real.exp (- (Real.log (q : ℝ)) ^ 2)) / (q : ℝ) ^ (tailExp p) := by
      have h1 : M ^ (2 ^ m) * pGc ≤
          ((tailCM p) ^ (2 ^ m) * (q : ℝ) ^ (tailKM p * 2 ^ m)) *
            (tailCG p * (q : ℝ) ^ (tailKG p) * Real.exp (- (Real.log (q : ℝ)) ^ 2)) :=
        mul_le_mul hM_pow hpGc_le2 hpGc0 (by unfold tailCM; have := weightCoef_pos p; positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 hCp.le
      have hEq :
          Cp * (((tailCM p) ^ (2 ^ m) * (q : ℝ) ^ (tailKM p * 2 ^ m)) *
              (tailCG p * (q : ℝ) ^ (tailKG p) * Real.exp (- (Real.log (q : ℝ)) ^ 2))) =
          (1 / 2 : ℝ) * (2 * Cp * (tailCM p) ^ (2 ^ m) * tailCG p *
            ((q : ℝ) ^ (tailKM p * 2 ^ m + tailKG p + tailExp p)) *
            Real.exp (- (Real.log (q : ℝ)) ^ 2)) / (q : ℝ) ^ (tailExp p) := by
        rw [pow_add, pow_add]
        field_simp [hq_pos.ne']
      linarith
    calc
      Cp * (M ^ (2 ^ m) * pGc) / t ^ (2 ^ (m + 1))
          ≤ Cp * (M ^ (2 ^ m) * pGc) := div_le_self (mul_nonneg hCp.le (mul_nonneg (pow_nonneg hM0 _) hpGc0)) htpow_ge1
      _ ≤ (1 / 2 : ℝ) * (2 * Cp * (tailCM p) ^ (2 ^ m) * tailCG p *
            ((q : ℝ) ^ (tailKM p * 2 ^ m + tailKG p + tailExp p)) *
            Real.exp (- (Real.log (q : ℝ)) ^ 2)) / (q : ℝ) ^ (tailExp p) := hprod_le
      _ ≤ (1 / 2 : ℝ) * 1 / (q : ℝ) ^ (tailExp p) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.hM_exp_le (by norm_num)) (by positivity)
      _ = (1 / 2 : ℝ) * (1 / (q : ℝ) ^ (tailExp p)) := by ring
  have hsplit :
      Cp * (A ^ (2 ^ m) + M ^ (2 ^ m) * pGc) / t ^ (2 ^ (m + 1)) =
      Cp * A ^ (2 ^ m) / t ^ (2 ^ (m + 1)) + Cp * (M ^ (2 ^ m) * pGc) / t ^ (2 ^ (m + 1)) := by ring
  change Cp * (A ^ (2 ^ m) + M ^ (2 ^ m) * pGc) / t ^ (2 ^ (m + 1)) ≤ 1 / (q : ℝ) ^ (tailExp p)
  rw [hsplit]
  linarith

namespace StageCtx

variable {p : TCC4Params} (ctx : StageCtx p)

/-! ### 2. Tail Bound #1: Two-Sided Occupancy (`htails_W` and `htails_U`) -/

open Classical in
/-- Deleted provisional arrivals at real head `w` using `nibbleColorDel w₀`. -/
def provArrivalsDel (w₀ : ctx.stageDat.V) (ω : ∀ u : ctx.stageDat.V, ctx.stageDat.VInput u)
    (w : Fin ctx.s.N) : ℕ :=
  (Finset.univ.filter fun u : ctx.stageDat.V =>
    ∃ c : Fin (p.mainN ctx.s.q), ctx.stageDat.nibbleColorDel w₀ ω u = some c ∧
      ctx.s.targetHead u.1 c = .inl w).card

open Classical in
/-- Deleted `nextI_aux` using `provArrivalsDel w₀` (independent of nibble coordinate `w₀`). -/
def nextI_auxDel (w₀ : ctx.stageDat.V) (z : ctx.StageSample) (h : ctx.s.Head) : ℕ :=
  if ctx.st.I_aux h < headCapVal (ctx.st.cap h) then
    match h with
    | .inl w =>
        let aw := ctx.provArrivalsDel w₀ (ctx.nibOf z) w
        let ghost : ℕ := if aw = 0 ∧ ctx.headCoinOf z (.inl w) = true then 1 else 0
        min (headCapVal (ctx.st.cap (.inl w))) (ctx.st.I_aux (.inl w) + aw + ghost)
    | .inr vc =>
        let bit : ℕ := if ctx.headCoinOf z (.inr vc) = true then 1 else 0
        min (headCapVal (ctx.st.cap (.inr vc))) (ctx.st.I_aux (.inr vc) + bit)
  else ctx.st.I_aux h

open Classical in
/-- Unified concentration tail for Stage-`(j + 1)` occupancy counts `htails_W` and `htails_U`:
for any head set `Hset` with `|Hset| ≤ 2 * q` and all heads within `LocalAdj`-distance `≤ 2`
of `anchor`, `Pr(|N' - E[N']| > q / log q) ≤ 1 / q^(tailExp p)`. -/
theorem prob_bad_tails_le {Cp : ℝ} (hCp : 0 < Cp)
    (hConcAt : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        {α : ι → Type} [∀ i, Fintype (α i)]
        (ν : ∀ i, FinDist (α i))
        (S : Finset ι)
        (Y : (∀ i, α i) → ℝ)
        (Ydel : {i // i ∈ S} → (∀ i, α i) → ℝ)
        (G : Set (∀ i, α i))
        {A M t : ℝ},
        ProbTools.DependsOn Y S →
        EventDependsOn G S →
        (∀ i : {i // i ∈ S}, ProbTools.DependsOn (Ydel i) S) →
        (∀ (i : {i // i ∈ S}) (ω₁ ω₂ : ∀ j, α j),
          (∀ j ∈ S, j ≠ i.1 → ω₁ j = ω₂ j) → Ydel i ω₁ = Ydel i ω₂) →
        0 ≤ A → 0 ≤ M → 0 < t →
        (∀ ω ∈ G, ∑ i : {i // i ∈ S}, (Y ω - Ydel i ω) ^ 2 ≤ A) →
        (∀ ω, ∑ i : {i // i ∈ S}, (Y ω - Ydel i ω) ^ 2 ≤ M) →
        (prodDist ν).probOf {ω | t < |Y ω - (prodDist ν).expect Y|} ≤
          Cp * (A ^ (2 ^ concMom p) + M ^ (2 ^ concMom p) * (prodDist ν).probOf Gᶜ) /
            t ^ (2 ^ (concMom p + 1)))
    (ht : TailLargeD p Cp ctx.s.d ctx.s.q)
    (anchor : LocalNode ctx.s) (Hset : Finset ctx.s.Head)
    (hH_dist : ∀ h ∈ Hset, ctx.headNode h ∈ RelBall (LocalAdj ctx.s) 2 anchor)
    (hH_card : (Hset.card : ℝ) ≤ 2 * (ctx.s.q : ℝ))
    (b' : Fin 2) (l : ℕ) :
    let nb := Hset.filter fun h => ctx.st.cap h = b'
    let N' : ctx.StageSample → ℝ := fun z => ((nb.filter fun h => l ≤ ctx.nextI_aux z h).card : ℝ)
    ctx.stageDist.probOf {z | (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) < |N' z - ctx.stageDist.expect N'|} ≤
      1 / (ctx.s.q : ℝ) ^ (tailExp p) := by
  intro nb N'
  let J : ℕ := nibbleJ p
  let S : Finset ctx.StageCoord := ctx.localCoordBall anchor (J + 4)
  let V_inner : Finset ctx.stageDat.V := ctx.localNibbleBall anchor (J + 3)
  let H_real : Finset (Fin ctx.s.N) :=
    Finset.univ.filter fun w : Fin ctx.s.N => (Sum.inl w : ctx.s.Head) ∈ nb
  -- Define `Ydel` on `i ∈ S`.
  let Ydel : {i // i ∈ S} → ctx.StageSample → ℝ := fun i z =>
    match i.1 with
    | .inl w₀ => ((nb.filter fun h => l ≤ ctx.nextI_auxDel w₀ z h).card : ℝ)
    | .inr h₀ => (((nb.erase h₀).filter fun h => l ≤ ctx.nextI_aux z h).card : ℝ)
  -- Good sampled-graph event `G`: bounded `sampDeg` on `V_inner` and bounded real-head menu deg on `H_real`.
  let G : Set ctx.StageSample :=
    {z | (∀ v ∈ V_inner, (Finset.univ.filter fun u : ctx.stageDat.V =>
            ctx.stageDat.sampAdj (ctx.nibOf z) v u).card ≤ sampDelta ctx.s.q) ∧
         (∀ w ∈ H_real, (Finset.univ.filter fun u : ctx.stageDat.V =>
            ∃ c ∈ ctx.stageDat.menuOf (ctx.nibOf z) u, ctx.s.targetHead u.1 c = .inl w).card ≤
              sampDelta ctx.s.q)}
  -- Support check for `N'`.
  have hYdep : ProbTools.DependsOn N' S := by
    intro z₁ z₂ hz
    dsimp only [N']
    congr 1; congr 1; ext h
    simp only [Finset.mem_filter]
    refine and_congr_right fun hh => ?_
    have hnd : ctx.headNode h ∈ RelBall (LocalAdj ctx.s) 2 anchor := hH_dist h (Finset.mem_filter.1 hh).1
    have heq : ctx.nextI_aux z₁ h = ctx.nextI_aux z₂ h := by
      refine ctx.nextI_aux_dependsOn_localCoordBall h z₁ z₂ fun c hc => hz c ?_
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have htr := relBall_trans (R := LocalAdj ctx.s) hnd (Finset.mem_filter.1 hc).2
      exact relBall_mono (LocalAdj ctx.s) (by omega) _ htr
    rw [heq]
  -- Support check for `G`.
  have hGdep : EventDependsOn G S := by
    intro z₁ z₂ hz
    have hmenu_eq : ∀ v : ctx.stageDat.V, (.inl v.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) (J + 4) anchor →
        ctx.stageDat.menuOf (ctx.nibOf z₁) v = ctx.stageDat.menuOf (ctx.nibOf z₂) v := by
      intro v hv
      have hmem : (Sum.inl v : ctx.StageCoord) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
      have hveq : ctx.nibOf z₁ v = ctx.nibOf z₂ v := hz (.inl v) hmem
      unfold FrozenListData.menuOf; rw [hveq]
    have h1_iff :
        (∀ v ∈ V_inner, (Finset.univ.filter fun u : ctx.stageDat.V =>
          ctx.stageDat.sampAdj (ctx.nibOf z₁) v u).card ≤ sampDelta ctx.s.q) ↔
        (∀ v ∈ V_inner, (Finset.univ.filter fun u : ctx.stageDat.V =>
          ctx.stageDat.sampAdj (ctx.nibOf z₂) v u).card ≤ sampDelta ctx.s.q) := by
      refine forall₂_congr fun v hv => ?_
      have hv_ball : (.inl v.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) (J + 3) anchor :=
        (Finset.mem_filter.1 hv).2
      have hmv := hmenu_eq v (relBall_mono (LocalAdj ctx.s) (by omega) _ hv_ball)
      have hcard_eq :
          (Finset.univ.filter fun u : ctx.stageDat.V => ctx.stageDat.sampAdj (ctx.nibOf z₁) v u).card =
          (Finset.univ.filter fun u : ctx.stageDat.V => ctx.stageDat.sampAdj (ctx.nibOf z₂) v u).card := by
        apply congrArg Finset.card; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold FrozenListData.sampAdj
        refine and_congr_right fun huv => ?_
        have hu_ball : (.inl u.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) (J + 4) anchor :=
          relBall_step (R := LocalAdj ctx.s) hv_ball (Or.inr (Or.inl ⟨v.1.2, u.1.2, huv⟩))
        rw [hmv, hmenu_eq u hu_ball]
      rw [hcard_eq]
    have h2_iff :
        (∀ w ∈ H_real, (Finset.univ.filter fun u : ctx.stageDat.V =>
          ∃ c ∈ ctx.stageDat.menuOf (ctx.nibOf z₁) u, ctx.s.targetHead u.1 c = .inl w).card ≤ sampDelta ctx.s.q) ↔
        (∀ w ∈ H_real, (Finset.univ.filter fun u : ctx.stageDat.V =>
          ∃ c ∈ ctx.stageDat.menuOf (ctx.nibOf z₂) u, ctx.s.targetHead u.1 c = .inl w).card ≤ sampDelta ctx.s.q) := by
      refine forall₂_congr fun w hw => ?_
      have hw_nb : (Sum.inl w : ctx.s.Head) ∈ nb := (Finset.mem_filter.1 hw).2
      have hw_ball : (Sum.inl w : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 2 anchor :=
        hH_dist (.inl w) (Finset.mem_filter.1 hw_nb).1
      have hcard_eq :
          (Finset.univ.filter fun u : ctx.stageDat.V =>
            ∃ c ∈ ctx.stageDat.menuOf (ctx.nibOf z₁) u, ctx.s.targetHead u.1 c = .inl w).card =
          (Finset.univ.filter fun u : ctx.stageDat.V =>
            ∃ c ∈ ctx.stageDat.menuOf (ctx.nibOf z₂) u, ctx.s.targetHead u.1 c = .inl w).card := by
        apply congrArg Finset.card; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hadj : ctx.s.G.Adj u.1.1 w
        · have hu_ball : (Sum.inl u.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) (J + 4) anchor :=
            relBall_mono (LocalAdj ctx.s) (by omega) _
              (relBall_step (R := LocalAdj ctx.s) hw_ball (Or.inl hadj.symm))
          rw [hmenu_eq u hu_ball]
        · have hno : ∀ M : Finset (Fin (p.mainN ctx.s.q)),
              ¬ ∃ c ∈ M, ctx.s.targetHead u.1 c = .inl w := by
            rintro M ⟨c, _, htar⟩; exact hadj (targetHead_adj_of_inl ctx.s htar)
          exact iff_of_false (hno _) (hno _)
      rw [hcard_eq]
    exact and_congr h1_iff h2_iff
  -- Support + coordinate-independence check for `Ydel`.
  have hYdel_ind : ∀ (i : {i // i ∈ S}) (z₁ z₂ : ctx.StageSample),
      (∀ j ∈ S, j ≠ i.1 → z₁ j = z₂ j) → Ydel i z₁ = Ydel i z₂ := by
    intro i z₁ z₂ hz
    rcases hi : i.1 with w₀ | h₀
    · dsimp only [Ydel]; rw [hi]
      apply congrArg Nat.cast; apply congrArg Finset.card; ext h
      simp only [Finset.mem_filter]
      refine and_congr_right fun hh => ?_
      have hnd : ctx.headNode h ∈ RelBall (LocalAdj ctx.s) 2 anchor := hH_dist h (Finset.mem_filter.1 hh).1
      have haux_eq : ctx.nextI_auxDel w₀ z₁ h = ctx.nextI_auxDel w₀ z₂ h := by
        unfold nextI_auxDel
        cases h with
        | inl w =>
          have hcoin : ctx.headCoinOf z₁ (.inl w) = ctx.headCoinOf z₂ (.inl w) :=
            hz (.inr (.inl w)) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
              relBall_mono (LocalAdj ctx.s) (by omega) _ hnd⟩) (by rw [hi]; exact Sum.inr_ne_inl)
          have hprov : ctx.provArrivalsDel w₀ (ctx.nibOf z₁) w = ctx.provArrivalsDel w₀ (ctx.nibOf z₂) w := by
            unfold provArrivalsDel
            apply congrArg Finset.card; ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hadj : ctx.s.G.Adj u.1.1 w
            · have hu_ball : (Sum.inl u.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 3 anchor :=
                relBall_step (R := LocalAdj ctx.s) hnd (Or.inl hadj.symm)
              have hcol : ctx.stageDat.nibbleColorDel w₀ (ctx.nibOf z₁) u =
                  ctx.stageDat.nibbleColorDel w₀ (ctx.nibOf z₂) u := by
                refine ctx.nibbleColorDel_dependsOn_erase w₀ u (ctx.localNibbleBall anchor (J + 4)) ?_
                  (ctx.nibOf z₁) (ctx.nibOf z₂) ?_
                · intro v hv
                  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
                  have htr := relBall_trans (R := LocalAdj ctx.s) hu_ball (ctx.relBall_G0_to_LocalAdj J hv)
                  exact relBall_mono (LocalAdj ctx.s) (by omega) _ htr
                · intro v hv hvne
                  exact hz (.inl v) (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2⟩)
                    (by rw [hi]; intro h'; exact hvne (Sum.inl.inj h'))
              rw [hcol]
            · have hno : ∀ f : ctx.stageDat.V → Option (Fin (p.mainN ctx.s.q)),
                  ¬ ∃ c, f u = some c ∧ ctx.s.targetHead u.1 c = .inl w := by
                rintro f ⟨c, _, htar⟩; exact hadj (targetHead_adj_of_inl ctx.s htar)
              exact iff_of_false (hno _) (hno _)
          simp only [hcoin, hprov]
        | inr vc =>
          have hcoin : ctx.headCoinOf z₁ (.inr vc) = ctx.headCoinOf z₂ (.inr vc) :=
            hz (.inr (.inr vc)) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
              relBall_mono (LocalAdj ctx.s) (by omega) _ hnd⟩) (by rw [hi]; exact Sum.inr_ne_inl)
          simp only [hcoin]
      rw [haux_eq]
    · dsimp only [Ydel]; rw [hi]
      apply congrArg Nat.cast; apply congrArg Finset.card; ext h
      simp only [Finset.mem_filter, Finset.mem_erase]
      refine and_congr_right fun ⟨hne, hh⟩ => ?_
      have hnd : ctx.headNode h ∈ RelBall (LocalAdj ctx.s) 2 anchor := hH_dist h (Finset.mem_filter.1 hh).1
      have haux_eq : ctx.nextI_aux z₁ h = ctx.nextI_aux z₂ h := by
        unfold nextI_aux
        cases h with
        | inl w =>
          have hcoin : ctx.headCoinOf z₁ (.inl w) = ctx.headCoinOf z₂ (.inl w) :=
            hz (.inr (.inl w)) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
              relBall_mono (LocalAdj ctx.s) (by omega) _ hnd⟩) (by rw [hi]; intro h'; exact hne (Sum.inr.inj h'))
          have hprov : ctx.provArrivals (ctx.nibOf z₁) w = ctx.provArrivals (ctx.nibOf z₂) w := by
            unfold provArrivals
            apply congrArg Finset.card; ext u
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hadj : ctx.s.G.Adj u.1.1 w
            · have hu_ball : (Sum.inl u.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 3 anchor :=
                relBall_step (R := LocalAdj ctx.s) hnd (Or.inl hadj.symm)
              have hcol : ctx.stageDat.nibbleColor (ctx.nibOf z₁) u = ctx.stageDat.nibbleColor (ctx.nibOf z₂) u := by
                refine ctx.nibbleColor_dependsOn_localNibbleBall u (ctx.nibOf z₁) (ctx.nibOf z₂) fun v hv => ?_
                have hvS : (Sum.inl v : ctx.StageCoord) ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  relBall_mono (LocalAdj ctx.s) (by omega) _
                    (relBall_trans (R := LocalAdj ctx.s) hu_ball (Finset.mem_filter.1 hv).2)⟩
                exact hz (.inl v) hvS (by rw [hi]; exact Sum.inl_ne_inr)
              rw [hcol]
            · have hno : ∀ f : ctx.stageDat.V → Option (Fin (p.mainN ctx.s.q)),
                  ¬ ∃ c, f u = some c ∧ ctx.s.targetHead u.1 c = .inl w := by
                rintro f ⟨c, _, htar⟩; exact hadj (targetHead_adj_of_inl ctx.s htar)
              exact iff_of_false (hno _) (hno _)
          simp only [hcoin, hprov]
        | inr vc =>
          have hcoin : ctx.headCoinOf z₁ (.inr vc) = ctx.headCoinOf z₂ (.inr vc) :=
            hz (.inr (.inr vc)) (Finset.mem_filter.2 ⟨Finset.mem_univ _,
              relBall_mono (LocalAdj ctx.s) (by omega) _ hnd⟩) (by rw [hi]; intro h'; exact hne (Sum.inr.inj h'))
          simp only [hcoin]
      rw [haux_eq]
  -- Wait: fix the `.inl` check above cleanly below by proving `provArrivals` agrees whenever `.inl` coords agree!
  have hYdel_dep : ∀ i : {i // i ∈ S}, ProbTools.DependsOn (Ydel i) S :=
    fun i z₁ z₂ hz => hYdel_ind i z₁ z₂ fun j hj _ => hz j hj
  -- Now bound `Pr(Gᶜ)` via `prob_badSampDeg_le` and `prob_badRealHeadDeg_le`.
  have hlog5 : (5 : ℝ) ≤ Real.log (ctx.s.q : ℝ) := (le_max_left _ _).trans ht.hlog_ge
  have hq_pos : (0 : ℝ) < (ctx.s.q : ℝ) := by exact_mod_cast (by have := ht.hstage.hq_ge3; omega : 0 < ctx.s.q)
  have hq_ge1 : (1 : ℝ) ≤ (ctx.s.q : ℝ) := by exact_mod_cast (by have := ht.hstage.hq_ge3; omega : 1 ≤ ctx.s.q)
  have hpGc : ctx.stageDist.probOf Gᶜ ≤
      tailCG p * (ctx.s.q : ℝ) ^ (tailKG p) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by
    have hsub : Gᶜ ⊆
        (⋃ v ∈ V_inner, {z : ctx.StageSample | sampDelta ctx.s.q <
          (Finset.univ.filter fun u : ctx.stageDat.V => ctx.stageDat.sampAdj (ctx.nibOf z) v u).card}) ∪
        (⋃ w ∈ H_real, {z : ctx.StageSample | sampDelta ctx.s.q <
          (Finset.univ.filter fun u : ctx.stageDat.V =>
            ∃ c ∈ ctx.stageDat.menuOf (ctx.nibOf z) u, ctx.s.targetHead u.1 c = .inl w).card}) := by
      intro z hz
      simp only [Set.mem_compl_iff, G, Set.mem_ofPred_eq, not_and_or, not_forall, not_le] at hz
      rcases hz with ⟨v, hv, hgt⟩ | ⟨w, hw, hgt⟩
      · exact Or.inl (Set.mem_biUnion hv hgt)
      · exact Or.inr (Set.mem_biUnion hw hgt)
    have hV_card : (V_inner.card : ℝ) ≤ (degCoef p : ℝ) ^ (J + 3) * (ctx.s.q : ℝ) ^ (J + 3) := by
      have h1 := ctx.localNibbleBall_card_le anchor (J + 3)
      have h2 := localMaxDeg_add_one_le ctx.s
      have h3 : V_inner.card ≤ (degCoef p * ctx.s.q) ^ (J + 3) :=
        h1.trans (Nat.pow_le_pow_left h2 _)
      have h4 : (V_inner.card : ℝ) ≤ ((degCoef p * ctx.s.q : ℕ) : ℝ) ^ (J + 3) := by exact_mod_cast h3
      rwa [Nat.cast_mul, mul_pow] at h4
    have hH_real_card : (H_real.card : ℝ) ≤ 2 * (ctx.s.q : ℝ) := by
      have h1 : H_real.card ≤ nb.card := by
        have hinj : Function.Injective (fun w : Fin ctx.s.N => (Sum.inl w : ctx.s.Head)) :=
          fun _ _ h => Sum.inl.inj h
        have hsub' : H_real.image (fun w : Fin ctx.s.N => (Sum.inl w : ctx.s.Head)) ⊆ nb := by
          intro h hh; rcases Finset.mem_image.1 hh with ⟨w, hw, rfl⟩; exact (Finset.mem_filter.1 hw).2
        calc H_real.card = (H_real.image _).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ nb.card := Finset.card_le_card hsub'
      exact (Nat.cast_le.2 (h1.trans (Finset.card_filter_le _ _))).trans hH_card
    have hsum1 : ctx.stageDist.probOf (⋃ v ∈ V_inner, {z : ctx.StageSample | sampDelta ctx.s.q <
          (Finset.univ.filter fun u : ctx.stageDat.V => ctx.stageDat.sampAdj (ctx.nibOf z) v u).card}) ≤
        (V_inner.card : ℝ) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by
      calc
        ctx.stageDist.probOf _
            ≤ ∑ v ∈ V_inner, ctx.stageDist.probOf {z | ctx.nibOf z ∈ {ω | sampDelta ctx.s.q <
                (Finset.univ.filter fun u : ctx.stageDat.V => ctx.stageDat.sampAdj ω v u).card}} :=
          ctx.stageDist.probOf_biUnion_le _ _
        _ = ∑ v ∈ V_inner, ctx.stageDat.nibbleDist.probOf {ω | sampDelta ctx.s.q <
              (Finset.univ.filter fun u : ctx.stageDat.V => ctx.stageDat.sampAdj ω v u).card} :=
          Finset.sum_congr rfl fun v _ => ctx.stageDist_probOf_nibble _
        _ ≤ ∑ _v ∈ V_inner, Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) :=
          Finset.sum_le_sum fun v _ => ctx.prob_badSampDeg_le v hlog5
        _ = (V_inner.card : ℝ) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ctx.stageDist.probOf (⋃ w ∈ H_real, {z : ctx.StageSample | sampDelta ctx.s.q <
          (Finset.univ.filter fun u : ctx.stageDat.V =>
            ∃ c ∈ ctx.stageDat.menuOf (ctx.nibOf z) u, ctx.s.targetHead u.1 c = .inl w).card}) ≤
        (H_real.card : ℝ) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by
      calc
        ctx.stageDist.probOf _
            ≤ ∑ w ∈ H_real, ctx.stageDist.probOf {z | ctx.nibOf z ∈ {ω | sampDelta ctx.s.q <
                (Finset.univ.filter fun u : ctx.stageDat.V =>
                  ∃ c ∈ ctx.stageDat.menuOf ω u, ctx.s.targetHead u.1 c = .inl w).card}} :=
          ctx.stageDist.probOf_biUnion_le _ _
        _ = ∑ w ∈ H_real, ctx.stageDat.nibbleDist.probOf {ω | sampDelta ctx.s.q <
              (Finset.univ.filter fun u : ctx.stageDat.V =>
                ∃ c ∈ ctx.stageDat.menuOf ω u, ctx.s.targetHead u.1 c = .inl w).card} :=
          Finset.sum_congr rfl fun w _ => ctx.stageDist_probOf_nibble _
        _ ≤ ∑ _w ∈ H_real, Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) :=
          Finset.sum_le_sum fun w _ => ctx.prob_badRealHeadDeg_le w hlog5
        _ = (H_real.card : ℝ) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hVH : (V_inner.card : ℝ) + (H_real.card : ℝ) ≤ tailCG p * (ctx.s.q : ℝ) ^ (tailKG p) := by
      have hD1 : (1 : ℝ) ≤ (degCoef p : ℝ) := by exact_mod_cast degCoef_pos p
      have hpowD : (degCoef p : ℝ) ^ (J + 3) ≤ (degCoef p : ℝ) ^ (J + 5) := pow_le_pow_right₀ hD1 (by omega)
      have hpowq1 : (ctx.s.q : ℝ) ^ (J + 3) ≤ (ctx.s.q : ℝ) ^ (tailKG p) :=
        pow_le_pow_right₀ hq_ge1 (by unfold tailKG; omega)
      have hpowq2 : (ctx.s.q : ℝ) ≤ (ctx.s.q : ℝ) ^ (tailKG p) := by
        simpa using pow_le_pow_right₀ hq_ge1 (show 1 ≤ tailKG p by unfold tailKG; omega)
      have h1 : (degCoef p : ℝ) ^ (J + 3) * (ctx.s.q : ℝ) ^ (J + 3) ≤
          (degCoef p : ℝ) ^ (J + 5) * (ctx.s.q : ℝ) ^ (tailKG p) :=
        mul_le_mul hpowD hpowq1 (by positivity) (by positivity)
      unfold tailCG
      have hqK_nn : 0 ≤ (ctx.s.q : ℝ) ^ (tailKG p) := by positivity
      have hD5_nn : 0 ≤ (degCoef p : ℝ) ^ (J + 5) := by positivity
      nlinarith
    calc
      ctx.stageDist.probOf Gᶜ
          ≤ ctx.stageDist.probOf _ + ctx.stageDist.probOf _ :=
        (ctx.stageDist.probOf_mono hsub).trans (ctx.stageDist.probOf_union_le _ _)
      _ ≤ ((V_inner.card : ℝ) + (H_real.card : ℝ)) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by
        linarith
      _ ≤ tailCG p * (ctx.s.q : ℝ) ^ (tailKG p) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) :=
        mul_le_mul_of_nonneg_right hVH (Real.exp_pos _).le
  -- Bound deterministic worst-case variance `M ≤ tailCM p * q^(tailKM p)`.
  let M : ℝ := tailCM p * (ctx.s.q : ℝ) ^ (tailKM p)
  have hM0 : 0 ≤ M := by dsimp [M]; unfold tailCM; have := weightCoef_pos p; positivity
  have hdet : ∀ z : ctx.StageSample, ∑ i : {i // i ∈ S}, (N' z - Ydel i z) ^ 2 ≤ M := by
    intro z
    have hdiff : ∀ i : {i // i ∈ S}, (N' z - Ydel i z) ^ 2 ≤ 4 * (ctx.s.q : ℝ) ^ 2 := by
      intro i
      have hN1 : 0 ≤ N' z := Nat.cast_nonneg _
      have hN2 : N' z ≤ 2 * (ctx.s.q : ℝ) :=
        (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _))).trans hH_card
      have hYd1 : 0 ≤ Ydel i z := by
        rcases hi : i.1 with w₀ | h₀ <;> (dsimp only [Ydel]; rw [hi]; exact Nat.cast_nonneg _)
      have hYd2 : Ydel i z ≤ 2 * (ctx.s.q : ℝ) := by
        rcases hi : i.1 with w₀ | h₀
        · dsimp only [Ydel]; rw [hi]
          exact (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _))).trans hH_card
        · dsimp only [Ydel]; rw [hi]
          exact (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans
            ((Finset.card_erase_le).trans (Finset.card_filter_le _ _)))).trans hH_card
      have habs : |N' z - Ydel i z| ≤ 2 * (ctx.s.q : ℝ) := abs_le.2 ⟨by linarith, by linarith⟩
      calc
        (N' z - Ydel i z) ^ 2 = |N' z - Ydel i z| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * (ctx.s.q : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = 4 * (ctx.s.q : ℝ) ^ 2 := by ring
    have hS_card : (S.card : ℝ) ≤ 3 * (degCoef p : ℝ) ^ (J + 4) * (ctx.s.q : ℝ) ^ (J + 5) := by
      have h1 := ctx.localCoordBall_card_le anchor (J + 4)
      have h2 := localMaxDeg_add_one_le ctx.s
      have h3 : S.card ≤ (ctx.s.q + 2) * (degCoef p * ctx.s.q) ^ (J + 4) :=
        h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _))
      have h4 : (S.card : ℝ) ≤ ((ctx.s.q : ℝ) + 2) * ((degCoef p : ℝ) * (ctx.s.q : ℝ)) ^ (J + 4) := by
        exact_mod_cast h3
      rw [mul_pow] at h4
      have hq3 : (ctx.s.q : ℝ) + 2 ≤ 3 * (ctx.s.q : ℝ) := by linarith
      calc
        (S.card : ℝ) ≤ 3 * (ctx.s.q : ℝ) * ((degCoef p : ℝ) ^ (J + 4) * (ctx.s.q : ℝ) ^ (J + 4)) :=
          h4.trans (mul_le_mul_of_nonneg_right hq3 (by positivity))
        _ = 3 * (degCoef p : ℝ) ^ (J + 4) * (ctx.s.q : ℝ) ^ (J + 5) := by
          rw [pow_succ]; ring
    calc
      ∑ i : {i // i ∈ S}, (N' z - Ydel i z) ^ 2
          ≤ ∑ _i : {i // i ∈ S}, (4 * (ctx.s.q : ℝ) ^ 2) := Finset.sum_le_sum fun i _ => hdiff i
      _ = (S.card : ℝ) * (4 * (ctx.s.q : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      _ ≤ (3 * (degCoef p : ℝ) ^ (J + 4) * (ctx.s.q : ℝ) ^ (J + 5)) * (4 * (ctx.s.q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hS_card (by positivity)
      _ = 12 * (degCoef p : ℝ) ^ (J + 4) * (ctx.s.q : ℝ) ^ (J + 7) := by
        rw [show J + 7 = (J + 5) + 2 by omega, pow_add]; ring
      _ ≤ M := by
        dsimp [M]; unfold tailCM
        have hD1 : (1 : ℝ) ≤ (degCoef p : ℝ) := by exact_mod_cast degCoef_pos p
        have hpowD : (degCoef p : ℝ) ^ (J + 4) ≤ (degCoef p : ℝ) ^ (J + 6) := pow_le_pow_right₀ hD1 (by omega)
        have hW1 : (1 : ℝ) ≤ (weightCoef p) ^ 4 := one_le_pow₀ (le_trans (by norm_num) (weightCoef_ge_two p))
        have hpowq : (ctx.s.q : ℝ) ^ (J + 7) ≤ (ctx.s.q : ℝ) ^ (tailKM p) :=
          pow_le_pow_right₀ hq_ge1 (by unfold tailKM; omega)
        have hcoef : 12 * (degCoef p : ℝ) ^ (J + 4) ≤ 75 * (degCoef p : ℝ) ^ (J + 6) * (weightCoef p) ^ 4 + 10 := by
          have hprod := le_mul_of_one_le_right
            (show 0 ≤ (degCoef p : ℝ) ^ (J + 6) by positivity) hW1
          linarith only [hpowD, hprod, show 0 ≤ (degCoef p : ℝ) ^ (J + 6) by positivity]
        exact mul_le_mul hcoef hpowq (by positivity) (by have := weightCoef_pos p; positivity)
  -- Bound on-event variance `A ≤ tailCA p * q * (log q)^(tailKA p)`.
  let A : ℝ := tailCA p * (ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ (tailKA p)
  have hA0 : 0 ≤ A := by
    have hW0 := weightCoef_pos p
    have hL0 : 0 < Real.log (ctx.s.q : ℝ) := by linarith
    dsimp [A]; unfold tailCA; positivity
  have hGA : ∀ z ∈ G, ∑ i : {i // i ∈ S}, (N' z - Ydel i z) ^ 2 ≤ A := by
    intro z hz
    -- Split `S` into nibble coords `S_nib` and head-coin coords `S_head`.
    let S_nib : Finset ctx.stageDat.V := Finset.univ.filter fun w₀ => (Sum.inl w₀ : ctx.StageCoord) ∈ S
    let S_head : Finset ctx.s.Head := Finset.univ.filter fun h₀ => (Sum.inr h₀ : ctx.StageCoord) ∈ S
    have hsum_split :
        ∑ i : {i // i ∈ S}, (N' z - Ydel i z) ^ 2 =
        (∑ w₀ ∈ S_nib, (N' z - ((nb.filter fun h => l ≤ ctx.nextI_auxDel w₀ z h).card : ℝ)) ^ 2) +
        (∑ h₀ ∈ S_head, (N' z - (((nb.erase h₀).filter fun h => l ≤ ctx.nextI_aux z h).card : ℝ)) ^ 2) := by
      let f : ctx.StageCoord → ℝ := fun c =>
        match c with
        | .inl w₀ => (N' z - ((nb.filter fun h => l ≤ ctx.nextI_auxDel w₀ z h).card : ℝ)) ^ 2
        | .inr h₀ => (N' z - (((nb.erase h₀).filter fun h => l ≤ ctx.nextI_aux z h).card : ℝ)) ^ 2
      have h1 : ∑ i : {i // i ∈ S}, (N' z - Ydel i z) ^ 2 = ∑ c ∈ S, f c := by
        rw [← Finset.sum_attach S f]
        refine Finset.sum_bij (fun i _ => ⟨i.1, i.2⟩) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Subtype.ext (congrArg Subtype.val h))
          (fun x _ => ⟨⟨x.1, x.2⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by rcases i with ⟨w₀ | h₀, _⟩ <;> dsimp only [Ydel, f])
      rw [h1, ← Finset.sum_filter_add_sum_filter_not S (fun c => c.isLeft) f]
      congr 1
      · refine Finset.sum_bij (fun c hc => match c, hc with | .inl w₀, _ => w₀ | .inr _, hc => by simp at hc)
          ?_ ?_ ?_ ?_
        · intro c hc; rcases c with w₀ | h₀
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).1⟩
          · simp at hc
        · intro c₁ hc₁ c₂ hc₂ h
          rcases c₁ with w₁ | h₁ <;> rcases c₂ with w₂ | h₂ <;> simp at hc₁ hc₂ h ⊢; exact h
        · intro w₀ hw₀
          exact ⟨.inl w₀, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hw₀).2, rfl⟩, rfl⟩
        · intro c hc; rcases c with w₀ | h₀ <;> [rfl; simp at hc]
      · refine Finset.sum_bij (fun c hc => match c, hc with | .inr h₀, _ => h₀ | .inl _, hc => by simp at hc)
          ?_ ?_ ?_ ?_
        · intro c hc; rcases c with w₀ | h₀
          · simp at hc
          · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).1⟩
        · intro c₁ hc₁ c₂ hc₂ h
          rcases c₁ with w₁ | h₁ <;> rcases c₂ with w₂ | h₂ <;> simp at hc₁ hc₂ h ⊢; exact h
        · intro h₀ hh₀
          exact ⟨.inr h₀, Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hh₀).2, by simp⟩, rfl⟩
        · intro c hc; rcases c with w₀ | h₀ <;> [simp at hc; rfl]
    -- Head-coin sum `≤ 2 * q`.
    have hhead_sum :
        (∑ h₀ ∈ S_head, (N' z - (((nb.erase h₀).filter fun h => l ≤ ctx.nextI_aux z h).card : ℝ)) ^ 2) ≤
          2 * (ctx.s.q : ℝ) := by
      have hterm : ∀ h₀ ∈ S_head,
          (N' z - (((nb.erase h₀).filter fun h => l ≤ ctx.nextI_aux z h).card : ℝ)) ^ 2 ≤
            if h₀ ∈ nb then (1 : ℝ) else 0 := by
        intro h₀ _
        by_cases hh₀ : h₀ ∈ nb
        · simp only [hh₀, ite_true]
          have hsub1 : ((nb.erase h₀).filter fun h => l ≤ ctx.nextI_aux z h) ⊆
              (nb.filter fun h => l ≤ ctx.nextI_aux z h) :=
            Finset.filter_subset_filter _ (Finset.erase_subset _ _)
          have hsub2 : (nb.filter fun h => l ≤ ctx.nextI_aux z h) ⊆
              insert h₀ ((nb.erase h₀).filter fun h => l ≤ ctx.nextI_aux z h) := by
            intro h hh
            by_cases heq : h = h₀
            · subst heq; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.2
                ⟨Finset.mem_erase.2 ⟨heq, (Finset.mem_filter.1 hh).1⟩, (Finset.mem_filter.1 hh).2⟩)
          have hc1 : ((nb.erase h₀).filter fun h => l ≤ ctx.nextI_aux z h).card ≤
              (nb.filter fun h => l ≤ ctx.nextI_aux z h).card := Finset.card_le_card hsub1
          have hc2 : (nb.filter fun h => l ≤ ctx.nextI_aux z h).card ≤
              ((nb.erase h₀).filter fun h => l ≤ ctx.nextI_aux z h).card + 1 :=
            (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _)
          have hdiff0 : 0 ≤ N' z - (((nb.erase h₀).filter fun h => l ≤ ctx.nextI_aux z h).card : ℝ) := by
            dsimp [N']; have : (((nb.erase h₀).filter fun h => l ≤ ctx.nextI_aux z h).card : ℝ) ≤
              ((nb.filter fun h => l ≤ ctx.nextI_aux z h).card : ℝ) := Nat.cast_le.2 hc1
            linarith
          have hdiff1 : N' z - (((nb.erase h₀).filter fun h => l ≤ ctx.nextI_aux z h).card : ℝ) ≤ 1 := by
            dsimp [N']; have : ((nb.filter fun h => l ≤ ctx.nextI_aux z h).card : ℝ) ≤
              (((nb.erase h₀).filter fun h => l ≤ ctx.nextI_aux z h).card : ℝ) + 1 := by exact_mod_cast hc2
            linarith
          nlinarith
        · simp only [hh₀, ite_false]
          have hEq : nb.erase h₀ = nb := Finset.erase_eq_of_notMem hh₀
          rw [hEq]; dsimp [N']; simp
      calc
        ∑ h₀ ∈ S_head, _ ≤ ∑ h₀ ∈ S_head, if h₀ ∈ nb then (1 : ℝ) else 0 := Finset.sum_le_sum hterm
        _ = ((S_head.filter fun h₀ => h₀ ∈ nb).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun h₀ _ => by split_ifs <;> simp
        _ ≤ (nb.card : ℝ) := Nat.cast_le.2 (Finset.card_le_card fun h hh => (Finset.mem_filter.1 hh).2)
        _ ≤ 2 * (ctx.s.q : ℝ) := (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans hH_card
    -- Nibble-coordinate sum via `sum_sq_bipartite_le` with `R w₀ w`!
    let ω := ctx.nibOf z
    let R : ctx.stageDat.V → Fin ctx.s.N → Prop := fun w₀ w =>
      ∃ u ∈ RelBall (ctx.sampAdjIn V_inner ω) J w₀,
        ∃ c ∈ ctx.stageDat.menuOf ω u, ctx.s.targetHead u.1 c = .inl w
    have hdiff_le_R : ∀ w₀ ∈ S_nib,
        |N' z - ((nb.filter fun h => l ≤ ctx.nextI_auxDel w₀ z h).card : ℝ)| ≤
          ∑ w ∈ H_real.filter (fun w => R w₀ w), (1 : ℝ) := by
      intro w₀ _
      let A1 := nb.filter fun h => l ≤ ctx.nextI_aux z h
      let A2 := nb.filter fun h => l ≤ ctx.nextI_auxDel w₀ z h
      let D := nb.filter fun h => ctx.nextI_aux z h ≠ ctx.nextI_auxDel w₀ z h
      have hdiff_D : |(A1.card : ℝ) - (A2.card : ℝ)| ≤ (D.card : ℝ) := by
        have h1 : A1 ⊆ A2 ∪ D := by
          intro h hh
          by_cases heq : ctx.nextI_aux z h = ctx.nextI_auxDel w₀ z h
          · exact Finset.mem_union_left _ (Finset.mem_filter.2
              ⟨(Finset.mem_filter.1 hh).1, heq ▸ (Finset.mem_filter.1 hh).2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hh).1, heq⟩)
        have h2 : A2 ⊆ A1 ∪ D := by
          intro h hh
          by_cases heq : ctx.nextI_aux z h = ctx.nextI_auxDel w₀ z h
          · exact Finset.mem_union_left _ (Finset.mem_filter.2
              ⟨(Finset.mem_filter.1 hh).1, heq.symm ▸ (Finset.mem_filter.1 hh).2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hh).1, heq⟩)
        have hc1 : (A1.card : ℝ) ≤ (A2.card : ℝ) + (D.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
        have hc2 : (A2.card : ℝ) ≤ (A1.card : ℝ) + (D.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have hD_le : D.card ≤ (H_real.filter fun w => R w₀ w).card := by
        have hsubD : D ⊆ (H_real.filter fun w => R w₀ w).image Sum.inl := by
          intro h hh
          obtain ⟨hnb, hne⟩ := Finset.mem_filter.1 hh
          cases h with
          | inr vc =>
            exfalso; apply hne; unfold nextI_aux nextI_auxDel; rfl
          | inl w =>
            have hprov_ne : ctx.provArrivals ω w ≠ ctx.provArrivalsDel w₀ ω w := by
              intro hp; apply hne
              unfold nextI_aux nextI_auxDel
              dsimp only [ω] at hp
              simp only [hp]
            have hex_u : ∃ u : ctx.stageDat.V,
                ¬ ((∃ c, ctx.stageDat.nibbleColor ω u = some c ∧ ctx.s.targetHead u.1 c = .inl w) ↔
                   (∃ c, ctx.stageDat.nibbleColorDel w₀ ω u = some c ∧ ctx.s.targetHead u.1 c = .inl w)) := by
              by_contra hall
              push Not at hall
              apply hprov_ne; unfold provArrivals provArrivalsDel
              apply congrArg Finset.card; ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact hall u
            obtain ⟨u, hu_niff⟩ := hex_u
            have hcol_ne : ctx.stageDat.nibbleColor ω u ≠ ctx.stageDat.nibbleColorDel w₀ ω u := by
              intro hceq; exact hu_niff (by rw [hceq])
            have hu_samp : u ∈ RelBall (ctx.stageDat.sampAdj ω) J w₀ := by
              by_contra hnot
              exact hcol_ne (ctx.stageDat.nibbleColor_eq_del_outside_sampBall w₀ ω u hnot)
            have hex_c : ∃ c ∈ ctx.stageDat.menuOf ω u, ctx.s.targetHead u.1 c = .inl w := by
              by_cases h1 : ∃ c, ctx.stageDat.nibbleColor ω u = some c ∧ ctx.s.targetHead u.1 c = .inl w
              · rcases h1 with ⟨c, hcol, htar⟩
                exact ⟨c, (ctx.stageDat.nibbleColorGen_mem hcol).1, htar⟩
              · have h2 : ∃ c, ctx.stageDat.nibbleColorDel w₀ ω u = some c ∧ ctx.s.targetHead u.1 c = .inl w := by
                  by_contra h2; exact hu_niff ⟨fun h => absurd h h1, fun h => absurd h h2⟩
                rcases h2 with ⟨c, hcol, htar⟩
                exact ⟨c, (ctx.stageDat.nibbleColorGen_mem hcol).1, htar⟩
            obtain ⟨c, hc_menu, htar⟩ := hex_c
            have hw_ball : (Sum.inl w : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 2 anchor :=
              hH_dist (.inl w) (Finset.mem_filter.1 hnb).1
            have hu_ball : (Sum.inl u.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 3 anchor :=
              relBall_step (R := LocalAdj ctx.s) hw_ball (Or.inl (targetHead_adj_of_inl ctx.s htar).symm)
            have hu_cont : RelBall ctx.stageDat.G₀.Adj J u ⊆ V_inner := by
              intro v hv
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
              have htr := relBall_trans (R := LocalAdj ctx.s) hu_ball (ctx.relBall_G0_to_LocalAdj J hv)
              exact relBall_mono (LocalAdj ctx.s) (by omega) _ htr
            have hw₀_in : w₀ ∈ RelBall (ctx.sampAdjIn V_inner ω) J u :=
              ctx.relBall_sampAdj_to_sampAdjIn V_inner ω J hu_cont
                (relBall_symm (ctx.stageDat.sampAdj_symm ω) J hu_samp)
            have hu_in : u ∈ RelBall (ctx.sampAdjIn V_inner ω) J w₀ :=
              relBall_symm (ctx.sampAdjIn_symm V_inner ω) J hw₀_in
            refine Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hnb⟩,
              ⟨u, hu_in, c, hc_menu, htar⟩⟩, rfl⟩
        exact (Finset.card_le_card hsubD).trans Finset.card_image_le
      calc
        |N' z - ((nb.filter fun h => l ≤ ctx.nextI_auxDel w₀ z h).card : ℝ)|
            ≤ (D.card : ℝ) := hdiff_D
        _ ≤ ((H_real.filter fun w => R w₀ w).card : ℝ) := Nat.cast_le.2 hD_le
        _ = ∑ _w ∈ H_real.filter (fun w => R w₀ w), (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hlog_pos : 0 < Real.log (ctx.s.q : ℝ) := by linarith
    have hΔ_le : (sampDelta ctx.s.q : ℝ) ≤ (Real.log (ctx.s.q : ℝ)) ^ 10 :=
      Nat.floor_le (by positivity)
    have hΔ1_le : (sampDelta ctx.s.q : ℝ) + 1 ≤ 2 * (Real.log (ctx.s.q : ℝ)) ^ 10 := by
      have : (1 : ℝ) ≤ (Real.log (ctx.s.q : ℝ)) ^ 10 := one_le_pow₀ (by linarith)
      linarith
    have hball_card : ∀ w₀ : ctx.stageDat.V,
        ((RelBall (ctx.sampAdjIn V_inner ω) J w₀).card : ℝ) ≤
          (2 : ℝ) ^ J * (Real.log (ctx.s.q : ℝ)) ^ (10 * J) := by
      intro w₀
      have h1 : ((RelBall (ctx.sampAdjIn V_inner ω) J w₀).card : ℝ) ≤ ((sampDelta ctx.s.q : ℝ) + 1) ^ J := by
        exact_mod_cast ctx.sampAdjIn_ball_card_le V_inner ω (sampDelta ctx.s.q) hz.1 w₀ J
      have h2 := pow_le_pow_left₀ (by positivity) hΔ1_le J
      rw [mul_pow, ← pow_mul] at h2
      exact h1.trans h2
    -- Right degree `M_out`: for fixed `w₀`, `|{w ∈ H_real | R w₀ w}| ≤ 2^(J+1) * (log q)^(10 J + 3)`.
    let M_out : ℝ := (2 : ℝ) ^ (J + 1) * (Real.log (ctx.s.q : ℝ)) ^ (10 * J + 3)
    have hMout : ∀ w₀ ∈ S_nib, ((H_real.filter fun w => R w₀ w).card : ℝ) ≤ M_out := by
      intro w₀ _
      let pairs := (RelBall (ctx.sampAdjIn V_inner ω) J w₀).biUnion fun u =>
        (ctx.stageDat.menuOf ω u).biUnion fun c =>
          match ctx.s.targetHead u.1 c with
          | .inl w => {w}
          | .inr _ => ∅
      have hsub : H_real.filter (fun w => R w₀ w) ⊆ pairs := by
        intro w hw
        obtain ⟨u, hu, c, hc, htar⟩ := (Finset.mem_filter.1 hw).2
        refine Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_biUnion.2 ⟨c, hc, ?_⟩⟩
        rw [htar]; exact Finset.mem_singleton_self w
      have hcard_le : pairs.card ≤ (RelBall (ctx.sampAdjIn V_inner ω) J w₀).card * nibbleH ctx.s.q := by
        calc
          pairs.card ≤ ∑ u ∈ RelBall (ctx.sampAdjIn V_inner ω) J w₀,
              ((ctx.stageDat.menuOf ω u).biUnion fun c =>
                match ctx.s.targetHead u.1 c with | .inl w => ({w} : Finset (Fin ctx.s.N)) | .inr _ => ∅).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ u ∈ RelBall (ctx.sampAdjIn V_inner ω) J w₀, (ctx.stageDat.menuOf ω u).card := by
            refine Finset.sum_le_sum fun u _ => ?_
            calc
              ((ctx.stageDat.menuOf ω u).biUnion fun c =>
                match ctx.s.targetHead u.1 c with | .inl w => ({w} : Finset (Fin ctx.s.N)) | .inr _ => ∅).card
                  ≤ ∑ c ∈ ctx.stageDat.menuOf ω u,
                      (match ctx.s.targetHead u.1 c with | .inl w => ({w} : Finset (Fin ctx.s.N)) | .inr _ => ∅).card :=
                Finset.card_biUnion_le
              _ ≤ ∑ _c ∈ ctx.stageDat.menuOf ω u, 1 := by
                refine Finset.sum_le_sum fun c _ => ?_
                cases ctx.s.targetHead u.1 c <;> simp
              _ = (ctx.stageDat.menuOf ω u).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ = (RelBall (ctx.sampAdjIn V_inner ω) J w₀).card * nibbleH ctx.s.q := by
            have hmc : ∀ u, (ctx.stageDat.menuOf ω u).card = nibbleH ctx.s.q := fun u => (ω u).1.1.2.2
            simp_rw [hmc, Finset.sum_const, smul_eq_mul]
      have hreal : ((H_real.filter fun w => R w₀ w).card : ℝ) ≤
          ((RelBall (ctx.sampAdjIn V_inner ω) J w₀).card : ℝ) * (nibbleH ctx.s.q : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans hcard_le
      calc
        ((H_real.filter fun w => R w₀ w).card : ℝ)
            ≤ ((2 : ℝ) ^ J * (Real.log (ctx.s.q : ℝ)) ^ (10 * J)) * (2 * (Real.log (ctx.s.q : ℝ)) ^ 3) :=
          hreal.trans (mul_le_mul (hball_card w₀) ctx.nibbleH_le_two_log_cube (Nat.cast_nonneg _) (by positivity))
        _ = M_out := by dsimp [M_out]; rw [pow_succ, pow_add]; ring
    -- Left degree `M_in`: for fixed `w ∈ H_real`, `|{w₀ ∈ S_nib | R w₀ w}| ≤ 2^J * (log q)^(10 J + 10)`.
    let M_in : ℝ := (2 : ℝ) ^ J * (Real.log (ctx.s.q : ℝ)) ^ (10 * J + 10)
    have hMin : ∀ w ∈ H_real, ((S_nib.filter fun w₀ => R w₀ w).card : ℝ) ≤ M_in := by
      intro w hw
      let Uw := Finset.univ.filter fun u : ctx.stageDat.V =>
        ∃ c ∈ ctx.stageDat.menuOf ω u, ctx.s.targetHead u.1 c = .inl w
      have hsub : S_nib.filter (fun w₀ => R w₀ w) ⊆
          Uw.biUnion fun u => RelBall (ctx.sampAdjIn V_inner ω) J u := by
        intro w₀ hw₀
        obtain ⟨u, hu, c, hc, htar⟩ := (Finset.mem_filter.1 hw₀).2
        exact Finset.mem_biUnion.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hc, htar⟩,
          relBall_symm (ctx.sampAdjIn_symm V_inner ω) J hu⟩
      have hcard_le : ((S_nib.filter fun w₀ => R w₀ w).card : ℝ) ≤
          ∑ u ∈ Uw, ((RelBall (ctx.sampAdjIn V_inner ω) J u).card : ℝ) := by
        have hnat := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        exact_mod_cast hnat
      have hUw_le : (Uw.card : ℝ) ≤ (Real.log (ctx.s.q : ℝ)) ^ 10 :=
        (Nat.cast_le.2 (hz.2 w hw)).trans hΔ_le
      calc
        ((S_nib.filter fun w₀ => R w₀ w).card : ℝ)
            ≤ ∑ _u ∈ Uw, ((2 : ℝ) ^ J * (Real.log (ctx.s.q : ℝ)) ^ (10 * J)) :=
          hcard_le.trans (Finset.sum_le_sum fun u _ => hball_card u)
        _ = (Uw.card : ℝ) * ((2 : ℝ) ^ J * (Real.log (ctx.s.q : ℝ)) ^ (10 * J)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Real.log (ctx.s.q : ℝ)) ^ 10 * ((2 : ℝ) ^ J * (Real.log (ctx.s.q : ℝ)) ^ (10 * J)) :=
          mul_le_mul_of_nonneg_right hUw_le (by positivity)
        _ = M_in := by dsimp [M_in]; rw [pow_add]; ring
    have hH_real_W : ∑ _w ∈ H_real, (1 : ℝ) ≤ 2 * (ctx.s.q : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hinj : Function.Injective (fun w : Fin ctx.s.N => (Sum.inl w : ctx.s.Head)) :=
        fun _ _ h => Sum.inl.inj h
      have hsub' : H_real.image (fun w : Fin ctx.s.N => (Sum.inl w : ctx.s.Head)) ⊆ nb := by
        intro h hh; rcases Finset.mem_image.1 hh with ⟨w, hw, rfl⟩; exact (Finset.mem_filter.1 hw).2
      have hc : H_real.card ≤ nb.card := by
        calc H_real.card = (H_real.image _).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ nb.card := Finset.card_le_card hsub'
      exact (Nat.cast_le.2 (hc.trans (Finset.card_filter_le _ _))).trans hH_card
    have hnib_sum :
        (∑ w₀ ∈ S_nib, (N' z - ((nb.filter fun h => l ≤ ctx.nextI_auxDel w₀ z h).card : ℝ)) ^ 2) ≤
          M_out * M_in * (2 * (ctx.s.q : ℝ)) := by
      calc
        ∑ w₀ ∈ S_nib, (N' z - ((nb.filter fun h => l ≤ ctx.nextI_auxDel w₀ z h).card : ℝ)) ^ 2
            ≤ ∑ w₀ ∈ S_nib, (∑ w ∈ H_real.filter (fun w => R w₀ w), (1 : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun w₀ hw₀ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_le_R w₀ hw₀) 2
        _ ≤ M_out * M_in * (2 * (ctx.s.q : ℝ)) :=
          sum_sq_bipartite_le S_nib H_real R (fun _ => 1) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
            hMout hMin hH_real_W (by dsimp [M_out]; positivity) (by dsimp [M_in]; positivity)
    rw [hsum_split]
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (ctx.s.q : ℝ) := by linarith
    have hlog_pow : (Real.log (ctx.s.q : ℝ)) ^ (20 * J + 13) ≤ (Real.log (ctx.s.q : ℝ)) ^ (tailKA p) :=
      pow_le_pow_right₀ hlog_ge1 (by unfold tailKA; omega)
    have hlog_KA_ge1 : (1 : ℝ) ≤ (Real.log (ctx.s.q : ℝ)) ^ (tailKA p) := one_le_pow₀ hlog_ge1
    have hprod_eq : M_out * M_in * (2 * (ctx.s.q : ℝ)) =
        (2 : ℝ) ^ (2 * J + 2) * (ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ (20 * J + 13) := by
      dsimp [M_out, M_in]
      rw [show 2 * J + 2 = (J + 1) + J + 1 by omega, show 20 * J + 13 = (10 * J + 3) + (10 * J + 10) by omega,
        pow_add, pow_add, pow_add]
      ring
    have h1 : M_out * M_in * (2 * (ctx.s.q : ℝ)) ≤
        (2 : ℝ) ^ (2 * J + 2) * (ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ (tailKA p) := by
      rw [hprod_eq]
      exact mul_le_mul_of_nonneg_left hlog_pow (by positivity)
    have h2 : 2 * (ctx.s.q : ℝ) ≤ 2 * (ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ (tailKA p) :=
      le_mul_of_one_le_right (by positivity) hlog_KA_ge1
    have hcoef : (2 : ℝ) ^ (2 * J + 2) + 2 ≤ tailCA p := by
      change _ ≤ 36 * (2 : ℝ) ^ (2 * J + 3) * weightCoef p + 10
      have hpow2 : (2 : ℝ) ^ (2 * J + 2) ≤ (2 : ℝ) ^ (2 * J + 3) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hscale := mul_le_mul_of_nonneg_left (weightCoef_ge_two p)
        (show 0 ≤ (2 : ℝ) ^ (2 * J + 3) by positivity)
      linarith only [hpow2, hscale, show 0 ≤ (2 : ℝ) ^ (2 * J + 3) by positivity]
    have h3 : ((2 : ℝ) ^ (2 * J + 2) + 2) * ((ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ (tailKA p)) ≤ A := by
      dsimp [A]
      have := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ (ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ (tailKA p) by positivity)
      linarith
    linarith
  have ht_pos : 0 < (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) := lt_of_lt_of_le (by norm_num) ht.hq_div_log_ge1
  have hconc_res := hConcAt ctx.stageCoordDist S N' Ydel G hYdep hGdep hYdel_dep hYdel_ind hA0 hM0 ht_pos hGA hdet
  exact hconc_res.trans (conc_tail_le_inv_pow hCp ht hA0 hM0 (FinDist.probOf_nonneg _ _) le_rfl le_rfl hpGc)

/-! ### 3. Tail Bound #2: Unified Unfinished Ordinary Mass (`deg`, `res_head`, `block`) -/

set_option maxHeartbeats 800000 in
open Classical in
/-- Unified concentration tail for weighted unfinished ordinary mass
`Y(ω) = ∑_{u ∈ Vk} wt u * 1_{retainedOf (nibbleColor ω) u = none}`:
covers `hord_unfin_deg`, `hord_unfin_res_head`, and `hord_unfin_block` simultaneously! -/
theorem prob_bad_unfin_weighted_le (hexp : ExpJointTailStmt) {Cp : ℝ} (hCp : 0 < Cp)
    (hConcAt : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        {α : ι → Type} [∀ i, Fintype (α i)]
        (ν : ∀ i, FinDist (α i))
        (S : Finset ι)
        (Y : (∀ i, α i) → ℝ)
        (Ydel : {i // i ∈ S} → (∀ i, α i) → ℝ)
        (G : Set (∀ i, α i))
        {A M t : ℝ},
        ProbTools.DependsOn Y S →
        EventDependsOn G S →
        (∀ i : {i // i ∈ S}, ProbTools.DependsOn (Ydel i) S) →
        (∀ (i : {i // i ∈ S}) (ω₁ ω₂ : ∀ j, α j),
          (∀ j ∈ S, j ≠ i.1 → ω₁ j = ω₂ j) → Ydel i ω₁ = Ydel i ω₂) →
        0 ≤ A → 0 ≤ M → 0 < t →
        (∀ ω ∈ G, ∑ i : {i // i ∈ S}, (Y ω - Ydel i ω) ^ 2 ≤ A) →
        (∀ ω, ∑ i : {i // i ∈ S}, (Y ω - Ydel i ω) ^ 2 ≤ M) →
        (prodDist ν).probOf {ω | t < |Y ω - (prodDist ν).expect Y|} ≤
          Cp * (A ^ (2 ^ concMom p) + M ^ (2 ^ concMom p) * (prodDist ν).probOf Gᶜ) /
            t ^ (2 ^ (concMom p + 1)))
    (ht : TailLargeD p Cp ctx.s.d ctx.s.q)
    (anchor : LocalNode ctx.s) (Vk : Finset ctx.stageDat.V)
    (hVk_dist : ∀ u ∈ Vk, (Sum.inl u.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 2 anchor)
    (wt : ctx.stageDat.V → ℝ)
    (hwt0 : ∀ u ∈ Vk, 0 ≤ wt u) (hwt1 : ∀ u ∈ Vk, wt u ≤ 1)
    (hwt_sum : ∑ u ∈ Vk, wt u ≤ weightCoef p * (ctx.s.q : ℝ)) :
    ctx.stageDist.probOf
        {z : ctx.StageSample |
          (7 : ℝ) / 1000 * p.η * (∑ u ∈ Vk, wt u) + (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) <
            ∑ u ∈ Vk.filter (fun u => ctx.nextF_ord z u.1 = none), wt u} ≤
      1 / (ctx.s.q : ℝ) ^ (tailExp p) := by
  let J : ℕ := nibbleJ p
  let Y : (∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) → ℝ := fun ω =>
    ∑ u ∈ Vk, if ctx.retainedOf (ctx.stageDat.nibbleColor ω) u = none then wt u else 0
  -- Show `E[Y] ≤ 0.007 * η * ∑_{u ∈ Vk} wt u`.
  have hEY_le : ctx.stageDat.nibbleDist.expect Y ≤ (7 : ℝ) / 1000 * p.η * ∑ u ∈ Vk, wt u := by
    have hY_rw : Y = fun ω =>
        ∑ u ∈ Vk, wt u * FinDist.ind {ω' | ctx.retainedOf (ctx.stageDat.nibbleColor ω') u = none} ω := by
      ext ω; dsimp only [Y]
      refine Finset.sum_congr rfl fun u _ => by
        by_cases h : ctx.retainedOf (ctx.stageDat.nibbleColor ω) u = none <;> simp [FinDist.ind, h]
    rw [hY_rw, FinDist.expect_sum]
    have hterm : ∀ u ∈ Vk,
        ctx.stageDat.nibbleDist.expect (fun ω =>
          wt u * FinDist.ind {ω' | ctx.retainedOf (ctx.stageDat.nibbleColor ω') u = none} ω) ≤
        wt u * ((7 : ℝ) / 1000 * p.η) := by
      intro u hu
      rw [FinDist.expect_const_mul, FinDist.expect_ind]
      have hprob_eq : ctx.stageDat.nibbleDist.probOf {ω' | ctx.retainedOf (ctx.stageDat.nibbleColor ω') u = none} =
          ctx.stageDist.probOf {z | ctx.nextF_ord z u.1 = none} := by
        rw [← ctx.stageDist_probOf_nibble]
        congr 1; ext z; simp only [Set.mem_ofPred_eq]
        unfold nextF_ord; simp [u.2]
      rw [hprob_eq]
      exact mul_le_mul_of_nonneg_left (ctx.prob_nextF_ord_none_lt hexp u).le (hwt0 u hu)
    calc
      ∑ u ∈ Vk, _ ≤ ∑ u ∈ Vk, wt u * ((7 : ℝ) / 1000 * p.η) := Finset.sum_le_sum hterm
      _ = (7 : ℝ) / 1000 * p.η * ∑ u ∈ Vk, wt u := by rw [← Finset.sum_mul, mul_comm]
  -- Reduce Stage probability to `nibbleDist` deviation `|Y - E[Y]| > q / log q`.
  have hsub_dev :
      {z : ctx.StageSample |
        (7 : ℝ) / 1000 * p.η * (∑ u ∈ Vk, wt u) + (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) <
          ∑ u ∈ Vk.filter (fun u => ctx.nextF_ord z u.1 = none), wt u} ⊆
      {z : ctx.StageSample | ctx.nibOf z ∈
        {ω | (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) < |Y ω - ctx.stageDat.nibbleDist.expect Y|}} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    have hY_eq : Y (ctx.nibOf z) = ∑ u ∈ Vk.filter (fun u => ctx.nextF_ord z u.1 = none), wt u := by
      dsimp only [Y]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => by
        have : ctx.nextF_ord z u.1 = ctx.retainedOf (ctx.stageDat.nibbleColor (ctx.nibOf z)) u := by
          unfold nextF_ord; simp [u.2]
        rw [this]
    rw [hY_eq]
    have hgt : (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) <
        (∑ u ∈ Vk.filter (fun u => ctx.nextF_ord z u.1 = none), wt u) - ctx.stageDat.nibbleDist.expect Y := by
      linarith
    exact lt_of_lt_of_le hgt (le_abs_self _)
  refine (ctx.stageDist.probOf_mono hsub_dev).trans ?_
  rw [ctx.stageDist_probOf_nibble]
  -- Now apply `hConcAt` on `ctx.stageDat.nibbleDist` with support `S = localNibbleBall anchor (J + 6)`.
  let S : Finset ctx.stageDat.V := ctx.localNibbleBall anchor (J + 6)
  let V_inner : Finset ctx.stageDat.V := ctx.localNibbleBall anchor (J + 5)
  let H_near : Finset (Fin ctx.s.N) :=
    Finset.univ.filter fun w : Fin ctx.s.N => (Sum.inl w : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 3 anchor
  let I_near : Finset (Fin ctx.s.numBlocks) :=
    Finset.univ.filter fun i : Fin ctx.s.numBlocks => ∃ u ∈ Vk, ctx.nontinyWeight i u.1
  let Ydel : {w₀ // w₀ ∈ S} → (∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) → ℝ := fun w₀ ω =>
    ∑ u ∈ Vk, if ctx.retainedOf (ctx.stageDat.nibbleColorDel w₀.1 ω) u = none then wt u else 0
  let G : Set (∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) :=
    {ω | (∀ v ∈ V_inner, (Finset.univ.filter fun u : ctx.stageDat.V =>
            ctx.stageDat.sampAdj ω v u).card ≤ sampDelta ctx.s.q) ∧
         (∀ w ∈ H_near, (Finset.univ.filter fun u : ctx.stageDat.V =>
            ∃ c ∈ ctx.stageDat.menuOf ω u, ctx.s.targetHead u.1 c = .inl w).card ≤ sampDelta ctx.s.q) ∧
         (∀ i ∈ I_near, ∀ c ∈ ctx.Qj, (Finset.univ.filter fun u : ctx.stageDat.V =>
            ctx.nontinyWeight i u.1 ∧ c ∈ ctx.stageDat.menuOf ω u).card ≤ sampDelta ctx.s.q)}
  -- Support check for `Y`.
  have hYdep : ProbTools.DependsOn Y S := by
    intro ω₁ ω₂ hω
    dsimp only [Y]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hret : ctx.retainedOf (ctx.stageDat.nibbleColor ω₁) u =
        ctx.retainedOf (ctx.stageDat.nibbleColor ω₂) u := by
      refine ctx.retainedOf_dependsOn_localNibbleBall u ω₁ ω₂ fun v hv => hω v ?_
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have htr := relBall_trans (R := LocalAdj ctx.s) (hVk_dist u hu) (Finset.mem_filter.1 hv).2
      exact relBall_mono (LocalAdj ctx.s) (by omega) _ htr
    rw [hret]
  -- Support check for `G`.
  have hGdep : EventDependsOn G S := by
    intro ω₁ ω₂ hω
    have hmenu_eq : ∀ v : ctx.stageDat.V, (Sum.inl v.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) (J + 6) anchor →
        ctx.stageDat.menuOf ω₁ v = ctx.stageDat.menuOf ω₂ v := by
      intro v hv
      have heq := hω v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
      unfold FrozenListData.menuOf; rw [heq]
    have h1 :
        (∀ v ∈ V_inner, (Finset.univ.filter fun u : ctx.stageDat.V =>
          ctx.stageDat.sampAdj ω₁ v u).card ≤ sampDelta ctx.s.q) ↔
        (∀ v ∈ V_inner, (Finset.univ.filter fun u : ctx.stageDat.V =>
          ctx.stageDat.sampAdj ω₂ v u).card ≤ sampDelta ctx.s.q) := by
      refine forall₂_congr fun v hv => ?_
      have hv_ball := (Finset.mem_filter.1 hv).2
      have hmv := hmenu_eq v (relBall_mono (LocalAdj ctx.s) (by omega) _ hv_ball)
      have hc : (Finset.univ.filter fun u : ctx.stageDat.V => ctx.stageDat.sampAdj ω₁ v u).card =
          (Finset.univ.filter fun u : ctx.stageDat.V => ctx.stageDat.sampAdj ω₂ v u).card := by
        apply congrArg Finset.card; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold FrozenListData.sampAdj
        refine and_congr_right fun huv => ?_
        have hu_ball : (Sum.inl u.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) (J + 6) anchor :=
          relBall_step (R := LocalAdj ctx.s) hv_ball (Or.inr (Or.inl ⟨v.1.2, u.1.2, huv⟩))
        rw [hmv, hmenu_eq u hu_ball]
      rw [hc]
    have h2 :
        (∀ w ∈ H_near, (Finset.univ.filter fun u : ctx.stageDat.V =>
          ∃ c ∈ ctx.stageDat.menuOf ω₁ u, ctx.s.targetHead u.1 c = .inl w).card ≤ sampDelta ctx.s.q) ↔
        (∀ w ∈ H_near, (Finset.univ.filter fun u : ctx.stageDat.V =>
          ∃ c ∈ ctx.stageDat.menuOf ω₂ u, ctx.s.targetHead u.1 c = .inl w).card ≤ sampDelta ctx.s.q) := by
      refine forall₂_congr fun w hw => ?_
      have hw_ball := (Finset.mem_filter.1 hw).2
      have hc : (Finset.univ.filter fun u : ctx.stageDat.V =>
            ∃ c ∈ ctx.stageDat.menuOf ω₁ u, ctx.s.targetHead u.1 c = .inl w).card =
          (Finset.univ.filter fun u : ctx.stageDat.V =>
            ∃ c ∈ ctx.stageDat.menuOf ω₂ u, ctx.s.targetHead u.1 c = .inl w).card := by
        apply congrArg Finset.card; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hadj : ctx.s.G.Adj u.1.1 w
        · have hu_ball : (Sum.inl u.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) (J + 6) anchor :=
            relBall_mono (LocalAdj ctx.s) (by omega) _
              (relBall_step (R := LocalAdj ctx.s) hw_ball (Or.inl hadj.symm))
          rw [hmenu_eq u hu_ball]
        · have hno : ∀ M : Finset (Fin (p.mainN ctx.s.q)),
              ¬ ∃ c ∈ M, ctx.s.targetHead u.1 c = .inl w := by
            rintro M ⟨c, _, htar⟩; exact hadj (targetHead_adj_of_inl ctx.s htar)
          exact iff_of_false (hno _) (hno _)
      rw [hc]
    have h3 :
        (∀ i ∈ I_near, ∀ c ∈ ctx.Qj, (Finset.univ.filter fun u : ctx.stageDat.V =>
          ctx.nontinyWeight i u.1 ∧ c ∈ ctx.stageDat.menuOf ω₁ u).card ≤ sampDelta ctx.s.q) ↔
        (∀ i ∈ I_near, ∀ c ∈ ctx.Qj, (Finset.univ.filter fun u : ctx.stageDat.V =>
          ctx.nontinyWeight i u.1 ∧ c ∈ ctx.stageDat.menuOf ω₂ u).card ≤ sampDelta ctx.s.q) := by
      have hlog_pos : 0 < Real.log (ctx.s.q : ℝ) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans ht.hlog_ge)
      refine forall₂_congr fun i hi => forall₂_congr fun c _ => ?_
      obtain ⟨u₀, hu₀Vk, hnt₀⟩ := (Finset.mem_filter.1 hi).2
      have hu₀_pos : 0 < ctx.s.blockWeight i (.inl u₀.1) := lt_trans (by positivity) hnt₀.2.1
      have hc : (Finset.univ.filter fun u : ctx.stageDat.V =>
            ctx.nontinyWeight i u.1 ∧ c ∈ ctx.stageDat.menuOf ω₁ u).card =
          (Finset.univ.filter fun u : ctx.stageDat.V =>
            ctx.nontinyWeight i u.1 ∧ c ∈ ctx.stageDat.menuOf ω₂ u).card := by
        apply congrArg Finset.card; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun hnt_u => ?_
        have hu_pos : 0 < ctx.s.blockWeight i (.inl u.1) := lt_trans (by positivity) hnt_u.2.1
        have hu_ball : (Sum.inl u.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) (J + 6) anchor :=
          relBall_mono (LocalAdj ctx.s) (by omega) _
            (relBall_trans (R := LocalAdj ctx.s) (hVk_dist u₀ hu₀Vk)
              (ctx.blockWeight_pos_pair_dist_le_three hu₀_pos hu_pos))
        rw [hmenu_eq u hu_ball]
      rw [hc]
    exact and_congr h1 (and_congr h2 h3)
  -- Coordinate independence of `Ydel w₀` on `S \ {w₀}`.
  have hYdel_ind : ∀ (w₀ : {w₀ // w₀ ∈ S}) (ω₁ ω₂ : ∀ u : ctx.stageDat.V, ctx.stageDat.VInput u),
      (∀ v ∈ S, v ≠ w₀.1 → ω₁ v = ω₂ v) → Ydel w₀ ω₁ = Ydel w₀ ω₂ := by
    intro w₀ ω₁ ω₂ hω
    have hlog_pos : 0 < Real.log (ctx.s.q : ℝ) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans ht.hlog_ge)
    have hcol_near : ∀ v : ctx.stageDat.V,
        (Sum.inl v.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 5 anchor →
        ctx.stageDat.nibbleColorDel w₀.1 ω₁ v = ctx.stageDat.nibbleColorDel w₀.1 ω₂ v := by
      intro v hv
      refine ctx.nibbleColorDel_dependsOn_erase w₀.1 v S ?_ ω₁ ω₂ hω
      intro x hx
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      exact relBall_mono (LocalAdj ctx.s) (by omega) _
        (relBall_trans (R := LocalAdj ctx.s) hv (ctx.relBall_G0_to_LocalAdj J hx))
    dsimp only [Ydel]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu_ball := hVk_dist u hu
    have hcol_u := hcol_near u (relBall_mono (LocalAdj ctx.s) (by omega) _ hu_ball)
    have hov_iff : ctx.overflowErasedOf (ctx.stageDat.nibbleColorDel w₀.1 ω₁) u ↔
        ctx.overflowErasedOf (ctx.stageDat.nibbleColorDel w₀.1 ω₂) u := by
      have hprov : ∀ w : Fin ctx.s.N, ctx.s.G.Adj u.1.1 w →
          (Finset.univ.filter fun u' : ctx.stageDat.V =>
            ∃ c', ctx.stageDat.nibbleColorDel w₀.1 ω₁ u' = some c' ∧ ctx.s.targetHead u'.1 c' = .inl w).card =
          (Finset.univ.filter fun u' : ctx.stageDat.V =>
            ∃ c', ctx.stageDat.nibbleColorDel w₀.1 ω₂ u' = some c' ∧ ctx.s.targetHead u'.1 c' = .inl w).card := by
        intro w hadj_uw
        apply congrArg Finset.card; ext u'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hadj_u'w : ctx.s.G.Adj u'.1.1 w
        · have hu'_ball : (Sum.inl u'.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 5 anchor :=
            relBall_mono (LocalAdj ctx.s) (by omega) _
              (relBall_step (R := LocalAdj ctx.s)
                (relBall_step (R := LocalAdj ctx.s) (w := (Sum.inl w : LocalNode ctx.s)) hu_ball (Or.inl hadj_uw))
                (Or.inl hadj_u'w.symm))
          rw [hcol_near u' hu'_ball]
        · have hno : ∀ f : ctx.stageDat.V → Option (Fin (p.mainN ctx.s.q)),
              ¬ ∃ c', f u' = some c' ∧ ctx.s.targetHead u'.1 c' = .inl w := by
            rintro f ⟨c', _, htar⟩; exact hadj_u'w (targetHead_adj_of_inl ctx.s htar)
          exact iff_of_false (hno _) (hno _)
      unfold overflowErasedOf
      constructor
      · rintro ⟨c, hcu, w, htar, hov⟩
        exact ⟨c, hcol_u ▸ hcu, w, htar, hprov w (targetHead_adj_of_inl ctx.s htar) ▸ hov⟩
      · rintro ⟨c, hcu, w, htar, hov⟩
        exact ⟨c, hcol_u.symm ▸ hcu, w, htar, (hprov w (targetHead_adj_of_inl ctx.s htar)).symm ▸ hov⟩
    have hpr_iff : ctx.prefixErasedOf (ctx.stageDat.nibbleColorDel w₀.1 ω₁) u ↔
        ctx.prefixErasedOf (ctx.stageDat.nibbleColorDel w₀.1 ω₂) u := by
      have hpref : ∀ (i : Fin ctx.s.numBlocks) (c : Fin (p.mainN ctx.s.q)),
          ctx.nontinyWeight i u.1 →
          ctx.prefSumOf (ctx.stageDat.nibbleColorDel w₀.1 ω₁) i c u =
            ctx.prefSumOf (ctx.stageDat.nibbleColorDel w₀.1 ω₂) i c u := by
        intro i c hnt_u
        have hu_pos : 0 < ctx.s.blockWeight i (.inl u.1) := lt_trans (by positivity) hnt_u.2.1
        unfold prefSumOf
        congr 1; ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun hnt_v => ?_
        have hv_pos : 0 < ctx.s.blockWeight i (.inl v.1) := lt_trans (by positivity) hnt_v.2.1
        have hv_ball : (Sum.inl v.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 5 anchor :=
          relBall_mono (LocalAdj ctx.s) (by omega) _
            (relBall_trans (R := LocalAdj ctx.s) hu_ball (ctx.blockWeight_pos_pair_dist_le_three hu_pos hv_pos))
        rw [hcol_near v hv_ball]
      unfold prefixErasedOf
      constructor
      · rintro ⟨c, hcu, i, hnt, hgt⟩
        exact ⟨c, hcol_u ▸ hcu, i, hnt, hpref i c hnt ▸ hgt⟩
      · rintro ⟨c, hcu, i, hnt, hgt⟩
        exact ⟨c, hcol_u.symm ▸ hcu, i, hnt, (hpref i c hnt).symm ▸ hgt⟩
    have hret_eq : ctx.retainedOf (ctx.stageDat.nibbleColorDel w₀.1 ω₁) u =
        ctx.retainedOf (ctx.stageDat.nibbleColorDel w₀.1 ω₂) u := by
      unfold retainedOf; simp only [hov_iff, hpr_iff, hcol_u]
    rw [hret_eq]
  have hYdel_dep : ∀ w₀ : {w₀ // w₀ ∈ S}, ProbTools.DependsOn (Ydel w₀) S :=
    fun w₀ ω₁ ω₂ hω => hYdel_ind w₀ ω₁ ω₂ fun v hv _ => hω v hv
  -- Bound `Pr(Gᶜ)`.
  have hlog5 : (5 : ℝ) ≤ Real.log (ctx.s.q : ℝ) := (le_max_left _ _).trans ht.hlog_ge
  have hq_pos : (0 : ℝ) < (ctx.s.q : ℝ) := by exact_mod_cast (by have := ht.hstage.hq_ge3; omega : 0 < ctx.s.q)
  have hq_ge1 : (1 : ℝ) ≤ (ctx.s.q : ℝ) := by exact_mod_cast (by have := ht.hstage.hq_ge3; omega : 1 ≤ ctx.s.q)
  have hpGc : ctx.stageDat.nibbleDist.probOf Gᶜ ≤
      tailCG p * (ctx.s.q : ℝ) ^ (tailKG p) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by
    let E1 := ⋃ v ∈ V_inner, {ω | sampDelta ctx.s.q <
      (Finset.univ.filter fun u : ctx.stageDat.V => ctx.stageDat.sampAdj ω v u).card}
    let E2 := ⋃ w ∈ H_near, {ω | sampDelta ctx.s.q <
      (Finset.univ.filter fun u : ctx.stageDat.V =>
        ∃ c ∈ ctx.stageDat.menuOf ω u, ctx.s.targetHead u.1 c = .inl w).card}
    let E3 := ⋃ ic ∈ I_near ×ˢ ctx.Qj, {ω | sampDelta ctx.s.q <
      (Finset.univ.filter fun u : ctx.stageDat.V =>
        ctx.nontinyWeight ic.1 u.1 ∧ ic.2 ∈ ctx.stageDat.menuOf ω u).card}
    have hsub : Gᶜ ⊆ (E1 ∪ E2) ∪ E3 := by
      intro ω hω
      simp only [Set.mem_compl_iff, G, Set.mem_ofPred_eq, not_and_or, not_forall, not_le] at hω
      rcases hω with ⟨v, hv, hgt⟩ | (⟨w, hw, hgt⟩ | ⟨i, hi, c, hc, hgt⟩)
      · exact Or.inl (Or.inl (Set.mem_biUnion hv hgt))
      · exact Or.inl (Or.inr (Set.mem_biUnion hw hgt))
      · exact Or.inr (Set.mem_biUnion (x := (i, c)) (Finset.mem_product.2 ⟨hi, hc⟩) hgt)
    have hP1 : ctx.stageDat.nibbleDist.probOf E1 ≤ (V_inner.card : ℝ) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by
      calc
        ctx.stageDat.nibbleDist.probOf E1 ≤ ∑ v ∈ V_inner, ctx.stageDat.nibbleDist.probOf _ :=
          ctx.stageDat.nibbleDist.probOf_biUnion_le _ _
        _ ≤ ∑ _v ∈ V_inner, Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) :=
          Finset.sum_le_sum fun v _ => ctx.prob_badSampDeg_le v hlog5
        _ = (V_inner.card : ℝ) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hP2 : ctx.stageDat.nibbleDist.probOf E2 ≤ (H_near.card : ℝ) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by
      calc
        ctx.stageDat.nibbleDist.probOf E2 ≤ ∑ w ∈ H_near, ctx.stageDat.nibbleDist.probOf _ :=
          ctx.stageDat.nibbleDist.probOf_biUnion_le _ _
        _ ≤ ∑ _w ∈ H_near, Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) :=
          Finset.sum_le_sum fun w _ => ctx.prob_badRealHeadDeg_le w hlog5
        _ = (H_near.card : ℝ) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hP3 : ctx.stageDat.nibbleDist.probOf E3 ≤
        ((I_near ×ˢ ctx.Qj).card : ℝ) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by
      calc
        ctx.stageDat.nibbleDist.probOf E3 ≤ ∑ ic ∈ I_near ×ˢ ctx.Qj, ctx.stageDat.nibbleDist.probOf _ :=
          ctx.stageDat.nibbleDist.probOf_biUnion_le _ _
        _ ≤ ∑ _ic ∈ I_near ×ˢ ctx.Qj, Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by
          refine Finset.sum_le_sum fun ic hic => ?_
          obtain ⟨u₀, _, hnt₀⟩ := (Finset.mem_filter.1 (Finset.mem_product.1 hic).1).2
          exact ctx.prob_badNontinyBlockDeg_le ic.1 hnt₀.1 ic.2 ht.hlog_ge
        _ = ((I_near ×ˢ ctx.Qj).card : ℝ) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hD1 : (1 : ℝ) ≤ (degCoef p : ℝ) := by exact_mod_cast degCoef_pos p
    have hV_le : (V_inner.card : ℝ) ≤ (degCoef p : ℝ) ^ (J + 5) * (ctx.s.q : ℝ) ^ (J + 5) := by
      have h1 : V_inner.card ≤ (degCoef p * ctx.s.q) ^ (J + 5) :=
        (ctx.localNibbleBall_card_le anchor (J + 5)).trans (Nat.pow_le_pow_left (localMaxDeg_add_one_le ctx.s) _)
      have h2 : (V_inner.card : ℝ) ≤ ((degCoef p * ctx.s.q : ℕ) : ℝ) ^ (J + 5) := by exact_mod_cast h1
      rwa [Nat.cast_mul, mul_pow] at h2
    have hH_le : (H_near.card : ℝ) ≤ (degCoef p : ℝ) ^ 3 * (ctx.s.q : ℝ) ^ 3 := by
      have hinj : Function.Injective (fun w : Fin ctx.s.N => (Sum.inl w : LocalNode ctx.s)) :=
        fun _ _ h => Sum.inl.inj h
      have hsubH : H_near.image (fun w : Fin ctx.s.N => (Sum.inl w : LocalNode ctx.s)) ⊆
          RelBall (LocalAdj ctx.s) 3 anchor := by
        intro x hx; rcases Finset.mem_image.1 hx with ⟨w, hw, rfl⟩; exact (Finset.mem_filter.1 hw).2
      have h1 : H_near.card ≤ (degCoef p * ctx.s.q) ^ 3 :=
        ((Finset.card_image_of_injective _ hinj).symm.le.trans (Finset.card_le_card hsubH)).trans
          ((ctx.localNodeBall_card_le anchor 3).trans (Nat.pow_le_pow_left (localMaxDeg_add_one_le ctx.s) _))
      have h2 : (H_near.card : ℝ) ≤ ((degCoef p * ctx.s.q : ℕ) : ℝ) ^ 3 := by exact_mod_cast h1
      rwa [Nat.cast_mul, mul_pow] at h2
    have hIQ_le : ((I_near ×ˢ ctx.Qj).card : ℝ) ≤ (degCoef p : ℝ) ^ 2 * (ctx.s.q : ℝ) ^ 5 := by
      have hsubI : I_near ⊆ Vk.biUnion fun u => Finset.univ.filter fun i => ctx.nontinyWeight i u.1 := by
        intro i hi
        obtain ⟨u, hu, hnt⟩ := (Finset.mem_filter.1 hi).2
        exact Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨Finset.mem_univ _, hnt⟩⟩
      have hI_le : (I_near.card : ℝ) ≤ (Vk.card : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ 2 := by
        have h1 : (I_near.card : ℝ) ≤ ∑ u ∈ Vk,
            ((Finset.univ.filter fun i : Fin ctx.s.numBlocks => ctx.nontinyWeight i u.1).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsubI).trans Finset.card_biUnion_le
        calc
          (I_near.card : ℝ) ≤ ∑ _u ∈ Vk, (Real.log (ctx.s.q : ℝ)) ^ 2 :=
            h1.trans (Finset.sum_le_sum fun u _ => ctx.nontiny_blocks_card_le u.1)
          _ = (Vk.card : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      have hVk_le : (Vk.card : ℝ) ≤ (degCoef p : ℝ) ^ 2 * (ctx.s.q : ℝ) ^ 2 := by
        have hsubV : Vk ⊆ ctx.localNibbleBall anchor 2 := fun u hu =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hVk_dist u hu⟩
        have h1 : Vk.card ≤ (degCoef p * ctx.s.q) ^ 2 :=
          ((Finset.card_le_card hsubV).trans (ctx.localNibbleBall_card_le anchor 2)).trans
            (Nat.pow_le_pow_left (localMaxDeg_add_one_le ctx.s) _)
        have h2 : (Vk.card : ℝ) ≤ ((degCoef p * ctx.s.q : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
        rwa [Nat.cast_mul, mul_pow] at h2
      have hlog_le_q : Real.log (ctx.s.q : ℝ) ≤ (ctx.s.q : ℝ) := by linarith [Real.log_le_sub_one_of_pos hq_pos]
      have hlog2_le : (Real.log (ctx.s.q : ℝ)) ^ 2 ≤ (ctx.s.q : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by linarith) hlog_le_q 2
      have hQ_le : (ctx.Qj.card : ℝ) ≤ (ctx.s.q : ℝ) := by
        have h1 : ctx.Qj.card ≤ ctx.s.q := binSize_le_q p ctx.s.q ctx.jFin
        exact_mod_cast h1
      rw [Finset.card_product, Nat.cast_mul]
      have hI_le2 : (I_near.card : ℝ) ≤ ((degCoef p : ℝ) ^ 2 * (ctx.s.q : ℝ) ^ 2) * (ctx.s.q : ℝ) ^ 2 :=
        hI_le.trans (mul_le_mul hVk_le hlog2_le (by positivity) (by positivity))
      have hprod := mul_le_mul hI_le2 hQ_le (Nat.cast_nonneg _) (by positivity)
      calc
        (I_near.card : ℝ) * (ctx.Qj.card : ℝ)
            ≤ ((degCoef p : ℝ) ^ 2 * (ctx.s.q : ℝ) ^ 2) * (ctx.s.q : ℝ) ^ 2 * (ctx.s.q : ℝ) := hprod
        _ = (degCoef p : ℝ) ^ 2 * (ctx.s.q : ℝ) ^ 5 := by ring
    have hsum_cards : (V_inner.card : ℝ) + (H_near.card : ℝ) + ((I_near ×ˢ ctx.Qj).card : ℝ) ≤
        tailCG p * (ctx.s.q : ℝ) ^ (tailKG p) := by
      have hpowD3 : (degCoef p : ℝ) ^ 3 ≤ (degCoef p : ℝ) ^ (J + 5) := pow_le_pow_right₀ hD1 (by omega)
      have hpowD2 : (degCoef p : ℝ) ^ 2 ≤ (degCoef p : ℝ) ^ (J + 5) := pow_le_pow_right₀ hD1 (by omega)
      have hpowq5 : (ctx.s.q : ℝ) ^ (J + 5) ≤ (ctx.s.q : ℝ) ^ (tailKG p) :=
        pow_le_pow_right₀ hq_ge1 (by unfold tailKG; omega)
      have hpowq3 : (ctx.s.q : ℝ) ^ 3 ≤ (ctx.s.q : ℝ) ^ (tailKG p) :=
        pow_le_pow_right₀ hq_ge1 (by unfold tailKG; omega)
      have hpowq5' : (ctx.s.q : ℝ) ^ 5 ≤ (ctx.s.q : ℝ) ^ (tailKG p) :=
        pow_le_pow_right₀ hq_ge1 (by unfold tailKG; omega)
      have h1 : (V_inner.card : ℝ) ≤ (degCoef p : ℝ) ^ (J + 5) * (ctx.s.q : ℝ) ^ (tailKG p) :=
        hV_le.trans (mul_le_mul_of_nonneg_left hpowq5 (by positivity))
      have h2 : (H_near.card : ℝ) ≤ (degCoef p : ℝ) ^ (J + 5) * (ctx.s.q : ℝ) ^ (tailKG p) :=
        hH_le.trans (mul_le_mul hpowD3 hpowq3 (by positivity) (by positivity))
      have h3 : ((I_near ×ˢ ctx.Qj).card : ℝ) ≤ (degCoef p : ℝ) ^ (J + 5) * (ctx.s.q : ℝ) ^ (tailKG p) :=
        hIQ_le.trans (mul_le_mul hpowD2 hpowq5' (by positivity) (by positivity))
      unfold tailCG
      have hqK_nn : 0 ≤ (ctx.s.q : ℝ) ^ (tailKG p) := by positivity
      have hD5_nn : 0 ≤ (degCoef p : ℝ) ^ (J + 5) := by positivity
      nlinarith
    have hunion1 := ctx.stageDat.nibbleDist.probOf_union_le (E1 ∪ E2) E3
    have hunion2 := ctx.stageDat.nibbleDist.probOf_union_le E1 E2
    calc
      ctx.stageDat.nibbleDist.probOf Gᶜ
          ≤ ctx.stageDat.nibbleDist.probOf E1 + ctx.stageDat.nibbleDist.probOf E2 +
              ctx.stageDat.nibbleDist.probOf E3 :=
        (ctx.stageDat.nibbleDist.probOf_mono hsub).trans (by linarith)
      _ ≤ ((V_inner.card : ℝ) + (H_near.card : ℝ) + ((I_near ×ˢ ctx.Qj).card : ℝ)) *
            Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by linarith
      _ ≤ tailCG p * (ctx.s.q : ℝ) ^ (tailKG p) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) :=
        mul_le_mul_of_nonneg_right hsum_cards (Real.exp_pos _).le
  -- Bound deterministic worst-case variance `M ≤ tailCM p * q^(tailKM p)`.
  let M : ℝ := tailCM p * (ctx.s.q : ℝ) ^ (tailKM p)
  have hM0 : 0 ≤ M := by dsimp [M]; unfold tailCM; have := weightCoef_pos p; positivity
  have hdet : ∀ ω, ∑ w₀ : {w₀ // w₀ ∈ S}, (Y ω - Ydel w₀ ω) ^ 2 ≤ M := by
    intro ω
    have hdiff : ∀ w₀ : {w₀ // w₀ ∈ S}, (Y ω - Ydel w₀ ω) ^ 2 ≤ (weightCoef p * (ctx.s.q : ℝ)) ^ 2 := by
      intro w₀
      have hY0 : 0 ≤ Y ω := Finset.sum_nonneg fun u hu => by split_ifs <;> [exact hwt0 u hu; exact le_rfl]
      have hY1 : Y ω ≤ weightCoef p * (ctx.s.q : ℝ) :=
        (Finset.sum_le_sum fun u hu => by split_ifs <;> [exact le_rfl; exact hwt0 u hu]).trans hwt_sum
      have hD0 : 0 ≤ Ydel w₀ ω := Finset.sum_nonneg fun u hu => by split_ifs <;> [exact hwt0 u hu; exact le_rfl]
      have hD1 : Ydel w₀ ω ≤ weightCoef p * (ctx.s.q : ℝ) :=
        (Finset.sum_le_sum fun u hu => by split_ifs <;> [exact le_rfl; exact hwt0 u hu]).trans hwt_sum
      have habs : |Y ω - Ydel w₀ ω| ≤ weightCoef p * (ctx.s.q : ℝ) := abs_le.2 ⟨by linarith, by linarith⟩
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hS_le : (S.card : ℝ) ≤ (degCoef p : ℝ) ^ (J + 6) * (ctx.s.q : ℝ) ^ (J + 6) := by
      have h1 : S.card ≤ (degCoef p * ctx.s.q) ^ (J + 6) :=
        (ctx.localNibbleBall_card_le anchor (J + 6)).trans (Nat.pow_le_pow_left (localMaxDeg_add_one_le ctx.s) _)
      have h2 : (S.card : ℝ) ≤ ((degCoef p * ctx.s.q : ℕ) : ℝ) ^ (J + 6) := by exact_mod_cast h1
      rwa [Nat.cast_mul, mul_pow] at h2
    calc
      ∑ w₀ : {w₀ // w₀ ∈ S}, (Y ω - Ydel w₀ ω) ^ 2
          ≤ ∑ _w₀ : {w₀ // w₀ ∈ S}, (weightCoef p * (ctx.s.q : ℝ)) ^ 2 := Finset.sum_le_sum fun w₀ _ => hdiff w₀
      _ = (S.card : ℝ) * ((weightCoef p) ^ 2 * (ctx.s.q : ℝ) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe, mul_pow]
      _ ≤ ((degCoef p : ℝ) ^ (J + 6) * (ctx.s.q : ℝ) ^ (J + 6)) * ((weightCoef p) ^ 2 * (ctx.s.q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hS_le (by have := weightCoef_pos p; positivity)
      _ = (degCoef p : ℝ) ^ (J + 6) * (weightCoef p) ^ 2 * (ctx.s.q : ℝ) ^ (J + 8) := by
        rw [show J + 8 = (J + 6) + 2 by omega, pow_add]; ring
      _ ≤ M := by
        dsimp [M]; unfold tailCM
        have hW2 := weightCoef_ge_two p
        have hWpow : (weightCoef p) ^ 2 ≤ (weightCoef p) ^ 4 := pow_le_pow_right₀ (by linarith) (by omega)
        have hpowq : (ctx.s.q : ℝ) ^ (J + 8) ≤ (ctx.s.q : ℝ) ^ (tailKM p) :=
          pow_le_pow_right₀ hq_ge1 (by unfold tailKM; omega)
        have hcoef : (degCoef p : ℝ) ^ (J + 6) * (weightCoef p) ^ 2 ≤
            75 * (degCoef p : ℝ) ^ (J + 6) * (weightCoef p) ^ 4 + 10 := by
          have : (degCoef p : ℝ) ^ (J + 6) * (weightCoef p) ^ 2 ≤
              (degCoef p : ℝ) ^ (J + 6) * (weightCoef p) ^ 4 :=
            mul_le_mul_of_nonneg_left hWpow (by positivity)
          have hnn : 0 ≤ (degCoef p : ℝ) ^ (J + 6) * (weightCoef p) ^ 4 := by have := weightCoef_pos p; positivity
          linarith
        exact mul_le_mul hcoef hpowq (by positivity) (by have := weightCoef_pos p; positivity)
  -- Bound on-event variance `A ≤ tailCA p * q * (log q)^(tailKA p)` via `sum_sq_bipartite_le`!
  let A : ℝ := tailCA p * (ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ (tailKA p)
  have hA0 : 0 ≤ A := by
    have hW0 := weightCoef_pos p
    have hL0 : 0 < Real.log (ctx.s.q : ℝ) := by linarith
    dsimp [A]; unfold tailCA; positivity
  have hGA : ∀ ω ∈ G, ∑ w₀ : {w₀ // w₀ ∈ S}, (Y ω - Ydel w₀ ω) ^ 2 ≤ A := by
    intro ω hω
    -- Define the 3-way symmetric influence relation `R w₀ u`: direct, overflow, or prefix!
    let R : ctx.stageDat.V → ctx.stageDat.V → Prop := fun w₀ u =>
      u ∈ RelBall (ctx.sampAdjIn V_inner ω) J w₀ ∨
      (∃ c ∈ ctx.stageDat.menuOf ω u, ∃ w ∈ H_near, ctx.s.targetHead u.1 c = .inl w ∧
        ∃ v ∈ RelBall (ctx.sampAdjIn V_inner ω) J w₀,
          ∃ c' ∈ ctx.stageDat.menuOf ω v, ctx.s.targetHead v.1 c' = .inl w) ∨
      (∃ c ∈ ctx.stageDat.menuOf ω u, ∃ i ∈ I_near, ctx.nontinyWeight i u.1 ∧
        ∃ v ∈ RelBall (ctx.sampAdjIn V_inner ω) J w₀,
          ctx.nontinyWeight i v.1 ∧ c ∈ ctx.stageDat.menuOf ω v)
    have hlog_pos : 0 < Real.log (ctx.s.q : ℝ) := by linarith
    have hdiff_le : ∀ w₀ : {w₀ // w₀ ∈ S},
        |Y ω - Ydel w₀ ω| ≤ ∑ u ∈ Vk.filter (fun u => R w₀.1 u), wt u := by
      intro w₀
      have hterm_le : ∀ u ∈ Vk,
          |(if ctx.retainedOf (ctx.stageDat.nibbleColor ω) u = none then wt u else 0) -
           (if ctx.retainedOf (ctx.stageDat.nibbleColorDel w₀.1 ω) u = none then wt u else 0)| ≤
          if R w₀.1 u then wt u else 0 := by
        intro u hu
        by_cases hR : R w₀.1 u
        · simp only [hR, ite_true]
          have h0 := hwt0 u hu
          split_ifs <;> simp [abs_of_nonneg h0, h0]
        · simp only [hR, ite_false]
          have hret_eq : ctx.retainedOf (ctx.stageDat.nibbleColor ω) u =
              ctx.retainedOf (ctx.stageDat.nibbleColorDel w₀.1 ω) u := by
            have hu_ball := hVk_dist u hu
            -- First: `nibbleColor ω u = nibbleColorDel w₀ ω u`.
            have hcol_u : ctx.stageDat.nibbleColor ω u = ctx.stageDat.nibbleColorDel w₀.1 ω u := by
              by_contra hne
              have hu_samp : u ∈ RelBall (ctx.stageDat.sampAdj ω) J w₀.1 := by
                by_contra hnot; exact hne (ctx.stageDat.nibbleColor_eq_del_outside_sampBall w₀.1 ω u hnot)
              have hu_cont : RelBall ctx.stageDat.G₀.Adj J u ⊆ V_inner := fun v hv =>
                Finset.mem_filter.2 ⟨Finset.mem_univ _, relBall_mono (LocalAdj ctx.s) (by omega) _
                  (relBall_trans (R := LocalAdj ctx.s) hu_ball (ctx.relBall_G0_to_LocalAdj J hv))⟩
              have hw₀_in := ctx.relBall_sampAdj_to_sampAdjIn V_inner ω J hu_cont
                (relBall_symm (ctx.stageDat.sampAdj_symm ω) J hu_samp)
              exact hR (Or.inl (relBall_symm (ctx.sampAdjIn_symm V_inner ω) J hw₀_in))
            -- Second: `overflowErasedOf` agrees at `u`.
            have hov_iff : ctx.overflowErasedOf (ctx.stageDat.nibbleColor ω) u ↔
                ctx.overflowErasedOf (ctx.stageDat.nibbleColorDel w₀.1 ω) u := by
              unfold overflowErasedOf
              have hprov : ∀ (c : Fin (p.mainN ctx.s.q)) (w : Fin ctx.s.N),
                  ctx.stageDat.nibbleColor ω u = some c → ctx.s.targetHead u.1 c = .inl w →
                  (Finset.univ.filter fun v : ctx.stageDat.V =>
                    ∃ c', ctx.stageDat.nibbleColor ω v = some c' ∧ ctx.s.targetHead v.1 c' = .inl w).card =
                  (Finset.univ.filter fun v : ctx.stageDat.V =>
                    ∃ c', ctx.stageDat.nibbleColorDel w₀.1 ω v = some c' ∧ ctx.s.targetHead v.1 c' = .inl w).card := by
                intro c w hcu htar
                have hw_near : w ∈ H_near := Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  relBall_step (R := LocalAdj ctx.s) hu_ball (Or.inl (targetHead_adj_of_inl ctx.s htar))⟩
                apply congrArg Finset.card; ext v
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                by_contra hiff_ne
                have hcol_ne : ctx.stageDat.nibbleColor ω v ≠ ctx.stageDat.nibbleColorDel w₀.1 ω v := by
                  intro hveq; apply hiff_ne; rw [hveq]
                have hv_samp : v ∈ RelBall (ctx.stageDat.sampAdj ω) J w₀.1 := by
                  by_contra hnot; exact hcol_ne (ctx.stageDat.nibbleColor_eq_del_outside_sampBall w₀.1 ω v hnot)
                have hex_c' : ∃ c' ∈ ctx.stageDat.menuOf ω v, ctx.s.targetHead v.1 c' = .inl w := by
                  by_cases h1 : ∃ c', ctx.stageDat.nibbleColor ω v = some c' ∧ ctx.s.targetHead v.1 c' = .inl w
                  · rcases h1 with ⟨c', hcv, htar'⟩
                    exact ⟨c', (ctx.stageDat.nibbleColorGen_mem hcv).1, htar'⟩
                  · have h2 : ∃ c', ctx.stageDat.nibbleColorDel w₀.1 ω v = some c' ∧ ctx.s.targetHead v.1 c' = .inl w := by
                      by_contra h2; exact hiff_ne (iff_of_false h1 h2)
                    rcases h2 with ⟨c', hcv, htar'⟩
                    exact ⟨c', (ctx.stageDat.nibbleColorGen_mem hcv).1, htar'⟩
                obtain ⟨c', hc'm, htar'⟩ := hex_c'
                have hv_ball : (Sum.inl v.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 4 anchor :=
                  relBall_step (R := LocalAdj ctx.s) (Finset.mem_filter.1 hw_near).2
                    (Or.inl (targetHead_adj_of_inl ctx.s htar').symm)
                have hv_cont : RelBall ctx.stageDat.G₀.Adj J v ⊆ V_inner := fun x hx =>
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, relBall_mono (LocalAdj ctx.s) (by omega) _
                    (relBall_trans (R := LocalAdj ctx.s) hv_ball (ctx.relBall_G0_to_LocalAdj J hx))⟩
                have hw₀_in := ctx.relBall_sampAdj_to_sampAdjIn V_inner ω J hv_cont
                  (relBall_symm (ctx.stageDat.sampAdj_symm ω) J hv_samp)
                exact hR (Or.inr (Or.inl ⟨c, (ctx.stageDat.nibbleColorGen_mem hcu).1, w, hw_near, htar,
                  v, relBall_symm (ctx.sampAdjIn_symm V_inner ω) J hw₀_in, c', hc'm, htar'⟩))
              constructor
              · rintro ⟨c, hcu, w, htar, hov⟩
                exact ⟨c, hcol_u ▸ hcu, w, htar, hprov c w hcu htar ▸ hov⟩
              · rintro ⟨c, hcu, w, htar, hov⟩
                exact ⟨c, hcol_u.symm ▸ hcu, w, htar, (hprov c w (hcol_u.symm ▸ hcu) htar).symm ▸ hov⟩
            -- Third: `prefixErasedOf` agrees at `u`.
            have hpr_iff : ctx.prefixErasedOf (ctx.stageDat.nibbleColor ω) u ↔
                ctx.prefixErasedOf (ctx.stageDat.nibbleColorDel w₀.1 ω) u := by
              unfold prefixErasedOf
              have hpref : ∀ (c : Fin (p.mainN ctx.s.q)) (i : Fin ctx.s.numBlocks),
                  ctx.stageDat.nibbleColor ω u = some c → ctx.nontinyWeight i u.1 →
                  ctx.prefSumOf (ctx.stageDat.nibbleColor ω) i c u =
                    ctx.prefSumOf (ctx.stageDat.nibbleColorDel w₀.1 ω) i c u := by
                intro c i hcu hnt_u
                have hi_near : i ∈ I_near := Finset.mem_filter.2 ⟨Finset.mem_univ _, u, hu, hnt_u⟩
                have hu_pos : 0 < ctx.s.blockWeight i (.inl u.1) := lt_trans (by positivity) hnt_u.2.1
                unfold prefSumOf
                congr 1; ext v
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                refine and_congr_right fun hnt_v => ?_
                refine and_congr_left fun _ => ?_
                by_contra hiff_ne
                have hcol_ne : ctx.stageDat.nibbleColor ω v ≠ ctx.stageDat.nibbleColorDel w₀.1 ω v := by
                  intro hveq; apply hiff_ne; rw [hveq]
                have hv_samp : v ∈ RelBall (ctx.stageDat.sampAdj ω) J w₀.1 := by
                  by_contra hnot; exact hcol_ne (ctx.stageDat.nibbleColor_eq_del_outside_sampBall w₀.1 ω v hnot)
                have hcm_v : c ∈ ctx.stageDat.menuOf ω v := by
                  by_cases h1 : ctx.stageDat.nibbleColor ω v = some c
                  · exact (ctx.stageDat.nibbleColorGen_mem h1).1
                  · have h2 : ctx.stageDat.nibbleColorDel w₀.1 ω v = some c := by
                      by_contra h2; exact hiff_ne (iff_of_false h1 h2)
                    exact (ctx.stageDat.nibbleColorGen_mem h2).1
                have hv_pos : 0 < ctx.s.blockWeight i (.inl v.1) := lt_trans (by positivity) hnt_v.2.1
                have hv_ball : (Sum.inl v.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 5 anchor :=
                  relBall_mono (LocalAdj ctx.s) (by omega) _
                    (relBall_trans (R := LocalAdj ctx.s) hu_ball (ctx.blockWeight_pos_pair_dist_le_three hu_pos hv_pos))
                have hv_cont : RelBall ctx.stageDat.G₀.Adj J v ⊆ V_inner := fun x hx =>
                  Finset.mem_filter.2 ⟨Finset.mem_univ _, relBall_mono (LocalAdj ctx.s) (by omega) _
                    (relBall_trans (R := LocalAdj ctx.s) hv_ball (ctx.relBall_G0_to_LocalAdj J hx))⟩
                have hw₀_in := ctx.relBall_sampAdj_to_sampAdjIn V_inner ω J hv_cont
                  (relBall_symm (ctx.stageDat.sampAdj_symm ω) J hv_samp)
                exact hR (Or.inr (Or.inr ⟨c, (ctx.stageDat.nibbleColorGen_mem hcu).1, i, hi_near, hnt_u,
                  v, relBall_symm (ctx.sampAdjIn_symm V_inner ω) J hw₀_in, hnt_v, hcm_v⟩))
              constructor
              · rintro ⟨c, hcu, i, hnt, hgt⟩
                exact ⟨c, hcol_u ▸ hcu, i, hnt, hpref c i hcu hnt ▸ hgt⟩
              · rintro ⟨c, hcu, i, hnt, hgt⟩
                exact ⟨c, hcol_u.symm ▸ hcu, i, hnt, (hpref c i (hcol_u.symm ▸ hcu) hnt).symm ▸ hgt⟩
            unfold retainedOf; simp only [hov_iff, hpr_iff, hcol_u]
          rw [hret_eq, sub_self, abs_zero]
      calc
        |Y ω - Ydel w₀ ω|
            = |∑ u ∈ Vk, ((if ctx.retainedOf (ctx.stageDat.nibbleColor ω) u = none then wt u else 0) -
                (if ctx.retainedOf (ctx.stageDat.nibbleColorDel w₀.1 ω) u = none then wt u else 0))| := by
          dsimp only [Y, Ydel]; rw [Finset.sum_sub_distrib]
        _ ≤ ∑ u ∈ Vk, |(if ctx.retainedOf (ctx.stageDat.nibbleColor ω) u = none then wt u else 0) -
              (if ctx.retainedOf (ctx.stageDat.nibbleColorDel w₀.1 ω) u = none then wt u else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ Vk, if R w₀.1 u then wt u else 0 := Finset.sum_le_sum hterm_le
        _ = ∑ u ∈ Vk.filter (fun u => R w₀.1 u), wt u := (Finset.sum_filter _ _).symm
    -- Degree bounds on `R` under `ω ∈ G`.
    have hΔ_le : (sampDelta ctx.s.q : ℝ) ≤ (Real.log (ctx.s.q : ℝ)) ^ 10 := Nat.floor_le (by positivity)
    have hΔ1_le : (sampDelta ctx.s.q : ℝ) + 1 ≤ 2 * (Real.log (ctx.s.q : ℝ)) ^ 10 := by
      have : (1 : ℝ) ≤ (Real.log (ctx.s.q : ℝ)) ^ 10 := one_le_pow₀ (by linarith)
      linarith
    have hball_card : ∀ w : ctx.stageDat.V,
        ((RelBall (ctx.sampAdjIn V_inner ω) J w).card : ℝ) ≤
          (2 : ℝ) ^ J * (Real.log (ctx.s.q : ℝ)) ^ (10 * J) := by
      intro w
      have h1 : ((RelBall (ctx.sampAdjIn V_inner ω) J w).card : ℝ) ≤ ((sampDelta ctx.s.q : ℝ) + 1) ^ J := by
        exact_mod_cast ctx.sampAdjIn_ball_card_le V_inner ω (sampDelta ctx.s.q) hω.1 w J
      have h2 := pow_le_pow_left₀ (by positivity) hΔ1_le J
      rw [mul_pow, ← pow_mul] at h2
      exact h1.trans h2
    let M_deg : ℝ := 5 * (2 : ℝ) ^ J * (Real.log (ctx.s.q : ℝ)) ^ (10 * J + 15)
    -- Right degree `M_out`: fixed `w₀ ∈ S`, count `u ∈ Vk` with `R w₀ u`.
    have hMout : ∀ w₀ ∈ S, ((Vk.filter fun u => R w₀ u).card : ℝ) ≤ M_deg := by
      intro w₀ _
      let B0 := RelBall (ctx.sampAdjIn V_inner ω) J w₀
      let U1 := B0
      let U2 := B0.biUnion fun v => (ctx.stageDat.menuOf ω v).biUnion fun c' =>
        match ctx.s.targetHead v.1 c' with
        | .inl w => if w ∈ H_near then Finset.univ.filter fun u : ctx.stageDat.V =>
              ∃ c ∈ ctx.stageDat.menuOf ω u, ctx.s.targetHead u.1 c = .inl w
            else ∅
        | .inr _ => ∅
      let U3 := B0.biUnion fun v => (ctx.stageDat.menuOf ω v).biUnion fun c =>
        (Finset.univ.filter fun i : Fin ctx.s.numBlocks => i ∈ I_near ∧ ctx.nontinyWeight i v.1).biUnion fun i =>
          Finset.univ.filter fun u : ctx.stageDat.V => ctx.nontinyWeight i u.1 ∧ c ∈ ctx.stageDat.menuOf ω u
      have hsub : Vk.filter (fun u => R w₀ u) ⊆ U1 ∪ U2 ∪ U3 := by
        intro u hu
        rcases (Finset.mem_filter.1 hu).2 with h1 | (⟨c, hc, w, hw, htar, v, hv, c', hc', htar'⟩ |
            ⟨c, hc, i, hi, hntu, v, hv, hntv, hcv⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          refine Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_biUnion.2 ⟨c', hc', ?_⟩⟩
          rw [htar']; simp only [hw, ite_true]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hc, htar⟩
        · refine Finset.mem_union_right _ ?_
          exact Finset.mem_biUnion.2 ⟨v, hv, Finset.mem_biUnion.2 ⟨c, hcv,
            Finset.mem_biUnion.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hntv⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hntu, hc⟩⟩⟩⟩
      have hU2_le : (U2.card : ℝ) ≤ (B0.card : ℝ) * (nibbleH ctx.s.q : ℝ) * (sampDelta ctx.s.q : ℝ) := by
        have hnat : U2.card ≤ B0.card * nibbleH ctx.s.q * sampDelta ctx.s.q := by
          calc
            U2.card ≤ ∑ v ∈ B0, ((ctx.stageDat.menuOf ω v).biUnion fun c' =>
                match ctx.s.targetHead v.1 c' with
                | .inl w => if w ∈ H_near then Finset.univ.filter fun u : ctx.stageDat.V =>
                      ∃ c ∈ ctx.stageDat.menuOf ω u, ctx.s.targetHead u.1 c = .inl w
                    else ∅
                | .inr _ => ∅).card := Finset.card_biUnion_le
            _ ≤ ∑ v ∈ B0, nibbleH ctx.s.q * sampDelta ctx.s.q := by
              refine Finset.sum_le_sum fun v _ => ?_
              calc
                ((ctx.stageDat.menuOf ω v).biUnion _).card ≤ ∑ c' ∈ ctx.stageDat.menuOf ω v,
                    (match ctx.s.targetHead v.1 c' with
                    | .inl w => if w ∈ H_near then Finset.univ.filter fun u : ctx.stageDat.V =>
                          ∃ c ∈ ctx.stageDat.menuOf ω u, ctx.s.targetHead u.1 c = Sum.inl w
                        else ∅
                    | .inr _ => ∅).card := Finset.card_biUnion_le
                _ ≤ ∑ _c' ∈ ctx.stageDat.menuOf ω v, sampDelta ctx.s.q := by
                  refine Finset.sum_le_sum fun c' _ => ?_
                  cases ctx.s.targetHead v.1 c' with
                  | inr _ => simp
                  | inl w =>
                    dsimp only
                    split_ifs with hw
                    · exact hω.2.1 w hw
                    · simp
                _ = nibbleH ctx.s.q * sampDelta ctx.s.q := by
                  rw [Finset.sum_const, smul_eq_mul]
                  exact congrArg (· * sampDelta ctx.s.q) (ω v).1.1.2.2
            _ = B0.card * (nibbleH ctx.s.q * sampDelta ctx.s.q) := by rw [Finset.sum_const, smul_eq_mul]
            _ = B0.card * nibbleH ctx.s.q * sampDelta ctx.s.q := by ring
        exact_mod_cast hnat
      have hU3_le : (U3.card : ℝ) ≤ (B0.card : ℝ) * (nibbleH ctx.s.q : ℝ) *
          (Real.log (ctx.s.q : ℝ)) ^ 2 * (sampDelta ctx.s.q : ℝ) := by
        have h1 : (U3.card : ℝ) ≤ ∑ v ∈ B0, ∑ c ∈ ctx.stageDat.menuOf ω v,
            ∑ i ∈ Finset.univ.filter (fun i : Fin ctx.s.numBlocks => i ∈ I_near ∧ ctx.nontinyWeight i v.1),
              ((Finset.univ.filter fun u : ctx.stageDat.V =>
                ctx.nontinyWeight i u.1 ∧ c ∈ ctx.stageDat.menuOf ω u).card : ℝ) := by
          have hnat : U3.card ≤ ∑ v ∈ B0, ∑ c ∈ ctx.stageDat.menuOf ω v,
              ∑ i ∈ Finset.univ.filter (fun i : Fin ctx.s.numBlocks => i ∈ I_near ∧ ctx.nontinyWeight i v.1),
                (Finset.univ.filter fun u : ctx.stageDat.V =>
                  ctx.nontinyWeight i u.1 ∧ c ∈ ctx.stageDat.menuOf ω u).card :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ =>
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ => Finset.card_biUnion_le))
          exact_mod_cast hnat
        calc
          (U3.card : ℝ) ≤ ∑ v ∈ B0, ∑ c ∈ ctx.stageDat.menuOf ω v,
              ∑ _i ∈ Finset.univ.filter (fun i : Fin ctx.s.numBlocks => i ∈ I_near ∧ ctx.nontinyWeight i v.1),
                (sampDelta ctx.s.q : ℝ) := by
            refine h1.trans (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun c hc =>
              Finset.sum_le_sum fun i hi => ?_)
            have hcQ : c ∈ ctx.Qj :=
              (Finset.mem_inter.1 (Finset.mem_filter.1 (ctx.frozenLists_subset_allowed v
                ((ω v).1.1.2.1 hc))).1).2
            exact Nat.cast_le.2 (hω.2.2 i (Finset.mem_filter.1 hi).2.1 c hcQ)
          _ ≤ ∑ v ∈ B0, ∑ _c ∈ ctx.stageDat.menuOf ω v, ((Real.log (ctx.s.q : ℝ)) ^ 2 * (sampDelta ctx.s.q : ℝ)) := by
            refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun c _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            have hsubI : (Finset.univ.filter fun i : Fin ctx.s.numBlocks => i ∈ I_near ∧ ctx.nontinyWeight i v.1) ⊆
                Finset.univ.filter fun i : Fin ctx.s.numBlocks => ctx.nontinyWeight i v.1 :=
              fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.2⟩
            exact (Nat.cast_le.2 (Finset.card_le_card hsubI)).trans (ctx.nontiny_blocks_card_le v.1)
          _ = (B0.card : ℝ) * (nibbleH ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ 2 * (sampDelta ctx.s.q : ℝ) := by
            have hmc : ∀ v, ((ctx.stageDat.menuOf ω v).card : ℝ) = (nibbleH ctx.s.q : ℝ) :=
              fun v => by exact_mod_cast (ω v).1.1.2.2
            simp_rw [Finset.sum_const, nsmul_eq_mul, hmc]
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
      have htot : ((Vk.filter fun u => R w₀ u).card : ℝ) ≤
          (B0.card : ℝ) * (1 + (nibbleH ctx.s.q : ℝ) * (sampDelta ctx.s.q : ℝ) +
            (nibbleH ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ 2 * (sampDelta ctx.s.q : ℝ)) := by
        have hnat : (Vk.filter fun u => R w₀ u).card ≤ U1.card + U2.card + U3.card :=
          ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have hreal : ((Vk.filter fun u => R w₀ u).card : ℝ) ≤ (B0.card : ℝ) + (U2.card : ℝ) + (U3.card : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hfac : 1 + (nibbleH ctx.s.q : ℝ) * (sampDelta ctx.s.q : ℝ) +
          (nibbleH ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ 2 * (sampDelta ctx.s.q : ℝ) ≤
          5 * (Real.log (ctx.s.q : ℝ)) ^ 15 := by
        have hh := ctx.nibbleH_le_two_log_cube
        have h1 : (1 : ℝ) ≤ (Real.log (ctx.s.q : ℝ)) ^ 15 := one_le_pow₀ (by linarith)
        have h2 : (nibbleH ctx.s.q : ℝ) * (sampDelta ctx.s.q : ℝ) ≤ 2 * (Real.log (ctx.s.q : ℝ)) ^ 15 := by
          have ha := mul_le_mul hh hΔ_le (Nat.cast_nonneg _) (by positivity)
          have hb : (Real.log (ctx.s.q : ℝ)) ^ 13 ≤ (Real.log (ctx.s.q : ℝ)) ^ 15 :=
            pow_le_pow_right₀ (by linarith) (by omega)
          have hc : 2 * (Real.log (ctx.s.q : ℝ)) ^ 3 * (Real.log (ctx.s.q : ℝ)) ^ 10 =
              2 * (Real.log (ctx.s.q : ℝ)) ^ 13 := by ring
          linarith
        have h3 : (nibbleH ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ 2 * (sampDelta ctx.s.q : ℝ) ≤
            2 * (Real.log (ctx.s.q : ℝ)) ^ 15 := by
          have ha := mul_le_mul hh hΔ_le (Nat.cast_nonneg _) (by positivity)
          have hb := mul_le_mul_of_nonneg_right ha (sq_nonneg (Real.log (ctx.s.q : ℝ)))
          have hc : (nibbleH ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ 2 * (sampDelta ctx.s.q : ℝ) =
              (nibbleH ctx.s.q : ℝ) * (sampDelta ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ 2 := by ring
          have hd : 2 * (Real.log (ctx.s.q : ℝ)) ^ 3 * (Real.log (ctx.s.q : ℝ)) ^ 10 * (Real.log (ctx.s.q : ℝ)) ^ 2 =
              2 * (Real.log (ctx.s.q : ℝ)) ^ 15 := by ring
          linarith
        linarith
      calc
        ((Vk.filter fun u => R w₀ u).card : ℝ)
            ≤ ((2 : ℝ) ^ J * (Real.log (ctx.s.q : ℝ)) ^ (10 * J)) * (5 * (Real.log (ctx.s.q : ℝ)) ^ 15) :=
          htot.trans (mul_le_mul (hball_card w₀) hfac (by positivity) (by positivity))
        _ = M_deg := by dsimp [M_deg]; rw [pow_add]; ring
    -- Left degree `M_in`: fixed `u ∈ Vk`, count `w₀ ∈ S` with `R w₀ u` (exact symmetric bound `≤ M_deg`!).
    have hMin : ∀ u ∈ Vk, ((S.filter fun w₀ => R w₀ u).card : ℝ) ≤ M_deg := by
      intro u _
      let W1 := RelBall (ctx.sampAdjIn V_inner ω) J u
      let W2 := (ctx.stageDat.menuOf ω u).biUnion fun c =>
        match ctx.s.targetHead u.1 c with
        | .inl w => if w ∈ H_near then
              (Finset.univ.filter fun v : ctx.stageDat.V =>
                ∃ c' ∈ ctx.stageDat.menuOf ω v, ctx.s.targetHead v.1 c' = .inl w).biUnion fun v =>
                RelBall (ctx.sampAdjIn V_inner ω) J v
            else ∅
        | .inr _ => ∅
      let W3 := (ctx.stageDat.menuOf ω u).biUnion fun c =>
        (Finset.univ.filter fun i : Fin ctx.s.numBlocks => i ∈ I_near ∧ ctx.nontinyWeight i u.1).biUnion fun i =>
          (Finset.univ.filter fun v : ctx.stageDat.V =>
            ctx.nontinyWeight i v.1 ∧ c ∈ ctx.stageDat.menuOf ω v).biUnion fun v =>
            RelBall (ctx.sampAdjIn V_inner ω) J v
      have hsub : S.filter (fun w₀ => R w₀ u) ⊆ W1 ∪ W2 ∪ W3 := by
        intro w₀ hw₀
        rcases (Finset.mem_filter.1 hw₀).2 with h1 | (⟨c, hc, w, hw, htar, v, hv, c', hc', htar'⟩ |
            ⟨c, hc, i, hi, hntu, v, hv, hntv, hcv⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (relBall_symm (ctx.sampAdjIn_symm V_inner ω) J h1))
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          refine Finset.mem_biUnion.2 ⟨c, hc, ?_⟩
          rw [htar]; simp only [hw, ite_true]
          exact Finset.mem_biUnion.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, c', hc', htar'⟩,
            relBall_symm (ctx.sampAdjIn_symm V_inner ω) J hv⟩
        · refine Finset.mem_union_right _ ?_
          exact Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_biUnion.2
            ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hntu⟩, Finset.mem_biUnion.2
              ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hntv, hcv⟩,
                relBall_symm (ctx.sampAdjIn_symm V_inner ω) J hv⟩⟩⟩
      let Bcap : ℝ := (2 : ℝ) ^ J * (Real.log (ctx.s.q : ℝ)) ^ (10 * J)
      have hW1_le : (W1.card : ℝ) ≤ Bcap := hball_card u
      have hW2_le : (W2.card : ℝ) ≤ (nibbleH ctx.s.q : ℝ) * (sampDelta ctx.s.q : ℝ) * Bcap := by
        have h1 : (W2.card : ℝ) ≤ ∑ c ∈ ctx.stageDat.menuOf ω u,
            ((match ctx.s.targetHead u.1 c with
            | .inl w => if w ∈ H_near then
                  (Finset.univ.filter fun v : ctx.stageDat.V =>
                    ∃ c' ∈ ctx.stageDat.menuOf ω v, ctx.s.targetHead v.1 c' = Sum.inl w).biUnion fun v =>
                    RelBall (ctx.sampAdjIn V_inner ω) J v
                else ∅
            | .inr _ => ∅).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        calc
          (W2.card : ℝ) ≤ ∑ _c ∈ ctx.stageDat.menuOf ω u, ((sampDelta ctx.s.q : ℝ) * Bcap) := by
            refine h1.trans (Finset.sum_le_sum fun c _ => ?_)
            cases ctx.s.targetHead u.1 c with
            | inr _ => simp; positivity
            | inl w =>
              dsimp only
              split_ifs with hw
              · have hbi : (((Finset.univ.filter fun v : ctx.stageDat.V =>
                      ∃ c' ∈ ctx.stageDat.menuOf ω v, ctx.s.targetHead v.1 c' = Sum.inl w).biUnion
                        (fun v => RelBall (ctx.sampAdjIn V_inner ω) J v)).card : ℝ) ≤
                    ∑ v ∈ Finset.univ.filter (fun v : ctx.stageDat.V =>
                      ∃ c' ∈ ctx.stageDat.menuOf ω v, ctx.s.targetHead v.1 c' = Sum.inl w),
                      ((RelBall (ctx.sampAdjIn V_inner ω) J v).card : ℝ) := by
                  exact_mod_cast Finset.card_biUnion_le
                calc
                  _ ≤ ∑ _v ∈ Finset.univ.filter (fun v : ctx.stageDat.V =>
                        ∃ c' ∈ ctx.stageDat.menuOf ω v, ctx.s.targetHead v.1 c' = Sum.inl w), Bcap :=
                    hbi.trans (Finset.sum_le_sum fun v _ => hball_card v)
                  _ = ((Finset.univ.filter fun v : ctx.stageDat.V =>
                        ∃ c' ∈ ctx.stageDat.menuOf ω v, ctx.s.targetHead v.1 c' = Sum.inl w).card : ℝ) * Bcap := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ (sampDelta ctx.s.q : ℝ) * Bcap :=
                    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hω.2.1 w hw)) (by dsimp [Bcap]; positivity)
              · simp; positivity
          _ = (nibbleH ctx.s.q : ℝ) * (sampDelta ctx.s.q : ℝ) * Bcap := by
            have hmc : ((ctx.stageDat.menuOf ω u).card : ℝ) = (nibbleH ctx.s.q : ℝ) := by
              exact_mod_cast (ω u).1.1.2.2
            rw [Finset.sum_const, nsmul_eq_mul, hmc]; ring
      have hW3_le : (W3.card : ℝ) ≤
          (nibbleH ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ 2 * (sampDelta ctx.s.q : ℝ) * Bcap := by
        have h1 : (W3.card : ℝ) ≤ ∑ c ∈ ctx.stageDat.menuOf ω u,
            ∑ i ∈ Finset.univ.filter (fun i : Fin ctx.s.numBlocks => i ∈ I_near ∧ ctx.nontinyWeight i u.1),
              ∑ v ∈ Finset.univ.filter (fun v : ctx.stageDat.V =>
                ctx.nontinyWeight i v.1 ∧ c ∈ ctx.stageDat.menuOf ω v),
                ((RelBall (ctx.sampAdjIn V_inner ω) J v).card : ℝ) := by
          have hnat : W3.card ≤ ∑ c ∈ ctx.stageDat.menuOf ω u,
              ∑ i ∈ Finset.univ.filter (fun i : Fin ctx.s.numBlocks => i ∈ I_near ∧ ctx.nontinyWeight i u.1),
                ∑ v ∈ Finset.univ.filter (fun v : ctx.stageDat.V =>
                  ctx.nontinyWeight i v.1 ∧ c ∈ ctx.stageDat.menuOf ω v),
                  (RelBall (ctx.sampAdjIn V_inner ω) J v).card :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c _ =>
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => Finset.card_biUnion_le))
          exact_mod_cast hnat
        calc
          (W3.card : ℝ) ≤ ∑ c ∈ ctx.stageDat.menuOf ω u,
              ∑ _i ∈ Finset.univ.filter (fun i : Fin ctx.s.numBlocks => i ∈ I_near ∧ ctx.nontinyWeight i u.1),
                ((sampDelta ctx.s.q : ℝ) * Bcap) := by
            refine h1.trans (Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun i hi => ?_)
            have hcQ : c ∈ ctx.Qj :=
              (Finset.mem_inter.1 (Finset.mem_filter.1 (ctx.frozenLists_subset_allowed u
                ((ω u).1.1.2.1 hc))).1).2
            calc
              ∑ v ∈ Finset.univ.filter (fun v : ctx.stageDat.V =>
                  ctx.nontinyWeight i v.1 ∧ c ∈ ctx.stageDat.menuOf ω v),
                  ((RelBall (ctx.sampAdjIn V_inner ω) J v).card : ℝ)
                  ≤ ∑ _v ∈ Finset.univ.filter (fun v : ctx.stageDat.V =>
                      ctx.nontinyWeight i v.1 ∧ c ∈ ctx.stageDat.menuOf ω v), Bcap :=
                Finset.sum_le_sum fun v _ => hball_card v
              _ = ((Finset.univ.filter fun v : ctx.stageDat.V =>
                    ctx.nontinyWeight i v.1 ∧ c ∈ ctx.stageDat.menuOf ω v).card : ℝ) * Bcap := by
                rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (sampDelta ctx.s.q : ℝ) * Bcap :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hω.2.2 i (Finset.mem_filter.1 hi).2.1 c hcQ))
                  (by dsimp [Bcap]; positivity)
          _ ≤ ∑ _c ∈ ctx.stageDat.menuOf ω u,
                ((Real.log (ctx.s.q : ℝ)) ^ 2 * ((sampDelta ctx.s.q : ℝ) * Bcap)) := by
            refine Finset.sum_le_sum fun c _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by dsimp [Bcap]; positivity)
            have hsubI : (Finset.univ.filter fun i : Fin ctx.s.numBlocks => i ∈ I_near ∧ ctx.nontinyWeight i u.1) ⊆
                Finset.univ.filter fun i : Fin ctx.s.numBlocks => ctx.nontinyWeight i u.1 :=
              fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.2⟩
            exact (Nat.cast_le.2 (Finset.card_le_card hsubI)).trans (ctx.nontiny_blocks_card_le u.1)
          _ = (nibbleH ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ 2 * (sampDelta ctx.s.q : ℝ) * Bcap := by
            have hmc : (ctx.stageDat.menuOf ω u).card = nibbleH ctx.s.q := (ω u).1.1.2.2
            rw [Finset.sum_const, nsmul_eq_mul, hmc]
            ring
      have htot : ((S.filter fun w₀ => R w₀ u).card : ℝ) ≤
          Bcap * (1 + (nibbleH ctx.s.q : ℝ) * (sampDelta ctx.s.q : ℝ) +
            (nibbleH ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ 2 * (sampDelta ctx.s.q : ℝ)) := by
        have hnat : (S.filter fun w₀ => R w₀ u).card ≤ W1.card + W2.card + W3.card :=
          ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have hreal : ((S.filter fun w₀ => R w₀ u).card : ℝ) ≤ (W1.card : ℝ) + (W2.card : ℝ) + (W3.card : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hfac : 1 + (nibbleH ctx.s.q : ℝ) * (sampDelta ctx.s.q : ℝ) +
          (nibbleH ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ 2 * (sampDelta ctx.s.q : ℝ) ≤
          5 * (Real.log (ctx.s.q : ℝ)) ^ 15 := by
        have hh := ctx.nibbleH_le_two_log_cube
        have h1 : (1 : ℝ) ≤ (Real.log (ctx.s.q : ℝ)) ^ 15 := one_le_pow₀ (by linarith)
        have h2 : (nibbleH ctx.s.q : ℝ) * (sampDelta ctx.s.q : ℝ) ≤ 2 * (Real.log (ctx.s.q : ℝ)) ^ 15 := by
          have ha := mul_le_mul hh hΔ_le (Nat.cast_nonneg _) (by positivity)
          have hb : (Real.log (ctx.s.q : ℝ)) ^ 13 ≤ (Real.log (ctx.s.q : ℝ)) ^ 15 :=
            pow_le_pow_right₀ (by linarith) (by omega)
          have hc : 2 * (Real.log (ctx.s.q : ℝ)) ^ 3 * (Real.log (ctx.s.q : ℝ)) ^ 10 =
              2 * (Real.log (ctx.s.q : ℝ)) ^ 13 := by ring
          linarith
        have h3 : (nibbleH ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ 2 * (sampDelta ctx.s.q : ℝ) ≤
            2 * (Real.log (ctx.s.q : ℝ)) ^ 15 := by
          have ha := mul_le_mul hh hΔ_le (Nat.cast_nonneg _) (by positivity)
          have hb := mul_le_mul_of_nonneg_right ha (sq_nonneg (Real.log (ctx.s.q : ℝ)))
          have hc : (nibbleH ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ 2 * (sampDelta ctx.s.q : ℝ) =
              (nibbleH ctx.s.q : ℝ) * (sampDelta ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ 2 := by ring
          have hd : 2 * (Real.log (ctx.s.q : ℝ)) ^ 3 * (Real.log (ctx.s.q : ℝ)) ^ 10 * (Real.log (ctx.s.q : ℝ)) ^ 2 =
              2 * (Real.log (ctx.s.q : ℝ)) ^ 15 := by ring
          linarith
        linarith
      calc
        ((S.filter fun w₀ => R w₀ u).card : ℝ)
            ≤ Bcap * (5 * (Real.log (ctx.s.q : ℝ)) ^ 15) :=
          htot.trans (mul_le_mul_of_nonneg_left hfac (by dsimp [Bcap]; positivity))
        _ = M_deg := by dsimp [Bcap, M_deg]; rw [pow_add]; ring
    have hsum_sq : ∑ w₀ : {w₀ // w₀ ∈ S}, (Y ω - Ydel w₀ ω) ^ 2 ≤
        M_deg * M_deg * (weightCoef p * (ctx.s.q : ℝ)) := by
      have h1 : ∑ w₀ : {w₀ // w₀ ∈ S}, (Y ω - Ydel w₀ ω) ^ 2 ≤
          ∑ w₀ ∈ S, (∑ u ∈ Vk.filter (fun u => R w₀ u), wt u) ^ 2 := by
        rw [← Finset.sum_attach S (fun w₀ => (∑ u ∈ Vk.filter (fun u => R w₀ u), wt u) ^ 2)]
        refine Finset.sum_le_sum fun w₀ _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_le w₀) 2
      have hMdeg0 : 0 ≤ M_deg := by
        change 0 ≤ 5 * (2 : ℝ) ^ J * (Real.log (ctx.s.q : ℝ)) ^ (10 * J + 15)
        positivity
      refine h1.trans ?_
      have hsq := sum_sq_bipartite_le (M_out := M_deg) (M_in := M_deg)
        S Vk R wt hwt0 hwt1 (fun i hi => by convert hMout i hi)
        (fun u hu => by convert hMin u hu) hwt_sum hMdeg0 hMdeg0
      convert hsq
    have hprod_le : M_deg * M_deg * (weightCoef p * (ctx.s.q : ℝ)) ≤ A := by
      have hEq : M_deg * M_deg * (weightCoef p * (ctx.s.q : ℝ)) =
          (25 * (2 : ℝ) ^ (2 * J) * weightCoef p) * (ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ (tailKA p) := by
        change (5 * (2 : ℝ) ^ J * (Real.log (ctx.s.q : ℝ)) ^ (10 * J + 15)) *
            (5 * (2 : ℝ) ^ J * (Real.log (ctx.s.q : ℝ)) ^ (10 * J + 15)) * _ =
            _ * (ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ (20 * J + 30)
        rw [show 20 * J + 30 = (10 * J + 15) + (10 * J + 15) by omega,
          show 2 * J = J + J by omega, pow_add (2 : ℝ) J J,
          pow_add (Real.log (ctx.s.q : ℝ)) (10 * J + 15) (10 * J + 15)]
        ring
      rw [hEq]
      have hpow : (2 : ℝ) ^ (2 * J) ≤ (2 : ℝ) ^ (2 * J + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hcoef : 25 * (2 : ℝ) ^ (2 * J) * weightCoef p ≤ 36 * (2 : ℝ) ^ (2 * J + 3) * weightCoef p + 10 := by
        have hscale := mul_le_mul_of_nonneg_right hpow (weightCoef_pos p).le
        have hpos := mul_nonneg (show 0 ≤ (2 : ℝ) ^ (2 * J + 3) by positivity) (weightCoef_pos p).le
        linarith only [hscale, hpos]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hq_pos.le) (by positivity)
    exact hsum_sq.trans hprod_le
  have ht_pos : 0 < (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) := lt_of_lt_of_le (by norm_num) ht.hq_div_log_ge1
  have hconc_res := hConcAt ctx.stageDat.vertexDist S Y Ydel G hYdep hGdep hYdel_dep hYdel_ind hA0 hM0 ht_pos hGA hdet
  exact hconc_res.trans (conc_tail_le_inv_pow hCp ht hA0 hM0 (FinDist.probOf_nonneg _ _) le_rfl le_rfl hpGc)

/-! ### 4. Tail Bound #3: Small-Cut Tiny-Weight Cap (`ExpJointTailStmt.1`) -/

open Classical in
/-- Small-cut tiny-weight sum tail: `Pr(∑_{tiny} w_i(u) 1_{nibbleColor u = some c} > b) ≤ 1 / q^(tailExp p)`. -/
theorem prob_bad_small_tiny_le (hexp : ExpJointTailStmt) {Cp : ℝ}
    (ht : TailLargeD p Cp ctx.s.d ctx.s.q)
    (i : Fin ctx.s.numBlocks) (hi : ctx.s.cutRatio i < TCC4Params.κ)
    (c : Fin (p.mainN ctx.s.q)) :
    ctx.stageDist.probOf
        {z : ctx.StageSample | TCC4Params.b <
          ∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V =>
              ctx.stageDat.nibbleColor (ctx.nibOf z) u = some c ∧
                ctx.s.blockWeight i (.inl u.1) ≤ ((Real.log (ctx.s.q : ℝ)) ^ 2)⁻¹),
            ctx.s.blockWeight i (.inl u.1)} ≤
      1 / (ctx.s.q : ℝ) ^ (tailExp p) := by
  have hsub_nib :
      {z : ctx.StageSample | TCC4Params.b <
        ∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V =>
            ctx.stageDat.nibbleColor (ctx.nibOf z) u = some c ∧
              ctx.s.blockWeight i (.inl u.1) ≤ ((Real.log (ctx.s.q : ℝ)) ^ 2)⁻¹),
          ctx.s.blockWeight i (.inl u.1)} =
      {z : ctx.StageSample | ctx.nibOf z ∈
        {ω | TCC4Params.b <
          ∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V =>
              ctx.stageDat.nibbleColor ω u = some c ∧
                ctx.s.blockWeight i (.inl u.1) ≤ ((Real.log (ctx.s.q : ℝ)) ^ 2)⁻¹),
            ctx.s.blockWeight i (.inl u.1)}} := rfl
  rw [hsub_nib, ctx.stageDist_probOf_nibble]
  have hlog_pos : 0 < Real.log (ctx.s.q : ℝ) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans ht.hlog_ge)
  have hq_pos : (0 : ℝ) < (ctx.s.q : ℝ) := by exact_mod_cast (by have := ht.hstage.hq_ge3; omega : 0 < ctx.s.q)
  let S : Finset ctx.stageDat.V := Finset.univ.filter fun u : ctx.stageDat.V =>
    ctx.s.blockWeight i (.inl u.1) ≤ ((Real.log (ctx.s.q : ℝ)) ^ 2)⁻¹
  let E : ctx.stageDat.V → Set (∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) :=
    fun u => {ω | ctx.stageDat.nibbleColor ω u = some c}
  let w : ctx.stageDat.V → ℝ := fun u => ctx.s.blockWeight i (.inl u.1)
  have hEq_ev :
      {ω | TCC4Params.b <
        ∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V =>
            ctx.stageDat.nibbleColor ω u = some c ∧
              ctx.s.blockWeight i (.inl u.1) ≤ ((Real.log (ctx.s.q : ℝ)) ^ 2)⁻¹),
          ctx.s.blockWeight i (.inl u.1)} =
      Set.univ ∩ {ω | TCC4Params.b < ∑ u ∈ S, if ω ∈ E u then w u else 0} := by
    ext ω; simp only [Set.univ_inter, Set.mem_ofPred_eq]
    have hsum : (∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V =>
          ctx.stageDat.nibbleColor ω u = some c ∧
            ctx.s.blockWeight i (.inl u.1) ≤ ((Real.log (ctx.s.q : ℝ)) ^ 2)⁻¹),
          ctx.s.blockWeight i (.inl u.1)) =
        ∑ u ∈ S, if ω ∈ E u then w u else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext u; simp [S, E, and_comm]
    rw [hsum]
  rw [hEq_ev]
  have hb_pos : (0 : ℝ) < TCC4Params.b := by unfold TCC4Params.b; norm_num
  by_cases hsum0 : ∑ u ∈ S, w u = 0
  · have hw0 : ∀ u ∈ S, w u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ => ctx.s.hweight_nonneg i _).1 hsum0
    have hempty : Set.univ ∩ {ω | TCC4Params.b < ∑ u ∈ S, if ω ∈ E u then w u else 0} = ∅ := by
      ext ω; simp only [Set.univ_inter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have h0 : (∑ u ∈ S, if ω ∈ E u then w u else 0) = 0 :=
        Finset.sum_eq_zero fun u hu => by split_ifs <;> [exact hw0 u hu; rfl]
      linarith
    rw [hempty, FinDist.probOf_empty]; positivity
  · have hsum_pos : 0 < ∑ u ∈ S, w u :=
      lt_of_le_of_ne (Finset.sum_nonneg fun u _ => ctx.s.hweight_nonneg i _) (Ne.symm hsum0)
    have hm_pos : (0 : ℝ) < (ctx.mj : ℝ) := Nat.cast_pos.2 ctx.mj_pos
    have hh_pos : (0 : ℝ) < (p.hstar : ℝ) := Nat.cast_pos.2 p.hstar_pos
    let β : ℝ := (p.hstar : ℝ) / (ctx.mj : ℝ)
    have hβ_pos : 0 < β := div_pos hh_pos hm_pos
    let x : ℝ := ((Real.log (ctx.s.q : ℝ)) ^ 2)⁻¹
    have hx_pos : 0 < x := by dsimp [x]; positivity
    let mean : ℝ := β * ∑ u ∈ S, w u
    have hmean_pos : 0 < mean := mul_pos hβ_pos hsum_pos
    have hsumS_le : ∑ u ∈ S, w u ≤ (101 : ℝ) / 100 * p.Dstar * p.K * (ctx.mj : ℝ) := by
      have hsub_st : S.image (fun u : ctx.stageDat.V => u.1) ⊆
          Finset.univ.filter (fun u : {v : Fin ctx.s.N // v ∈ ctx.s.S} => ctx.st.ordStage u = ctx.jFin) := by
        intro u hu; rcases Finset.mem_image.1 hu with ⟨u', _, rfl⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 u'.2).2⟩
      have hstage := ctx.st.hblock_stage_weight i ctx.jFin
      have hnotκ : ¬ (TCC4Params.κ ≤ ctx.s.cutRatio i) := not_le.2 hi
      simp only [hnotκ, ite_false] at hstage
      calc
        ∑ u ∈ S, w u = ∑ u ∈ S.image (fun u : ctx.stageDat.V => u.1), ctx.s.blockWeight i (.inl u) :=
          (Finset.sum_image (g := fun u : ctx.stageDat.V => u.1)
            (f := fun u => ctx.s.blockWeight i (.inl u)) (fun _ _ _ _ h => Subtype.ext h)).symm
        _ ≤ (101 : ℝ) / 100 * p.Dstar * p.K * (ctx.mj : ℝ) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_st fun _ _ _ => ctx.s.hweight_nonneg i _).trans hstage
    have hmean_le : mean ≤ (101 : ℝ) / 100 * p.Dstar * p.K * (p.hstar : ℝ) := by
      dsimp only [mean, β]
      calc
        (p.hstar : ℝ) / (ctx.mj : ℝ) * ∑ u ∈ S, w u
            ≤ (p.hstar : ℝ) / (ctx.mj : ℝ) * ((101 : ℝ) / 100 * p.Dstar * p.K * (ctx.mj : ℝ)) :=
          mul_le_mul_of_nonneg_left hsumS_le hβ_pos.le
        _ = (101 : ℝ) / 100 * p.Dstar * p.K * (p.hstar : ℝ) := by field_simp [hm_pos.ne']
    have henv := (prefix_envelope_bounds p).2
    have hratio_lt : Real.exp 1 * mean / TCC4Params.b < (1 : ℝ) / 2 := by
      rw [div_lt_iff₀ hb_pos]
      have h1 := mul_le_mul_of_nonneg_left hmean_le (Real.exp_pos 1).le
      linarith
    have hmean_lt : mean < TCC4Params.b := by
      have he1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
      have h1 : Real.exp 1 * mean < (1 : ℝ) / 2 * TCC4Params.b := (div_lt_iff₀ hb_pos).1 hratio_lt
      nlinarith
    have hjoint : ∀ T : Finset ctx.stageDat.V, T ⊆ S →
        ctx.stageDat.nibbleDist.probOf (Set.univ ∩ ⋂ u ∈ T, E u) ≤
          β ^ T.card * (if (Set.univ : Set (∀ u : ctx.stageDat.V, ctx.stageDat.VInput u)) = Set.univ then 1 else β) := by
      intro T _
      simp only [Set.univ_inter, ite_true, mul_one]
      have hEq : (⋂ u ∈ T, E u) = {ω | ∀ u ∈ T, ctx.stageDat.nibbleColor ω u = some c} := by
        ext ω; simp [E]
      rw [hEq]
      have hlog_nn : 0 ≤ Real.log (2 / p.α) / (ctx.Lj : ℝ) := by
        have hα0 := p.α_pos
        have : 0 ≤ Real.log (2 / p.α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith [α_lt_half p])
        positivity
      exact (ctx.stageDat.nibble_joint_bound T (fun _ => c)).trans
        (pow_le_pow_left₀ hlog_nn ctx.log_two_div_α_div_Lj_le T.card)
    have htail := hexp.1 ctx.stageDat.nibbleDist S Set.univ E w β x TCC4Params.b
      hβ_pos hx_pos hb_pos (fun u hu => ⟨ctx.s.hweight_nonneg i _, (Finset.mem_filter.1 hu).2⟩)
      hjoint hmean_lt hmean_pos
    simp only [ite_true, one_mul] at htail
    have htail' : ctx.stageDat.nibbleDist.probOf (Set.univ ∩ {ω | TCC4Params.b < ∑ u ∈ S, if ω ∈ E u then w u else 0}) ≤
        (Real.exp 1 * mean / TCC4Params.b) ^ (TCC4Params.b / x) := by
      convert htail using 2
      ext ω; simp only [Set.univ_inter, Set.mem_ofPred_eq]
      have hsum_eq : (∑ u ∈ S, if ω ∈ E u then w u else 0) =
          (∑ x ∈ S, @ite ℝ (ω ∈ E x) (Classical.propDecidable (ω ∈ E x)) (w x) 0) :=
        Finset.sum_congr rfl fun u _ => by by_cases h : ω ∈ E u <;> simp [h]
      rw [hsum_eq]
    have hhalf_le_exp : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have he_lt4 : Real.exp 1 < 4 := by linarith [exp_1_lt_272]
      have hehalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rw [Real.exp_neg, ← one_div (Real.exp (1 / 2 : ℝ))]
      exact one_div_le_one_div_of_le (Real.exp_pos _) hehalf
    have hbx : TCC4Params.b / x = TCC4Params.b * (Real.log (ctx.s.q : ℝ)) ^ 2 := by
      dsimp [x]; rw [div_inv_eq_mul]
    have hrpow : (Real.exp 1 * mean / TCC4Params.b) ^ (TCC4Params.b / x) ≤
        Real.exp (- (TCC4Params.b / 2) * (Real.log (ctx.s.q : ℝ)) ^ 2) := by
      have h1 : (Real.exp 1 * mean / TCC4Params.b) ^ (TCC4Params.b / x) ≤
          (Real.exp (-(1 / 2 : ℝ))) ^ (TCC4Params.b / x) :=
        Real.rpow_le_rpow (by positivity) (hratio_lt.le.trans hhalf_le_exp) (by positivity)
      refine h1.trans_eq ?_
      rw [← Real.exp_mul, hbx]
      congr 1; ring
    have hinv : Real.exp (- (TCC4Params.b / 2) * (Real.log (ctx.s.q : ℝ)) ^ 2) ≤
        1 / (ctx.s.q : ℝ) ^ (tailExp p) := by
      rw [le_div_iff₀ (pow_pos hq_pos _), mul_comm]
      exact ht.htiny_exp_le
    exact htail'.trans (hrpow.trans hinv)

/-! ### 5. Tail Bound #4: Large-Cut Prospective Column Mass (`hlarge_col_mass`) -/

open Classical in
/-- Large-cut prospective menu column mass tail: `≤ 1 / q^(tailExp p)`. -/
theorem prob_bad_large_col_le {Cp : ℝ} (ht : TailLargeD p Cp ctx.s.d ctx.s.q)
    (i : Fin ctx.s.numBlocks) (hi : TCC4Params.κ ≤ ctx.s.cutRatio i)
    (c : Fin (p.mainN ctx.s.q)) :
    ctx.stageDist.probOf
        {z : ctx.StageSample | (Real.log (ctx.s.q : ℝ)) ^ 10 <
          ∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V => c ∈ ctx.stageDat.menuOf (ctx.nibOf z) u),
            ctx.s.blockWeight i (.inl u.1)} ≤
      1 / (ctx.s.q : ℝ) ^ (tailExp p) := by
  have hsub_nib :
      {z : ctx.StageSample | (Real.log (ctx.s.q : ℝ)) ^ 10 <
        ∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V => c ∈ ctx.stageDat.menuOf (ctx.nibOf z) u),
          ctx.s.blockWeight i (.inl u.1)} =
      {z : ctx.StageSample | ctx.nibOf z ∈
        {ω | (Real.log (ctx.s.q : ℝ)) ^ 10 <
          ∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V => c ∈ ctx.stageDat.menuOf ω u),
            ctx.s.blockWeight i (.inl u.1)}} := rfl
  rw [hsub_nib, ctx.stageDist_probOf_nibble]
  have hq_pos : (0 : ℝ) < (ctx.s.q : ℝ) := by exact_mod_cast (by have := ht.hstage.hq_ge3; omega : 0 < ctx.s.q)
  have hlog5 : (5 : ℝ) ≤ Real.log (ctx.s.q : ℝ) := (le_max_left _ _).trans ht.hlog_ge
  have hexp_le : Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) ≤ Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 2) :=
    Real.exp_le_exp.2 (by linarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log (ctx.s.q : ℝ)) (by omega : 2 ≤ 10)])
  have hinv : Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 2) ≤ 1 / (ctx.s.q : ℝ) ^ (tailExp p) := by
    rw [le_div_iff₀ (pow_pos hq_pos _), mul_comm]
    exact ht.hlarge_col_exp_le
  exact (ctx.prob_badProspLargeCol_le i hi c ht.hlog_ge).trans (hexp_le.trans hinv)

/-! ### 6. Tail Bound #5: Large-Cut Product Increment `prodInc i` (`hlarge_prod`) -/

open Classical in
/-- Deleted `prodInc i` using `nibbleColorDel w₀`. -/
def prodIncDel (i : Fin ctx.s.numBlocks) (w₀ : ctx.stageDat.V)
    (ω : ∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) : ℝ :=
  (∑ u : ctx.stageDat.V,
    ∑ v ∈ Finset.univ.filter (fun v : ctx.stageDat.V =>
        v ≠ u ∧ ∃ c, ctx.stageDat.nibbleColorDel w₀ ω u = some c ∧
          ctx.stageDat.nibbleColorDel w₀ ω v = some c),
      ctx.s.blockWeight i (.inl u.1) * ctx.s.blockWeight i (.inl v.1)) +
  2 * (∑ u : ctx.stageDat.V,
    ∑ v ∈ Finset.univ.filter (fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
        ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧ ctx.stageDat.nibbleColorDel w₀ ω u = some c),
      ctx.s.blockWeight i (.inl u.1) * ctx.s.blockWeight i (.inl v))

open Classical in
/-- Concentration tail for `prodInc i` on any nonempty large-cut block `i`: `≤ 1 / q^(tailExp p)`. -/
theorem prob_bad_large_prod_le {Cp : ℝ} (hCp : 0 < Cp)
    (hConcAt : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        {α : ι → Type} [∀ i, Fintype (α i)]
        (ν : ∀ i, FinDist (α i))
        (S : Finset ι)
        (Y : (∀ i, α i) → ℝ)
        (Ydel : {i // i ∈ S} → (∀ i, α i) → ℝ)
        (G : Set (∀ i, α i))
        {A M t : ℝ},
        ProbTools.DependsOn Y S →
        EventDependsOn G S →
        (∀ i : {i // i ∈ S}, ProbTools.DependsOn (Ydel i) S) →
        (∀ (i : {i // i ∈ S}) (ω₁ ω₂ : ∀ j, α j),
          (∀ j ∈ S, j ≠ i.1 → ω₁ j = ω₂ j) → Ydel i ω₁ = Ydel i ω₂) →
        0 ≤ A → 0 ≤ M → 0 < t →
        (∀ ω ∈ G, ∑ i : {i // i ∈ S}, (Y ω - Ydel i ω) ^ 2 ≤ A) →
        (∀ ω, ∑ i : {i // i ∈ S}, (Y ω - Ydel i ω) ^ 2 ≤ M) →
        (prodDist ν).probOf {ω | t < |Y ω - (prodDist ν).expect Y|} ≤
          Cp * (A ^ (2 ^ concMom p) + M ^ (2 ^ concMom p) * (prodDist ν).probOf Gᶜ) /
            t ^ (2 ^ (concMom p + 1)))
    (ht : TailLargeD p Cp ctx.s.d ctx.s.q)
    (i : Fin ctx.s.numBlocks) (hi : TCC4Params.κ ≤ ctx.s.cutRatio i)
    {rep : Fin ctx.s.N} (hrep : rep ∈ ctx.s.blockVerts i) :
    ctx.stageDist.probOf
        {z : ctx.StageSample |
          ctx.stageDat.nibbleDist.expect (ctx.prodInc i) + (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) <
            ctx.prodInc i (ctx.nibOf z)} ≤
      1 / (ctx.s.q : ℝ) ^ (tailExp p) := by
  let J : ℕ := nibbleJ p
  let anchor : LocalNode ctx.s := .inl rep
  let S : Finset ctx.stageDat.V := ctx.localNibbleBall anchor (J + 3)
  let V_inner : Finset ctx.stageDat.V := ctx.localNibbleBall anchor (J + 2)
  let Y : (∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) → ℝ := ctx.prodInc i
  let Ydel : {w₀ // w₀ ∈ S} → (∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) → ℝ :=
    fun w₀ ω => ctx.prodIncDel i w₀.1 ω
  have hsub_dev :
      {z : ctx.StageSample |
        ctx.stageDat.nibbleDist.expect Y + (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) < Y (ctx.nibOf z)} ⊆
      {z : ctx.StageSample | ctx.nibOf z ∈
        {ω | (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) < |Y ω - ctx.stageDat.nibbleDist.expect Y|}} := by
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  refine (ctx.stageDist.probOf_mono hsub_dev).trans ?_
  rw [ctx.stageDist_probOf_nibble]
  let G : Set (∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) :=
    {ω | (∀ v ∈ V_inner, (Finset.univ.filter fun u : ctx.stageDat.V =>
            ctx.stageDat.sampAdj ω v u).card ≤ sampDelta ctx.s.q) ∧
         (∀ c ∈ ctx.Qj, (∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V => c ∈ ctx.stageDat.menuOf ω u),
            ctx.s.blockWeight i (.inl u.1)) ≤ (Real.log (ctx.s.q : ℝ)) ^ 10)}
  -- Helper: any `u` with `w_i(u) > 0` lies at dist `≤ 2` from `anchor`.
  have hpos_dist : ∀ u : ctx.stageDat.V, 0 < ctx.s.blockWeight i (.inl u.1) →
      (Sum.inl u.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 2 anchor :=
    fun u hpos => ctx.blockWeight_pos_dist_le_two hrep hpos
  -- Support check for `Y`.
  have hYdep : ProbTools.DependsOn Y S := by
    intro ω₁ ω₂ hω
    have hcol_pos : ∀ u : ctx.stageDat.V, 0 < ctx.s.blockWeight i (.inl u.1) →
        ctx.stageDat.nibbleColor ω₁ u = ctx.stageDat.nibbleColor ω₂ u := by
      intro u hpos
      refine ctx.nibbleColor_dependsOn_localNibbleBall u ω₁ ω₂ fun v hv => hω v ?_
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      exact relBall_mono (LocalAdj ctx.s) (by omega) _
        (relBall_trans (R := LocalAdj ctx.s) (hpos_dist u hpos) (Finset.mem_filter.1 hv).2)
    dsimp only [Y]; unfold prodInc
    congr 1
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : ctx.s.blockWeight i (.inl u.1) = 0
      · simp [hu]
      · have hu_pos : 0 < ctx.s.blockWeight i (.inl u.1) :=
          lt_of_le_of_ne (ctx.s.hweight_nonneg i _) (Ne.symm hu)
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : ctx.s.blockWeight i (.inl v.1) = 0
        · simp [hv]
        · have hv_pos : 0 < ctx.s.blockWeight i (.inl v.1) :=
            lt_of_le_of_ne (ctx.s.hweight_nonneg i _) (Ne.symm hv)
          rw [hcol_pos u hu_pos, hcol_pos v hv_pos]
    · congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : ctx.s.blockWeight i (.inl u.1) = 0
      · simp [hu]
      · have hu_pos : 0 < ctx.s.blockWeight i (.inl u.1) :=
          lt_of_le_of_ne (ctx.s.hweight_nonneg i _) (Ne.symm hu)
        rw [hcol_pos u hu_pos]
  -- Support check for `G`.
  have hGdep : EventDependsOn G S := by
    intro ω₁ ω₂ hω
    have hmenu_eq : ∀ v : ctx.stageDat.V, (Sum.inl v.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) (J + 3) anchor →
        ctx.stageDat.menuOf ω₁ v = ctx.stageDat.menuOf ω₂ v := by
      intro v hv
      have heq := hω v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
      unfold FrozenListData.menuOf; rw [heq]
    have h1 :
        (∀ v ∈ V_inner, (Finset.univ.filter fun u : ctx.stageDat.V =>
          ctx.stageDat.sampAdj ω₁ v u).card ≤ sampDelta ctx.s.q) ↔
        (∀ v ∈ V_inner, (Finset.univ.filter fun u : ctx.stageDat.V =>
          ctx.stageDat.sampAdj ω₂ v u).card ≤ sampDelta ctx.s.q) := by
      refine forall₂_congr fun v hv => ?_
      have hv_ball := (Finset.mem_filter.1 hv).2
      have hmv := hmenu_eq v (relBall_mono (LocalAdj ctx.s) (by omega) _ hv_ball)
      have hc : (Finset.univ.filter fun u : ctx.stageDat.V => ctx.stageDat.sampAdj ω₁ v u).card =
          (Finset.univ.filter fun u : ctx.stageDat.V => ctx.stageDat.sampAdj ω₂ v u).card := by
        apply congrArg Finset.card; ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold FrozenListData.sampAdj
        refine and_congr_right fun huv => ?_
        have hu_ball : (Sum.inl u.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) (J + 3) anchor :=
          relBall_step (R := LocalAdj ctx.s) hv_ball (Or.inr (Or.inl ⟨v.1.2, u.1.2, huv⟩))
        rw [hmv, hmenu_eq u hu_ball]
      rw [hc]
    have h2 :
        (∀ c ∈ ctx.Qj, (∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V => c ∈ ctx.stageDat.menuOf ω₁ u),
          ctx.s.blockWeight i (.inl u.1)) ≤ (Real.log (ctx.s.q : ℝ)) ^ 10) ↔
        (∀ c ∈ ctx.Qj, (∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V => c ∈ ctx.stageDat.menuOf ω₂ u),
          ctx.s.blockWeight i (.inl u.1)) ≤ (Real.log (ctx.s.q : ℝ)) ^ 10) := by
      refine forall₂_congr fun c _ => ?_
      have hs : (∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V => c ∈ ctx.stageDat.menuOf ω₁ u),
            ctx.s.blockWeight i (.inl u.1)) =
          (∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V => c ∈ ctx.stageDat.menuOf ω₂ u),
            ctx.s.blockWeight i (.inl u.1)) := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : ctx.s.blockWeight i (.inl u.1) = 0
        · simp [hu]
        · have hu_pos : 0 < ctx.s.blockWeight i (.inl u.1) :=
            lt_of_le_of_ne (ctx.s.hweight_nonneg i _) (Ne.symm hu)
          rw [hmenu_eq u (relBall_mono (LocalAdj ctx.s) (by omega) _ (hpos_dist u hu_pos))]
      rw [hs]
    exact and_congr h1 h2
  -- Coordinate independence of `Ydel w₀` on `S \ {w₀}`.
  have hYdel_ind : ∀ (w₀ : {w₀ // w₀ ∈ S}) (ω₁ ω₂ : ∀ u : ctx.stageDat.V, ctx.stageDat.VInput u),
      (∀ v ∈ S, v ≠ w₀.1 → ω₁ v = ω₂ v) → Ydel w₀ ω₁ = Ydel w₀ ω₂ := by
    intro w₀ ω₁ ω₂ hω
    have hcol_pos : ∀ u : ctx.stageDat.V, 0 < ctx.s.blockWeight i (.inl u.1) →
        ctx.stageDat.nibbleColorDel w₀.1 ω₁ u = ctx.stageDat.nibbleColorDel w₀.1 ω₂ u := by
      intro u hpos
      refine ctx.nibbleColorDel_dependsOn_erase w₀.1 u S ?_ ω₁ ω₂ hω
      intro v hv
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      exact relBall_mono (LocalAdj ctx.s) (by omega) _
        (relBall_trans (R := LocalAdj ctx.s) (hpos_dist u hpos) (ctx.relBall_G0_to_LocalAdj J hv))
    dsimp only [Ydel]; unfold prodIncDel
    congr 1
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : ctx.s.blockWeight i (.inl u.1) = 0
      · simp [hu]
      · have hu_pos : 0 < ctx.s.blockWeight i (.inl u.1) :=
          lt_of_le_of_ne (ctx.s.hweight_nonneg i _) (Ne.symm hu)
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : ctx.s.blockWeight i (.inl v.1) = 0
        · simp [hv]
        · have hv_pos : 0 < ctx.s.blockWeight i (.inl v.1) :=
            lt_of_le_of_ne (ctx.s.hweight_nonneg i _) (Ne.symm hv)
          rw [hcol_pos u hu_pos, hcol_pos v hv_pos]
    · congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : ctx.s.blockWeight i (.inl u.1) = 0
      · simp [hu]
      · have hu_pos : 0 < ctx.s.blockWeight i (.inl u.1) :=
          lt_of_le_of_ne (ctx.s.hweight_nonneg i _) (Ne.symm hu)
        rw [hcol_pos u hu_pos]
  have hYdel_dep : ∀ w₀ : {w₀ // w₀ ∈ S}, ProbTools.DependsOn (Ydel w₀) S :=
    fun w₀ ω₁ ω₂ hω => hYdel_ind w₀ ω₁ ω₂ fun v hv _ => hω v hv
  -- Bound `Pr(Gᶜ)`.
  have hlog5 : (5 : ℝ) ≤ Real.log (ctx.s.q : ℝ) := (le_max_left _ _).trans ht.hlog_ge
  have hq_pos : (0 : ℝ) < (ctx.s.q : ℝ) := by exact_mod_cast (by have := ht.hstage.hq_ge3; omega : 0 < ctx.s.q)
  have hq_ge1 : (1 : ℝ) ≤ (ctx.s.q : ℝ) := by exact_mod_cast (by have := ht.hstage.hq_ge3; omega : 1 ≤ ctx.s.q)
  have hpGc : ctx.stageDat.nibbleDist.probOf Gᶜ ≤
      tailCG p * (ctx.s.q : ℝ) ^ (tailKG p) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by
    let E1 := ⋃ v ∈ V_inner, {ω | sampDelta ctx.s.q <
      (Finset.univ.filter fun u : ctx.stageDat.V => ctx.stageDat.sampAdj ω v u).card}
    let E2 := ⋃ c ∈ ctx.Qj, {ω | (Real.log (ctx.s.q : ℝ)) ^ 10 <
      ∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V => c ∈ ctx.stageDat.menuOf ω u),
        ctx.s.blockWeight i (.inl u.1)}
    have hsub : Gᶜ ⊆ E1 ∪ E2 := by
      intro ω hω
      simp only [Set.mem_compl_iff, G, Set.mem_ofPred_eq, not_and_or, not_forall, not_le] at hω
      rcases hω with ⟨v, hv, hgt⟩ | ⟨c, hc, hgt⟩
      · exact Or.inl (Set.mem_biUnion hv hgt)
      · exact Or.inr (Set.mem_biUnion hc hgt)
    have hP1 : ctx.stageDat.nibbleDist.probOf E1 ≤ (V_inner.card : ℝ) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by
      calc
        ctx.stageDat.nibbleDist.probOf E1 ≤ ∑ v ∈ V_inner, ctx.stageDat.nibbleDist.probOf _ :=
          ctx.stageDat.nibbleDist.probOf_biUnion_le _ _
        _ ≤ ∑ _v ∈ V_inner, Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) :=
          Finset.sum_le_sum fun v _ => ctx.prob_badSampDeg_le v hlog5
        _ = (V_inner.card : ℝ) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hP2 : ctx.stageDat.nibbleDist.probOf E2 ≤ (ctx.Qj.card : ℝ) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by
      calc
        ctx.stageDat.nibbleDist.probOf E2 ≤ ∑ c ∈ ctx.Qj, ctx.stageDat.nibbleDist.probOf _ :=
          ctx.stageDat.nibbleDist.probOf_biUnion_le _ _
        _ ≤ ∑ _c ∈ ctx.Qj, Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) :=
          Finset.sum_le_sum fun c _ => ctx.prob_badProspLargeCol_le i hi c ht.hlog_ge
        _ = (ctx.Qj.card : ℝ) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hD1 : (1 : ℝ) ≤ (degCoef p : ℝ) := by exact_mod_cast degCoef_pos p
    have hV_le : (V_inner.card : ℝ) ≤ (degCoef p : ℝ) ^ (J + 2) * (ctx.s.q : ℝ) ^ (J + 2) := by
      have h1 : V_inner.card ≤ (degCoef p * ctx.s.q) ^ (J + 2) :=
        (ctx.localNibbleBall_card_le anchor (J + 2)).trans (Nat.pow_le_pow_left (localMaxDeg_add_one_le ctx.s) _)
      have h2 : (V_inner.card : ℝ) ≤ ((degCoef p * ctx.s.q : ℕ) : ℝ) ^ (J + 2) := by exact_mod_cast h1
      rwa [Nat.cast_mul, mul_pow] at h2
    have hQ_le : (ctx.Qj.card : ℝ) ≤ (ctx.s.q : ℝ) := by exact_mod_cast binSize_le_q p ctx.s.q ctx.jFin
    have hsum_cards : (V_inner.card : ℝ) + (ctx.Qj.card : ℝ) ≤ tailCG p * (ctx.s.q : ℝ) ^ (tailKG p) := by
      have hpowD : (degCoef p : ℝ) ^ (J + 2) ≤ (degCoef p : ℝ) ^ (J + 5) := pow_le_pow_right₀ hD1 (by omega)
      have hpowq : (ctx.s.q : ℝ) ^ (J + 2) ≤ (ctx.s.q : ℝ) ^ (tailKG p) :=
        pow_le_pow_right₀ hq_ge1 (by unfold tailKG; omega)
      have hpowq1 : (ctx.s.q : ℝ) ≤ (ctx.s.q : ℝ) ^ (tailKG p) := by
        simpa using pow_le_pow_right₀ hq_ge1 (show 1 ≤ tailKG p by unfold tailKG; omega)
      have h1 := hV_le.trans (mul_le_mul hpowD hpowq (by positivity) (by positivity))
      unfold tailCG
      have hqK_nn : 0 ≤ (ctx.s.q : ℝ) ^ (tailKG p) := by positivity
      have hD5_nn : 0 ≤ (degCoef p : ℝ) ^ (J + 5) := by positivity
      nlinarith
    calc
      ctx.stageDat.nibbleDist.probOf Gᶜ
          ≤ ctx.stageDat.nibbleDist.probOf E1 + ctx.stageDat.nibbleDist.probOf E2 :=
        (ctx.stageDat.nibbleDist.probOf_mono hsub).trans (ctx.stageDat.nibbleDist.probOf_union_le _ _)
      _ ≤ ((V_inner.card : ℝ) + (ctx.Qj.card : ℝ)) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by linarith
      _ ≤ tailCG p * (ctx.s.q : ℝ) ^ (tailKG p) * Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) :=
        mul_le_mul_of_nonneg_right hsum_cards (Real.exp_pos _).le
  -- Bound total block weight `∑_{u : V_j} w_i(u) ≤ weightCoef p * q` and `∑_{u : S} w_i(u) ≤ weightCoef p * q`.
  have hsum_all_S : ∑ u : {x : Fin ctx.s.N // x ∈ ctx.s.S}, ctx.s.blockWeight i (.inl u) ≤
      weightCoef p * (ctx.s.q : ℝ) := by
    have h1 : ∑ u : {x : Fin ctx.s.N // x ∈ ctx.s.S}, ctx.s.blockWeight i (.inl u) ≤
        ∑ x : ctx.s.Site, ctx.s.blockWeight i x := by
      rw [Fintype.sum_sum_type]
      linarith [Finset.sum_nonneg fun e (_ : e ∈ Finset.univ) => ctx.s.hweight_nonneg i (.inr e)]
    have h2 : ∑ x : ctx.s.Site, ctx.s.blockWeight i x ≤ ctx.s.cutRatio i * (ctx.s.q : ℝ) :=
      ctx.s.hweight_sum_sites i
    have h3 : ctx.s.cutRatio i ≤ weightCoef p :=
      (ctx.s.hcut_le i).trans (le_trans (by linarith) (le_max_right (p.D_e + 2) (p.K + 2)))
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right h3 hq_pos.le)
  have hsum_Vj : ∑ u : ctx.stageDat.V, ctx.s.blockWeight i (.inl u.1) ≤ weightCoef p * (ctx.s.q : ℝ) := by
    calc
      ∑ u : ctx.stageDat.V, ctx.s.blockWeight i (.inl u.1)
          = ∑ u ∈ (Finset.univ : Finset ctx.stageDat.V).image (fun u : ctx.stageDat.V => u.1),
              ctx.s.blockWeight i (.inl u) :=
        (Finset.sum_image (g := fun u : ctx.stageDat.V => u.1)
          (f := fun u => ctx.s.blockWeight i (.inl u)) (fun _ _ _ _ h => Subtype.ext h)).symm
      _ ≤ ∑ u : {x : Fin ctx.s.N // x ∈ ctx.s.S}, ctx.s.blockWeight i (.inl u) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => ctx.s.hweight_nonneg i _
      _ ≤ weightCoef p * (ctx.s.q : ℝ) := hsum_all_S
  -- Deterministic worst-case variance `M ≤ tailCM p * q^(tailKM p)`.
  let M : ℝ := tailCM p * (ctx.s.q : ℝ) ^ (tailKM p)
  have hM0 : 0 ≤ M := by dsimp [M]; unfold tailCM; have := weightCoef_pos p; positivity
  have hdet : ∀ ω, ∑ w₀ : {w₀ // w₀ ∈ S}, (Y ω - Ydel w₀ ω) ^ 2 ≤ M := by
    intro ω
    have hval_le : ∀ f : ctx.stageDat.V → Option (Fin (p.mainN ctx.s.q)),
        0 ≤ (∑ u : ctx.stageDat.V, ∑ v ∈ Finset.univ.filter (fun v : ctx.stageDat.V =>
            v ≠ u ∧ ∃ c, f u = some c ∧ f v = some c),
            ctx.s.blockWeight i (.inl u.1) * ctx.s.blockWeight i (.inl v.1)) +
          2 * (∑ u : ctx.stageDat.V, ∑ v ∈ Finset.univ.filter (fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
            ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧ f u = some c),
            ctx.s.blockWeight i (.inl u.1) * ctx.s.blockWeight i (.inl v)) ∧
        (∑ u : ctx.stageDat.V, ∑ v ∈ Finset.univ.filter (fun v : ctx.stageDat.V =>
            v ≠ u ∧ ∃ c, f u = some c ∧ f v = some c),
            ctx.s.blockWeight i (.inl u.1) * ctx.s.blockWeight i (.inl v.1)) +
          2 * (∑ u : ctx.stageDat.V, ∑ v ∈ Finset.univ.filter (fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
            ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧ f u = some c),
            ctx.s.blockWeight i (.inl u.1) * ctx.s.blockWeight i (.inl v)) ≤
          3 * (weightCoef p * (ctx.s.q : ℝ)) ^ 2 := by
      intro f
      have hnn1 : 0 ≤ ∑ u : ctx.stageDat.V, ∑ v ∈ Finset.univ.filter (fun v : ctx.stageDat.V =>
          v ≠ u ∧ ∃ c, f u = some c ∧ f v = some c),
          ctx.s.blockWeight i (.inl u.1) * ctx.s.blockWeight i (.inl v.1) :=
        Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
          mul_nonneg (ctx.s.hweight_nonneg i _) (ctx.s.hweight_nonneg i _)
      have hnn2 : 0 ≤ ∑ u : ctx.stageDat.V, ∑ v ∈ Finset.univ.filter (fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
          ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧ f u = some c),
          ctx.s.blockWeight i (.inl u.1) * ctx.s.blockWeight i (.inl v) :=
        Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
          mul_nonneg (ctx.s.hweight_nonneg i _) (ctx.s.hweight_nonneg i _)
      have h1 : (∑ u : ctx.stageDat.V, ∑ v ∈ Finset.univ.filter (fun v : ctx.stageDat.V =>
          v ≠ u ∧ ∃ c, f u = some c ∧ f v = some c),
          ctx.s.blockWeight i (.inl u.1) * ctx.s.blockWeight i (.inl v.1)) ≤ (weightCoef p * (ctx.s.q : ℝ)) ^ 2 := by
        calc
          _ ≤ ∑ u : ctx.stageDat.V, ∑ v : ctx.stageDat.V,
                ctx.s.blockWeight i (.inl u.1) * ctx.s.blockWeight i (.inl v.1) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => mul_nonneg (ctx.s.hweight_nonneg i _) (ctx.s.hweight_nonneg i _)
          _ = (∑ u : ctx.stageDat.V, ctx.s.blockWeight i (.inl u.1)) ^ 2 := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
          _ ≤ (weightCoef p * (ctx.s.q : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => ctx.s.hweight_nonneg i _) hsum_Vj 2
      have h2 : (∑ u : ctx.stageDat.V, ∑ v ∈ Finset.univ.filter (fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
          ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧ f u = some c),
          ctx.s.blockWeight i (.inl u.1) * ctx.s.blockWeight i (.inl v)) ≤ (weightCoef p * (ctx.s.q : ℝ)) ^ 2 := by
        calc
          _ ≤ ∑ u : ctx.stageDat.V, ∑ v : {x : Fin ctx.s.N // x ∈ ctx.s.S},
                ctx.s.blockWeight i (.inl u.1) * ctx.s.blockWeight i (.inl v) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => mul_nonneg (ctx.s.hweight_nonneg i _) (ctx.s.hweight_nonneg i _)
          _ = (∑ u : ctx.stageDat.V, ctx.s.blockWeight i (.inl u.1)) *
                (∑ v : {x : Fin ctx.s.N // x ∈ ctx.s.S}, ctx.s.blockWeight i (.inl v)) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ ≤ (weightCoef p * (ctx.s.q : ℝ)) * (weightCoef p * (ctx.s.q : ℝ)) :=
            mul_le_mul hsum_Vj hsum_all_S (Finset.sum_nonneg fun _ _ => ctx.s.hweight_nonneg i _)
              (by have := weightCoef_pos p; positivity)
          _ = (weightCoef p * (ctx.s.q : ℝ)) ^ 2 := (sq _).symm
      exact ⟨by linarith, by linarith⟩
    have hdiff : ∀ w₀ : {w₀ // w₀ ∈ S}, (Y ω - Ydel w₀ ω) ^ 2 ≤ 9 * (weightCoef p) ^ 4 * (ctx.s.q : ℝ) ^ 4 := by
      intro w₀
      have hY := hval_le (ctx.stageDat.nibbleColor ω)
      have hD := hval_le (ctx.stageDat.nibbleColorDel w₀.1 ω)
      change 0 ≤ Y ω ∧ Y ω ≤ 3 * (weightCoef p * (ctx.s.q : ℝ)) ^ 2 at hY
      change 0 ≤ Ydel w₀ ω ∧ Ydel w₀ ω ≤ 3 * (weightCoef p * (ctx.s.q : ℝ)) ^ 2 at hD
      have habs : |Y ω - Ydel w₀ ω| ≤ 3 * (weightCoef p * (ctx.s.q : ℝ)) ^ 2 :=
        abs_le.2 ⟨by linarith [hY.1, hD.2], by linarith [hY.2, hD.1]⟩
      calc
        (Y ω - Ydel w₀ ω) ^ 2 = |Y ω - Ydel w₀ ω| ^ 2 := (sq_abs _).symm
        _ ≤ (3 * (weightCoef p * (ctx.s.q : ℝ)) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = 9 * (weightCoef p) ^ 4 * (ctx.s.q : ℝ) ^ 4 := by ring
    have hS_le : (S.card : ℝ) ≤ (degCoef p : ℝ) ^ (J + 3) * (ctx.s.q : ℝ) ^ (J + 3) := by
      have h1 : S.card ≤ (degCoef p * ctx.s.q) ^ (J + 3) :=
        (ctx.localNibbleBall_card_le anchor (J + 3)).trans (Nat.pow_le_pow_left (localMaxDeg_add_one_le ctx.s) _)
      have h2 : (S.card : ℝ) ≤ ((degCoef p * ctx.s.q : ℕ) : ℝ) ^ (J + 3) := by exact_mod_cast h1
      rwa [Nat.cast_mul, mul_pow] at h2
    calc
      ∑ w₀ : {w₀ // w₀ ∈ S}, (Y ω - Ydel w₀ ω) ^ 2
          ≤ ∑ _w₀ : {w₀ // w₀ ∈ S}, (9 * (weightCoef p) ^ 4 * (ctx.s.q : ℝ) ^ 4) :=
        Finset.sum_le_sum fun w₀ _ => hdiff w₀
      _ = (S.card : ℝ) * (9 * (weightCoef p) ^ 4 * (ctx.s.q : ℝ) ^ 4) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]
      _ ≤ ((degCoef p : ℝ) ^ (J + 3) * (ctx.s.q : ℝ) ^ (J + 3)) * (9 * (weightCoef p) ^ 4 * (ctx.s.q : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_right hS_le (by have := weightCoef_pos p; positivity)
      _ = 9 * (degCoef p : ℝ) ^ (J + 3) * (weightCoef p) ^ 4 * (ctx.s.q : ℝ) ^ (J + 7) := by
        rw [show J + 7 = (J + 3) + 4 by omega, pow_add]; ring
      _ ≤ M := by
        dsimp [M]; unfold tailCM
        have hD1 : (1 : ℝ) ≤ (degCoef p : ℝ) := by exact_mod_cast degCoef_pos p
        have hpowD : (degCoef p : ℝ) ^ (J + 3) ≤ (degCoef p : ℝ) ^ (J + 6) := pow_le_pow_right₀ hD1 (by omega)
        have hpowq : (ctx.s.q : ℝ) ^ (J + 7) ≤ (ctx.s.q : ℝ) ^ (tailKM p) :=
          pow_le_pow_right₀ hq_ge1 (by unfold tailKM; omega)
        have hW4_nn : 0 ≤ (weightCoef p) ^ 4 := by have := weightCoef_pos p; positivity
        have hcoef : 9 * (degCoef p : ℝ) ^ (J + 3) * (weightCoef p) ^ 4 ≤
            75 * (degCoef p : ℝ) ^ (J + 6) * (weightCoef p) ^ 4 + 10 := by
          have hle := mul_le_mul_of_nonneg_right hpowD hW4_nn
          have hnn : 0 ≤ (degCoef p : ℝ) ^ (J + 6) * (weightCoef p) ^ 4 := by positivity
          linarith
        exact mul_le_mul hcoef hpowq (by positivity) (by positivity)
  -- On-event variance `A ≤ tailCA p * q * (log q)^(tailKA p)` via `sum_sq_bipartite_le`!
  let A : ℝ := tailCA p * (ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ (tailKA p)
  have hA0 : 0 ≤ A := by
    have hW0 := weightCoef_pos p
    have hL0 : 0 < Real.log (ctx.s.q : ℝ) := by linarith
    dsimp [A]; unfold tailCA; positivity
  have hGA : ∀ ω ∈ G, ∑ w₀ : {w₀ // w₀ ∈ S}, (Y ω - Ydel w₀ ω) ^ 2 ≤ A := by
    intro ω hω
    let Upos : Finset ctx.stageDat.V := Finset.univ.filter fun u : ctx.stageDat.V =>
      0 < ctx.s.blockWeight i (.inl u.1)
    let R : ctx.stageDat.V → ctx.stageDat.V → Prop := fun w₀ u =>
      u ∈ RelBall (ctx.sampAdjIn V_inner ω) J w₀
    let w : ctx.stageDat.V → ℝ := fun u => ctx.s.blockWeight i (.inl u.1)
    have hw0 : ∀ u ∈ Upos, 0 ≤ w u := fun u _ => ctx.s.hweight_nonneg i _
    have hw1 : ∀ u ∈ Upos, w u ≤ 1 := fun u _ =>
      (Finset.single_le_sum (fun i' _ => ctx.s.hweight_nonneg i' _) (Finset.mem_univ i)).trans
        (ctx.s.hweight_sum_blocks (.inl u.1))
    -- Pointwise difference bound: `|prodInc - prodIncDel| ≤ 6 * (log q)^10 * ∑_{u ∈ Upos, R w₀ u} w u`.
    have hdiff_le : ∀ w₀ : {w₀ // w₀ ∈ S},
        |Y ω - Ydel w₀ ω| ≤ 6 * (Real.log (ctx.s.q : ℝ)) ^ 10 *
          ∑ u ∈ Upos.filter (fun u => R w₀.1 u), w u := by
      intro w₀
      let f := ctx.stageDat.nibbleColor ω
      let f' := ctx.stageDat.nibbleColorDel w₀.1 ω
      have hcol_cap : ∀ (g : ctx.stageDat.V → Option (Fin (p.mainN ctx.s.q))),
          (∀ u c, g u = some c → c ∈ ctx.stageDat.menuOf ω u ∧ c ∈ ctx.Qj) →
          ∀ c ∈ ctx.Qj, (∑ v ∈ Finset.univ.filter (fun v : ctx.stageDat.V => g v = some c), w v) ≤
            (Real.log (ctx.s.q : ℝ)) ^ 10 := by
        intro g hg c hcQ
        have hsub : (Finset.univ.filter fun v : ctx.stageDat.V => g v = some c) ⊆
            Finset.univ.filter fun v : ctx.stageDat.V => c ∈ ctx.stageDat.menuOf ω v := by
          intro v hv; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hg v c (Finset.mem_filter.1 hv).2).1⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ctx.s.hweight_nonneg i _).trans
          (hω.2 c hcQ)
      have hf_mem : ∀ u c, f u = some c → c ∈ ctx.stageDat.menuOf ω u ∧ c ∈ ctx.Qj := fun u c h =>
        ⟨(ctx.stageDat.nibbleColorGen_mem h).1,
          (Finset.mem_inter.1 (Finset.mem_filter.1 (ctx.frozenLists_subset_allowed u
            (ctx.stageDat.nibbleColorGen_mem h).2)).1).2⟩
      have hf'_mem : ∀ u c, f' u = some c → c ∈ ctx.stageDat.menuOf ω u ∧ c ∈ ctx.Qj := fun u c h =>
        ⟨(ctx.stageDat.nibbleColorGen_mem h).1,
          (Finset.mem_inter.1 (Finset.mem_filter.1 (ctx.frozenLists_subset_allowed u
            (ctx.stageDat.nibbleColorGen_mem h).2)).1).2⟩
      have hchange_R : ∀ u ∈ Upos, f u ≠ f' u → R w₀.1 u := by
        intro u hu hne
        have hu_samp : u ∈ RelBall (ctx.stageDat.sampAdj ω) J w₀.1 := by
          by_contra hnot; exact hne (ctx.stageDat.nibbleColor_eq_del_outside_sampBall w₀.1 ω u hnot)
        have hu_pos : 0 < ctx.s.blockWeight i (.inl u.1) := (Finset.mem_filter.1 hu).2
        have hu_cont : RelBall ctx.stageDat.G₀.Adj J u ⊆ V_inner := fun x hx =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, relBall_mono (LocalAdj ctx.s) (by omega) _
            (relBall_trans (R := LocalAdj ctx.s) (hpos_dist u hu_pos) (ctx.relBall_G0_to_LocalAdj J hx))⟩
        have hw₀_in := ctx.relBall_sampAdj_to_sampAdjIn V_inner ω J hu_cont
          (relBall_symm (ctx.stageDat.sampAdj_symm ω) J hu_samp)
        exact relBall_symm (ctx.sampAdjIn_symm V_inner ω) J hw₀_in
      -- Bound within-stage difference `|T1(f) - T1(f')| ≤ 4 * (log q)^10 * ∑_{u ∈ Upos, R w₀ u} w u`.
      let T1 : (ctx.stageDat.V → Option (Fin (p.mainN ctx.s.q))) → ℝ := fun g =>
        ∑ u : ctx.stageDat.V, ∑ v ∈ Finset.univ.filter (fun v : ctx.stageDat.V =>
            v ≠ u ∧ ∃ c, g u = some c ∧ g v = some c), w u * w v
      have hT1_diff : |T1 f - T1 f'| ≤ 4 * (Real.log (ctx.s.q : ℝ)) ^ 10 *
          ∑ u ∈ Upos.filter (fun u => R w₀.1 u), w u := by
        have hstep : ∀ u v : ctx.stageDat.V,
            |(if v ≠ u ∧ ∃ c, f u = some c ∧ f v = some c then w u * w v else 0) -
             (if v ≠ u ∧ ∃ c, f' u = some c ∧ f' v = some c then w u * w v else 0)| ≤
            (if u ∈ Upos ∧ R w₀.1 u ∧ (∃ c, f u = some c ∧ f v = some c) then w u * w v else 0) +
            (if u ∈ Upos ∧ R w₀.1 u ∧ (∃ c, f' u = some c ∧ f' v = some c) then w u * w v else 0) +
            (if v ∈ Upos ∧ R w₀.1 v ∧ (∃ c, f u = some c ∧ f v = some c) then w u * w v else 0) +
            (if v ∈ Upos ∧ R w₀.1 v ∧ (∃ c, f' u = some c ∧ f' v = some c) then w u * w v else 0) := by
          intro u v
          have hnn : 0 ≤ w u * w v := mul_nonneg (ctx.s.hweight_nonneg i _) (ctx.s.hweight_nonneg i _)
          have hnn1 : 0 ≤ if u ∈ Upos ∧ R w₀.1 u ∧ (∃ c, f u = some c ∧ f v = some c) then w u * w v else 0 := by split_ifs <;> linarith
          have hnn2 : 0 ≤ if u ∈ Upos ∧ R w₀.1 u ∧ (∃ c, f' u = some c ∧ f' v = some c) then w u * w v else 0 := by split_ifs <;> linarith
          have hnn3 : 0 ≤ if v ∈ Upos ∧ R w₀.1 v ∧ (∃ c, f u = some c ∧ f v = some c) then w u * w v else 0 := by split_ifs <;> linarith
          have hnn4 : 0 ≤ if v ∈ Upos ∧ R w₀.1 v ∧ (∃ c, f' u = some c ∧ f' v = some c) then w u * w v else 0 := by split_ifs <;> linarith
          by_cases h1 : v ≠ u ∧ ∃ c, f u = some c ∧ f v = some c <;>
            by_cases h2 : v ≠ u ∧ ∃ c, f' u = some c ∧ f' v = some c
          · have hlhs : |(if v ≠ u ∧ ∃ c, f u = some c ∧ f v = some c then w u * w v else 0) -
                (if v ≠ u ∧ ∃ c, f' u = some c ∧ f' v = some c then w u * w v else 0)| = 0 := by
              rw [ite_eq_left h1, ite_eq_left h2, sub_self, abs_zero]
            linarith
          · have hlhs : |(if v ≠ u ∧ ∃ c, f u = some c ∧ f v = some c then w u * w v else 0) -
                (if v ≠ u ∧ ∃ c, f' u = some c ∧ f' v = some c then w u * w v else 0)| = w u * w v := by
              rw [ite_eq_left h1, ite_eq_right h2, sub_zero, abs_of_nonneg hnn]
            rw [hlhs]
            by_cases hu0 : w u = 0
            · have : w u * w v = 0 := by rw [hu0, zero_mul]
              linarith
            · by_cases hv0 : w v = 0
              · have : w u * w v = 0 := by rw [hv0, mul_zero]
                linarith
              · have huP : u ∈ Upos := Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  lt_of_le_of_ne (ctx.s.hweight_nonneg i _) (Ne.symm hu0)⟩
                have hvP : v ∈ Upos := Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  lt_of_le_of_ne (ctx.s.hweight_nonneg i _) (Ne.symm hv0)⟩
                have hne_or : f u ≠ f' u ∨ f v ≠ f' v := by
                  by_contra hboth; push Not at hboth
                  apply h2; refine ⟨h1.1, ?_⟩
                  rcases h1.2 with ⟨c, hcu, hcv⟩
                  exact ⟨c, hboth.1 ▸ hcu, hboth.2 ▸ hcv⟩
                rcases hne_or with hneu | hnev
                · have hRu : R w₀.1 u := hchange_R u huP hneu
                  have hc : u ∈ Upos ∧ R w₀.1 u ∧ (∃ c, f u = some c ∧ f v = some c) := ⟨huP, hRu, h1.2⟩
                  have hterm : (if u ∈ Upos ∧ R w₀.1 u ∧ (∃ c, f u = some c ∧ f v = some c) then w u * w v else 0) = w u * w v :=
                    ite_eq_left hc
                  linarith
                · have hRv : R w₀.1 v := hchange_R v hvP hnev
                  have hc : v ∈ Upos ∧ R w₀.1 v ∧ (∃ c, f u = some c ∧ f v = some c) := ⟨hvP, hRv, h1.2⟩
                  have hterm : (if v ∈ Upos ∧ R w₀.1 v ∧ (∃ c, f u = some c ∧ f v = some c) then w u * w v else 0) = w u * w v :=
                    ite_eq_left hc
                  linarith
          · have hlhs : |(if v ≠ u ∧ ∃ c, f u = some c ∧ f v = some c then w u * w v else 0) -
                (if v ≠ u ∧ ∃ c, f' u = some c ∧ f' v = some c then w u * w v else 0)| = w u * w v := by
              rw [ite_eq_right h1, ite_eq_left h2, zero_sub, abs_neg, abs_of_nonneg hnn]
            rw [hlhs]
            by_cases hu0 : w u = 0
            · have : w u * w v = 0 := by rw [hu0, zero_mul]
              linarith
            · by_cases hv0 : w v = 0
              · have : w u * w v = 0 := by rw [hv0, mul_zero]
                linarith
              · have huP : u ∈ Upos := Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  lt_of_le_of_ne (ctx.s.hweight_nonneg i _) (Ne.symm hu0)⟩
                have hvP : v ∈ Upos := Finset.mem_filter.2 ⟨Finset.mem_univ _,
                  lt_of_le_of_ne (ctx.s.hweight_nonneg i _) (Ne.symm hv0)⟩
                have hne_or : f u ≠ f' u ∨ f v ≠ f' v := by
                  by_contra hboth; push Not at hboth
                  apply h1; refine ⟨h2.1, ?_⟩
                  rcases h2.2 with ⟨c, hcu, hcv⟩
                  exact ⟨c, hboth.1.symm ▸ hcu, hboth.2.symm ▸ hcv⟩
                rcases hne_or with hneu | hnev
                · have hRu : R w₀.1 u := hchange_R u huP hneu
                  have hc : u ∈ Upos ∧ R w₀.1 u ∧ (∃ c, f' u = some c ∧ f' v = some c) := ⟨huP, hRu, h2.2⟩
                  have hterm : (if u ∈ Upos ∧ R w₀.1 u ∧ (∃ c, f' u = some c ∧ f' v = some c) then w u * w v else 0) = w u * w v :=
                    ite_eq_left hc
                  linarith
                · have hRv : R w₀.1 v := hchange_R v hvP hnev
                  have hc : v ∈ Upos ∧ R w₀.1 v ∧ (∃ c, f' u = some c ∧ f' v = some c) := ⟨hvP, hRv, h2.2⟩
                  have hterm : (if v ∈ Upos ∧ R w₀.1 v ∧ (∃ c, f' u = some c ∧ f' v = some c) then w u * w v else 0) = w u * w v :=
                    ite_eq_left hc
                  linarith
          · have hlhs : |(if v ≠ u ∧ ∃ c, f u = some c ∧ f v = some c then w u * w v else 0) -
                (if v ≠ u ∧ ∃ c, f' u = some c ∧ f' v = some c then w u * w v else 0)| = 0 := by
              rw [ite_eq_right h1, ite_eq_right h2, sub_self, abs_zero]
            linarith
        have hcol_sum : ∀ (g : ctx.stageDat.V → Option (Fin (p.mainN ctx.s.q))),
            (∀ u c, g u = some c → c ∈ ctx.stageDat.menuOf ω u ∧ c ∈ ctx.Qj) →
            (∑ u : ctx.stageDat.V, ∑ v : ctx.stageDat.V,
              if u ∈ Upos ∧ R w₀.1 u ∧ (∃ c, g u = some c ∧ g v = some c) then w u * w v else 0) ≤
              (Real.log (ctx.s.q : ℝ)) ^ 10 * ∑ u ∈ Upos.filter (fun u => R w₀.1 u), w u := by
          intro g hg
          have hinner : ∀ u : ctx.stageDat.V,
              (∑ v : ctx.stageDat.V, if u ∈ Upos ∧ R w₀.1 u ∧ (∃ c, g u = some c ∧ g v = some c) then w u * w v else 0) ≤
              if u ∈ Upos ∧ R w₀.1 u then w u * (Real.log (ctx.s.q : ℝ)) ^ 10 else 0 := by
            intro u
            by_cases huR : u ∈ Upos ∧ R w₀.1 u
            · rw [ite_eq_left huR]
              simp only [huR.1, huR.2, true_and]
              cases hgu : g u with
              | none =>
                have h0 : (∑ v : ctx.stageDat.V, if ∃ c, (none : Option _) = some c ∧ g v = some c then w u * w v else 0) = 0 :=
                  Finset.sum_eq_zero fun v _ => by simp
                rw [h0]
                have := ctx.s.hweight_nonneg i (.inl u.1)
                have : 0 < Real.log (ctx.s.q : ℝ) := by linarith
                positivity
              | some c₀ =>
                have hEq : (∑ v : ctx.stageDat.V, if ∃ c, some c₀ = some c ∧ g v = some c then w u * w v else 0) =
                    w u * ∑ v ∈ Finset.univ.filter (fun v : ctx.stageDat.V => g v = some c₀), w v := by
                  rw [Finset.sum_filter, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun v _ => ?_
                  by_cases hv : g v = some c₀
                  · have hex : ∃ c, some c₀ = some c ∧ g v = some c := ⟨c₀, rfl, hv⟩
                    rw [ite_eq_left hex, ite_eq_left hv]
                  · have hno : ¬ ∃ c, some c₀ = some c ∧ g v = some c := by
                      rintro ⟨c, hc, hgv⟩; injection hc with hceq; subst hceq; exact hv hgv
                    rw [ite_eq_right hno, ite_eq_right hv, mul_zero]
                rw [hEq]
                exact mul_le_mul_of_nonneg_left (hcol_cap g hg c₀ (hg u c₀ hgu).2) (ctx.s.hweight_nonneg i _)
            · have h0 : (∑ v : ctx.stageDat.V,
                  if u ∈ Upos ∧ R w₀.1 u ∧ (∃ c, g u = some c ∧ g v = some c) then w u * w v else 0) = 0 :=
                Finset.sum_eq_zero fun v _ => ite_eq_right fun hp => absurd ⟨hp.1, hp.2.1⟩ huR
              rw [h0, ite_eq_right huR]
          calc
            ∑ u : ctx.stageDat.V, ∑ v : ctx.stageDat.V, _
                ≤ ∑ u : ctx.stageDat.V, if u ∈ Upos ∧ R w₀.1 u then w u * (Real.log (ctx.s.q : ℝ)) ^ 10 else 0 :=
              Finset.sum_le_sum fun u _ => hinner u
            _ = (Real.log (ctx.s.q : ℝ)) ^ 10 * ∑ u ∈ Upos.filter (fun u => R w₀.1 u), w u := by
              rw [← Finset.sum_filter, Finset.mul_sum]
              have hF : (Finset.univ.filter fun u : ctx.stageDat.V => u ∈ Upos ∧ R w₀.1 u) =
                  Upos.filter (fun u => R w₀.1 u) := by ext u; simp
              rw [hF]
              refine Finset.sum_congr rfl fun u _ => mul_comm _ _
        have hswap_sum : ∀ (g : ctx.stageDat.V → Option (Fin (p.mainN ctx.s.q))),
            (∑ u : ctx.stageDat.V, ∑ v : ctx.stageDat.V,
              if v ∈ Upos ∧ R w₀.1 v ∧ (∃ c, g u = some c ∧ g v = some c) then w u * w v else 0) =
            (∑ u : ctx.stageDat.V, ∑ v : ctx.stageDat.V,
              if u ∈ Upos ∧ R w₀.1 u ∧ (∃ c, g u = some c ∧ g v = some c) then w u * w v else 0) := by
          intro g
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          have hiff : (∃ c, g v = some c ∧ g u = some c) ↔ (∃ c, g u = some c ∧ g v = some c) := by
            constructor <;> rintro ⟨c, h1, h2⟩ <;> exact ⟨c, h2, h1⟩
          simp only [hiff, mul_comm (w v) (w u)]
        have hT1_sub : |T1 f - T1 f'| ≤
            ∑ u : ctx.stageDat.V, ∑ v : ctx.stageDat.V,
              |(if v ≠ u ∧ ∃ c, f u = some c ∧ f v = some c then w u * w v else 0) -
               (if v ≠ u ∧ ∃ c, f' u = some c ∧ f' v = some c then w u * w v else 0)| := by
          have hEq : T1 f - T1 f' = ∑ u : ctx.stageDat.V, ∑ v : ctx.stageDat.V,
              ((if v ≠ u ∧ ∃ c, f u = some c ∧ f v = some c then w u * w v else 0) -
               (if v ≠ u ∧ ∃ c, f' u = some c ∧ f' v = some c then w u * w v else 0)) := by
            dsimp only [T1]
            simp_rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
          rw [hEq]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _)
        have hsum4 := Finset.sum_le_sum (s := (Finset.univ : Finset ctx.stageDat.V))
          fun u _ => Finset.sum_le_sum (s := (Finset.univ : Finset ctx.stageDat.V)) fun v _ => hstep u v
        simp_rw [Finset.sum_add_distrib] at hsum4
        have hf1 := hcol_sum f hf_mem
        have hf2 := hcol_sum f' hf'_mem
        have hs1 := hswap_sum f
        have hs2 := hswap_sum f'
        linarith
      -- Bound cross-pilot difference `|T2(f) - T2(f')| ≤ (log q)^10 * ∑_{u ∈ Upos, R w₀ u} w u`.
      let T2 : (ctx.stageDat.V → Option (Fin (p.mainN ctx.s.q))) → ℝ := fun g =>
        ∑ u : ctx.stageDat.V, ∑ v ∈ Finset.univ.filter (fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
            ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧ g u = some c), w u * ctx.s.blockWeight i (.inl v)
      have hT2_diff : |T2 f - T2 f'| ≤ (Real.log (ctx.s.q : ℝ)) ^ 10 *
          ∑ u ∈ Upos.filter (fun u => R w₀.1 u), w u := by
        have hterm : ∀ u : ctx.stageDat.V,
            |(∑ v ∈ Finset.univ.filter (fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
                ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧ f u = some c), w u * ctx.s.blockWeight i (.inl v)) -
             (∑ v ∈ Finset.univ.filter (fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
                ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧ f' u = some c), w u * ctx.s.blockWeight i (.inl v))| ≤
            if u ∈ Upos ∧ R w₀.1 u then w u * (Real.log (ctx.s.q : ℝ)) ^ 10 else 0 := by
          intro u
          by_cases hu0 : w u = 0
          · simp [hu0]
          · have huP : u ∈ Upos := Finset.mem_filter.2 ⟨Finset.mem_univ _,
              lt_of_le_of_ne (ctx.s.hweight_nonneg i _) (Ne.symm hu0)⟩
            by_cases hfeq : f u = f' u
            · rw [hfeq, sub_self, abs_zero]
              split_ifs
              · have := ctx.s.hweight_nonneg i (.inl u.1)
                have : 0 < Real.log (ctx.s.q : ℝ) := by linarith
                positivity
              · exact le_rfl
            · have hRu : R w₀.1 u := hchange_R u huP hfeq
              simp only [huP, hRu, and_self, ite_true]
              have hpilot_cap : ∀ g : ctx.stageDat.V → Option (Fin (p.mainN ctx.s.q)),
                  0 ≤ (∑ v ∈ Finset.univ.filter (fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
                      ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧ g u = some c), w u * ctx.s.blockWeight i (.inl v)) ∧
                  (∑ v ∈ Finset.univ.filter (fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
                      ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧ g u = some c), w u * ctx.s.blockWeight i (.inl v)) ≤
                    w u * (Real.log (ctx.s.q : ℝ)) ^ 10 := by
                intro g
                refine ⟨Finset.sum_nonneg fun v _ => mul_nonneg (ctx.s.hweight_nonneg i _) (ctx.s.hweight_nonneg i _), ?_⟩
                rw [← Finset.mul_sum]
                refine mul_le_mul_of_nonneg_left ?_ (ctx.s.hweight_nonneg i _)
                cases hgu : g u with
                | none =>
                  have hempty : (Finset.univ.filter fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
                      ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧ (none : Option _) = some c) = ∅ := by
                    ext v; simp
                  rw [hempty, Finset.sum_empty]
                  have : 0 < Real.log (ctx.s.q : ℝ) := by linarith
                  positivity
                | some c₀ =>
                  have hsub : (Finset.univ.filter fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
                      ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧ some c₀ = some c) ⊆
                      Finset.univ.filter fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} => ctx.st.f_pilot v = some c₀ := by
                    intro v hv
                    rcases (Finset.mem_filter.1 hv).2 with ⟨c, _, hpil, hceq⟩
                    injection hceq with hce; subst hce
                    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hpil⟩
                  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ctx.s.hweight_nonneg i _).trans
                    (ctx.st.hpilot_large_col_mass i hi c₀)
              have h1 := hpilot_cap f
              have h2 := hpilot_cap f'
              exact abs_le.2 ⟨by linarith, by linarith⟩
        have hT2_sub : |T2 f - T2 f'| ≤ ∑ u : ctx.stageDat.V,
            |(∑ v ∈ Finset.univ.filter (fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
                ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧ f u = some c), w u * ctx.s.blockWeight i (.inl v)) -
             (∑ v ∈ Finset.univ.filter (fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
                ∃ c ∈ ctx.Qj, ctx.st.f_pilot v = some c ∧ f' u = some c), w u * ctx.s.blockWeight i (.inl v))| := by
          dsimp only [T2]; rw [← Finset.sum_sub_distrib]
          exact Finset.abs_sum_le_sum_abs _ _
        calc
          |T2 f - T2 f'|
              ≤ ∑ u : ctx.stageDat.V, if u ∈ Upos ∧ R w₀.1 u then w u * (Real.log (ctx.s.q : ℝ)) ^ 10 else 0 :=
            hT2_sub.trans (Finset.sum_le_sum fun u _ => hterm u)
          _ = (Real.log (ctx.s.q : ℝ)) ^ 10 * ∑ u ∈ Upos.filter (fun u => R w₀.1 u), w u := by
            rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_filter]
            have hF : (Finset.univ.filter fun u : ctx.stageDat.V => u ∈ Upos ∧ R w₀.1 u) =
                Upos.filter (fun u => R w₀.1 u) := by ext u; simp
            rw [hF, Finset.sum_filter]
            refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
      have hYD_eq : Y ω - Ydel w₀ ω = (T1 f - T1 f') + 2 * (T2 f - T2 f') := by
        dsimp only [Y, Ydel, T1, T2, f, f', w]; unfold prodInc prodIncDel; ring
      rw [hYD_eq]
      calc
        |(T1 f - T1 f') + 2 * (T2 f - T2 f')|
            ≤ |T1 f - T1 f'| + |2 * (T2 f - T2 f')| := abs_add_le _ _
        _ = |T1 f - T1 f'| + 2 * |T2 f - T2 f'| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 6 * (Real.log (ctx.s.q : ℝ)) ^ 10 * ∑ u ∈ Upos.filter (fun u => R w₀.1 u), w u := by linarith
    -- Now apply `sum_sq_bipartite_le` to `R w₀ u`.
    have hlog_pos : 0 < Real.log (ctx.s.q : ℝ) := by linarith
    have hΔ1_le : (sampDelta ctx.s.q : ℝ) + 1 ≤ 2 * (Real.log (ctx.s.q : ℝ)) ^ 10 := by
      have : (sampDelta ctx.s.q : ℝ) ≤ (Real.log (ctx.s.q : ℝ)) ^ 10 := Nat.floor_le (by positivity)
      have : (1 : ℝ) ≤ (Real.log (ctx.s.q : ℝ)) ^ 10 := one_le_pow₀ (by linarith)
      linarith
    let Bcap : ℝ := (2 : ℝ) ^ J * (Real.log (ctx.s.q : ℝ)) ^ (10 * J)
    have hball_card : ∀ v : ctx.stageDat.V, ((RelBall (ctx.sampAdjIn V_inner ω) J v).card : ℝ) ≤ Bcap := by
      intro v
      have h1 : ((RelBall (ctx.sampAdjIn V_inner ω) J v).card : ℝ) ≤ ((sampDelta ctx.s.q : ℝ) + 1) ^ J := by
        exact_mod_cast ctx.sampAdjIn_ball_card_le V_inner ω (sampDelta ctx.s.q) hω.1 v J
      have h2 := pow_le_pow_left₀ (by positivity) hΔ1_le J
      rw [mul_pow, ← pow_mul] at h2
      exact h1.trans h2
    have hMout : ∀ w₀ ∈ S, ((Upos.filter fun u => R w₀ u).card : ℝ) ≤ Bcap := fun w₀ _ =>
      (Nat.cast_le.2 (Finset.card_le_card fun u hu => (Finset.mem_filter.1 hu).2)).trans (hball_card w₀)
    have hMin : ∀ u ∈ Upos, ((S.filter fun w₀ => R w₀ u).card : ℝ) ≤ Bcap := fun u _ =>
      (Nat.cast_le.2 (Finset.card_le_card fun w₀ hw₀ =>
        relBall_symm (ctx.sampAdjIn_symm V_inner ω) J (Finset.mem_filter.1 hw₀).2)).trans (hball_card u)
    have hUpos_sum : ∑ u ∈ Upos, w u ≤ weightCoef p * (ctx.s.q : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => ctx.s.hweight_nonneg i _).trans
        hsum_Vj
    have hsq_sum : ∑ w₀ : {w₀ // w₀ ∈ S}, (Y ω - Ydel w₀ ω) ^ 2 ≤
        36 * (Real.log (ctx.s.q : ℝ)) ^ 20 * (Bcap * Bcap * (weightCoef p * (ctx.s.q : ℝ))) := by
      have h1 : ∑ w₀ : {w₀ // w₀ ∈ S}, (Y ω - Ydel w₀ ω) ^ 2 ≤
          ∑ w₀ ∈ S, (36 * (Real.log (ctx.s.q : ℝ)) ^ 20) * (∑ u ∈ Upos.filter (fun u => R w₀ u), w u) ^ 2 := by
        rw [← Finset.sum_attach S (fun w₀ => (36 * (Real.log (ctx.s.q : ℝ)) ^ 20) *
          (∑ u ∈ Upos.filter (fun u => R w₀ u), w u) ^ 2)]
        refine Finset.sum_le_sum fun w₀ _ => ?_
        have hstep := pow_le_pow_left₀ (abs_nonneg _) (hdiff_le w₀) 2
        rw [sq_abs] at hstep
        have heq : (6 * (Real.log (ctx.s.q : ℝ)) ^ 10 * ∑ u ∈ Upos.filter (fun u => R w₀.1 u), w u) ^ 2 =
            36 * (Real.log (ctx.s.q : ℝ)) ^ 20 * (∑ u ∈ Upos.filter (fun u => R w₀.1 u), w u) ^ 2 := by ring
        linarith
      rw [← Finset.mul_sum] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (sum_sq_bipartite_le S Upos R w hw0 hw1 hMout hMin hUpos_sum
          (by dsimp [Bcap]; positivity) (by dsimp [Bcap]; positivity))
        (by positivity))
    have hfin : 36 * (Real.log (ctx.s.q : ℝ)) ^ 20 * (Bcap * Bcap * (weightCoef p * (ctx.s.q : ℝ))) ≤ A := by
      have hEq : 36 * (Real.log (ctx.s.q : ℝ)) ^ 20 * (Bcap * Bcap * (weightCoef p * (ctx.s.q : ℝ))) =
          36 * (2 : ℝ) ^ (2 * J) * weightCoef p * (ctx.s.q : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ (20 * J + 20) := by
        dsimp [Bcap]
        rw [show 2 * J = J + J by omega, show 20 * J + 20 = 20 + 10 * J + 10 * J by omega,
          pow_add, pow_add, pow_add]
        ring
      rw [hEq]
      dsimp [A]; unfold tailCA tailKA
      have hpow2 : (2 : ℝ) ^ (2 * J) ≤ (2 : ℝ) ^ (2 * J + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hpowlog : (Real.log (ctx.s.q : ℝ)) ^ (20 * J + 20) ≤ (Real.log (ctx.s.q : ℝ)) ^ (20 * J + 30) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hW0 := weightCoef_pos p
      have hcoef : 36 * (2 : ℝ) ^ (2 * J) * weightCoef p ≤ 36 * (2 : ℝ) ^ (2 * J + 3) * weightCoef p + 10 := by
        nlinarith
      exact mul_le_mul (mul_le_mul_of_nonneg_right hcoef hq_pos.le) hpowlog (by positivity) (by positivity)
    exact hsq_sum.trans hfin
  have ht_pos : 0 < (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) := lt_of_lt_of_le (by norm_num) ht.hq_div_log_ge1
  have hconc_res := hConcAt ctx.stageDat.vertexDist S Y Ydel G hYdep hGdep hYdel_dep hYdel_ind hA0 hM0 ht_pos hGA hdet
  exact hconc_res.trans (conc_tail_le_inv_pow hCp ht hA0 hM0 (FinDist.probOf_nonneg _ _) le_rfl le_rfl hpGc)

/-! ### 7. Tail Bound #6: Cut-Traffic Exponential MGF Tail (`ExpJointTailStmt.2`) -/

open Classical in
/-- Cut-traffic MGF upper tail for any block `i`: `≤ 1 / q^(tailExp p)`. -/
theorem prob_bad_cut_traffic_le (hexp : ExpJointTailStmt) {Cp : ℝ}
    (ht : TailLargeD p Cp ctx.s.d ctx.s.q) (i : Fin ctx.s.numBlocks) :
    let E_cut_j : ℕ :=
      ∑ u ∈ Finset.univ.filter (fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} => ctx.st.ordStage u = ctx.jFin),
        (ctx.Qj.filter fun c => ∃ w ∈ ctx.s.blockVerts i, ctx.s.targetHead u c = .inl w).card
    ctx.stageDist.probOf
        {z : ctx.StageSample |
          (4 : ℝ) / 3 * ((p.hstar : ℝ) * (E_cut_j : ℝ) / (ctx.mj : ℝ)) +
            p.ζ * (ctx.s.q : ℝ) / (4 * ((1 + 2 * p.B : ℕ) : ℝ)) <
            ctx.cutInc i (ctx.nibOf z)} ≤
      1 / (ctx.s.q : ℝ) ^ (tailExp p) := by
  intro E_cut_j
  let lam_hi : ℝ := (p.hstar : ℝ) * (E_cut_j : ℝ) / (ctx.mj : ℝ)
  let Δ_cut : ℝ := p.ζ * (ctx.s.q : ℝ) / (4 * ((1 + 2 * p.B : ℕ) : ℝ))
  have hsub_nib :
      {z : ctx.StageSample | (4 : ℝ) / 3 * lam_hi + Δ_cut < ctx.cutInc i (ctx.nibOf z)} =
      {z : ctx.StageSample | ctx.nibOf z ∈ {ω | (4 : ℝ) / 3 * lam_hi + Δ_cut < ctx.cutInc i ω}} := rfl
  rw [hsub_nib, ctx.stageDist_probOf_nibble]
  have hm_pos : (0 : ℝ) < (ctx.mj : ℝ) := Nat.cast_pos.2 ctx.mj_pos
  have hq_pos : (0 : ℝ) < (ctx.s.q : ℝ) := by exact_mod_cast (by have := ht.hstage.hq_ge3; omega : 0 < ctx.s.q)
  let β : ℝ := (p.hstar : ℝ) / (ctx.mj : ℝ)
  have hβ_nn : 0 ≤ β := by dsimp [β]; positivity
  let choose : ctx.stageDat.V → Fin (p.mainN ctx.s.q) → Set (∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) :=
    fun u c => {ω | ctx.stageDat.nibbleColor ω u = some c}
  have hdisj : ∀ u ∈ (Finset.univ : Finset ctx.stageDat.V), ∀ c₁ ∈ ctx.Qj, ∀ c₂ ∈ ctx.Qj,
      c₁ ≠ c₂ → Disjoint (choose u c₁) (choose u c₂) := by
    intro u _ c₁ _ c₂ _ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (Option.some.inj (h1.symm.trans h2))
  have hk_le2 : ∀ u ∈ (Finset.univ : Finset ctx.stageDat.V), ∀ c ∈ ctx.Qj, ctx.cutSendInd i u c ≤ 2 := by
    intro u _ c _; unfold cutSendInd; split_ifs <;> omega
  have hjoint : ∀ (T : Finset ctx.stageDat.V) (col : ctx.stageDat.V → Fin (p.mainN ctx.s.q)),
      T ⊆ Finset.univ → (∀ u ∈ T, col u ∈ ctx.Qj) →
      ctx.stageDat.nibbleDist.probOf (⋂ u ∈ T, choose u (col u)) ≤ β ^ T.card := by
    intro T col _ _
    have hEq : (⋂ u ∈ T, choose u (col u)) = {ω | ∀ u ∈ T, ctx.stageDat.nibbleColor ω u = some (col u)} := by
      ext ω; simp [choose]
    rw [hEq]
    have hlog_nn : 0 ≤ Real.log (2 / p.α) / (ctx.Lj : ℝ) := by
      have hα0 := p.α_pos
      have : 0 ≤ Real.log (2 / p.α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith [α_lt_half p])
      positivity
    exact (ctx.stageDat.nibble_joint_bound T col).trans
      (pow_le_pow_left₀ hlog_nn ctx.log_two_div_α_div_Lj_le T.card)
  have hmgf := hexp.2 ctx.stageDat.nibbleDist Finset.univ ctx.Qj choose (ctx.cutSendInd i) β
    hβ_nn hdisj hk_le2 hjoint
  have hY_eq : (fun ω => ∑ u : ctx.stageDat.V, ∑ c ∈ ctx.Qj,
      @ite ℝ (ω ∈ choose u c) (Classical.propDecidable (ω ∈ choose u c)) (ctx.cutSendInd i u c : ℝ) 0) =
      ctx.cutInc i := by
    ext ω; unfold cutInc
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun c _ => ?_
    by_cases h : ctx.stageDat.nibbleColor ω u = some c <;> simp [choose, h]
  have hlam_le : β * (∑ u : ctx.stageDat.V, ∑ c ∈ ctx.Qj, (ctx.cutSendInd i u c : ℝ)) ≤ lam_hi := by
    have hsum := ctx.sum_cutSendInd_le_E_cut i
    calc
      β * (∑ u : ctx.stageDat.V, ∑ c ∈ ctx.Qj, (ctx.cutSendInd i u c : ℝ))
          ≤ β * (E_cut_j : ℝ) := mul_le_mul_of_nonneg_left hsum hβ_nn
      _ = lam_hi := by dsimp [β, lam_hi]; ring
  have hmgf' : ctx.stageDat.nibbleDist.expect (fun ω => Real.exp (ctx.cutInc i ω / 4)) ≤
      Real.exp (lam_hi / 3) := by
    rw [← hY_eq]
    exact hmgf.trans (Real.exp_le_exp.2 (by linarith))
  have hsub_exp :
      {ω | (4 : ℝ) / 3 * lam_hi + Δ_cut < ctx.cutInc i ω} ⊆
      {ω | Real.exp (lam_hi / 3 + Δ_cut / 4) < Real.exp (ctx.cutInc i ω / 4)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact Real.exp_lt_exp.2 (by linarith)
  have hmarkov := probOf_gt_le_expect_div ctx.stageDat.nibbleDist
    (fun ω => Real.exp (ctx.cutInc i ω / 4)) (fun _ => (Real.exp_pos _).le)
    (Real.exp_pos (lam_hi / 3 + Δ_cut / 4))
  have hdiv_eq : Real.exp (lam_hi / 3) / Real.exp (lam_hi / 3 + Δ_cut / 4) =
      Real.exp (- (p.ζ / (16 * ((1 + 2 * p.B : ℕ) : ℝ))) * (ctx.s.q : ℝ)) := by
    rw [← Real.exp_sub]
    congr 1; dsimp [Δ_cut]; ring
  have hinv : Real.exp (- (p.ζ / (16 * ((1 + 2 * p.B : ℕ) : ℝ))) * (ctx.s.q : ℝ)) ≤
      1 / (ctx.s.q : ℝ) ^ (tailExp p) := by
    rw [le_div_iff₀ (pow_pos hq_pos _), mul_comm]
    exact ht.hcut_exp_le
  exact (ctx.stageDat.nibbleDist.probOf_mono hsub_exp).trans <|
    hmarkov.trans ((div_le_div_of_nonneg_right hmgf' (Real.exp_pos _).le).trans (hdiv_eq ▸ hinv))

end StageCtx

end

end TCC4.M3
