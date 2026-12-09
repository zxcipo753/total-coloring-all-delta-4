module

public import TCC4.Contracts
public import TCC4.M3_OrdinaryStages.ClockEnclosure
public import TCC4.M3_OrdinaryStages.DiscreteThreshold
public import TCC4.M3_OrdinaryStages.FrozenListNibble.Bounds

@[expose] public section

/-!
# Single-Stage Setup & Deterministic Transition (`OrdinaryStageState s j → s (j + 1)`)

Sets up Stage `j` (`j < p.B`) from `st : OrdinaryStageState s j` for sufficiently large `d`:
1. `StageLargeD p d q` asymptotic threshold bundle + `exists_stageLargeD`.
2. `binSize` bounds (`mainN / B ≤ m_j ≤ mainN / B + 1`, `0.9 q / B ≤ m_j`),
   `targetHead` injectivity in both color and vertex, and unique real-head color per `(u, w)`.
3. Unified local graph `LocalAdj` on `LocalNode := Fin s.N ⊕ Fin s.numEarly` with uniform degree
   `≤ O_p(q)` (used for polynomial LLL dependency bounds independent of `N`).
4. Construction of `frozenLists` and `stageDat : FrozenListData p s.q s.d Lj` with `L_j ≥ 0.32 m_j`
   and `log(2 / α) / L_j ≤ h_* / m_j`.
5. Stage-`j` product probability space `StageCoord := stageDat.V ⊕ s.Head`, `stageDist`,
   exact nibble projection lemmas, transition maps `nextI_aux`, `overflowErased`, `prefixErased`,
   `nextF_ord`, and all deterministic invariants of `OrdinaryStageState s (j + 1)`.
-/

namespace TCC4.M3

open scoped BigOperators
open TCC4 TCC4.ProbTools

noncomputable section

/-! ### 1. Asymptotic Threshold `StageLargeD` & `binSize` Bounds -/

/-- Sufficiently-large `(d, q)` hypothesis bundle for Stage `j` setup & expectations. -/
structure StageLargeD (p : TCC4Params) (d q : ℕ) : Prop where
  hq_ge3 : 3 ≤ q
  hd_le_q : d + 1 ≤ q
  hq_le_2d : q ≤ 2 * d
  hlargeNibble : NibbleLargeQ p q
  hvac_lt :
    p.α + nibbleDelta p +
      2 / (p.α * Real.sqrt (nibbleH q : ℝ)) +
      2 * (nibbleD0 p q : ℝ) / (p.α * (nibbleH q : ℝ)) +
      (nibbleH q : ℝ) * (nibbleT p : ℝ) * Real.exp (- nibbleBadRate p * (nibbleH q : ℝ)) <
        (3 : ℝ) / 1000 * p.η
  hmarg_err :
    (nibbleH q : ℝ) ^ 2 * (nibbleT p : ℝ) * Real.exp (- nibbleBadRate p * (nibbleH q : ℝ)) ≤
      (1 : ℝ) / 10000
  hbin_lo : (9 : ℝ) / 10 * (q : ℝ) / (p.B : ℝ) ≤ ((p.mainN q / p.B : ℕ) : ℝ)
  hbin_ge_200 : (200 : ℝ) ≤ ((p.mainN q / p.B : ℕ) : ℝ)
  hbin_sigma : (1 : ℝ) ≤ (1 : ℝ) / 100 * p.σ * ((p.mainN q / p.B : ℕ) : ℝ)
  hh_le_bin : nibbleH q ≤ Nat.floor ((32 : ℝ) / 100 * ((p.mainN q / p.B : ℕ) : ℝ))
  hq_log_small :
    ((2 * p.B + 5 : ℕ) : ℝ) * ((q : ℝ) / Real.log (q : ℝ)) ≤
      min (p.σ / 40) (TCC4Params.g / 1000) * ((p.mainN q / p.B : ℕ) : ℝ)

lemma mainN_ge_half_q (p : TCC4Params) {q : ℕ} :
    (1 - p.r) * (q : ℝ) ≤ (p.mainN q : ℝ) := by
  unfold TCC4Params.mainN TCC4Params.rq
  have hr0 := p.r_pos
  have hr1 := p.r_lt_half
  have hfl : (Nat.floor (p.r * (q : ℝ)) : ℝ) ≤ p.r * (q : ℝ) := Nat.floor_le (by positivity)
  have hle : Nat.floor (p.r * (q : ℝ)) ≤ q := by
    have : (Nat.floor (p.r * (q : ℝ)) : ℝ) ≤ (q : ℝ) := by nlinarith
    exact_mod_cast this
  rw [Nat.cast_sub hle]
  linarith

/-- Uniform existence of `d₀(p)` guaranteeing `StageLargeD p s.d s.q` for all `d₀ ≤ s.d`. -/
theorem exists_stageLargeD (p : TCC4Params) :
    ∃ d₀ : ℕ, ∀ (s : SiteSetup p), d₀ ≤ s.d → StageLargeD p s.d s.q := by
  obtain ⟨q₁, hq₁⟩ := exists_nibble_large_q0 p (ε := (1 : ℝ) / 10000) (by norm_num)
  have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  have hσ_pos : 0 < p.σ := p.σ_pos
  have hg_pos : 0 < TCC4Params.g := TCC4Params.g_pos
  have hr_le : p.r ≤ (1 : ℝ) / 100 := by
    unfold TCC4Params.r
    have hε := p.ε₀_le
    linarith
  -- Choose `q₂` so that `(2 / cH) * (log q)^3 ≤ q^(1/2)`, via `exists_log_pow_le_rpow`.
  let cH : ℝ := (28 : ℝ) / 100 / (p.B : ℝ)
  have hcH : 0 < cH := by dsimp [cH]; positivity
  obtain ⟨q₂, hq₂⟩ := exists_log_pow_le_rpow 3 (ε := (1 : ℝ) / 2) (C := 2 / cH) (by norm_num) (by positivity)
  -- Choose `q₃` so that `((2B + 5) * B / (0.9 * min(σ/40, g/1000))) ≤ log q`.
  let Mlog : ℝ := ((2 * p.B + 5 : ℕ) : ℝ) * (p.B : ℝ) / ((9 : ℝ) / 10 * min (p.σ / 40) (TCC4Params.g / 1000))
  have hMlog_pos : 0 < Mlog := by
    have hmin : 0 < min (p.σ / 40) (TCC4Params.g / 1000) := lt_min (by positivity) (by positivity)
    dsimp [Mlog]; positivity
  let q₃ : ℕ := Nat.ceil (Real.exp (max 1 Mlog)) + 10
  let q₄ : ℕ := Nat.ceil (max (400 * (p.B : ℝ)) (max (200 / p.σ * (p.B : ℝ)) (100 * (p.B : ℝ) + 4 / cH ^ 2))) + 10
  let d₀ : ℕ := max (max q₁ q₂) (max q₃ q₄)
  refine ⟨d₀, fun s hd => ?_⟩
  have hq_ge_d₀ : d₀ ≤ s.q := le_trans hd (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self s.d) s.hq_lo))
  have hq1 : q₁ ≤ s.q := (le_max_left _ _).trans ((le_max_left _ _).trans hq_ge_d₀)
  have hq2 : q₂ ≤ s.q := (le_max_right _ _).trans ((le_max_left _ _).trans hq_ge_d₀)
  have hq3 : q₃ ≤ s.q := (le_max_left _ _).trans ((le_max_right _ _).trans hq_ge_d₀)
  have hq4 : q₄ ≤ s.q := (le_max_right _ _).trans ((le_max_right _ _).trans hq_ge_d₀)
  obtain ⟨hlarge, hvac, hmarg⟩ := hq₁ s.q hq1
  have hq_ge3 : 3 ≤ s.q := le_trans (by omega : 3 ≤ q₃) hq3
  have hq_pos : (0 : ℝ) < (s.q : ℝ) := by exact_mod_cast (by omega : 0 < s.q)
  have hq4_real : max (400 * (p.B : ℝ)) (max (200 / p.σ * (p.B : ℝ)) (100 * (p.B : ℝ) + 4 / cH ^ 2)) ≤ (s.q : ℝ) := by
    have h1 : max (400 * (p.B : ℝ)) (max (200 / p.σ * (p.B : ℝ)) (100 * (p.B : ℝ) + 4 / cH ^ 2)) ≤
        (Nat.ceil (max (400 * (p.B : ℝ)) (max (200 / p.σ * (p.B : ℝ)) (100 * (p.B : ℝ) + 4 / cH ^ 2))) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (max (400 * (p.B : ℝ)) (max (200 / p.σ * (p.B : ℝ)) (100 * (p.B : ℝ) + 4 / cH ^ 2))) : ℝ) ≤ (s.q : ℝ) :=
      Nat.cast_le.2 (le_trans (Nat.le_add_right _ 10) hq4)
    linarith
  have hq_ge_400B : 400 * (p.B : ℝ) ≤ (s.q : ℝ) := (le_max_left _ _).trans hq4_real
  have hq_ge_sig : 200 / p.σ * (p.B : ℝ) ≤ (s.q : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hq4_real)
  have hq_ge_cH : 100 * (p.B : ℝ) + 4 / cH ^ 2 ≤ (s.q : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hq4_real)
  have hbin_lo : (9 : ℝ) / 10 * (s.q : ℝ) / (p.B : ℝ) ≤ ((p.mainN s.q / p.B : ℕ) : ℝ) := by
    have hdiv_ge : (p.mainN s.q : ℝ) / (p.B : ℝ) - 1 ≤ ((p.mainN s.q / p.B : ℕ) : ℝ) := by
      have hmod : (p.mainN s.q / p.B) * p.B + p.mainN s.q % p.B = p.mainN s.q := by
        rw [mul_comm]; exact Nat.div_add_mod _ _
      have hrem : p.mainN s.q % p.B < p.B := Nat.mod_lt _ p.B_pos
      have h1 : ((p.mainN s.q : ℝ)) < (((p.mainN s.q / p.B : ℕ) : ℝ) + 1) * (p.B : ℝ) := by
        have : p.mainN s.q < (p.mainN s.q / p.B + 1) * p.B := by nlinarith
        exact_mod_cast this
      rw [sub_le_iff_le_add, div_le_iff₀ hB_pos]
      linarith
    have hmain : (99 : ℝ) / 100 * (s.q : ℝ) ≤ (p.mainN s.q : ℝ) := by
      have := mainN_ge_half_q p (q := s.q)
      nlinarith
    have hdiv2 : (99 : ℝ) / 100 * (s.q : ℝ) / (p.B : ℝ) ≤ (p.mainN s.q : ℝ) / (p.B : ℝ) :=
      div_le_div_of_nonneg_right hmain hB_pos.le
    have h1_le : (1 : ℝ) ≤ (9 : ℝ) / 100 * (s.q : ℝ) / (p.B : ℝ) := by
      rw [le_div_iff₀ hB_pos]; linarith
    have hsplit : (99 : ℝ) / 100 * (s.q : ℝ) / (p.B : ℝ) =
        (9 : ℝ) / 10 * (s.q : ℝ) / (p.B : ℝ) + (9 : ℝ) / 100 * (s.q : ℝ) / (p.B : ℝ) := by ring
    linarith
  have hbin_ge_200 : (200 : ℝ) ≤ ((p.mainN s.q / p.B : ℕ) : ℝ) := by
    have : (200 : ℝ) ≤ (9 : ℝ) / 10 * (s.q : ℝ) / (p.B : ℝ) := by
      rw [le_div_iff₀ hB_pos]; linarith
    linarith
  have hbin_sigma : (1 : ℝ) ≤ (1 : ℝ) / 100 * p.σ * ((p.mainN s.q / p.B : ℕ) : ℝ) := by
    have h1 : (9 : ℝ) / 10 * (s.q : ℝ) / (p.B : ℝ) ≥ 180 / p.σ := by
      rw [ge_iff_le, le_div_iff₀ hB_pos]
      have hmul := mul_le_mul_of_nonneg_left hq_ge_sig (by norm_num : (0 : ℝ) ≤ 9 / 10)
      have hsimp : (9 : ℝ) / 10 * (200 / p.σ * (p.B : ℝ)) = 180 / p.σ * (p.B : ℝ) := by ring
      linarith
    have h2 : (1 : ℝ) / 100 * p.σ * (180 / p.σ) = (18 : ℝ) / 10 := by field_simp [hσ_pos.ne']; norm_num
    nlinarith
  have hlog_ge : max 1 Mlog ≤ Real.log (s.q : ℝ) := by
    have hexp : Real.exp (max 1 Mlog) ≤ (s.q : ℝ) := by
      have h1 : Real.exp (max 1 Mlog) ≤ (Nat.ceil (Real.exp (max 1 Mlog)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp (max 1 Mlog)) : ℝ) ≤ (s.q : ℝ) :=
        Nat.cast_le.2 (le_trans (Nat.le_add_right _ 10) hq3)
      linarith
    have := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log (s.q : ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlog_ge)
  have hh_le_bin : nibbleH s.q ≤ Nat.floor ((32 : ℝ) / 100 * ((p.mainN s.q / p.B : ℕ) : ℝ)) := by
    apply Nat.le_floor
    have hlog3 : (Real.log (s.q : ℝ)) ^ 3 ≤ (cH / 2) * (s.q : ℝ) ^ ((1 : ℝ) / 2) := by
      have hraw := hq₂ s.q hq2
      have hmul := mul_le_mul_of_nonneg_left hraw (show 0 ≤ cH / 2 by positivity)
      have hL : cH / 2 * (2 / cH * (Real.log (s.q : ℝ)) ^ 3) = (Real.log (s.q : ℝ)) ^ 3 := by
        field_simp [hcH.ne']
      linarith
    have hsq_le_q : (s.q : ℝ) ^ ((1 : ℝ) / 2) ≤ (s.q : ℝ) := by
      have hq1_r : (1 : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast (by omega : 1 ≤ s.q)
      simpa using Real.rpow_le_rpow_of_exponent_le hq1_r (show (1 : ℝ) / 2 ≤ 1 by norm_num)
    have hceil : (nibbleH s.q : ℝ) < (Real.log (s.q : ℝ)) ^ 3 + 1 := by
      unfold nibbleH; exact Nat.ceil_lt_add_one (by positivity)
    have h1_le : (1 : ℝ) ≤ (cH / 2) * (s.q : ℝ) := by
      have hq_cH2 : 4 / cH ^ 2 ≤ (s.q : ℝ) := by linarith
      have h1 : 2 / cH ≤ (s.q : ℝ) := by
        have hpos : 0 < cH := hcH
        have hcH_le1 : cH ≤ 1 := by
          dsimp [cH]; rw [div_le_one hB_pos]; linarith [B_ge_real p]
        have : 2 / cH ≤ 4 / cH ^ 2 := by
          rw [div_le_div_iff₀ hpos (sq_pos_of_pos hpos)]
          nlinarith
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ cH / 2 by positivity)
      have hsimp : cH / 2 * (2 / cH) = 1 := by field_simp [hcH.ne']
      linarith
    have hlog3_q : (Real.log (s.q : ℝ)) ^ 3 ≤ (cH / 2) * (s.q : ℝ) :=
      hlog3.trans (mul_le_mul_of_nonneg_left hsq_le_q (by positivity))
    have htot : (nibbleH s.q : ℝ) ≤ cH * (s.q : ℝ) := by linarith
    have hbound : cH * (s.q : ℝ) ≤ (32 : ℝ) / 100 * ((p.mainN s.q / p.B : ℕ) : ℝ) := by
      have h1 : cH * (s.q : ℝ) = (28 : ℝ) / 100 * (s.q : ℝ) / (p.B : ℝ) := by dsimp [cH]; ring
      have h2 : (32 : ℝ) / 100 * ((9 : ℝ) / 10 * (s.q : ℝ) / (p.B : ℝ)) =
          (288 : ℝ) / 1000 * (s.q : ℝ) / (p.B : ℝ) := by ring
      have h3 : (28 : ℝ) / 100 * (s.q : ℝ) / (p.B : ℝ) ≤ (288 : ℝ) / 1000 * (s.q : ℝ) / (p.B : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hB_pos.le
      have h4 : (32 : ℝ) / 100 * ((9 : ℝ) / 10 * (s.q : ℝ) / (p.B : ℝ)) ≤
          (32 : ℝ) / 100 * ((p.mainN s.q / p.B : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hbin_lo (by norm_num)
      linarith
    linarith
  have hq_log_small :
      ((2 * p.B + 5 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) ≤
        min (p.σ / 40) (TCC4Params.g / 1000) * ((p.mainN s.q / p.B : ℕ) : ℝ) := by
    have hM : Mlog ≤ Real.log (s.q : ℝ) := (le_max_right _ _).trans hlog_ge
    have hmin_pos : 0 < min (p.σ / 40) (TCC4Params.g / 1000) := lt_min (by positivity) (by positivity)
    have hden_pos : 0 < (9 : ℝ) / 10 * min (p.σ / 40) (TCC4Params.g / 1000) := by positivity
    have hstep : ((2 * p.B + 5 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) ≤
        min (p.σ / 40) (TCC4Params.g / 1000) * ((9 : ℝ) / 10 * (s.q : ℝ) / (p.B : ℝ)) := by
      have hM' : ((2 * p.B + 5 : ℕ) : ℝ) * (p.B : ℝ) ≤
          Real.log (s.q : ℝ) * ((9 : ℝ) / 10 * min (p.σ / 40) (TCC4Params.g / 1000)) :=
        (div_le_iff₀ hden_pos).1 hM
      have hmul := mul_le_mul_of_nonneg_right hM' hq_pos.le
      have hdiv := div_le_div_of_nonneg_right hmul (mul_pos hlog_pos hB_pos).le
      have hL : ((2 * p.B + 5 : ℕ) : ℝ) * (p.B : ℝ) * (s.q : ℝ) / (Real.log (s.q : ℝ) * (p.B : ℝ)) =
          ((2 * p.B + 5 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) := by
        field_simp [hlog_pos.ne', hB_pos.ne']
      have hR : Real.log (s.q : ℝ) * ((9 : ℝ) / 10 * min (p.σ / 40) (TCC4Params.g / 1000)) * (s.q : ℝ) /
          (Real.log (s.q : ℝ) * (p.B : ℝ)) =
          min (p.σ / 40) (TCC4Params.g / 1000) * ((9 : ℝ) / 10 * (s.q : ℝ) / (p.B : ℝ)) := by
        field_simp [hlog_pos.ne', hB_pos.ne']
      linarith
    exact hstep.trans (mul_le_mul_of_nonneg_left hbin_lo hmin_pos.le)
  exact ⟨hq_ge3, s.hq_lo, s.hq_hi, hlarge, hvac, hmarg, hbin_lo, hbin_ge_200, hbin_sigma, hh_le_bin, hq_log_small⟩

/-- Exact cardinality bounds for `binSize p q k = |{c : Fin (mainN q) | c % B = k}|`:
`mainN q / B ≤ binSize p q k ≤ mainN q / B + 1`. -/
lemma binSize_bounds (p : TCC4Params) (q : ℕ) (k : Fin p.B) :
    p.mainN q / p.B ≤ binSize p q k ∧ binSize p q k ≤ p.mainN q / p.B + 1 := by
  classical
  let n := p.mainN q
  let B := p.B
  have hB : 0 < B := p.B_pos
  have hk : k.1 < B := k.2
  have hlo : n / B ≤ binSize p q k := by
    let f : Fin (n / B) → Fin n := fun t =>
      ⟨t.1 * B + k.1, by
        have h1 : t.1 + 1 ≤ n / B := t.2
        have h2 : (t.1 + 1) * B ≤ (n / B) * B := Nat.mul_le_mul_right B h1
        have h3 : (n / B) * B ≤ n := Nat.div_mul_le_self n B
        have h4 : t.1 * B + k.1 < (t.1 + 1) * B := by
          rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left hk _
        exact lt_of_lt_of_le h4 (h2.trans h3)⟩
    have hf_inj : Function.Injective f := by
      intro t₁ t₂ h
      have hv := congrArg Fin.val h
      dsimp [f] at hv
      have : t₁.1 * B = t₂.1 * B := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hB this)
    have hsub : Finset.univ.image f ⊆ colorBin p q k := by
      intro c hc
      rcases Finset.mem_image.1 hc with ⟨t, _, rfl⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.ext ?_⟩
      change (t.1 * B + k.1) % B = k.1
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk]
    calc
      n / B = (Finset.univ : Finset (Fin (n / B))).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (colorBin p q k).card := Finset.card_le_card hsub
  have hhi : binSize p q k ≤ n / B + 1 := by
    let g : {c : Fin n // c ∈ colorBin p q k} → Fin (n / B + 1) := fun c =>
      ⟨c.1.1 / B, Nat.lt_succ_of_le (Nat.div_le_div_right c.1.2.le)⟩
    have hg_inj : Function.Injective g := by
      intro c₁ c₂ h
      have hq : c₁.1.1 / B = c₂.1.1 / B := congrArg Fin.val h
      have hr₁ : c₁.1.1 % B = k.1 := congrArg Fin.val (Finset.mem_filter.1 c₁.2).2
      have hr₂ : c₂.1.1 % B = k.1 := congrArg Fin.val (Finset.mem_filter.1 c₂.2).2
      apply Subtype.ext; apply Fin.ext
      have h1 := Nat.div_add_mod c₁.1.1 B
      have h2 := Nat.div_add_mod c₂.1.1 B
      rw [← h1, ← h2, hq, hr₁, hr₂]
    calc
      binSize p q k = Fintype.card {c : Fin n // c ∈ colorBin p q k} := (Fintype.card_coe _).symm
      _ ≤ Fintype.card (Fin (n / B + 1)) := Fintype.card_le_of_injective g hg_inj
      _ = n / B + 1 := Fintype.card_fin _
  exact ⟨hlo, hhi⟩

lemma binSize_le_q (p : TCC4Params) (q : ℕ) (k : Fin p.B) : binSize p q k ≤ q := by
  calc
    binSize p q k ≤ (Finset.univ : Finset (Fin (p.mainN q))).card := Finset.card_le_univ _
    _ = p.mainN q := Fintype.card_fin _
    _ ≤ q := Nat.sub_le _ _

/-! ### 2. `realHead` / `targetHead` Injectivity & Uniqueness -/

section TargetHeadProps

variable {p : TCC4Params} (s : SiteSetup p)

lemma realHead_spec {u : Fin s.N} {c : Fin s.q} {w : Fin s.N}
    (h : s.realHead u c = some w) :
    ∃ hadj : s.G.Adj u w, s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c := by
  classical
  unfold SiteSetup.realHead at h
  split_ifs at h with hex
  · injection h with hw
    rw [← hw]
    exact Classical.choose_spec hex

lemma realHead_eq_some_of_edge {u w : Fin s.N} {c : Fin s.q}
    (hadj : s.G.Adj u w) (hφ : s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c) :
    s.realHead u c = some w := by
  classical
  unfold SiteSetup.realHead
  have hex : ∃ w' : Fin s.N, ∃ hadj' : s.G.Adj u w',
      s.φ_ext ⟨s(u, w'), s.G.mem_edgeSet.2 hadj'⟩ = some c := ⟨w, hadj, hφ⟩
  simp only [hex, dite_true]
  congr 1
  obtain ⟨hadj', hφ'⟩ := Classical.choose_spec hex
  by_contra hne
  have he_ne : (⟨s(u, Classical.choose hex), s.G.mem_edgeSet.2 hadj'⟩ : s.G.edgeSet) ≠
      ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ := by
    intro heq
    have hs : s(u, Classical.choose hex) = s(u, w) := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨_, hw⟩ | ⟨hu1, _⟩
    · exact hne hw
    · exact s.G.ne_of_adj hadj hu1
  exact s.hφ_ext _ _ he_ne ⟨u, by simp, by simp⟩ c hφ' hφ

lemma realHead_unique_color {u w : Fin s.N} {c₁ c₂ : Fin s.q}
    (h₁ : s.realHead u c₁ = some w) (h₂ : s.realHead u c₂ = some w) : c₁ = c₂ := by
  obtain ⟨hadj₁, hφ₁⟩ := realHead_spec s h₁
  obtain ⟨hadj₂, hφ₂⟩ := realHead_spec s h₂
  have hsome : some c₁ = some c₂ := hφ₁.symm.trans hφ₂
  exact Option.some.inj hsome

lemma realHead_injective_vertex {u₁ u₂ w : Fin s.N} {c : Fin s.q}
    (h₁ : s.realHead u₁ c = some w) (h₂ : s.realHead u₂ c = some w) : u₁ = u₂ := by
  obtain ⟨hadj₁, hφ₁⟩ := realHead_spec s h₁
  obtain ⟨hadj₂, hφ₂⟩ := realHead_spec s h₂
  by_contra hne
  have he_ne : (⟨s(u₁, w), s.G.mem_edgeSet.2 hadj₁⟩ : s.G.edgeSet) ≠
      ⟨s(u₂, w), s.G.mem_edgeSet.2 hadj₂⟩ := by
    intro heq
    have hs : s(u₁, w) = s(u₂, w) := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨hu, _⟩ | ⟨hu1, _⟩
    · exact hne hu
    · exact s.G.ne_of_adj hadj₁ hu1
  exact s.hφ_ext _ _ he_ne ⟨w, by simp, by simp⟩ c hφ₁ hφ₂

lemma targetHead_eq_inl_iff {u : {v : Fin s.N // v ∈ s.S}} {c : Fin (p.mainN s.q)} {w : Fin s.N} :
    s.targetHead u c = .inl w ↔
      s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c) = some w := by
  unfold SiteSetup.targetHead
  cases h : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c) <;> simp

lemma targetHead_injective_color (u : {v : Fin s.N // v ∈ s.S}) :
    Function.Injective (fun c : Fin (p.mainN s.q) => s.targetHead u c) := by
  intro c₁ c₂ h
  dsimp only at h
  unfold SiteSetup.targetHead at h
  cases h₁ : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c₁) with
  | none =>
    cases h₂ : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c₂) with
    | none =>
      rw [h₁, h₂] at h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      exact h.2
    | some w₂ => rw [h₁, h₂] at h; simp at h
  | some w₁ =>
    cases h₂ : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c₂) with
    | none => rw [h₁, h₂] at h; simp at h
    | some w₂ =>
      rw [h₁, h₂] at h
      injection h with hw
      subst hw
      have hcast := realHead_unique_color s h₁ h₂
      exact Fin.ext (congrArg (fun x : Fin s.q => x.1) hcast)

lemma targetHead_injective_vertex (c : Fin (p.mainN s.q)) :
    Function.Injective (fun u : {v : Fin s.N // v ∈ s.S} => s.targetHead u c) := by
  intro u₁ u₂ h
  dsimp only at h
  unfold SiteSetup.targetHead at h
  cases h₁ : s.realHead u₁.1 (Fin.castLE (Nat.sub_le s.q _) c) with
  | none =>
    cases h₂ : s.realHead u₂.1 (Fin.castLE (Nat.sub_le s.q _) c) with
    | none =>
      rw [h₁, h₂] at h
      simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      exact h.1
    | some w₂ => rw [h₁, h₂] at h; simp at h
  | some w₁ =>
    cases h₂ : s.realHead u₂.1 (Fin.castLE (Nat.sub_le s.q _) c) with
    | none => rw [h₁, h₂] at h; simp at h
    | some w₂ =>
      rw [h₁, h₂] at h
      injection h with hw
      subst hw
      exact Subtype.ext (realHead_injective_vertex s h₁ h₂)

lemma targetHead_adj_of_inl {u : {v : Fin s.N // v ∈ s.S}} {c : Fin (p.mainN s.q)} {w : Fin s.N}
    (h : s.targetHead u c = .inl w) : s.G.Adj u.1 w :=
  (realHead_spec s ((targetHead_eq_inl_iff s).1 h)).1

/-- At most one main color `c` targets a given real head `w` from a given vertex `u`. -/
lemma targetHead_unique_color_real {u : {v : Fin s.N // v ∈ s.S}} {w : Fin s.N}
    {c₁ c₂ : Fin (p.mainN s.q)}
    (h₁ : s.targetHead u c₁ = .inl w) (h₂ : s.targetHead u c₂ = .inl w) : c₁ = c₂ :=
  targetHead_injective_color s u (h₁.trans h₂.symm)

/-! ### 3. Unified Local Graph `LocalAdj` for Polynomial LLL Dependency Bounds -/

/-- Node universe `Fin s.N ⊕ Fin s.numEarly` unifying vertices, ordinary sites, blocks, and early rows. -/
abbrev LocalNode : Type := Fin s.N ⊕ Fin s.numEarly

/-- Unified symmetric local adjacency on `LocalNode` combining `G`, `H`, `earlyMembers`, and
within-block co-membership. Every node has degree `O_p(q)` independent of `N`. -/
def LocalAdj : LocalNode s → LocalNode s → Prop
  | .inl u, .inl v =>
      s.G.Adj u v ∨
      (∃ hu : u ∈ s.S, ∃ hv : v ∈ s.S, s.Ho.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
      (∃ i : Fin s.numBlocks, u ∈ s.blockVerts i ∧ v ∈ s.blockVerts i)
  | .inl u, .inr e =>
      u ∈ s.earlyMembers e ∨ (∃ hu : u ∈ s.S, s.H.Adj (.inl ⟨u, hu⟩) (.inr e))
  | .inr e, .inl u =>
      u ∈ s.earlyMembers e ∨ (∃ hu : u ∈ s.S, s.H.Adj (.inr e) (.inl ⟨u, hu⟩))
  | .inr e₁, .inr e₂ =>
      s.H.Adj (.inr e₁) (.inr e₂)

lemma LocalAdj_symm (a b : LocalNode s) (h : LocalAdj s a b) : LocalAdj s b a := by
  cases a with
  | inl u =>
    cases b with
    | inl v =>
      rcases h with hG | ⟨hu, hv, hH⟩ | ⟨i, hu, hv⟩
      · exact Or.inl hG.symm
      · exact Or.inr (Or.inl ⟨hv, hu, hH.symm⟩)
      · exact Or.inr (Or.inr ⟨i, hv, hu⟩)
    | inr e =>
      rcases h with hm | ⟨hu, hH⟩
      · exact Or.inl hm
      · exact Or.inr ⟨hu, hH.symm⟩
  | inr e =>
    cases b with
    | inl u =>
      rcases h with hm | ⟨hu, hH⟩
      · exact Or.inl hm
      · exact Or.inr ⟨hu, hH.symm⟩
    | inr e₂ => exact h.symm

/-- Canonical uniform `LocalAdj` degree bound `≤ 5 * q + ⌈D_e q⌉`. -/
def localMaxDeg : ℕ := 5 * s.q + Nat.ceil (p.D_e * (s.q : ℝ))

open Classical in
lemma LocalAdj_deg_le (a : LocalNode s) :
    (Finset.univ.filter fun b : LocalNode s => LocalAdj s a b).card ≤ localMaxDeg s := by
  have hd_le_q : s.d ≤ s.q := Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self s.d) s.hq_lo)
  have hblk_le : ∀ i : Fin s.numBlocks, (s.blockVerts i).card ≤ 2 * s.q := by
    intro i
    have h1 := s.hblock_card_hi i
    have hε : p.ε₀ / TCC4Params.a ≤ 1 := by
      unfold TCC4Params.a
      have := p.ε₀_le
      linarith
    have h2 : ((s.blockVerts i).card : ℝ) ≤ (2 * s.q : ℕ) := by
      push_cast; nlinarith
    exact_mod_cast h2
  cases a with
  | inl u =>
    let S_G : Finset (LocalNode s) := (Finset.univ.filter fun v : Fin s.N => s.G.Adj u v).image Sum.inl
    let S_H : Finset (LocalNode s) :=
      if hu : u ∈ s.S then
        (Finset.univ.filter fun y : s.Site => s.H.Adj (.inl ⟨u, hu⟩) y).image
          (fun y => match y with | .inl v => .inl v.1 | .inr e => .inr e)
      else ∅
    let S_blk : Finset (LocalNode s) :=
      if h : ∃ i : Fin s.numBlocks, u ∈ s.blockVerts i then
        (s.blockVerts (Classical.choose h)).image Sum.inl
      else ∅
    let S_em : Finset (LocalNode s) :=
      (Finset.univ.filter fun e : Fin s.numEarly => u ∈ s.earlyMembers e).image Sum.inr
    have hsub : (Finset.univ.filter fun b : LocalNode s => LocalAdj s (.inl u) b) ⊆
        S_G ∪ S_H ∪ S_blk ∪ S_em := by
      intro b hb
      have hadj : LocalAdj s (.inl u) b := (Finset.mem_filter.1 hb).2
      cases b with
      | inl v =>
        rcases hadj with hG | ⟨hu, hv, hH⟩ | ⟨i, hui, hvi⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hG⟩, rfl⟩)))
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          simp only [S_H, hu, dite_true, Finset.mem_image]
          exact ⟨.inl ⟨v, hv⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hH⟩, rfl⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          have hex : ∃ i', u ∈ s.blockVerts i' := ⟨i, hui⟩
          simp only [S_blk, hex, dite_true, Finset.mem_image]
          have hi_eq : Classical.choose hex = i := by
            by_contra hne
            exact Finset.disjoint_left.1 (s.hblocks_disj hne) (Classical.choose_spec hex) hui
          rw [hi_eq]
          exact ⟨v, hvi, rfl⟩
      | inr e =>
        rcases hadj with hm | ⟨hu, hH⟩
        · exact Finset.mem_union_right _ (Finset.mem_image.2
            ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩, rfl⟩)
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          simp only [S_H, hu, dite_true, Finset.mem_image]
          exact ⟨.inr e, Finset.mem_filter.2 ⟨Finset.mem_univ _, hH⟩, rfl⟩
    have hcG : S_G.card ≤ s.q := by
      calc
        S_G.card ≤ (Finset.univ.filter fun v : Fin s.N => s.G.Adj u v).card := Finset.card_image_le
        _ = @SimpleGraph.degree _ s.G u (by classical infer_instance) := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
        _ = s.d := s.hreg u
        _ ≤ s.q := hd_le_q
    have hcH : S_H.card ≤ s.q := by
      dsimp only [S_H]
      split_ifs with hu
      · calc
          ((Finset.univ.filter fun y : s.Site => s.H.Adj (.inl ⟨u, hu⟩) y).image _).card
              ≤ (Finset.univ.filter fun y : s.Site => s.H.Adj (.inl ⟨u, hu⟩) y).card := Finset.card_image_le
          _ = @SimpleGraph.degree _ s.H (.inl ⟨u, hu⟩) (by classical infer_instance) := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
          _ ≤ s.d := s.hH_deg_ord ⟨u, hu⟩
          _ ≤ s.q := hd_le_q
      · simp
    have hcBlk : S_blk.card ≤ 2 * s.q := by
      dsimp only [S_blk]
      split_ifs with hex
      · exact Finset.card_image_le.trans (hblk_le _)
      · simp
    have hcEm : S_em.card ≤ 1 := by
      calc
        S_em.card ≤ (Finset.univ.filter fun e : Fin s.numEarly => u ∈ s.earlyMembers e).card :=
          Finset.card_image_le
        _ ≤ 1 := Finset.card_le_one.2 fun e₁ he₁ e₂ he₂ => by
          by_contra hne
          exact Finset.disjoint_left.1 (s.hearly_disj hne)
            (Finset.mem_filter.1 he₁).2 (Finset.mem_filter.1 he₂).2
    have hq_pos : 1 ≤ s.q := le_trans (Nat.succ_le_succ (Nat.zero_le s.d)) s.hq_lo
    calc
      (Finset.univ.filter fun b : LocalNode s => LocalAdj s (.inl u) b).card
          ≤ (S_G ∪ S_H ∪ S_blk ∪ S_em).card := Finset.card_le_card hsub
      _ ≤ S_G.card + S_H.card + S_blk.card + S_em.card := by
        calc
          (S_G ∪ S_H ∪ S_blk ∪ S_em).card ≤ (S_G ∪ S_H ∪ S_blk).card + S_em.card := Finset.card_union_le _ _
          _ ≤ (S_G ∪ S_H).card + S_blk.card + S_em.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ S_G.card + S_H.card + S_blk.card + S_em.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ ≤ localMaxDeg s := by unfold localMaxDeg; omega
  | inr e =>
    let S_em : Finset (LocalNode s) := (s.earlyMembers e).image Sum.inl
    let S_H : Finset (LocalNode s) :=
      (Finset.univ.filter fun y : s.Site => s.H.Adj (.inr e) y).image
        (fun y => match y with | .inl v => .inl v.1 | .inr e' => .inr e')
    have hsub : (Finset.univ.filter fun b : LocalNode s => LocalAdj s (.inr e) b) ⊆ S_em ∪ S_H := by
      intro b hb
      have hadj : LocalAdj s (.inr e) b := (Finset.mem_filter.1 hb).2
      cases b with
      | inl u =>
        rcases hadj with hm | ⟨hu, hH⟩
        · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨u, hm, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.2
            ⟨.inl ⟨u, hu⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hH⟩, rfl⟩)
      | inr e' =>
        exact Finset.mem_union_right _ (Finset.mem_image.2
          ⟨.inr e', Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩, rfl⟩)
    have hcEm : S_em.card ≤ 2 := Finset.card_image_le.trans (s.hearly_card_hi e)
    have hcH : S_H.card ≤ Nat.ceil (p.D_e * (s.q : ℝ)) := by
      have hdeg := s.hH_deg_early e
      have hle : @SimpleGraph.degree _ s.H (.inr e) (by classical infer_instance) ≤
          Nat.ceil (p.D_e * (s.q : ℝ)) := by
        have : ((@SimpleGraph.degree _ s.H (.inr e) (by classical infer_instance) : ℕ) : ℝ) ≤
            (Nat.ceil (p.D_e * (s.q : ℝ)) : ℝ) := hdeg.trans (Nat.le_ceil _)
        exact_mod_cast this
      have hcard_eq : (Finset.univ.filter fun y : s.Site => s.H.Adj (.inr e) y).card =
          @SimpleGraph.degree _ s.H (.inr e) (by classical infer_instance) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
      exact Finset.card_image_le.trans (hcard_eq.le.trans (by convert hle))
    have hq_pos : 1 ≤ s.q := le_trans (Nat.succ_le_succ (Nat.zero_le s.d)) s.hq_lo
    have hfin : (Finset.univ.filter fun b : LocalNode s => LocalAdj s (.inr e) b).card ≤
        S_em.card + S_H.card := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    unfold localMaxDeg
    omega

end TargetHeadProps

/-! ### 4. Stage-`j` Context, Frozen Lists & `stageDat : FrozenListData` -/

/-- Bundled Stage-`j` inputs for advancing `OrdinaryStageState s j → OrdinaryStageState s (j + 1)`. -/
structure StageCtx (p : TCC4Params) where
  s : SiteSetup p
  j : ℕ
  hj : j < p.B
  st : OrdinaryStageState s j
  hlarge : StageLargeD p s.d s.q

namespace StageCtx

variable {p : TCC4Params} (ctx : StageCtx p)

def jFin : Fin p.B := ⟨ctx.j, ctx.hj⟩

open Classical in
/-- Ordinary sites active in Stage `j`. -/
def Vj : Finset {v : Fin ctx.s.N // v ∈ ctx.s.S} :=
  ctx.st.V_rem.filter fun u => ctx.st.ordStage u = ctx.jFin

/-- Color bin `Q_j` used in Stage `j`. -/
def Qj : Finset (Fin (p.mainN ctx.s.q)) :=
  colorBin p ctx.s.q ctx.jFin

/-- Size `m_j = |Q_j|` of color bin `Q_j`. -/
def mj : ℕ := binSize p ctx.s.q ctx.jFin

/-- Common frozen list size `L_j = ⌊(p_j - σ/4)(1 - g + σ) m_j⌋`. -/
def Lj : ℕ :=
  Nat.floor ((p.pBench ctx.j - p.σ / 4) * (1 - TCC4Params.g + p.σ) * (ctx.mj : ℝ))

open Classical in
/-- Available colors for `u ∈ V_j` in `Q_j` targeting unsaturated heads before Stage `j`. -/
def allowed (u : {v : Fin ctx.s.N // v ∈ ctx.s.S}) : Finset (Fin (p.mainN ctx.s.q)) :=
  (ctx.st.L_rem u ∩ ctx.Qj).filter fun c =>
    ctx.st.I_aux (ctx.s.targetHead u c) < headCapVal (ctx.st.cap (ctx.s.targetHead u c))

lemma mj_ge_div : p.mainN ctx.s.q / p.B ≤ ctx.mj :=
  (binSize_bounds p ctx.s.q ctx.jFin).1

lemma mj_ge_200 : (200 : ℝ) ≤ (ctx.mj : ℝ) :=
  ctx.hlarge.hbin_ge_200.trans (Nat.cast_le.2 ctx.mj_ge_div)

lemma mj_pos : 0 < ctx.mj := by
  have : (0 : ℝ) < (ctx.mj : ℝ) := lt_of_lt_of_le (by norm_num) ctx.mj_ge_200
  exact_mod_cast this

lemma mj_sigma_ge1 : (1 : ℝ) ≤ (1 : ℝ) / 100 * p.σ * (ctx.mj : ℝ) := by
  have h1 := ctx.hlarge.hbin_sigma
  have h2 : ((p.mainN ctx.s.q / p.B : ℕ) : ℝ) ≤ (ctx.mj : ℝ) := Nat.cast_le.2 ctx.mj_ge_div
  have hσ0 := p.σ_pos
  nlinarith

lemma list_factor_ge_0325 :
    (325 : ℝ) / 1000 ≤ (p.pBench ctx.j - p.σ / 4) * (1 - TCC4Params.g + p.σ) := by
  have hp : (33 : ℝ) / 100 < p.pBench ctx.j := pBench_gt_33 p ctx.hj.le
  have hσ0 := p.σ_pos
  have hσ_le : p.σ ≤ (1 : ℝ) / 1000 := by
    unfold TCC4Params.σ
    have := p.ε₀_le
    linarith
  have hg : TCC4Params.g < (1 : ℝ) / 100 := TCC4Params.g_lt_γ
  nlinarith

lemma Lj_ge_032_mj : (32 : ℝ) / 100 * (ctx.mj : ℝ) ≤ (ctx.Lj : ℝ) := by
  have h1 := ctx.list_factor_ge_0325
  have h2 := ctx.mj_ge_200
  have hfl : (p.pBench ctx.j - p.σ / 4) * (1 - TCC4Params.g + p.σ) * (ctx.mj : ℝ) - 1 < (ctx.Lj : ℝ) := by
    unfold Lj; linarith [Nat.lt_floor_add_one ((p.pBench ctx.j - p.σ / 4) * (1 - TCC4Params.g + p.σ) * (ctx.mj : ℝ))]
  nlinarith

lemma Lj_pos : 0 < ctx.Lj := by
  have h1 := ctx.Lj_ge_032_mj
  have h2 := ctx.mj_ge_200
  have : (0 : ℝ) < (ctx.Lj : ℝ) := by linarith
  exact_mod_cast this

lemma nibbleH_le_Lj : nibbleH ctx.s.q ≤ ctx.Lj := by
  have h1 := ctx.hlarge.hh_le_bin
  have h2 : (Nat.floor ((32 : ℝ) / 100 * ((p.mainN ctx.s.q / p.B : ℕ) : ℝ)) : ℝ) ≤
      (32 : ℝ) / 100 * ((p.mainN ctx.s.q / p.B : ℕ) : ℝ) := Nat.floor_le (by positivity)
  have h3 : ((p.mainN ctx.s.q / p.B : ℕ) : ℝ) ≤ (ctx.mj : ℝ) := Nat.cast_le.2 ctx.mj_ge_div
  have h4 := ctx.Lj_ge_032_mj
  have h5 : (nibbleH ctx.s.q : ℝ) ≤ (ctx.Lj : ℝ) := by
    have : (nibbleH ctx.s.q : ℝ) ≤ (Nat.floor ((32 : ℝ) / 100 * ((p.mainN ctx.s.q / p.B : ℕ) : ℝ)) : ℝ) :=
      Nat.cast_le.2 h1
    linarith
  exact_mod_cast h5

/-- Key Lemma 5.2 → Section 6 bridge: `log (2 / α) / L_j ≤ h_* / m_j`. -/
lemma log_two_div_α_div_Lj_le :
    Real.log (2 / p.α) / (ctx.Lj : ℝ) ≤ (p.hstar : ℝ) / (ctx.mj : ℝ) := by
  have h1 := log_two_div_α_lt_032_hstar p
  have h2 := ctx.Lj_ge_032_mj
  have hLpos : (0 : ℝ) < (ctx.Lj : ℝ) := Nat.cast_pos.2 ctx.Lj_pos
  have hmpos : (0 : ℝ) < (ctx.mj : ℝ) := Nat.cast_pos.2 ctx.mj_pos
  rw [div_le_div_iff₀ hLpos hmpos]
  nlinarith

/-- Lower bound on `Lj`: `p_j * (1 - g) * m_j ≤ L_j`. -/
lemma pBench_one_sub_g_mj_le_Lj :
    p.pBench ctx.j * (1 - TCC4Params.g) * (ctx.mj : ℝ) ≤ (ctx.Lj : ℝ) := by
  have hm := list_vs_coldeg_margin p ctx.hj.le
  have hD : 1 < p.Dstar := p.Dstar_gt_one
  have hp0 : 0 < p.pBench ctx.j := lt_trans (by norm_num) (pBench_gt_33 p ctx.hj.le)
  have hg0 : 0 < 1 - TCC4Params.g := by
    have := TCC4Params.g_lt_γ; unfold TCC4Params.γ at this; linarith
  have hmul : p.pBench ctx.j * (1 - TCC4Params.g) < p.pBench ctx.j * (1 - TCC4Params.g) * p.Dstar := by
    nlinarith [mul_pos hp0 hg0]
  have hfl : (p.pBench ctx.j - p.σ / 4) * (1 - TCC4Params.g + p.σ) * (ctx.mj : ℝ) - 1 < (ctx.Lj : ℝ) := by
    unfold Lj; linarith [Nat.lt_floor_add_one ((p.pBench ctx.j - p.σ / 4) * (1 - TCC4Params.g + p.σ) * (ctx.mj : ℝ))]
  have hsig := ctx.mj_sigma_ge1
  nlinarith

/-- Helper: counting unsaturated heads inside any `Hset : Finset s.Head` satisfying `hhead_types` and `htails`. -/
lemma nonfull_count_bounds (Hset : Finset ctx.s.Head)
    (htypes : ∀ b' : Fin 2,
      let π : ℝ := if b' = 0 then TCC4Params.π₁ else TCC4Params.π₂
      |((Hset.filter fun h => ctx.st.cap h = b').card : ℝ) - π * (Hset.card : ℝ)| ≤
        (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ))
    (htails : ∀ b' : Fin 2,
      let nb := Hset.filter fun h => ctx.st.cap h = b'
      |((nb.filter fun h => b'.1 + 1 ≤ ctx.st.I_aux h).card : ℝ) -
          (nb.card : ℝ) * p.QBench ctx.j (b'.1 + 1)| ≤
        (ctx.j : ℝ) * p.v₀ * (nb.card : ℝ) +
          ((ctx.j + 1 : ℕ) : ℝ) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ))) :
    let nonfull := Hset.filter fun h => ctx.st.I_aux h < headCapVal (ctx.st.cap h)
    (p.pBench ctx.j - (ctx.j : ℝ) * p.v₀) * (Hset.card : ℝ) -
        ((2 * ctx.j + 4 : ℕ) : ℝ) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) ≤ (nonfull.card : ℝ) ∧
    (nonfull.card : ℝ) ≤
      (p.pBench ctx.j + (ctx.j : ℝ) * p.v₀) * (Hset.card : ℝ) +
        ((2 * ctx.j + 4 : ℕ) : ℝ) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) := by
  classical
  intro nonfull
  let nb0 := Hset.filter fun h => ctx.st.cap h = 0
  let nb1 := Hset.filter fun h => ctx.st.cap h = 1
  have hdisj : Disjoint nb0 nb1 := by
    rw [Finset.disjoint_left]; intro h h0 h1
    have e0 := (Finset.mem_filter.1 h0).2
    have e1 := (Finset.mem_filter.1 h1).2
    rw [e0] at e1; exact absurd e1 (by decide)
  have hunion : nb0 ∪ nb1 = Hset := by
    ext h; simp only [nb0, nb1, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hh, _⟩ | ⟨hh, _⟩) <;> exact hh
    · intro hh
      have hcap2 : ctx.st.cap h = 0 ∨ ctx.st.cap h = 1 := by
        rcases hcap : ctx.st.cap h with ⟨n, hn⟩
        have hcases : n = 0 ∨ n = 1 := by omega
        rcases hcases with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hcap2 with hcap | hcap
      · exact Or.inl ⟨hh, hcap⟩
      · exact Or.inr ⟨hh, hcap⟩
  have hsum_nb : (nb0.card : ℝ) + (nb1.card : ℝ) = (Hset.card : ℝ) := by
    have : nb0.card + nb1.card = Hset.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact_mod_cast this
  have hnf_split : (nonfull.card : ℝ) =
      ((nb0.card : ℝ) - ((nb0.filter fun h => 1 ≤ ctx.st.I_aux h).card : ℝ)) +
      ((nb1.card : ℝ) - ((nb1.filter fun h => 2 ≤ ctx.st.I_aux h).card : ℝ)) := by
    have hpart : nonfull =
        (nb0.filter fun h => ¬ (1 ≤ ctx.st.I_aux h)) ∪
        (nb1.filter fun h => ¬ (2 ≤ ctx.st.I_aux h)) := by
      ext h
      dsimp only [nonfull, nb0, nb1]
      simp only [Finset.mem_union, Finset.mem_filter]
      unfold headCapVal
      constructor
      · rintro ⟨hh, hlt⟩
        have hcap2 : ctx.st.cap h = 0 ∨ ctx.st.cap h = 1 := by
          rcases hcap : ctx.st.cap h with ⟨n, hn⟩
          have hcases : n = 0 ∨ n = 1 := by omega
          rcases hcases with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hcap2 with hcap | hcap
        · rw [hcap] at hlt; exact Or.inl ⟨⟨hh, hcap⟩, by omega⟩
        · rw [hcap] at hlt; exact Or.inr ⟨⟨hh, hcap⟩, by omega⟩
      · rintro (⟨⟨hh, hcap⟩, hlt⟩ | ⟨⟨hh, hcap⟩, hlt⟩) <;> rw [hcap] <;> exact ⟨hh, by omega⟩
    have hdisj_nf : Disjoint (nb0.filter fun h => ¬ (1 ≤ ctx.st.I_aux h))
        (nb1.filter fun h => ¬ (2 ≤ ctx.st.I_aux h)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
    have h0 : (nb0.filter fun h => ¬ (1 ≤ ctx.st.I_aux h)).card +
        (nb0.filter fun h => 1 ≤ ctx.st.I_aux h).card = nb0.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 => h1 h2)]
      congr 1; ext h; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have h1 : (nb1.filter fun h => ¬ (2 ≤ ctx.st.I_aux h)).card +
        (nb1.filter fun h => 2 ≤ ctx.st.I_aux h).card = nb1.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 => h1 h2)]
      congr 1; ext h; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have htot : nonfull.card =
        (nb0.filter fun h => ¬ (1 ≤ ctx.st.I_aux h)).card +
        (nb1.filter fun h => ¬ (2 ≤ ctx.st.I_aux h)).card := by
      rw [hpart, Finset.card_union_of_disjoint hdisj_nf]
    have h0r : ((nb0.filter fun h => ¬ (1 ≤ ctx.st.I_aux h)).card : ℝ) +
        ((nb0.filter fun h => 1 ≤ ctx.st.I_aux h).card : ℝ) = (nb0.card : ℝ) := by exact_mod_cast h0
    have h1r : ((nb1.filter fun h => ¬ (2 ≤ ctx.st.I_aux h)).card : ℝ) +
        ((nb1.filter fun h => 2 ≤ ctx.st.I_aux h).card : ℝ) = (nb1.card : ℝ) := by exact_mod_cast h1
    have htotr : (nonfull.card : ℝ) =
        ((nb0.filter fun h => ¬ (1 ≤ ctx.st.I_aux h)).card : ℝ) +
        ((nb1.filter fun h => ¬ (2 ≤ ctx.st.I_aux h)).card : ℝ) := by exact_mod_cast htot
    linarith
  have ht0 : -((ctx.j : ℝ) * p.v₀ * (nb0.card : ℝ) + ((ctx.j + 1 : ℕ) : ℝ) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ))) ≤
      ((nb0.filter fun h => 1 ≤ ctx.st.I_aux h).card : ℝ) - (nb0.card : ℝ) * p.QBench ctx.j 1 ∧
      ((nb0.filter fun h => 1 ≤ ctx.st.I_aux h).card : ℝ) - (nb0.card : ℝ) * p.QBench ctx.j 1 ≤
      (ctx.j : ℝ) * p.v₀ * (nb0.card : ℝ) + ((ctx.j + 1 : ℕ) : ℝ) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) := by
    have h := htails 0
    simp only [Fin.val_zero, zero_add] at h
    rw [abs_le] at h
    exact h
  have ht1 : -((ctx.j : ℝ) * p.v₀ * (nb1.card : ℝ) + ((ctx.j + 1 : ℕ) : ℝ) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ))) ≤
      ((nb1.filter fun h => 2 ≤ ctx.st.I_aux h).card : ℝ) - (nb1.card : ℝ) * p.QBench ctx.j 2 ∧
      ((nb1.filter fun h => 2 ≤ ctx.st.I_aux h).card : ℝ) - (nb1.card : ℝ) * p.QBench ctx.j 2 ≤
      (ctx.j : ℝ) * p.v₀ * (nb1.card : ℝ) + ((ctx.j + 1 : ℕ) : ℝ) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) := by
    have h := htails 1
    simp only [Fin.val_one, Nat.reduceAdd] at h
    rw [abs_le] at h
    exact h
  have hty0 : -((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) ≤ (nb0.card : ℝ) - TCC4Params.π₁ * (Hset.card : ℝ) ∧
      (nb0.card : ℝ) - TCC4Params.π₁ * (Hset.card : ℝ) ≤ (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) := by
    have h := htypes 0
    simp only [ite_true] at h
    rw [abs_le] at h
    exact h
  have hty1 : -((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) ≤ (nb1.card : ℝ) - TCC4Params.π₂ * (Hset.card : ℝ) ∧
      (nb1.card : ℝ) - TCC4Params.π₂ * (Hset.card : ℝ) ≤ (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) := by
    have h := htypes 1
    simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false] at h
    rw [abs_le] at h
    exact h
  have hQ1 := QBench_bounds p ctx.hj.le 1
  have hQ2 := QBench_bounds p ctx.hj.le 2
  have hp_eq : p.pBench ctx.j =
      TCC4Params.π₁ * (1 - p.QBench ctx.j 1) + TCC4Params.π₂ * (1 - p.QBench ctx.j 2) :=
    pBench_eq_QBench p ctx.j
  have h1Q1_0 : 0 ≤ 1 - p.QBench ctx.j 1 := by linarith [hQ1.2]
  have h1Q1_1 : 1 - p.QBench ctx.j 1 ≤ 1 := by linarith [hQ1.1]
  have h1Q2_0 : 0 ≤ 1 - p.QBench ctx.j 2 := by linarith [hQ2.2]
  have h1Q2_1 : 1 - p.QBench ctx.j 2 ≤ 1 := by linarith [hQ2.1]
  have hqlog_nn : 0 ≤ (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) := by
    have hlog_pos : 0 < Real.log (ctx.s.q : ℝ) := Real.log_pos (by
      have : (3 : ℝ) ≤ (ctx.s.q : ℝ) := by exact_mod_cast ctx.hlarge.hq_ge3
      linarith)
    positivity
  have hcast_j : ((2 * ctx.j + 4 : ℕ) : ℝ) = 2 * ((ctx.j + 1 : ℕ) : ℝ) + 2 := by push_cast; ring
  have hmul_sum : (ctx.j : ℝ) * p.v₀ * (nb0.card : ℝ) + (ctx.j : ℝ) * p.v₀ * (nb1.card : ℝ) =
      (ctx.j : ℝ) * p.v₀ * (Hset.card : ℝ) := by rw [← mul_add, hsum_nb]
  have hexp_lo :
      (TCC4Params.π₁ * (1 - p.QBench ctx.j 1) + TCC4Params.π₂ * (1 - p.QBench ctx.j 2) - (ctx.j : ℝ) * p.v₀) *
        (Hset.card : ℝ) =
      TCC4Params.π₁ * (Hset.card : ℝ) * (1 - p.QBench ctx.j 1) +
      TCC4Params.π₂ * (Hset.card : ℝ) * (1 - p.QBench ctx.j 2) -
      (ctx.j : ℝ) * p.v₀ * (Hset.card : ℝ) := by ring
  have hexp_hi :
      (TCC4Params.π₁ * (1 - p.QBench ctx.j 1) + TCC4Params.π₂ * (1 - p.QBench ctx.j 2) + (ctx.j : ℝ) * p.v₀) *
        (Hset.card : ℝ) =
      TCC4Params.π₁ * (Hset.card : ℝ) * (1 - p.QBench ctx.j 1) +
      TCC4Params.π₂ * (Hset.card : ℝ) * (1 - p.QBench ctx.j 2) +
      (ctx.j : ℝ) * p.v₀ * (Hset.card : ℝ) := by ring
  constructor
  · rw [hnf_split, hp_eq, hcast_j, hexp_lo]
    have hsub0 : TCC4Params.π₁ * (Hset.card : ℝ) * (1 - p.QBench ctx.j 1) - (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) ≤
        (nb0.card : ℝ) * (1 - p.QBench ctx.j 1) := by
      have hm1 := mul_le_mul_of_nonneg_right hty0.1 h1Q1_0
      have hm2 := mul_le_mul_of_nonneg_left h1Q1_1 hqlog_nn
      linarith
    have hsub1 : TCC4Params.π₂ * (Hset.card : ℝ) * (1 - p.QBench ctx.j 2) - (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) ≤
        (nb1.card : ℝ) * (1 - p.QBench ctx.j 2) := by
      have hm1 := mul_le_mul_of_nonneg_right hty1.1 h1Q2_0
      have hm2 := mul_le_mul_of_nonneg_left h1Q2_1 hqlog_nn
      linarith
    have hnb0_id : (nb0.card : ℝ) - (nb0.card : ℝ) * p.QBench ctx.j 1 = (nb0.card : ℝ) * (1 - p.QBench ctx.j 1) := by ring
    have hnb1_id : (nb1.card : ℝ) - (nb1.card : ℝ) * p.QBench ctx.j 2 = (nb1.card : ℝ) * (1 - p.QBench ctx.j 2) := by ring
    linarith [ht0.2, ht1.2]
  · rw [hnf_split, hp_eq, hcast_j, hexp_hi]
    have hadd0 : (nb0.card : ℝ) * (1 - p.QBench ctx.j 1) ≤
        TCC4Params.π₁ * (Hset.card : ℝ) * (1 - p.QBench ctx.j 1) + (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_right hty0.2 h1Q1_0
      have hm2 := mul_le_mul_of_nonneg_left h1Q1_1 hqlog_nn
      linarith
    have hadd1 : (nb1.card : ℝ) * (1 - p.QBench ctx.j 2) ≤
        TCC4Params.π₂ * (Hset.card : ℝ) * (1 - p.QBench ctx.j 2) + (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_right hty1.2 h1Q2_0
      have hm2 := mul_le_mul_of_nonneg_left h1Q2_1 hqlog_nn
      linarith
    have hnb0_id : (nb0.card : ℝ) - (nb0.card : ℝ) * p.QBench ctx.j 1 = (nb0.card : ℝ) * (1 - p.QBench ctx.j 1) := by ring
    have hnb1_id : (nb1.card : ℝ) - (nb1.card : ℝ) * p.QBench ctx.j 2 = (nb1.card : ℝ) * (1 - p.QBench ctx.j 2) := by ring
    linarith [ht0.1, ht1.1]

/-- Available list lower bound: `L_j ≤ (allowed u).card` for every `u ∈ V_j`. -/
lemma Lj_le_allowed_card (u : {v : Fin ctx.s.N // v ∈ ctx.s.S}) :
    ctx.Lj ≤ (ctx.allowed u).card := by
  classical
  let W : Finset ctx.s.Head := (ctx.st.L_rem u ∩ ctx.Qj).image (fun c => ctx.s.targetHead u c)
  have hW_card : W.card = (ctx.st.L_rem u ∩ ctx.Qj).card :=
    Finset.card_image_of_injective _ (targetHead_injective_color ctx.s u)
  have hall_eq : (ctx.allowed u).card =
      (W.filter fun h => ctx.st.I_aux h < headCapVal (ctx.st.cap h)).card := by
    have hbij : (W.filter fun h => ctx.st.I_aux h < headCapVal (ctx.st.cap h)) =
        (ctx.allowed u).image (fun c => ctx.s.targetHead u c) := by
      ext h; simp only [W, allowed, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨c, hc, rfl⟩, hlt⟩; exact ⟨c, ⟨hc, hlt⟩, rfl⟩
      · rintro ⟨c, ⟨hc, hlt⟩, rfl⟩; exact ⟨⟨c, hc, rfl⟩, hlt⟩
    rw [hbij, Finset.card_image_of_injective _ (targetHead_injective_color ctx.s u)]
  have hnf := (ctx.nonfull_count_bounds W
    (fun b' => ctx.st.hhead_types_W u ctx.jFin b')
    (fun b' => ctx.st.htails_W u ctx.jFin le_rfl b' (b'.1 + 1) (by omega) le_rfl)).1
  have hcredit : (1 - TCC4Params.g + p.σ) * (ctx.mj : ℝ) ≤ (W.card : ℝ) := by
    rw [hW_card]; exact ctx.st.hlist_credit u ctx.jFin
  have hB_v0 : (ctx.j : ℝ) * p.v₀ ≤ p.σ / 100 := by
    have hjB : (ctx.j : ℝ) ≤ (p.B : ℝ) := Nat.cast_le.2 ctx.hj.le
    have hv0_nn : 0 ≤ p.v₀ := by unfold TCC4Params.v₀; positivity
    have hBv := B_mul_v₀_le p
    have hmin : min p.η p.σ ≤ p.σ := min_le_right _ _
    have hσ0 := p.σ_pos
    nlinarith
  have hqlog : ((2 * ctx.j + 4 : ℕ) : ℝ) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) ≤
      (p.σ / 40) * (ctx.mj : ℝ) := by
    have hj_lt := ctx.hj
    have hj_le : ((2 * ctx.j + 4 : ℕ) : ℝ) ≤ ((2 * p.B + 5 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * ctx.j + 4 ≤ 2 * p.B + 5)
    have hlog_pos : 0 < Real.log (ctx.s.q : ℝ) := Real.log_pos (by
      have : (3 : ℝ) ≤ (ctx.s.q : ℝ) := by exact_mod_cast ctx.hlarge.hq_ge3
      linarith)
    have hqlog_nn : 0 ≤ (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) := by positivity
    have h1 := ctx.hlarge.hq_log_small
    have h2 : min (p.σ / 40) (TCC4Params.g / 1000) ≤ p.σ / 40 := min_le_left _ _
    have h3 : ((p.mainN ctx.s.q / p.B : ℕ) : ℝ) ≤ (ctx.mj : ℝ) := Nat.cast_le.2 ctx.mj_ge_div
    have hσ0 := p.σ_pos
    nlinarith
  have h1g_ge : (9 : ℝ) / 10 ≤ 1 - TCC4Params.g + p.σ := by
    have := TCC4Params.g_lt_γ; unfold TCC4Params.γ at this; linarith [p.σ_pos]
  have hp_sub : 0 ≤ p.pBench ctx.j - (ctx.j : ℝ) * p.v₀ := by
    have hp := pBench_gt_33 p ctx.hj.le
    have hσ_le : p.σ ≤ (1 : ℝ) / 1000 := by unfold TCC4Params.σ; linarith [p.ε₀_le]
    linarith
  have hfl_le : (ctx.Lj : ℝ) ≤ (p.pBench ctx.j - p.σ / 4) * (1 - TCC4Params.g + p.σ) * (ctx.mj : ℝ) := by
    unfold Lj
    have hp := pBench_gt_33 p ctx.hj.le
    have hσ_le : p.σ ≤ (1 : ℝ) / 1000 := by unfold TCC4Params.σ; linarith [p.ε₀_le]
    exact Nat.floor_le (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Nat.cast_nonneg _))
  have hreal : (ctx.Lj : ℝ) ≤ ((ctx.allowed u).card : ℝ) := by
    rw [hall_eq]
    have hstep1 : (p.pBench ctx.j - (ctx.j : ℝ) * p.v₀) * ((1 - TCC4Params.g + p.σ) * (ctx.mj : ℝ)) ≤
        (p.pBench ctx.j - (ctx.j : ℝ) * p.v₀) * (W.card : ℝ) :=
      mul_le_mul_of_nonneg_left hcredit hp_sub
    have hσ0 := p.σ_pos
    have hm_nn : 0 ≤ (ctx.mj : ℝ) := Nat.cast_nonneg _
    have hdiff : (p.σ / 4 - p.σ / 100) * ((9 : ℝ) / 10 * (ctx.mj : ℝ)) ≤
        ((p.pBench ctx.j - (ctx.j : ℝ) * p.v₀) - (p.pBench ctx.j - p.σ / 4)) *
          ((1 - TCC4Params.g + p.σ) * (ctx.mj : ℝ)) := by
      refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h1g_ge hm_nn) (by linarith) (by linarith)
    nlinarith
  exact_mod_cast hreal

open Classical in
/-- Color-degree upper bound on `allowed`: for every `u` and `c ∈ Q_j`, at most `L_j`
`H_o`-neighbors `w ∈ V_j` have `c ∈ allowed w`. -/
lemma allowed_col_deg_le (u : {v : Fin ctx.s.N // v ∈ ctx.s.S}) (c : Fin (p.mainN ctx.s.q)) :
    (Finset.univ.filter fun w : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
      ctx.s.Ho.Adj u w ∧ w ∈ ctx.Vj ∧ c ∈ ctx.allowed w).card ≤ ctx.Lj := by
  classical
  let Nv : Finset {x : Fin ctx.s.N // x ∈ ctx.s.S} :=
    Finset.univ.filter fun w => ctx.s.Ho.Adj u w ∧ w ∈ ctx.st.V_rem ∧ ctx.st.ordStage w = ctx.jFin
  let U : Finset ctx.s.Head := Nv.image (fun w => ctx.s.targetHead w c)
  have hU_card : U.card = Nv.card :=
    Finset.card_image_of_injective _ (targetHead_injective_vertex ctx.s c)
  have hcard_le_nf :
      (Finset.univ.filter fun w : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
        ctx.s.Ho.Adj u w ∧ w ∈ ctx.Vj ∧ c ∈ ctx.allowed w).card ≤
      (U.filter fun h => ctx.st.I_aux h < headCapVal (ctx.st.cap h)).card := by
    have hsub : (Finset.univ.filter fun w : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
        ctx.s.Ho.Adj u w ∧ w ∈ ctx.Vj ∧ c ∈ ctx.allowed w).image (fun w => ctx.s.targetHead w c) ⊆
        U.filter fun h => ctx.st.I_aux h < headCapVal (ctx.st.cap h) := by
      intro h hh
      rcases Finset.mem_image.1 hh with ⟨w, hw, rfl⟩
      obtain ⟨hadj, hwV, hca⟩ := (Finset.mem_filter.1 hw).2
      obtain ⟨hwR, hwS⟩ := Finset.mem_filter.1 hwV
      have hlt := (Finset.mem_filter.1 hca).2
      exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj, hwR, hwS⟩, rfl⟩, hlt⟩
    calc
      (Finset.univ.filter fun w : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
          ctx.s.Ho.Adj u w ∧ w ∈ ctx.Vj ∧ c ∈ ctx.allowed w).card
          = ((Finset.univ.filter fun w : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
              ctx.s.Ho.Adj u w ∧ w ∈ ctx.Vj ∧ c ∈ ctx.allowed w).image (fun w => ctx.s.targetHead w c)).card :=
        (Finset.card_image_of_injective _ (targetHead_injective_vertex ctx.s c)).symm
      _ ≤ (U.filter fun h => ctx.st.I_aux h < headCapVal (ctx.st.cap h)).card :=
        Finset.card_le_card hsub
  have hnf := (ctx.nonfull_count_bounds U
    (fun b' => ctx.st.hhead_types_U u ctx.jFin c b')
    (fun b' => ctx.st.htails_U u ctx.jFin le_rfl c b' (b'.1 + 1) (by omega) le_rfl)).2
  have hdeg : (U.card : ℝ) ≤ (1 - TCC4Params.g) * p.Dstar * (ctx.mj : ℝ) +
      (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) := by
    rw [hU_card]; exact ctx.st.hdeg_credit u ctx.jFin
  have hp_le1 : p.pBench ctx.j ≤ 1 := by
    have hst := benchState_nonneg_and_sum_le_one p ctx.j ctx.hj.le
    unfold TCC4Params.pBench TCC4Params.π₂
    linarith [hst.1, hst.2.1, hst.2.2]
  have hB_v0 : (ctx.j : ℝ) * p.v₀ ≤ p.σ / 100 := by
    have hjB : (ctx.j : ℝ) ≤ (p.B : ℝ) := Nat.cast_le.2 ctx.hj.le
    have hv0_nn : 0 ≤ p.v₀ := by unfold TCC4Params.v₀; positivity
    have hBv := B_mul_v₀_le p
    have hmin : min p.η p.σ ≤ p.σ := min_le_right _ _
    have hσ0 := p.σ_pos
    nlinarith
  have hD_le : p.Dstar ≤ (1001 : ℝ) / 1000 := Dstar_le_1001 p
  have hqlog : ((2 * ctx.j + 5 : ℕ) : ℝ) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) ≤
      (p.σ / 40) * (ctx.mj : ℝ) := by
    have hj_le : ((2 * ctx.j + 5 : ℕ) : ℝ) ≤ ((2 * p.B + 5 : ℕ) : ℝ) := by
      have hjB := ctx.hj
      exact_mod_cast (by omega : 2 * ctx.j + 5 ≤ 2 * p.B + 5)
    have hlog_pos : 0 < Real.log (ctx.s.q : ℝ) := Real.log_pos (by
      have : (3 : ℝ) ≤ (ctx.s.q : ℝ) := by exact_mod_cast ctx.hlarge.hq_ge3
      linarith)
    have hqlog_nn : 0 ≤ (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) := by positivity
    have h1 := ctx.hlarge.hq_log_small
    have h2 : min (p.σ / 40) (TCC4Params.g / 1000) ≤ p.σ / 40 := min_le_left _ _
    have h3 : ((p.mainN ctx.s.q / p.B : ℕ) : ℝ) ≤ (ctx.mj : ℝ) := Nat.cast_le.2 ctx.mj_ge_div
    have hσ0 := p.σ_pos
    nlinarith
  have hmargin := list_vs_coldeg_margin p ctx.hj.le
  have hfl : (p.pBench ctx.j - p.σ / 4) * (1 - TCC4Params.g + p.σ) * (ctx.mj : ℝ) - 1 < (ctx.Lj : ℝ) := by
    unfold Lj; linarith [Nat.lt_floor_add_one ((p.pBench ctx.j - p.σ / 4) * (1 - TCC4Params.g + p.σ) * (ctx.mj : ℝ))]
  have hsig1 := ctx.mj_sigma_ge1
  have hqlog_single : (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) ≤ (p.σ / 40) * (ctx.mj : ℝ) := by
    have hlog_pos : 0 < Real.log (ctx.s.q : ℝ) := Real.log_pos (by
      have : (3 : ℝ) ≤ (ctx.s.q : ℝ) := by exact_mod_cast ctx.hlarge.hq_ge3
      linarith)
    have hge1 : (1 : ℝ) ≤ ((2 * ctx.j + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * ctx.j + 5)
    have hnn : 0 ≤ (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) := by positivity
    nlinarith
  have h1g_le1 : 1 - TCC4Params.g ≤ 1 := by linarith [TCC4Params.g_pos]
  have h1g_nn : 0 ≤ 1 - TCC4Params.g := by
    have := TCC4Params.g_lt_γ; unfold TCC4Params.γ at this; linarith
  have hreal :
      ((U.filter fun h => ctx.st.I_aux h < headCapVal (ctx.st.cap h)).card : ℝ) ≤ (ctx.Lj : ℝ) := by
    have hp_nn : 0 ≤ p.pBench ctx.j + (ctx.j : ℝ) * p.v₀ := by
      have := pBench_gt_33 p ctx.hj.le
      have hv0_nn : 0 ≤ p.v₀ := by unfold TCC4Params.v₀; positivity
      nlinarith
    have hstep1 :
        (p.pBench ctx.j + (ctx.j : ℝ) * p.v₀) * (U.card : ℝ) ≤
        (p.pBench ctx.j + (ctx.j : ℝ) * p.v₀) *
          ((1 - TCC4Params.g) * p.Dstar * (ctx.mj : ℝ) + (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) :=
      mul_le_mul_of_nonneg_left hdeg hp_nn
    have hσ_le : p.σ ≤ (1 : ℝ) / 1000 := by unfold TCC4Params.σ; linarith [p.ε₀_le]
    have hD_pos := p.Dstar_pos
    have hm_nn : 0 ≤ (ctx.mj : ℝ) := Nat.cast_nonneg _
    have hcast_j : ((2 * ctx.j + 5 : ℕ) : ℝ) = ((2 * ctx.j + 4 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hqlog_nn : 0 ≤ (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) := by
      have hlog_pos : 0 < Real.log (ctx.s.q : ℝ) := Real.log_pos (by
        have : (3 : ℝ) ≤ (ctx.s.q : ℝ) := by exact_mod_cast ctx.hlarge.hq_ge3
        linarith)
      positivity
    have hterm_qlog :
        (p.pBench ctx.j + (ctx.j : ℝ) * p.v₀) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) +
          ((2 * ctx.j + 4 : ℕ) : ℝ) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) ≤
        ((2 * ctx.j + 5 : ℕ) : ℝ) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) +
          (p.σ / 100) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) := by
      have hcoef : p.pBench ctx.j + (ctx.j : ℝ) * p.v₀ ≤ 1 + p.σ / 100 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hcoef hqlog_nn
      rw [hcast_j]
      linarith
    have hterm_qlog2 :
        (p.σ / 100) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) ≤ (p.σ / 1000) * (ctx.mj : ℝ) := by
      have hcoef : p.σ / 100 ≤ (1 : ℝ) / 1000 := by linarith
      have h1 : (p.σ / 100) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) ≤
          ((1 : ℝ) / 1000) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoef hqlog_nn
      linarith
    have hterm_v0 : (ctx.j : ℝ) * p.v₀ * ((1 - TCC4Params.g) * p.Dstar * (ctx.mj : ℝ)) ≤
        (11 : ℝ) / 1000 * p.σ * (ctx.mj : ℝ) := by
      have h1 : (1 - TCC4Params.g) * p.Dstar ≤ (11 : ℝ) / 10 := by
        have := mul_le_mul h1g_le1 hD_le (by linarith) (by norm_num)
        linarith
      have h2 : (ctx.j : ℝ) * p.v₀ * ((1 - TCC4Params.g) * p.Dstar) ≤ (11 : ℝ) / 1000 * p.σ := by
        have hv0_nn : 0 ≤ (ctx.j : ℝ) * p.v₀ := by unfold TCC4Params.v₀; positivity
        have := mul_le_mul hB_v0 h1 (by positivity) (by linarith [p.σ_pos])
        linarith
      exact (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 hm_nn)
    have hmargin_m :
        (p.pBench ctx.j * (1 - TCC4Params.g) * p.Dstar + (5 : ℝ) / 100 * p.σ) * (ctx.mj : ℝ) ≤
          (p.pBench ctx.j - p.σ / 4) * (1 - TCC4Params.g + p.σ) * (ctx.mj : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [hmargin]) hm_nn
    have hexpand :
        (p.pBench ctx.j + (ctx.j : ℝ) * p.v₀) *
            ((1 - TCC4Params.g) * p.Dstar * (ctx.mj : ℝ) + (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) =
          p.pBench ctx.j * (1 - TCC4Params.g) * p.Dstar * (ctx.mj : ℝ) +
          (ctx.j : ℝ) * p.v₀ * ((1 - TCC4Params.g) * p.Dstar * (ctx.mj : ℝ)) +
          (p.pBench ctx.j + (ctx.j : ℝ) * p.v₀) * ((ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) := by ring
    have hσm_nn : 0 ≤ p.σ * (ctx.mj : ℝ) := mul_nonneg p.σ_pos.le hm_nn
    linarith
  exact hcard_le_nf.trans (by exact_mod_cast hreal)

/-- Deterministic frozen list of exact size `L_j` for each `u ∈ V_j` (first `L_j` colors of `allowed u`). -/
def frozenLists (u : {x : {v : Fin ctx.s.N // v ∈ ctx.s.S} // x ∈ ctx.Vj}) :
    Finset (Fin (p.mainN ctx.s.q)) :=
  (Finset.univ : Finset (Fin ctx.Lj)).image fun r =>
    ((ctx.allowed u.1).orderEmbOfFin rfl) (Fin.castLE (ctx.Lj_le_allowed_card u.1) r)

lemma frozenLists_subset_allowed (u : {x : {v : Fin ctx.s.N // v ∈ ctx.s.S} // x ∈ ctx.Vj}) :
    ctx.frozenLists u ⊆ ctx.allowed u.1 := by
  intro c hc
  rcases Finset.mem_image.1 hc with ⟨r, _, rfl⟩
  exact Finset.orderEmbOfFin_mem (ctx.allowed u.1) rfl _

lemma frozenLists_card (u : {x : {v : Fin ctx.s.N // v ∈ ctx.s.S} // x ∈ ctx.Vj}) :
    (ctx.frozenLists u).card = ctx.Lj := by
  rw [frozenLists, Finset.card_image_of_injective]
  · exact Fintype.card_fin _
  · intro r₁ r₂ h
    have h1 := ((ctx.allowed u.1).orderEmbOfFin rfl).injective h
    exact Fin.ext (by simpa [Fin.val_castLE] using congrArg Fin.val h1)

lemma stageDat_hdeg (u : {x : {v : Fin ctx.s.N // v ∈ ctx.s.S} // x ∈ ctx.Vj}) :
    letI : DecidableRel (ctx.s.Ho.comap (Subtype.val : {x // x ∈ ctx.Vj} → _)).Adj := by classical infer_instance
    (Finset.univ.filter fun w : {x : {v : Fin ctx.s.N // v ∈ ctx.s.S} // x ∈ ctx.Vj} =>
      (ctx.s.Ho.comap Subtype.val).Adj u w).card ≤ ctx.s.d := by
  classical
  have hbij :
      (Finset.univ.filter fun w : {x : {v : Fin ctx.s.N // v ∈ ctx.s.S} // x ∈ ctx.Vj} =>
        ctx.s.Ho.Adj u.1 w.1).card ≤
      (Finset.univ.filter fun y : ctx.s.Site => ctx.s.H.Adj (.inl u.1) y).card := by
    let f : {w : {x // x ∈ ctx.Vj} // ctx.s.Ho.Adj u.1 w.1} →
        {y : ctx.s.Site // ctx.s.H.Adj (.inl u.1) y} := fun w => ⟨.inl w.1.1, w.2⟩
    have hf : Function.Injective f := fun w₁ w₂ h => by
      have := congrArg Subtype.val h
      injection this with h1
      exact Subtype.ext (Subtype.ext h1)
    have h1 := Fintype.card_le_of_injective f hf
    simpa [Fintype.card_subtype] using h1
  have hdeg_eq : (Finset.univ.filter fun y : ctx.s.Site => ctx.s.H.Adj (.inl u.1) y).card =
      @SimpleGraph.degree _ ctx.s.H (.inl u.1) (by classical infer_instance) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
  convert hbij.trans (hdeg_eq ▸ ctx.s.hH_deg_ord u.1) using 2
  ext w; rfl

lemma stageDat_hcol_deg (u : {x : {v : Fin ctx.s.N // v ∈ ctx.s.S} // x ∈ ctx.Vj})
    (c : Fin (p.mainN ctx.s.q)) (_ : c ∈ ctx.frozenLists u) :
    letI : DecidableRel (ctx.s.Ho.comap (Subtype.val : {x // x ∈ ctx.Vj} → _)).Adj := by classical infer_instance
    (Finset.univ.filter fun w : {x : {v : Fin ctx.s.N // v ∈ ctx.s.S} // x ∈ ctx.Vj} =>
      (ctx.s.Ho.comap Subtype.val).Adj u w ∧ c ∈ ctx.frozenLists w).card ≤ ctx.Lj := by
  classical
  have hle :
      (Finset.univ.filter fun w : {x : {v : Fin ctx.s.N // v ∈ ctx.s.S} // x ∈ ctx.Vj} =>
        ctx.s.Ho.Adj u.1 w.1 ∧ c ∈ ctx.frozenLists w).card ≤
      (Finset.univ.filter fun w : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
        ctx.s.Ho.Adj u.1 w ∧ w ∈ ctx.Vj ∧ c ∈ ctx.allowed w).card := by
    let f : {w : {x // x ∈ ctx.Vj} // ctx.s.Ho.Adj u.1 w.1 ∧ c ∈ ctx.frozenLists w} →
        {w : {x : Fin ctx.s.N // x ∈ ctx.s.S} // ctx.s.Ho.Adj u.1 w ∧ w ∈ ctx.Vj ∧ c ∈ ctx.allowed w} :=
      fun w => ⟨w.1.1, w.2.1, w.1.2, ctx.frozenLists_subset_allowed w.1 w.2.2⟩
    have hf : Function.Injective f := fun w₁ w₂ h => by
      have hval : (f w₁).1 = (f w₂).1 := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext hval)
    simpa [Fintype.card_subtype] using Fintype.card_le_of_injective f hf
  convert hle.trans (ctx.allowed_col_deg_le u.1 c) using 2
  ext w; rfl

/-- The Stage-`j` `FrozenListData` instance on `V_j` with `G₀ = H_o[V_j]` and `frozenLists`. -/
abbrev stageDat : FrozenListData p ctx.s.q ctx.s.d ctx.Lj where
  V := {x : {v : Fin ctx.s.N // v ∈ ctx.s.S} // x ∈ ctx.Vj}
  fintypeV := inferInstance
  decEqV := inferInstance
  G₀ := ctx.s.Ho.comap Subtype.val
  decAdj := by classical infer_instance
  Q := Fin (p.mainN ctx.s.q)
  fintypeQ := inferInstance
  linOrderQ := inferInstance
  lists := ctx.frozenLists
  hlargeQ := ctx.hlarge.hlargeNibble
  hh_le_L := ctx.nibbleH_le_Lj
  hL_card := ctx.frozenLists_card
  hdeg := ctx.stageDat_hdeg
  hcol_deg := ctx.stageDat_hcol_deg

/-! ### 5. Provisional Head-Hit Rate `qj w ≤ u_j`, Stage Product Space & Transition Maps -/

open Classical in
/-- Provisional Stage-`j` sender count at a real head `w : Fin s.N` before overflow/prefix erasure. -/
def provArrivals (ω : ∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) (w : Fin ctx.s.N) : ℕ :=
  (Finset.univ.filter fun u : ctx.stageDat.V =>
    ∃ c : Fin (p.mainN ctx.s.q), ctx.stageDat.nibbleColor ω u = some c ∧ ctx.s.targetHead u.1 c = .inl w).card

/-- Deterministic marginal provisional hit probability `q_j(w) = Pr(provArrivals w ≥ 1)` at real head `w`. -/
def qj (w : Fin ctx.s.N) : ℝ :=
  ctx.stageDat.nibbleDist.probOf {ω | 1 ≤ ctx.provArrivals ω w}

lemma qj_nonneg (w : Fin ctx.s.N) : 0 ≤ ctx.qj w :=
  FinDist.probOf_nonneg _ _

open Classical in
/-- Aligned Stage-`j` sites that have a `Q_j` incidence to real head `w`. -/
def alignedInc (w : Fin ctx.s.N) : Finset ctx.stageDat.V :=
  Finset.univ.filter fun u : ctx.stageDat.V =>
    ∃ c ∈ ctx.Qj, ctx.s.targetHead u.1 c = .inl w

lemma alignedInc_card_le_raw (w : Fin ctx.s.N) :
    ((ctx.alignedInc w).card : ℝ) ≤
      (1 - TCC4Params.g) * (ctx.mj : ℝ) / (p.B : ℝ) + (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) := by
  classical
  have hbij : (ctx.alignedInc w).card =
      (Finset.univ.filter fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
        u ∈ ctx.st.V_rem ∧ ctx.st.ordStage u = ctx.jFin ∧
          ∃ c ∈ ctx.Qj, ctx.s.targetHead u c = .inl w).card := by
    refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
    · intro u hu
      obtain ⟨huR, huS⟩ := Finset.mem_filter.1 u.2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, huR, huS, (Finset.mem_filter.1 hu).2⟩
    · intro u₁ _ u₂ _ h; exact Subtype.ext h
    · intro u hu
      obtain ⟨huR, huS, hex⟩ := (Finset.mem_filter.1 hu).2
      exact ⟨⟨u, Finset.mem_filter.2 ⟨huR, huS⟩⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hex⟩, rfl⟩
  rw [hbij]
  exact ctx.st.haligned_head w ctx.jFin

lemma alignedInc_card_le_mj_div_B (w : Fin ctx.s.N) :
    ((ctx.alignedInc w).card : ℝ) ≤ (ctx.mj : ℝ) / (p.B : ℝ) := by
  have h1 := ctx.alignedInc_card_le_raw w
  have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  have hqlog : (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) ≤ TCC4Params.g * (ctx.mj : ℝ) / (p.B : ℝ) := by
    have h := ctx.hlarge.hq_log_small
    have hmin : min (p.σ / 40) (TCC4Params.g / 1000) ≤ TCC4Params.g / 1000 := min_le_right _ _
    have hdiv : ((p.mainN ctx.s.q / p.B : ℕ) : ℝ) ≤ (ctx.mj : ℝ) := Nat.cast_le.2 ctx.mj_ge_div
    have hB_le : (p.B : ℝ) ≤ ((2 * p.B + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : p.B ≤ 2 * p.B + 5)
    have hqlog_nn : 0 ≤ (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) := by
      have hlog_pos : 0 < Real.log (ctx.s.q : ℝ) := Real.log_pos (by
        have : (3 : ℝ) ≤ (ctx.s.q : ℝ) := by exact_mod_cast ctx.hlarge.hq_ge3
        linarith)
      positivity
    rw [le_div_iff₀ hB_pos]
    have hg0 := TCC4Params.g_pos
    nlinarith
  have hrewrite : (1 - TCC4Params.g) * (ctx.mj : ℝ) / (p.B : ℝ) + TCC4Params.g * (ctx.mj : ℝ) / (p.B : ℝ) =
      (ctx.mj : ℝ) / (p.B : ℝ) := by ring
  linarith

/-- Key marginal dominance: `q_j(w) ≤ u_j < 1` for every real head `w : Fin s.N`. -/
lemma qj_le_uBench (w : Fin ctx.s.N) : ctx.qj w ≤ p.uBench ctx.j := by
  classical
  have hL_pos : (0 : ℝ) < (ctx.Lj : ℝ) := Nat.cast_pos.2 ctx.Lj_pos
  have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  have hm_pos : (0 : ℝ) < (ctx.mj : ℝ) := Nat.cast_pos.2 ctx.mj_pos
  have hp_pos : 0 < p.pBench ctx.j := lt_trans (by norm_num) (pBench_gt_33 p ctx.hj.le)
  have h1g_pos : 0 < 1 - TCC4Params.g := by
    have := TCC4Params.g_lt_γ; unfold TCC4Params.γ at this; linarith
  have hsub : {ω | 1 ≤ ctx.provArrivals ω w} ⊆
      ⋃ u ∈ ctx.alignedInc w, {ω | ∃ c ∈ ctx.Qj, ctx.s.targetHead u.1 c = .inl w ∧
        ctx.stageDat.nibbleColor ω u = some c} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, provArrivals] at hω
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hω)
    obtain ⟨c, hcol, htar⟩ := (Finset.mem_filter.1 hu).2
    have hcQ : c ∈ ctx.Qj :=
      (Finset.mem_inter.1 (Finset.mem_filter.1 (ctx.frozenLists_subset_allowed u (ctx.stageDat.nibbleColorGen_mem hcol).2)).1).2
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hcQ, htar⟩, c, hcQ, htar, hcol⟩
  have hsingle : ∀ u ∈ ctx.alignedInc w,
      ctx.stageDat.nibbleDist.probOf
          {ω | ∃ c ∈ ctx.Qj, ctx.s.targetHead u.1 c = .inl w ∧ ctx.stageDat.nibbleColor ω u = some c} ≤
        (1 + (1 : ℝ) / 10000) / (ctx.Lj : ℝ) := by
    intro u hu
    obtain ⟨c₀, _, htar₀⟩ := (Finset.mem_filter.1 hu).2
    have hEq :
        {ω | ∃ c ∈ ctx.Qj, ctx.s.targetHead u.1 c = .inl w ∧ ctx.stageDat.nibbleColor ω u = some c} ⊆
        {ω | ctx.stageDat.nibbleColor ω u = some c₀} := by
      intro ω ⟨c, _, htar, hcol⟩
      have heq := targetHead_unique_color_real ctx.s htar htar₀
      rwa [heq] at hcol
    have hm := ctx.stageDat.nibble_marginal_bound u c₀
    exact (ctx.stageDat.nibbleDist.probOf_mono hEq).trans
      (hm.trans (div_le_div_of_nonneg_right (by linarith [ctx.hlarge.hmarg_err]) hL_pos.le))
  have hsum :
      ctx.qj w ≤ ((ctx.alignedInc w).card : ℝ) * ((1 + (1 : ℝ) / 10000) / (ctx.Lj : ℝ)) := by
    unfold qj
    calc
      ctx.stageDat.nibbleDist.probOf {ω | 1 ≤ ctx.provArrivals ω w}
          ≤ ctx.stageDat.nibbleDist.probOf
              (⋃ u ∈ ctx.alignedInc w, {ω | ∃ c ∈ ctx.Qj, ctx.s.targetHead u.1 c = .inl w ∧
                ctx.stageDat.nibbleColor ω u = some c}) :=
        ctx.stageDat.nibbleDist.probOf_mono hsub
      _ ≤ ∑ u ∈ ctx.alignedInc w, ctx.stageDat.nibbleDist.probOf
            {ω | ∃ c ∈ ctx.Qj, ctx.s.targetHead u.1 c = .inl w ∧ ctx.stageDat.nibbleColor ω u = some c} :=
        ctx.stageDat.nibbleDist.probOf_biUnion_le _ _
      _ ≤ ∑ _u ∈ ctx.alignedInc w, ((1 + (1 : ℝ) / 10000) / (ctx.Lj : ℝ)) :=
        Finset.sum_le_sum hsingle
      _ = ((ctx.alignedInc w).card : ℝ) * ((1 + (1 : ℝ) / 10000) / (ctx.Lj : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hinc := ctx.alignedInc_card_le_raw w
  have hqlog : (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) ≤
      (1 - TCC4Params.g) * (ctx.mj : ℝ) / (2000 * (p.B : ℝ)) := by
    have h := ctx.hlarge.hq_log_small
    have hmin : min (p.σ / 40) (TCC4Params.g / 1000) ≤ TCC4Params.g / 1000 := min_le_right _ _
    have hdiv : ((p.mainN ctx.s.q / p.B : ℕ) : ℝ) ≤ (ctx.mj : ℝ) := Nat.cast_le.2 ctx.mj_ge_div
    have hB_le : (p.B : ℝ) ≤ ((2 * p.B + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : p.B ≤ 2 * p.B + 5)
    have hqlog_nn : 0 ≤ (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) := by
      have hlog_pos : 0 < Real.log (ctx.s.q : ℝ) := Real.log_pos (by
        have : (3 : ℝ) ≤ (ctx.s.q : ℝ) := by exact_mod_cast ctx.hlarge.hq_ge3
        linarith)
      positivity
    have hg_lt : TCC4Params.g / 1000 ≤ (1 - TCC4Params.g) / 2000 := by
      have := TCC4Params.g_lt_γ; unfold TCC4Params.γ at this; linarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hL_ge := ctx.pBench_one_sub_g_mj_le_Lj
  have hinc2 : ((ctx.alignedInc w).card : ℝ) ≤
      (1 + (1 : ℝ) / 2000) * ((1 - TCC4Params.g) * (ctx.mj : ℝ) / (p.B : ℝ)) := by
    have : (1 - TCC4Params.g) * (ctx.mj : ℝ) / (p.B : ℝ) +
        (1 - TCC4Params.g) * (ctx.mj : ℝ) / (2000 * (p.B : ℝ)) =
        (1 + (1 : ℝ) / 2000) * ((1 - TCC4Params.g) * (ctx.mj : ℝ) / (p.B : ℝ)) := by ring
    linarith
  have hbound :
      ((ctx.alignedInc w).card : ℝ) * ((1 + (1 : ℝ) / 10000) / (ctx.Lj : ℝ)) ≤ p.uBench ctx.j := by
    unfold TCC4Params.uBench TCC4Params.C
    have hstep1 :
        ((ctx.alignedInc w).card : ℝ) * ((1 + (1 : ℝ) / 10000) / (ctx.Lj : ℝ)) ≤
        ((1 + (1 : ℝ) / 2000) * ((1 - TCC4Params.g) * (ctx.mj : ℝ) / (p.B : ℝ))) *
          ((1 + (1 : ℝ) / 10000) / (p.pBench ctx.j * (1 - TCC4Params.g) * (ctx.mj : ℝ))) := by
      refine mul_le_mul hinc2 ?_ (by positivity) (by positivity)
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hL_ge
    have hsimp :
        ((1 + (1 : ℝ) / 2000) * ((1 - TCC4Params.g) * (ctx.mj : ℝ) / (p.B : ℝ))) *
          ((1 + (1 : ℝ) / 10000) / (p.pBench ctx.j * (1 - TCC4Params.g) * (ctx.mj : ℝ))) =
        ((1 + (1 : ℝ) / 2000) * (1 + (1 : ℝ) / 10000)) / ((p.B : ℝ) * p.pBench ctx.j) := by
      field_simp [hB_pos.ne', hp_pos.ne', h1g_pos.ne', hm_pos.ne']
    have hnum : (1 + (1 : ℝ) / 2000) * (1 + (1 : ℝ) / 10000) ≤ (1001 : ℝ) / 1000 := by norm_num
    have hstep2 :
        ((1 + (1 : ℝ) / 2000) * (1 + (1 : ℝ) / 10000)) / ((p.B : ℝ) * p.pBench ctx.j) ≤
        ((1001 : ℝ) / 1000) / ((p.B : ℝ) * p.pBench ctx.j) :=
      div_le_div_of_nonneg_right hnum (mul_pos hB_pos hp_pos).le
    linarith
  exact hsum.trans hbound

lemma uBench_lt_one : p.uBench ctx.j < 1 := by
  have hu := (uBench_bounds p ctx.hj.le).2
  have hB := B_ge_real p
  have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  have : (304 : ℝ) / 100 / (p.B : ℝ) < 1 := by rw [div_lt_one hB_pos]; linarith
  linarith

lemma uBench_nonneg : 0 ≤ p.uBench ctx.j := (uBench_bounds p ctx.hj.le).1.le

/-- Private ghost-arrival probability `(u_j - q_j(w)) / (1 - q_j(w)) ∈ [0, 1]` for real head `w`. -/
def ghostProb (w : Fin ctx.s.N) : ℝ :=
  (p.uBench ctx.j - ctx.qj w) / (1 - ctx.qj w)

lemma ghostProb_nonneg (w : Fin ctx.s.N) : 0 ≤ ctx.ghostProb w := by
  unfold ghostProb
  have h1 := ctx.qj_le_uBench w
  have h2 := ctx.uBench_lt_one
  exact div_nonneg (by linarith) (by linarith)

lemma ghostProb_le_one (w : Fin ctx.s.N) : ctx.ghostProb w ≤ 1 := by
  unfold ghostProb
  have h1 := ctx.qj_le_uBench w
  have h2 := ctx.uBench_lt_one
  rw [div_le_one (by linarith)]
  linarith

/-- Multiple provisional arrivals bound: `Pr(provArrivals w ≥ 2) ≤ p.v₀`. -/
lemma prob_provArrivals_ge_two_le (w : Fin ctx.s.N) :
    ctx.stageDat.nibbleDist.probOf {ω | 2 ≤ ctx.provArrivals ω w} ≤ p.v₀ := by
  classical
  let A := ctx.alignedInc w
  let pairSet : Finset (ctx.stageDat.V × ctx.stageDat.V) :=
    (A ×ˢ A).filter fun uv => uv.1.1.1 < uv.2.1.1
  have hsub : {ω | 2 ≤ ctx.provArrivals ω w} ⊆
      ⋃ uv ∈ pairSet, {ω |
        (∃ c₁ ∈ ctx.Qj, ctx.s.targetHead uv.1.1 c₁ = .inl w ∧ ctx.stageDat.nibbleColor ω uv.1 = some c₁) ∧
        (∃ c₂ ∈ ctx.Qj, ctx.s.targetHead uv.2.1 c₂ = .inl w ∧ ctx.stageDat.nibbleColor ω uv.2 = some c₂)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, provArrivals] at hω
    let Sω := Finset.univ.filter fun u : ctx.stageDat.V =>
      ∃ c : Fin (p.mainN ctx.s.q), ctx.stageDat.nibbleColor ω u = some c ∧ ctx.s.targetHead u.1 c = .inl w
    have hSω_eq : Sω.card = ctx.provArrivals ω w := by
      unfold provArrivals; congr 1
    have hgt1 : 1 < Sω.card := by
      change 2 ≤ ctx.provArrivals ω w at hω
      omega
    obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.1 hgt1
    obtain ⟨c₁, hcol₁, htar₁⟩ := (Finset.mem_filter.1 hu₁).2
    obtain ⟨c₂, hcol₂, htar₂⟩ := (Finset.mem_filter.1 hu₂).2
    have hc₁Q : c₁ ∈ ctx.Qj :=
      (Finset.mem_inter.1 (Finset.mem_filter.1 (ctx.frozenLists_subset_allowed u₁ (ctx.stageDat.nibbleColorGen_mem hcol₁).2)).1).2
    have hc₂Q : c₂ ∈ ctx.Qj :=
      (Finset.mem_inter.1 (Finset.mem_filter.1 (ctx.frozenLists_subset_allowed u₂ (ctx.stageDat.nibbleColorGen_mem hcol₂).2)).1).2
    have hu₁A : u₁ ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, c₁, hc₁Q, htar₁⟩
    have hu₂A : u₂ ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, c₂, hc₂Q, htar₂⟩
    have hne_fin : u₁.1.1 ≠ u₂.1.1 := fun h => hne (Subtype.ext (Subtype.ext h))
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    rcases lt_or_gt_of_ne hne_fin with hlt | hgt
    · exact ⟨(u₁, u₂), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu₁A, hu₂A⟩, hlt⟩,
        ⟨c₁, hc₁Q, htar₁, hcol₁⟩, ⟨c₂, hc₂Q, htar₂, hcol₂⟩⟩
    · exact ⟨(u₂, u₁), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu₂A, hu₁A⟩, hgt⟩,
        ⟨c₂, hc₂Q, htar₂, hcol₂⟩, ⟨c₁, hc₁Q, htar₁, hcol₁⟩⟩
  have hpair_card : 2 * pairSet.card ≤ A.card * A.card := by
    let swapSet : Finset (ctx.stageDat.V × ctx.stageDat.V) :=
      pairSet.image fun uv => (uv.2, uv.1)
    have hswap_card : swapSet.card = pairSet.card :=
      Finset.card_image_of_injective _ fun a b h => by
        rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
    have hdisj : Disjoint pairSet swapSet := by
      rw [Finset.disjoint_left]
      intro uv huv hsw
      have h1 := (Finset.mem_filter.1 huv).2
      rcases Finset.mem_image.1 hsw with ⟨ab, hab, heq⟩
      have h2 := (Finset.mem_filter.1 hab).2
      rcases uv with ⟨u, v⟩; rcases ab with ⟨a, b⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact lt_asymm h1 h2
    have hunion_sub : pairSet ∪ swapSet ⊆ A ×ˢ A := by
      refine Finset.union_subset (Finset.filter_subset _ _) ?_
      intro uv hsw
      rcases Finset.mem_image.1 hsw with ⟨ab, hab, rfl⟩
      obtain ⟨ha, hb⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hab).1
      exact Finset.mem_product.2 ⟨hb, ha⟩
    calc
      2 * pairSet.card = pairSet.card + swapSet.card := by rw [hswap_card]; omega
      _ = (pairSet ∪ swapSet).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (A ×ˢ A).card := Finset.card_le_card hunion_sub
      _ = A.card * A.card := Finset.card_product A A
  have hpair_prob : ∀ uv ∈ pairSet,
      ctx.stageDat.nibbleDist.probOf
          {ω | (∃ c₁ ∈ ctx.Qj, ctx.s.targetHead uv.1.1 c₁ = .inl w ∧ ctx.stageDat.nibbleColor ω uv.1 = some c₁) ∧
               (∃ c₂ ∈ ctx.Qj, ctx.s.targetHead uv.2.1 c₂ = .inl w ∧ ctx.stageDat.nibbleColor ω uv.2 = some c₂)} ≤
        ((p.hstar : ℝ) / (ctx.mj : ℝ)) ^ 2 := by
    intro uv huv
    obtain ⟨hprod, hlt⟩ := Finset.mem_filter.1 huv
    obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.1 hprod
    obtain ⟨c₁, _, htar₁⟩ := (Finset.mem_filter.1 hu₁).2
    obtain ⟨c₂, _, htar₂⟩ := (Finset.mem_filter.1 hu₂).2
    have hne : uv.1 ≠ uv.2 := fun h => ne_of_lt hlt (by rw [h])
    let col : ctx.stageDat.V → Fin (p.mainN ctx.s.q) := fun u => if u = uv.1 then c₁ else c₂
    have hsub_j :
        {ω | (∃ c₁' ∈ ctx.Qj, ctx.s.targetHead uv.1.1 c₁' = .inl w ∧ ctx.stageDat.nibbleColor ω uv.1 = some c₁') ∧
             (∃ c₂' ∈ ctx.Qj, ctx.s.targetHead uv.2.1 c₂' = .inl w ∧ ctx.stageDat.nibbleColor ω uv.2 = some c₂')} ⊆
        {ω | ∀ v ∈ ({uv.1, uv.2} : Finset ctx.stageDat.V), ctx.stageDat.nibbleColor ω v = some (col v)} := by
      intro ω ⟨⟨c₁', _, ht₁, hc₁⟩, ⟨c₂', _, ht₂, hc₂⟩⟩ v hv
      rcases Finset.mem_insert.1 hv with rfl | hv2
      · simp only [col, ite_true]
        rwa [targetHead_unique_color_real ctx.s ht₁ htar₁] at hc₁
      · rw [Finset.mem_singleton.1 hv2]
        simp only [col, Ne.symm hne, ite_false]
        rwa [targetHead_unique_color_real ctx.s ht₂ htar₂] at hc₂
    have hjoint := ctx.stageDat.nibble_joint_bound ({uv.1, uv.2} : Finset ctx.stageDat.V) col
    rw [Finset.card_pair hne] at hjoint
    have hlog_nn : 0 ≤ Real.log (2 / p.α) / (ctx.Lj : ℝ) := by
      have hα0 := p.α_pos
      have hlog : 0 ≤ Real.log (2 / p.α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith [α_lt_half p])
      exact div_nonneg hlog (Nat.cast_nonneg _)
    exact (ctx.stageDat.nibbleDist.probOf_mono hsub_j).trans
      (hjoint.trans (pow_le_pow_left₀ hlog_nn ctx.log_two_div_α_div_Lj_le 2))
  have hsum_le :
      ctx.stageDat.nibbleDist.probOf {ω | 2 ≤ ctx.provArrivals ω w} ≤
        (pairSet.card : ℝ) * ((p.hstar : ℝ) / (ctx.mj : ℝ)) ^ 2 := by
    calc
      ctx.stageDat.nibbleDist.probOf {ω | 2 ≤ ctx.provArrivals ω w}
          ≤ ctx.stageDat.nibbleDist.probOf (⋃ uv ∈ pairSet, _) := ctx.stageDat.nibbleDist.probOf_mono hsub
      _ ≤ ∑ uv ∈ pairSet, ctx.stageDat.nibbleDist.probOf _ := ctx.stageDat.nibbleDist.probOf_biUnion_le _ _
      _ ≤ ∑ _uv ∈ pairSet, ((p.hstar : ℝ) / (ctx.mj : ℝ)) ^ 2 := Finset.sum_le_sum hpair_prob
      _ = (pairSet.card : ℝ) * ((p.hstar : ℝ) / (ctx.mj : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_r : (pairSet.card : ℝ) ≤ ((A.card : ℝ) ^ 2) / 2 := by
    have h : 2 * (pairSet.card : ℝ) ≤ (A.card : ℝ) * (A.card : ℝ) := by exact_mod_cast hpair_card
    linarith
  have hA_le := ctx.alignedInc_card_le_mj_div_B w
  have hm_pos : (0 : ℝ) < (ctx.mj : ℝ) := Nat.cast_pos.2 ctx.mj_pos
  have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  have hA_sq : (A.card : ℝ) ^ 2 ≤ ((ctx.mj : ℝ) / (p.B : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hA_le 2
  unfold TCC4Params.v₀
  calc
    ctx.stageDat.nibbleDist.probOf {ω | 2 ≤ ctx.provArrivals ω w}
        ≤ (pairSet.card : ℝ) * ((p.hstar : ℝ) / (ctx.mj : ℝ)) ^ 2 := hsum_le
    _ ≤ (((ctx.mj : ℝ) / (p.B : ℝ)) ^ 2 / 2) * ((p.hstar : ℝ) / (ctx.mj : ℝ)) ^ 2 := by
      refine mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = ((p.hstar : ℝ) ^ 2 / (p.B : ℝ) ^ 2) / 2 := by field_simp [hm_pos.ne', hB_pos.ne']
    _ ≤ (p.hstar : ℝ) ^ 2 / (p.B : ℝ) ^ 2 := by
      have : 0 ≤ (p.hstar : ℝ) ^ 2 / (p.B : ℝ) ^ 2 := by positivity
      linarith

/-! ### 6. Stage-`j` Product Space (`StageCoord`, `stageDist`) & Transition Maps -/

/-- Coordinates of the Stage-`j` independent product space:
`.inl u` = frozen-list nibble inputs of `u ∈ V_j`;
`.inr h` = private ghost/virtual arrival coin at head `h : s.Head`. -/
abbrev StageCoord : Type := ctx.stageDat.V ⊕ ctx.s.Head

/-- Value type at each Stage-`j` coordinate. -/
def StageVal : ctx.StageCoord → Type
  | .inl u => ctx.stageDat.VInput u
  | .inr _ => Bool

instance instFintypeStageVal (c : ctx.StageCoord) : Fintype (ctx.StageVal c) := by
  cases c <;> dsimp [StageVal] <;> infer_instance

/-- Sample point of the Stage-`j` product probability space. -/
abbrev StageSample : Type := ∀ c : ctx.StageCoord, ctx.StageVal c

/-- Independent per-coordinate distribution on `StageCoord`. -/
def stageCoordDist : ∀ c : ctx.StageCoord, FinDist (ctx.StageVal c)
  | .inl u => ctx.stageDat.vertexDist u
  | .inr (.inl w) => FinDist.bernoulli (ctx.ghostProb w) (ctx.ghostProb_nonneg w) (ctx.ghostProb_le_one w)
  | .inr (.inr _) => FinDist.bernoulli (p.uBench ctx.j) ctx.uBench_nonneg ctx.uBench_lt_one.le

/-- Stage-`j` independent product distribution. -/
def stageDist : FinDist ctx.StageSample := prodDist ctx.stageCoordDist

/-- Extract the nibble input profile from a Stage-`j` sample. -/
def nibOf (z : ctx.StageSample) : ∀ u : ctx.stageDat.V, ctx.stageDat.VInput u :=
  fun u => z (.inl u)

/-- Extract the head-coin profile from a Stage-`j` sample. -/
def headCoinOf (z : ctx.StageSample) : ctx.s.Head → Bool :=
  fun h => z (.inr h)

/-- Equivalence splitting `StageSample` into `(nibble profile) × (head coins)`. -/
def splitStageEquiv :
    ctx.StageSample ≃ (∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) × (ctx.s.Head → Bool) where
  toFun z := (ctx.nibOf z, ctx.headCoinOf z)
  invFun nh c := match c with | .inl u => nh.1 u | .inr h => nh.2 h
  left_inv z := funext fun c => by cases c <;> rfl
  right_inv nh := by rcases nh with ⟨n, h⟩; apply Prod.ext <;> rfl

/-- Per-head Bernoulli distribution (explicitly typed as `FinDist Bool`). -/
def headCoinCoordDist : ctx.s.Head → FinDist Bool
  | .inl w => FinDist.bernoulli (ctx.ghostProb w) (ctx.ghostProb_nonneg w) (ctx.ghostProb_le_one w)
  | .inr _ => FinDist.bernoulli (p.uBench ctx.j) ctx.uBench_nonneg ctx.uBench_lt_one.le

/-- Head-coin product distribution. -/
def headCoinDist : FinDist (ctx.s.Head → Bool) :=
  prodDist ctx.headCoinCoordDist

lemma stageDist_prob_join (n : ∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) (hc : ctx.s.Head → Bool) :
    ctx.stageDist.prob (ctx.splitStageEquiv.symm (n, hc)) =
      ctx.stageDat.nibbleDist.prob n * ctx.headCoinDist.prob hc := by
  unfold stageDist headCoinDist FrozenListData.nibbleDist
  rw [prodDist_prob, prodDist_prob, prodDist_prob, Fintype.prod_sum_type]
  congr 1
  refine Finset.prod_congr rfl fun h _ => ?_
  cases h <;> rfl

/-- Exact Fubini identity splitting `stageDist` into nibble inputs × head coins. -/
theorem stageDist_expect_split (X : ctx.StageSample → ℝ) :
    ctx.stageDist.expect X =
      ∑ n : (∀ u : ctx.stageDat.V, ctx.stageDat.VInput u),
        ctx.stageDat.nibbleDist.prob n *
          ctx.headCoinDist.expect (fun hc => X (ctx.splitStageEquiv.symm (n, hc))) := by
  unfold FinDist.expect
  rw [Fintype.sum_equiv ctx.splitStageEquiv
    (fun z => ctx.stageDist.prob z * X z)
    (fun nh => ctx.stageDist.prob (ctx.splitStageEquiv.symm nh) * X (ctx.splitStageEquiv.symm nh))
    (fun z => by
      rw [ctx.splitStageEquiv.symm_apply_apply z])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun hc _ => ?_
  rw [ctx.stageDist_prob_join n hc]
  ring

/-- Projection of expectations depending only on nibble coordinates `nibOf z`. -/
theorem stageDist_expect_nibble (X : (∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) → ℝ) :
    ctx.stageDist.expect (fun z => X (ctx.nibOf z)) = ctx.stageDat.nibbleDist.expect X := by
  rw [ctx.stageDist_expect_split]
  have hinner : ∀ n, ctx.headCoinDist.expect (fun hc => X (ctx.nibOf (ctx.splitStageEquiv.symm (n, hc)))) = X n :=
    fun n => ctx.headCoinDist.expect_const (X n)
  simp_rw [hinner]
  rfl

/-- Projection of probabilities depending only on nibble coordinates `nibOf z`. -/
theorem stageDist_probOf_nibble (E : Set (∀ u : ctx.stageDat.V, ctx.stageDat.VInput u)) :
    ctx.stageDist.probOf {z | ctx.nibOf z ∈ E} = ctx.stageDat.nibbleDist.probOf E := by
  rw [← FinDist.expect_ind, ← FinDist.expect_ind, ← ctx.stageDist_expect_nibble]
  congr 1

/-! ### 7. Stage-`j` Transition Maps (`nextI_aux`, `overflowErased`, `prefixErased`, `nextF_ord`) -/

/-- Auxiliary head load after Stage `j` (incorporating provisional arrivals + ghosts, capped at `cap`). -/
def nextI_aux (z : ctx.StageSample) (h : ctx.s.Head) : ℕ :=
  if ctx.st.I_aux h < headCapVal (ctx.st.cap h) then
    match h with
    | .inl w =>
        let aw := ctx.provArrivals (ctx.nibOf z) w
        let ghost : ℕ := if aw = 0 ∧ ctx.headCoinOf z (.inl w) = true then 1 else 0
        min (headCapVal (ctx.st.cap (.inl w))) (ctx.st.I_aux (.inl w) + aw + ghost)
    | .inr vc =>
        let bit : ℕ := if ctx.headCoinOf z (.inr vc) = true then 1 else 0
        min (headCapVal (ctx.st.cap (.inr vc))) (ctx.st.I_aux (.inr vc) + bit)
  else ctx.st.I_aux h

open Classical in
/-- Generic overflow-erasure predicate parameterized by an arbitrary partial coloring `f : V_j → Option Q`
(so both `nibbleColor` and `nibbleColorDel w` share one definition). -/
def overflowErasedOf (f : ctx.stageDat.V → Option (Fin (p.mainN ctx.s.q)))
    (u : ctx.stageDat.V) : Prop :=
  ∃ c : Fin (p.mainN ctx.s.q), f u = some c ∧
    ∃ w : Fin ctx.s.N, ctx.s.targetHead u.1 c = .inl w ∧
      headCapVal (ctx.st.cap (.inl w)) <
        ctx.st.I_aux (.inl w) +
          (Finset.univ.filter fun u' : ctx.stageDat.V =>
            ∃ c' : Fin (p.mainN ctx.s.q), f u' = some c' ∧ ctx.s.targetHead u'.1 c' = .inl w).card

/-- Overflow erasure for Stage `j` under `nibbleColor`. -/
def overflowErased (z : ctx.StageSample) (u : ctx.stageDat.V) : Prop :=
  ctx.overflowErasedOf (ctx.stageDat.nibbleColor (ctx.nibOf z)) u

/-- Nontiny light contributor predicate for small-cut block `i` and ordinary site `u`. -/
def nontinyWeight (i : Fin ctx.s.numBlocks) (u : {v : Fin ctx.s.N // v ∈ ctx.s.S}) : Prop :=
  ctx.s.cutRatio i < TCC4Params.κ ∧
    ((Real.log (ctx.s.q : ℝ)) ^ 2)⁻¹ < ctx.s.blockWeight i (.inl u) ∧
    ctx.s.blockWeight i (.inl u) ≤ TCC4Params.b

/-- Strict deterministic ordering of `stageDat.V` for small-cut prefix erasure at block `i`:
increasing by `blockWeight i`, tie-broken by vertex index. -/
def ltPref (i : Fin ctx.s.numBlocks) (v u : ctx.stageDat.V) : Prop :=
  ctx.s.blockWeight i (.inl v.1) < ctx.s.blockWeight i (.inl u.1) ∨
    (ctx.s.blockWeight i (.inl v.1) = ctx.s.blockWeight i (.inl u.1) ∧ v.1.1 < u.1.1)

lemma ltPref_irrefl (i : Fin ctx.s.numBlocks) (u : ctx.stageDat.V) : ¬ ctx.ltPref i u u := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h

lemma ltPref_trans (i : Fin ctx.s.numBlocks) {a b c : ctx.stageDat.V}
    (hab : ctx.ltPref i a b) (hbc : ctx.ltPref i b c) : ctx.ltPref i a c := by
  rcases hab with h1 | ⟨e1, h1⟩ <;> rcases hbc with h2 | ⟨e2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, lt_trans h1 h2⟩

lemma ltPref_trichotomy (i : Fin ctx.s.numBlocks) (a b : ctx.stageDat.V) :
    ctx.ltPref i a b ∨ a = b ∨ ctx.ltPref i b a := by
  rcases lt_trichotomy (ctx.s.blockWeight i (.inl a.1)) (ctx.s.blockWeight i (.inl b.1)) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy a.1.1 b.1.1 with hvlt | hveq | hvgt
    · exact Or.inl (Or.inr ⟨heq, hvlt⟩)
    · exact Or.inr (Or.inl (Subtype.ext (Subtype.ext hveq)))
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hvgt⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

open Classical in
/-- Inclusive prefix sum of nontiny light contributors to `(i, c)` up to `u` under partial coloring `f`. -/
def prefSumOf (f : ctx.stageDat.V → Option (Fin (p.mainN ctx.s.q)))
    (i : Fin ctx.s.numBlocks) (c : Fin (p.mainN ctx.s.q)) (u : ctx.stageDat.V) : ℝ :=
  ∑ v ∈ Finset.univ.filter (fun v : ctx.stageDat.V =>
      ctx.nontinyWeight i v.1 ∧ f v = some c ∧ (ctx.ltPref i v u ∨ v = u)),
    ctx.s.blockWeight i (.inl v.1)

/-- Generic small-cut nontiny prefix erasure predicate parameterized by `f : V_j → Option Q`. -/
def prefixErasedOf (f : ctx.stageDat.V → Option (Fin (p.mainN ctx.s.q)))
    (u : ctx.stageDat.V) : Prop :=
  ∃ c : Fin (p.mainN ctx.s.q), f u = some c ∧
    ∃ i : Fin ctx.s.numBlocks, ctx.nontinyWeight i u.1 ∧
      (6 : ℝ) / 1000 - TCC4Params.b < ctx.prefSumOf f i c u

/-- Small-cut nontiny prefix erasure for Stage `j` under `nibbleColor`. -/
def prefixErased (z : ctx.StageSample) (u : ctx.stageDat.V) : Prop :=
  ctx.prefixErasedOf (ctx.stageDat.nibbleColor (ctx.nibOf z)) u

open Classical in
/-- Retained partial coloring on `V_j` from an arbitrary provisional coloring `f`. -/
def retainedOf (f : ctx.stageDat.V → Option (Fin (p.mainN ctx.s.q)))
    (u : ctx.stageDat.V) : Option (Fin (p.mainN ctx.s.q)) :=
  if ctx.overflowErasedOf f u ∨ ctx.prefixErasedOf f u then none else f u

open Classical in
/-- Stage-`(j + 1)` partial ordinary coloring `nextF_ord z`. -/
def nextF_ord (z : ctx.StageSample) (u : {v : Fin ctx.s.N // v ∈ ctx.s.S}) :
    Option (Fin (p.mainN ctx.s.q)) :=
  if hu : u ∈ ctx.Vj then
    ctx.retainedOf (ctx.stageDat.nibbleColor (ctx.nibOf z)) ⟨u, hu⟩
  else ctx.st.f_ord u

/-! ### 8. Deterministic Invariants of `OrdinaryStageState s (j + 1)` -/

lemma nextF_ord_eq_nibble_of_some {z : ctx.StageSample} {u : ctx.stageDat.V} {c : Fin (p.mainN ctx.s.q)}
    (h : ctx.nextF_ord z u.1 = some c) :
    ctx.stageDat.nibbleColor (ctx.nibOf z) u = some c ∧
      ¬ ctx.overflowErased z u ∧ ¬ ctx.prefixErased z u := by
  classical
  unfold nextF_ord retainedOf at h
  simp only [u.2, dite_true] at h
  by_cases her : ctx.overflowErased z u ∨ ctx.prefixErased z u
  · have her' : ctx.overflowErasedOf (ctx.stageDat.nibbleColor (ctx.nibOf z)) u ∨
        ctx.prefixErasedOf (ctx.stageDat.nibbleColor (ctx.nibOf z)) u := her
    simp only [Subtype.eta, her', ite_true] at h
    simp at h
  · have her' : ¬ (ctx.overflowErasedOf (ctx.stageDat.nibbleColor (ctx.nibOf z)) u ∨
        ctx.prefixErasedOf (ctx.stageDat.nibbleColor (ctx.nibOf z)) u) := her
    simp only [Subtype.eta, her', ite_false] at h
    push Not at her
    exact ⟨h, her.1, her.2⟩

lemma nextF_ord_of_notMem_Vj (z : ctx.StageSample) {u : {v : Fin ctx.s.N // v ∈ ctx.s.S}}
    (hu : u ∉ ctx.Vj) : ctx.nextF_ord z u = ctx.st.f_ord u := by
  classical
  unfold nextF_ord
  simp [hu]

lemma nextF_ord_mem_allowed {z : ctx.StageSample} {u : ctx.stageDat.V} {c : Fin (p.mainN ctx.s.q)}
    (h : ctx.nextF_ord z u.1 = some c) : c ∈ ctx.allowed u.1 :=
  ctx.frozenLists_subset_allowed u (ctx.stageDat.nibbleColorGen_mem (ctx.nextF_ord_eq_nibble_of_some h).1).2

lemma nextF_ord_binOf_of_Vj {z : ctx.StageSample} {u : ctx.stageDat.V} {c : Fin (p.mainN ctx.s.q)}
    (h : ctx.nextF_ord z u.1 = some c) : binOf p ctx.s.q c = ctx.jFin :=
  (Finset.mem_filter.1 (Finset.mem_inter.1 (Finset.mem_filter.1 (ctx.nextF_ord_mem_allowed h)).1).2).2

lemma nextF_ord_proper (z : ctx.StageSample) :
    ∀ u v, ctx.s.Ho.Adj u v → ∀ c, ctx.nextF_ord z u = some c → ctx.nextF_ord z v ≠ some c := by
  intro u v huv c hcu hcv
  by_cases hu : u ∈ ctx.Vj <;> by_cases hv : v ∈ ctx.Vj
  · have hnu := (ctx.nextF_ord_eq_nibble_of_some (u := ⟨u, hu⟩) hcu).1
    have hnv := (ctx.nextF_ord_eq_nibble_of_some (u := ⟨v, hv⟩) hcv).1
    exact ctx.stageDat.nibbleColorGen_proper (fun _ => true) (ctx.nibOf z)
      (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv hnu hnv
  · rw [ctx.nextF_ord_of_notMem_Vj z hv] at hcv
    have hall := ctx.nextF_ord_mem_allowed (u := ⟨u, hu⟩) hcu
    have hcL : c ∈ ctx.st.L_rem u := (Finset.mem_inter.1 (Finset.mem_filter.1 hall).1).1
    have hbin : binOf p ctx.s.q c = ctx.jFin := ctx.nextF_ord_binOf_of_Vj (u := ⟨u, hu⟩) hcu
    rcases ctx.st.hf_dom v c hcv with hp | ⟨_, hlt, hbv⟩
    · exact (ctx.st.hL_rem_def u c).1 hcL v huv hp
    · rw [hbv] at hbin
      have : (ctx.st.ordStage v).1 = ctx.j := congrArg Fin.val hbin
      omega
  · rw [ctx.nextF_ord_of_notMem_Vj z hu] at hcu
    have hall := ctx.nextF_ord_mem_allowed (u := ⟨v, hv⟩) hcv
    have hcL : c ∈ ctx.st.L_rem v := (Finset.mem_inter.1 (Finset.mem_filter.1 hall).1).1
    have hbin : binOf p ctx.s.q c = ctx.jFin := ctx.nextF_ord_binOf_of_Vj (u := ⟨v, hv⟩) hcv
    rcases ctx.st.hf_dom u c hcu with hp | ⟨_, hlt, hbu⟩
    · exact (ctx.st.hL_rem_def v c).1 hcL u huv.symm hp
    · rw [hbu] at hbin
      have : (ctx.st.ordStage u).1 = ctx.j := congrArg Fin.val hbin
      omega
  · rw [ctx.nextF_ord_of_notMem_Vj z hu] at hcu
    rw [ctx.nextF_ord_of_notMem_Vj z hv] at hcv
    exact ctx.st.hf_proper u v huv c hcu hcv

lemma nextF_ord_extends_pilot (z : ctx.StageSample) :
    ∀ u c, ctx.st.f_pilot u = some c → ctx.nextF_ord z u = some c := by
  intro u c hp
  have hu : u ∉ ctx.Vj := fun h => ctx.st.hpilot_dom u c hp (Finset.mem_filter.1 h).1
  rw [ctx.nextF_ord_of_notMem_Vj z hu]
  exact ctx.st.hf_extends_pilot u c hp

lemma nextF_ord_dom (z : ctx.StageSample) :
    ∀ u c, ctx.nextF_ord z u = some c →
      ctx.st.f_pilot u = some c ∨
        (u ∈ ctx.st.V_rem ∧ (ctx.st.ordStage u).1 < ctx.j + 1 ∧ binOf p ctx.s.q c = ctx.st.ordStage u) := by
  intro u c h
  by_cases hu : u ∈ ctx.Vj
  · obtain ⟨huR, huS⟩ := Finset.mem_filter.1 hu
    have hbin := ctx.nextF_ord_binOf_of_Vj (u := ⟨u, hu⟩) h
    refine Or.inr ⟨huR, ?_, hbin.trans huS.symm⟩
    rw [huS]; exact Nat.lt_succ_self ctx.j
  · rw [ctx.nextF_ord_of_notMem_Vj z hu] at h
    rcases ctx.st.hf_dom u c h with hp | ⟨huR, hlt, hbin⟩
    · exact Or.inl hp
    · exact Or.inr ⟨huR, Nat.lt_succ_of_lt hlt, hbin⟩

lemma nextI_aux_le_cap (z : ctx.StageSample) (h : ctx.s.Head) :
    ctx.nextI_aux z h ≤ headCapVal (ctx.st.cap h) := by
  unfold nextI_aux
  split_ifs with hlt
  · cases h with
    | inl w => exact min_le_left _ _
    | inr vc => exact min_le_left _ _
  · exact ctx.st.haux_le_cap h

lemma nextI_aux_ge_prev (z : ctx.StageSample) (h : ctx.s.Head) :
    ctx.st.I_aux h ≤ ctx.nextI_aux z h := by
  unfold nextI_aux
  split_ifs with hlt
  · cases h with
    | inl w => exact le_min hlt.le (by omega)
    | inr vc => exact le_min hlt.le (by omega)
  · exact le_rfl

lemma next_load_le_aux (z : ctx.StageSample) (w : Fin ctx.s.N) :
    ctx.s.partialOrdRealLoad (ctx.nextF_ord z) w ≤ ctx.nextI_aux z (.inl w) := by
  classical
  let Snew := Finset.univ.filter fun u : {v : Fin ctx.s.N // v ∈ ctx.s.S} =>
    ∃ c : Fin (p.mainN ctx.s.q), ctx.nextF_ord z u = some c ∧
      ∃ hadj : ctx.s.G.Adj u.1 w,
        ctx.s.φ_ext ⟨s(u.1, w), ctx.s.G.mem_edgeSet.2 hadj⟩ = some (Fin.castLE (Nat.sub_le ctx.s.q _) c)
  let Sold := Finset.univ.filter fun u : {v : Fin ctx.s.N // v ∈ ctx.s.S} =>
    ∃ c : Fin (p.mainN ctx.s.q), ctx.st.f_ord u = some c ∧
      ∃ hadj : ctx.s.G.Adj u.1 w,
        ctx.s.φ_ext ⟨s(u.1, w), ctx.s.G.mem_edgeSet.2 hadj⟩ = some (Fin.castLE (Nat.sub_le ctx.s.q _) c)
  let Sstage := Snew.filter fun u => u ∈ ctx.Vj
  have hsub_union : Snew ⊆ Sold ∪ Sstage := by
    intro u hu
    by_cases huV : u ∈ ctx.Vj
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hu, huV⟩)
    · refine Finset.mem_union_left _ ?_
      obtain ⟨c, hfc, hadj, hφ⟩ := (Finset.mem_filter.1 hu).2
      rw [ctx.nextF_ord_of_notMem_Vj z huV] at hfc
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hfc, hadj, hφ⟩
  have hcard_le : ctx.s.partialOrdRealLoad (ctx.nextF_ord z) w ≤
      ctx.s.partialOrdRealLoad ctx.st.f_ord w + Sstage.card := by
    change Snew.card ≤ Sold.card + Sstage.card
    exact (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
  have hprev_load := ctx.st.hload_le_aux w
  by_cases hunsat : ctx.st.I_aux (.inl w) < headCapVal (ctx.st.cap (.inl w))
  · by_cases hov : headCapVal (ctx.st.cap (.inl w)) <
        ctx.st.I_aux (.inl w) + ctx.provArrivals (ctx.nibOf z) w
    · have hempty : Sstage = ∅ := by
        ext u
        simp only [Sstage, Snew, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rintro ⟨⟨c, hfc, hadj, hφ⟩, huV⟩
        have h1 := ctx.nextF_ord_eq_nibble_of_some (u := ⟨u, huV⟩) hfc
        have htar : ctx.s.targetHead u c = .inl w :=
          (targetHead_eq_inl_iff ctx.s).2 (realHead_eq_some_of_edge ctx.s hadj hφ)
        have hov' : headCapVal (ctx.st.cap (.inl w)) <
            ctx.st.I_aux (.inl w) +
              (Finset.univ.filter fun u' : ctx.stageDat.V =>
                ∃ c' : Fin (p.mainN ctx.s.q), ctx.stageDat.nibbleColor (ctx.nibOf z) u' = some c' ∧
                  ctx.s.targetHead u'.1 c' = .inl w).card := by
          convert hov using 2
          unfold provArrivals; congr 1
        exact h1.2.1 ⟨c, h1.1, w, htar, by convert hov'⟩
      rw [hempty, Finset.card_empty, add_zero] at hcard_le
      exact hcard_le.trans (hprev_load.trans (ctx.nextI_aux_ge_prev z (.inl w)))
    · push Not at hov
      have hstage_le_aw : Sstage.card ≤ ctx.provArrivals (ctx.nibOf z) w := by
        let f : {u // u ∈ Sstage} →
            {u : ctx.stageDat.V // ∃ c, ctx.stageDat.nibbleColor (ctx.nibOf z) u = some c ∧
              ctx.s.targetHead u.1 c = .inl w} := fun u =>
          ⟨⟨u.1, (Finset.mem_filter.1 u.2).2⟩, by
            obtain ⟨huN, huV⟩ := Finset.mem_filter.1 u.2
            obtain ⟨c, hfc, hadj, hφ⟩ := (Finset.mem_filter.1 huN).2
            have h1 := ctx.nextF_ord_eq_nibble_of_some (u := ⟨u.1, huV⟩) hfc
            have htar := (targetHead_eq_inl_iff ctx.s).2 (realHead_eq_some_of_edge ctx.s hadj hφ)
            exact ⟨c, h1.1, htar⟩⟩
        have hf : Function.Injective f := fun a b h => by
          have hv : (f a).1.1 = (f b).1.1 := congrArg (fun x => x.1.1) h
          exact Subtype.ext hv
        have h := Fintype.card_le_of_injective f hf
        rw [Fintype.card_coe, Fintype.card_subtype] at h
        convert h using 1
        unfold provArrivals; congr 1
      have hnext_eq : ctx.nextI_aux z (.inl w) =
          min (headCapVal (ctx.st.cap (.inl w)))
            (ctx.st.I_aux (.inl w) + ctx.provArrivals (ctx.nibOf z) w +
              if ctx.provArrivals (ctx.nibOf z) w = 0 ∧ ctx.headCoinOf z (.inl w) = true then 1 else 0) := by
        unfold nextI_aux; simp [hunsat]
      rw [hnext_eq]
      exact le_min (by omega) (by omega)
  · have hempty : Sstage = ∅ := by
      ext u
      simp only [Sstage, Snew, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      rintro ⟨⟨c, hfc, hadj, hφ⟩, huV⟩
      have hall := ctx.nextF_ord_mem_allowed (u := ⟨u, huV⟩) hfc
      have htar : ctx.s.targetHead u c = .inl w :=
        (targetHead_eq_inl_iff ctx.s).2 (realHead_eq_some_of_edge ctx.s hadj hφ)
      have hlt := (Finset.mem_filter.1 hall).2
      rw [htar] at hlt
      exact hunsat hlt
    rw [hempty, Finset.card_empty, add_zero] at hcard_le
    exact hcard_le.trans (hprev_load.trans (ctx.nextI_aux_ge_prev z (.inl w)))

open Classical in
/-- Deterministic bound on retained nontiny light contributors at `(i, c)` for small-cut `i`: `≤ 0.006 - b`. -/
lemma retained_nontiny_light_le (z : ctx.StageSample) (i : Fin ctx.s.numBlocks)
    (c : Fin (p.mainN ctx.s.q)) :
    (∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V =>
        ctx.nontinyWeight i u.1 ∧ ctx.nextF_ord z u.1 = some c),
      ctx.s.blockWeight i (.inl u.1)) ≤ (6 : ℝ) / 1000 - TCC4Params.b := by
  classical
  let R := Finset.univ.filter fun u : ctx.stageDat.V =>
    ctx.nontinyWeight i u.1 ∧ ctx.nextF_ord z u.1 = some c
  rcases R.eq_empty_or_nonempty with hR_empty | hR_ne
  · have hEq : (Finset.univ.filter fun u : ctx.stageDat.V =>
        ctx.nontinyWeight i u.1 ∧ ctx.nextF_ord z u.1 = some c) = R := by
      ext u; simp [R]
    rw [hEq, hR_empty, Finset.sum_empty]
    unfold TCC4Params.b; norm_num
  · -- Extract maximum element `u_max ∈ R` under the strict linear order `ltPref i`.
    have hex_max : ∀ (T : Finset ctx.stageDat.V), T.Nonempty →
        ∃ m ∈ T, ∀ v ∈ T, ctx.ltPref i v m ∨ v = m := by
      intro T
      induction T using Finset.induction with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | @insert a s ha ih =>
        intro _
        rcases s.eq_empty_or_nonempty with rfl | hs_ne
        · exact ⟨a, Finset.mem_singleton_self a, fun v hv => Or.inr (Finset.mem_singleton.1 hv)⟩
        · obtain ⟨m, hm, hmax⟩ := ih hs_ne
          rcases ctx.ltPref_trichotomy i a m with hlt | rfl | hgt
          · refine ⟨m, Finset.mem_insert_of_mem hm, fun v hv => ?_⟩
            rcases Finset.mem_insert.1 hv with rfl | hvs
            · exact Or.inl hlt
            · exact hmax v hvs
          · refine ⟨a, Finset.mem_insert_self a s, fun v hv => ?_⟩
            rcases Finset.mem_insert.1 hv with rfl | hvs
            · exact Or.inr rfl
            · exact hmax v hvs
          · refine ⟨a, Finset.mem_insert_self a s, fun v hv => ?_⟩
            rcases Finset.mem_insert.1 hv with rfl | hvs
            · exact Or.inr rfl
            · rcases hmax v hvs with hvm | rfl
              · exact Or.inl (ctx.ltPref_trans i hvm hgt)
              · exact Or.inl hgt
    obtain ⟨umax, humax, hmax⟩ := hex_max R hR_ne
    obtain ⟨hnt_max, hf_max⟩ := (Finset.mem_filter.1 humax).2
    have hnib_max := ctx.nextF_ord_eq_nibble_of_some hf_max
    have hnot_pref : ¬ ((6 : ℝ) / 1000 - TCC4Params.b <
        ctx.prefSumOf (ctx.stageDat.nibbleColor (ctx.nibOf z)) i c umax) :=
      fun hgt => hnib_max.2.2 ⟨c, hnib_max.1, i, hnt_max, hgt⟩
    push Not at hnot_pref
    have hsub : R ⊆ Finset.univ.filter (fun v : ctx.stageDat.V =>
        ctx.nontinyWeight i v.1 ∧ ctx.stageDat.nibbleColor (ctx.nibOf z) v = some c ∧
          (ctx.ltPref i v umax ∨ v = umax)) := by
      intro v hv
      obtain ⟨hnt, hfv⟩ := (Finset.mem_filter.1 hv).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hnt, (ctx.nextF_ord_eq_nibble_of_some hfv).1, hmax v hv⟩
    have hsum_le : ∑ u ∈ R, ctx.s.blockWeight i (.inl u.1) ≤
        ctx.prefSumOf (ctx.stageDat.nibbleColor (ctx.nibOf z)) i c umax := by
      unfold prefSumOf
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => ctx.s.hweight_nonneg i (.inl v.1)
      intro v hv
      have h := hsub hv
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h
    exact hsum_le.trans hnot_pref

open Classical in
/-- Small-cut light contributor cap `hsmall_ord_light` for Stage `j + 1`, given the tiny-weight cap
on `c ∈ Q_j`. -/
lemma next_small_ord_light_of_tiny (z : ctx.StageSample) (i : Fin ctx.s.numBlocks)
    (hi : ctx.s.cutRatio i < TCC4Params.κ) (c : Fin (p.mainN ctx.s.q))
    (htiny : c ∈ ctx.Qj →
      (∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V =>
          ctx.stageDat.nibbleColor (ctx.nibOf z) u = some c ∧
            ctx.s.blockWeight i (.inl u.1) ≤ ((Real.log (ctx.s.q : ℝ)) ^ 2)⁻¹),
        ctx.s.blockWeight i (.inl u.1)) ≤ TCC4Params.b) :
    (∑ u ∈ Finset.univ.filter (fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
        u ∈ ctx.st.V_rem ∧ ctx.nextF_ord z u = some c ∧ ctx.s.blockWeight i (.inl u) ≤ TCC4Params.b),
      ctx.s.blockWeight i (.inl u)) ≤ (6 : ℝ) / 1000 := by
  classical
  by_cases hcQ : c ∈ ctx.Qj
  · let AllV := Finset.univ.filter fun u : ctx.stageDat.V =>
      ctx.nextF_ord z u.1 = some c ∧ ctx.s.blockWeight i (.inl u.1) ≤ TCC4Params.b
    have hfilt_sub :
        (Finset.univ.filter fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
          u ∈ ctx.st.V_rem ∧ ctx.nextF_ord z u = some c ∧ ctx.s.blockWeight i (.inl u) ≤ TCC4Params.b) ⊆
        AllV.image (fun u : ctx.stageDat.V => u.1) := by
      intro u hu
      obtain ⟨huR, hfc, hwb⟩ := (Finset.mem_filter.1 hu).2
      have huV : u ∈ ctx.Vj := by
        by_contra hnot
        rw [ctx.nextF_ord_of_notMem_Vj z hnot] at hfc
        rcases ctx.st.hf_dom u c hfc with hp | ⟨_, hlt, hbin⟩
        · exact ctx.st.hpilot_dom u c hp huR
        · have hcbin : binOf p ctx.s.q c = ctx.jFin := (Finset.mem_filter.1 hcQ).2
          rw [hbin] at hcbin
          have : (ctx.st.ordStage u).1 = ctx.j := congrArg Fin.val hcbin
          omega
      exact Finset.mem_image.2 ⟨⟨u, huV⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hfc, hwb⟩, rfl⟩
    let TinyV := AllV.filter fun u => ctx.s.blockWeight i (.inl u.1) ≤ ((Real.log (ctx.s.q : ℝ)) ^ 2)⁻¹
    let NontinyV := AllV.filter fun u => ¬ (ctx.s.blockWeight i (.inl u.1) ≤ ((Real.log (ctx.s.q : ℝ)) ^ 2)⁻¹)
    have hsplit_sum :
        (∑ u ∈ AllV, ctx.s.blockWeight i (.inl u.1)) =
        (∑ u ∈ TinyV, ctx.s.blockWeight i (.inl u.1)) +
        (∑ u ∈ NontinyV, ctx.s.blockWeight i (.inl u.1)) :=
      (Finset.sum_filter_add_sum_filter_not AllV _ _).symm
    have htiny_sub : TinyV ⊆ Finset.univ.filter fun u : ctx.stageDat.V =>
        ctx.stageDat.nibbleColor (ctx.nibOf z) u = some c ∧
          ctx.s.blockWeight i (.inl u.1) ≤ ((Real.log (ctx.s.q : ℝ)) ^ 2)⁻¹ := by
      intro u hu
      obtain ⟨hA, hwt⟩ := Finset.mem_filter.1 hu
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (ctx.nextF_ord_eq_nibble_of_some (Finset.mem_filter.1 hA).2.1).1, hwt⟩
    have hnontiny_sub : NontinyV ⊆ Finset.univ.filter fun u : ctx.stageDat.V =>
        ctx.nontinyWeight i u.1 ∧ ctx.nextF_ord z u.1 = some c := by
      intro u hu
      obtain ⟨hA, hwt⟩ := Finset.mem_filter.1 hu
      obtain ⟨hfc, hwb⟩ := (Finset.mem_filter.1 hA).2
      push Not at hwt
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hi, hwt, hwb⟩, hfc⟩
    have h1 : (∑ u ∈ TinyV, ctx.s.blockWeight i (.inl u.1)) ≤ TCC4Params.b := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => ctx.s.hweight_nonneg i _).trans (htiny hcQ)
      intro u hu
      have h := htiny_sub hu
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h
    have h2 : (∑ u ∈ NontinyV, ctx.s.blockWeight i (.inl u.1)) ≤ (6 : ℝ) / 1000 - TCC4Params.b := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => ctx.s.hweight_nonneg i _).trans
        (ctx.retained_nontiny_light_le z i c)
      intro u hu
      have h := hnontiny_sub hu
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h
    calc
      (∑ u ∈ Finset.univ.filter (fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
          u ∈ ctx.st.V_rem ∧ ctx.nextF_ord z u = some c ∧ ctx.s.blockWeight i (.inl u) ≤ TCC4Params.b),
        ctx.s.blockWeight i (.inl u))
          ≤ ∑ u ∈ AllV.image (fun u : ctx.stageDat.V => u.1), ctx.s.blockWeight i (.inl u) :=
        Finset.sum_le_sum_of_subset_of_nonneg hfilt_sub fun _ _ _ => ctx.s.hweight_nonneg i _
      _ = ∑ u ∈ AllV, ctx.s.blockWeight i (.inl u.1) := by
        rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      _ ≤ (6 : ℝ) / 1000 := by linarith
  · have hEq :
        (Finset.univ.filter fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
          u ∈ ctx.st.V_rem ∧ ctx.nextF_ord z u = some c ∧ ctx.s.blockWeight i (.inl u) ≤ TCC4Params.b) =
        (Finset.univ.filter fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
          u ∈ ctx.st.V_rem ∧ ctx.st.f_ord u = some c ∧ ctx.s.blockWeight i (.inl u) ≤ TCC4Params.b) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases huV : u ∈ ctx.Vj
      · have h1 : ctx.nextF_ord z u ≠ some c := fun h => by
          have hbin := ctx.nextF_ord_binOf_of_Vj (u := ⟨u, huV⟩) h
          exact hcQ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hbin⟩)
        have h2 : ctx.st.f_ord u ≠ some c := fun h => by
          rcases ctx.st.hf_dom u c h with hp | ⟨_, hlt, _⟩
          · exact ctx.st.hpilot_dom u c hp (Finset.mem_filter.1 huV).1
          · have hst := (Finset.mem_filter.1 huV).2
            have : (ctx.st.ordStage u).1 = ctx.j := congrArg Fin.val hst
            omega
        simp [h1, h2]
      · rw [ctx.nextF_ord_of_notMem_Vj z huV]
    rw [hEq]
    exact ctx.st.hsmall_ord_light i hi c

open Classical in
/-- Large-cut column mass bound `hlarge_col_mass` for Stage `j + 1`, given the Stage-`j`
prospective menu mass bound `≤ (log q)^10` on `c ∈ Q_j`. -/
lemma next_large_col_mass_of_prosp (z : ctx.StageSample) (i : Fin ctx.s.numBlocks)
    (hi : TCC4Params.κ ≤ ctx.s.cutRatio i) (c : Fin (p.mainN ctx.s.q))
    (hprosp : c ∈ ctx.Qj →
      (∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V => c ∈ ctx.stageDat.menuOf (ctx.nibOf z) u),
        ctx.s.blockWeight i (.inl u.1)) ≤ (Real.log (ctx.s.q : ℝ)) ^ 10) :
    (∑ u ∈ Finset.univ.filter (fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} => ctx.nextF_ord z u = some c),
      ctx.s.blockWeight i (.inl u)) ≤ 2 * (Real.log (ctx.s.q : ℝ)) ^ 10 := by
  by_cases hcQ : c ∈ ctx.Qj
  · let Pset := Finset.univ.filter fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} => ctx.st.f_pilot u = some c
    let M0 : Finset ctx.stageDat.V := Finset.univ.filter fun u : ctx.stageDat.V =>
      c ∈ ctx.stageDat.menuOf (ctx.nibOf z) u
    let Mset := M0.image (fun u : ctx.stageDat.V => u.1)
    have hsub : (Finset.univ.filter fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} => ctx.nextF_ord z u = some c) ⊆
        Pset ∪ Mset := by
      intro u hu
      have hfc : ctx.nextF_ord z u = some c := (Finset.mem_filter.1 hu).2
      by_cases huV : u ∈ ctx.Vj
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨u, huV⟩, ?_, rfl⟩)
        have hnib := (ctx.nextF_ord_eq_nibble_of_some (u := ⟨u, huV⟩) hfc).1
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (ctx.stageDat.nibbleColorGen_mem hnib).1⟩
      · rw [ctx.nextF_ord_of_notMem_Vj z huV] at hfc
        rcases ctx.st.hf_dom u c hfc with hp | ⟨_, hlt, hbin⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩)
        · have hcbin : binOf p ctx.s.q c = ctx.jFin := (Finset.mem_filter.1 hcQ).2
          rw [hbin] at hcbin
          have : (ctx.st.ordStage u).1 = ctx.j := congrArg Fin.val hcbin
          omega
    have hP := ctx.st.hpilot_large_col_mass i hi c
    have hM : (∑ u ∈ Mset, ctx.s.blockWeight i (.inl u)) ≤ (Real.log (ctx.s.q : ℝ)) ^ 10 := by
      dsimp only [Mset]
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      convert hprosp hcQ using 2
    have hunion_le :
        (∑ u ∈ Pset ∪ Mset, ctx.s.blockWeight i (.inl u)) ≤
          (∑ u ∈ Pset, ctx.s.blockWeight i (.inl u)) + (∑ u ∈ Mset, ctx.s.blockWeight i (.inl u)) := by
      have h1 := Finset.sum_union_inter (s₁ := Pset) (s₂ := Mset) (f := fun u => ctx.s.blockWeight i (.inl u))
      have hnn : 0 ≤ ∑ u ∈ Pset ∩ Mset, ctx.s.blockWeight i (.inl u) :=
        Finset.sum_nonneg fun _ _ => ctx.s.hweight_nonneg i _
      linarith
    calc
      (∑ u ∈ Finset.univ.filter (fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} => ctx.nextF_ord z u = some c),
        ctx.s.blockWeight i (.inl u))
          ≤ ∑ u ∈ Pset ∪ Mset, ctx.s.blockWeight i (.inl u) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ctx.s.hweight_nonneg i _
      _ ≤ (∑ u ∈ Pset, ctx.s.blockWeight i (.inl u)) + (∑ u ∈ Mset, ctx.s.blockWeight i (.inl u)) :=
        hunion_le
      _ ≤ 2 * (Real.log (ctx.s.q : ℝ)) ^ 10 := by linarith
  · have hEq :
        (Finset.univ.filter fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} => ctx.nextF_ord z u = some c) =
        (Finset.univ.filter fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} => ctx.st.f_ord u = some c) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases huV : u ∈ ctx.Vj
      · have h1 : ctx.nextF_ord z u ≠ some c := fun h =>
          hcQ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ctx.nextF_ord_binOf_of_Vj (u := ⟨u, huV⟩) h⟩)
        have h2 : ctx.st.f_ord u ≠ some c := fun h => by
          rcases ctx.st.hf_dom u c h with hp | ⟨_, hlt, _⟩
          · exact ctx.st.hpilot_dom u c hp (Finset.mem_filter.1 huV).1
          · have hst := (Finset.mem_filter.1 huV).2
            have : (ctx.st.ordStage u).1 = ctx.j := congrArg Fin.val hst
            omega
        simp [h1, h2]
      · rw [ctx.nextF_ord_of_notMem_Vj z huV]
    rw [hEq]
    exact ctx.st.hlarge_col_mass i hi c

end StageCtx

end

end TCC4.M3
