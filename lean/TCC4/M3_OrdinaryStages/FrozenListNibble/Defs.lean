module

public import TCC4.M3_OrdinaryStages.ClockEnclosure
public import TCC4.M3_OrdinaryStages.DiscreteThreshold
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Frozen-List Coloring Nibble (Lemma 5.2): Definitions, Deterministic Bounds, and Locality

Defines the self-contained fixed-radius random coloring procedure of Lemma 5.2 on an
arbitrary finite graph `G₀` with frozen lists of common size `L`:
- Deterministic parameters `nibbleT`, `nibbleDelta`, `nibbleJ`, `nibbleH`, `nibbleD0`,
  `nibbleL`, `nibbleS`, plus the elementary telescoping Riemann sum bound
  `δ * ∑_{i < J} h / l_i ≤ log (2 / α)`.
- Uniform permutation picker `pickFromPerm` and finite product probability space `nibbleDist`
  (one independent `FinDist` coordinate per vertex `v : V`).
- Recursive interval evolution `liveSet`, `propChoice`, `nibbleColor`, and single-vertex
  deleted evolution `liveSetDel`, `propChoiceDel`, `nibbleColorDel`.
- Deterministic properness, list membership, `G₀`-ball locality, and sampled-graph
  deletion locality (`nibbleColor ω v ≠ nibbleColorDel w ω v → SampWalk ω w v J`).
-/

namespace TCC4.M3

open scoped BigOperators
open TCC4 TCC4.ProbTools

noncomputable section

/-! ### 1. Deterministic Nibble Parameters and Telescoping Bound -/

/-- Number of intervals `T = ⌈16 / α²⌉`. -/
def nibbleT (p : TCC4Params) : ℕ :=
  Nat.ceil ((16 : ℝ) / p.α ^ 2)

/-- Interval width `δ = 1 / T`. -/
def nibbleDelta (p : TCC4Params) : ℝ :=
  (1 : ℝ) / (nibbleT p : ℝ)

/-- Number of active intervals `J = ⌊(1 - α) * T⌋`. -/
def nibbleJ (p : TCC4Params) : ℕ :=
  Nat.floor ((1 - p.α) * (nibbleT p : ℝ))

/-- Sampled menu size `h = ⌈(log q)³⌉`. -/
def nibbleH (q : ℕ) : ℕ :=
  Nat.ceil ((Real.log (q : ℝ)) ^ 3)

/-- Per-interval sampled color-degree cap `d₀ = ⌈(1 + α/8) * δ * h⌉`. -/
def nibbleD0 (p : TCC4Params) (q : ℕ) : ℕ :=
  Nat.ceil ((1 + p.α / 8) * nibbleDelta p * (nibbleH q : ℝ))

/-- Target live-list size `l_i` and thinning survival factor `s_i` (`l₀ = h`). -/
def nibbleLS (p : TCC4Params) (q : ℕ) : ℕ → ℝ × ℝ
  | 0 => ((nibbleH q : ℝ), (1 - 1 / (nibbleH q : ℝ)) ^ (nibbleD0 p q))
  | i + 1 =>
      let prev := nibbleLS p q i
      let lNext := prev.2 * prev.1
      (lNext, (1 - 1 / lNext) ^ (nibbleD0 p q))

def nibbleL (p : TCC4Params) (q : ℕ) (i : ℕ) : ℝ := (nibbleLS p q i).1
def nibbleS (p : TCC4Params) (q : ℕ) (i : ℕ) : ℝ := (nibbleLS p q i).2

lemma nibbleL_zero (p : TCC4Params) (q : ℕ) : nibbleL p q 0 = (nibbleH q : ℝ) := rfl

lemma nibbleS_eq (p : TCC4Params) (q : ℕ) (i : ℕ) :
    nibbleS p q i = (1 - 1 / nibbleL p q i) ^ (nibbleD0 p q) := by
  cases i <;> rfl

lemma nibbleL_succ (p : TCC4Params) (q : ℕ) (i : ℕ) :
    nibbleL p q (i + 1) = nibbleS p q i * nibbleL p q i := rfl

lemma nibbleL_eq_prod_S (p : TCC4Params) (q : ℕ) :
    ∀ i : ℕ, nibbleL p q i = (nibbleH q : ℝ) * ∏ k ∈ Finset.range i, nibbleS p q k
  | 0 => by simp [nibbleL_zero]
  | i + 1 => by
      rw [nibbleL_succ, nibbleL_eq_prod_S p q i, Finset.prod_range_succ]
      ring

lemma α_lt_half (p : TCC4Params) : p.α < (1 : ℝ) / 2 := by
  have h := η_le p
  unfold TCC4Params.α
  norm_num at h ⊢
  linarith

lemma nibbleT_ge_16 (p : TCC4Params) : 16 ≤ nibbleT p := by
  unfold nibbleT
  have hα0 := p.α_pos
  have hα1 : p.α ≤ 1 := (α_lt_half p).le.trans (by norm_num)
  have h1 : (16 : ℝ) ≤ 16 / p.α ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hα0)]
    nlinarith
  have h2 : (16 : ℝ) ≤ (Nat.ceil ((16 : ℝ) / p.α ^ 2) : ℝ) := h1.trans (Nat.le_ceil _)
  exact_mod_cast h2

lemma nibbleT_pos (p : TCC4Params) : 0 < nibbleT p :=
  lt_of_lt_of_le (by norm_num) (nibbleT_ge_16 p)

lemma nibbleDelta_pos (p : TCC4Params) : 0 < nibbleDelta p := by
  unfold nibbleDelta
  exact one_div_pos.2 (Nat.cast_pos.2 (nibbleT_pos p))

lemma nibbleJ_le_T (p : TCC4Params) : nibbleJ p ≤ nibbleT p := by
  unfold nibbleJ
  have hT0 : (0 : ℝ) ≤ (nibbleT p : ℝ) := Nat.cast_nonneg _
  have hα0 := p.α_pos
  have hle : (1 - p.α) * (nibbleT p : ℝ) ≤ (nibbleT p : ℝ) := by nlinarith
  exact Nat.floor_le_of_le (by exact_mod_cast hle)

lemma nibbleJ_lt_T (p : TCC4Params) : nibbleJ p < nibbleT p := by
  unfold nibbleJ
  have hT_ge : (16 : ℝ) / p.α ^ 2 ≤ (nibbleT p : ℝ) := Nat.le_ceil _
  have hα0 := p.α_pos
  have hα1 := α_lt_half p
  have h1 : (1 : ℝ) < p.α * (nibbleT p : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hT_ge hα0.le
    have hsimp : p.α * (16 / p.α ^ 2) = 16 / p.α := by field_simp [hα0.ne']
    have h16 : (1 : ℝ) < 16 / p.α := by rw [lt_div_iff₀ hα0]; linarith
    linarith
  have hlt : (1 - p.α) * (nibbleT p : ℝ) < (nibbleT p : ℝ) := by linarith
  exact (Nat.floor_lt (by nlinarith [Nat.cast_nonneg (α := ℝ) (nibbleT p)])).2 hlt

lemma nibbleJ_pos (p : TCC4Params) : 0 < nibbleJ p := by
  unfold nibbleJ
  apply Nat.floor_pos.2
  have hT : (16 : ℝ) ≤ (nibbleT p : ℝ) := by exact_mod_cast nibbleT_ge_16 p
  have hα := α_lt_half p
  nlinarith

lemma nibbleJ_mul_delta_le (p : TCC4Params) :
    (nibbleJ p : ℝ) * nibbleDelta p ≤ 1 - p.α := by
  unfold nibbleDelta
  have hT_pos : (0 : ℝ) < (nibbleT p : ℝ) := Nat.cast_pos.2 (nibbleT_pos p)
  have hJ : (nibbleJ p : ℝ) ≤ (1 - p.α) * (nibbleT p : ℝ) :=
    Nat.floor_le (by nlinarith [α_lt_half p, hT_pos])
  rw [mul_one_div, div_le_iff₀ hT_pos]
  exact hJ

lemma unscheduled_frac_le (p : TCC4Params) :
    ((nibbleT p - nibbleJ p : ℕ) : ℝ) / (nibbleT p : ℝ) ≤ p.α + nibbleDelta p := by
  have hT_pos : (0 : ℝ) < (nibbleT p : ℝ) := Nat.cast_pos.2 (nibbleT_pos p)
  have hJ_le := nibbleJ_le_T p
  have hJ_gt : (1 - p.α) * (nibbleT p : ℝ) - 1 < (nibbleJ p : ℝ) :=
    Nat.sub_one_lt_floor _
  rw [Nat.cast_sub hJ_le, div_le_iff₀ hT_pos]
  unfold nibbleDelta
  have h1 : (p.α + 1 / (nibbleT p : ℝ)) * (nibbleT p : ℝ) = p.α * (nibbleT p : ℝ) + 1 := by
    field_simp [hT_pos.ne']
  linarith

/-- Threshold on `q` ensuring `d₀ / (δ * h) ≤ 1 + α/4` and `α * h / 2 ≥ 4`. -/
def NibbleLargeQ (p : TCC4Params) (q : ℕ) : Prop :=
  2 ≤ q ∧
  (8 : ℝ) / (p.α * nibbleDelta p) ≤ (nibbleH q : ℝ) ∧
  (8 : ℝ) / p.α ≤ (nibbleH q : ℝ)

lemma exists_nibbleLargeQ (p : TCC4Params) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → NibbleLargeQ p q := by
  have hα0 := p.α_pos
  have hδ0 := nibbleDelta_pos p
  let M : ℝ := max ((8 : ℝ) / (p.α * nibbleDelta p)) ((8 : ℝ) / p.α)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let q₀ : ℕ := max 2 (Nat.ceil (Real.exp (M + 1)))
  refine ⟨q₀, fun q hq => ?_⟩
  have hq2 : 2 ≤ q := (le_max_left _ _).trans hq
  have hq_exp : Real.exp (M + 1) ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hq))
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hq_exp
  have hlog_ge : M + 1 ≤ Real.log (q : ℝ) := (Real.le_log_iff_exp_le hq_pos).2 hq_exp
  have hlog1 : 1 ≤ Real.log (q : ℝ) := by linarith
  have hlog3 : M ≤ (Real.log (q : ℝ)) ^ 3 := by
    have hsq : 1 ≤ (Real.log (q : ℝ)) ^ 2 := by nlinarith
    have hpow : Real.log (q : ℝ) ≤ (Real.log (q : ℝ)) ^ 3 := by nlinarith
    linarith
  have hh_ge : M ≤ (nibbleH q : ℝ) := hlog3.trans (Nat.le_ceil _)
  exact ⟨hq2, (le_max_left _ _).trans hh_ge, (le_max_right _ _).trans hh_ge⟩

lemma nibbleH_pos_of_large {p : TCC4Params} {q : ℕ} (hq : NibbleLargeQ p q) :
    0 < nibbleH q := by
  have hα0 := p.α_pos
  have h : (0 : ℝ) < (nibbleH q : ℝ) := lt_of_lt_of_le (by positivity) hq.2.2
  exact_mod_cast h

lemma nibbleD0_ratio_bounds {p : TCC4Params} {q : ℕ} (hq : NibbleLargeQ p q) :
    1 + p.α / 8 ≤ (nibbleD0 p q : ℝ) / (nibbleDelta p * (nibbleH q : ℝ)) ∧
    (nibbleD0 p q : ℝ) / (nibbleDelta p * (nibbleH q : ℝ)) ≤ 1 + p.α / 4 := by
  have hα0 := p.α_pos
  have hδ0 := nibbleDelta_pos p
  have hh0 : (0 : ℝ) < (nibbleH q : ℝ) := Nat.cast_pos.2 (nibbleH_pos_of_large hq)
  have hδh_pos : 0 < nibbleDelta p * (nibbleH q : ℝ) := mul_pos hδ0 hh0
  have hceil_lo : (1 + p.α / 8) * nibbleDelta p * (nibbleH q : ℝ) ≤ (nibbleD0 p q : ℝ) :=
    Nat.le_ceil _
  have hceil_hi : (nibbleD0 p q : ℝ) < (1 + p.α / 8) * nibbleDelta p * (nibbleH q : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h1_le : (1 : ℝ) ≤ (p.α / 8) * (nibbleDelta p * (nibbleH q : ℝ)) := by
    have h := hq.2.1
    rw [div_le_iff₀ (mul_pos hα0 hδ0)] at h
    linarith
  constructor
  · rw [le_div_iff₀ hδh_pos]
    linarith
  · rw [div_le_iff₀ hδh_pos]
    linarith

lemma nibbleL_lower_and_bounds {p : TCC4Params} {q : ℕ} (hq : NibbleLargeQ p q) :
    ∀ i : ℕ, i ≤ nibbleJ p →
      (nibbleH q : ℝ) - (i : ℝ) * (nibbleD0 p q : ℝ) ≤ nibbleL p q i ∧
      p.α * (nibbleH q : ℝ) / 2 ≤ nibbleL p q i ∧
      (4 : ℝ) ≤ nibbleL p q i ∧
      nibbleL p q i ≤ (nibbleH q : ℝ) ∧
      0 < nibbleS p q i ∧
      nibbleS p q i ≤ 1 := by
  have hα0 := p.α_pos
  have hα_half := α_lt_half p
  have hδ0 := nibbleDelta_pos p
  have hh0 : (0 : ℝ) < (nibbleH q : ℝ) := Nat.cast_pos.2 (nibbleH_pos_of_large hq)
  have hd0_hi := (nibbleD0_ratio_bounds hq).2
  have hlin_floor : ∀ i : ℕ, i ≤ nibbleJ p →
      p.α * (nibbleH q : ℝ) / 2 ≤ (nibbleH q : ℝ) - (i : ℝ) * (nibbleD0 p q : ℝ) := by
    intro i hi
    have hiJ : (i : ℝ) ≤ (nibbleJ p : ℝ) := Nat.cast_le.2 hi
    have hd0_le : (nibbleD0 p q : ℝ) ≤ (1 + p.α / 4) * nibbleDelta p * (nibbleH q : ℝ) := by
      have := (div_le_iff₀ (mul_pos hδ0 hh0)).1 hd0_hi
      linarith
    have hJd : (nibbleJ p : ℝ) * nibbleDelta p ≤ 1 - p.α := nibbleJ_mul_delta_le p
    have hprod : (i : ℝ) * (nibbleD0 p q : ℝ) ≤ (1 - p.α) * (1 + p.α / 4) * (nibbleH q : ℝ) := by
      calc
        (i : ℝ) * (nibbleD0 p q : ℝ)
            ≤ (nibbleJ p : ℝ) * ((1 + p.α / 4) * nibbleDelta p * (nibbleH q : ℝ)) :=
          mul_le_mul hiJ hd0_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = ((nibbleJ p : ℝ) * nibbleDelta p) * ((1 + p.α / 4) * (nibbleH q : ℝ)) := by ring
        _ ≤ (1 - p.α) * ((1 + p.α / 4) * (nibbleH q : ℝ)) :=
          mul_le_mul_of_nonneg_right hJd (by positivity)
        _ = (1 - p.α) * (1 + p.α / 4) * (nibbleH q : ℝ) := by ring
    have hquad : (1 - p.α) * (1 + p.α / 4) ≤ 1 - p.α / 2 := by nlinarith [sq_nonneg p.α]
    nlinarith
  have h4_le : (4 : ℝ) ≤ p.α * (nibbleH q : ℝ) / 2 := by
    have h := hq.2.2
    rw [div_le_iff₀ hα0] at h
    linarith
  have hS_of_L : ∀ {i : ℕ}, (4 : ℝ) ≤ nibbleL p q i → 0 < nibbleS p q i ∧ nibbleS p q i ≤ 1 := by
    intro i hL
    rw [nibbleS_eq]
    have h1 : 0 < 1 - 1 / nibbleL p q i := by
      have : 1 / nibbleL p q i ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
      linarith
    have h2 : 1 - 1 / nibbleL p q i ≤ 1 := by
      have : 0 ≤ 1 / nibbleL p q i := by positivity
      linarith
    exact ⟨pow_pos h1 _, pow_le_one₀ h1.le h2⟩
  intro i
  induction i with
  | zero =>
    intro _
    have hL0 : nibbleL p q 0 = (nibbleH q : ℝ) := nibbleL_zero p q
    have hfloor : p.α * (nibbleH q : ℝ) / 2 ≤ nibbleL p q 0 := by
      rw [hL0]; nlinarith
    have h4 : (4 : ℝ) ≤ nibbleL p q 0 := h4_le.trans hfloor
    obtain ⟨hS0, hS1⟩ := hS_of_L h4
    exact ⟨by simp [hL0], hfloor, h4, by rw [hL0], hS0, hS1⟩
  | succ k ih =>
    intro hkJ
    obtain ⟨hlin_k, _, h4_k, hle_k, _, hS1_k⟩ := ih (Nat.le_of_succ_le hkJ)
    have hLk_pos : 0 < nibbleL p q k := lt_of_lt_of_le (by norm_num) h4_k
    have hinv_le1 : 1 / nibbleL p q k ≤ 1 := by
      rw [div_le_one hLk_pos]; linarith
    have hbern : 1 - (nibbleD0 p q : ℝ) * (1 / nibbleL p q k) ≤ nibbleS p q k := by
      rw [nibbleS_eq]
      exact one_sub_mul_le_pow (by positivity) hinv_le1 (nibbleD0 p q)
    have hL_step : nibbleL p q k - (nibbleD0 p q : ℝ) ≤ nibbleL p q (k + 1) := by
      rw [nibbleL_succ]
      have hmul := mul_le_mul_of_nonneg_right hbern hLk_pos.le
      have hsimp : (1 - (nibbleD0 p q : ℝ) * (1 / nibbleL p q k)) * nibbleL p q k =
          nibbleL p q k - (nibbleD0 p q : ℝ) := by
        field_simp [hLk_pos.ne']
      linarith
    have hlin_next : (nibbleH q : ℝ) - ((k + 1 : ℕ) : ℝ) * (nibbleD0 p q : ℝ) ≤ nibbleL p q (k + 1) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have hfloor_next : p.α * (nibbleH q : ℝ) / 2 ≤ nibbleL p q (k + 1) :=
      (hlin_floor (k + 1) hkJ).trans hlin_next
    have h4_next : (4 : ℝ) ≤ nibbleL p q (k + 1) := h4_le.trans hfloor_next
    have hle_next : nibbleL p q (k + 1) ≤ (nibbleH q : ℝ) := by
      rw [nibbleL_succ]
      nlinarith
    obtain ⟨hS0_next, hS1_next⟩ := hS_of_L h4_next
    exact ⟨hlin_next, hfloor_next, h4_next, hle_next, hS0_next, hS1_next⟩

/-- Elementary telescoping Riemann bound (manuscript line 647):
`δ * ∑_{i < J} (h / l_i) ≤ log (2 / α)`. -/
theorem nibble_riemann_sum_le {p : TCC4Params} {q : ℕ} (hq : NibbleLargeQ p q) :
    nibbleDelta p * ∑ i ∈ Finset.range (nibbleJ p), (nibbleH q : ℝ) / nibbleL p q i ≤
      Real.log (2 / p.α) := by
  have hα0 := p.α_pos
  have hδ0 := nibbleDelta_pos p
  have hh0 : (0 : ℝ) < (nibbleH q : ℝ) := Nat.cast_pos.2 (nibbleH_pos_of_large hq)
  set β : ℝ := (nibbleD0 p q : ℝ) / (nibbleDelta p * (nibbleH q : ℝ))
  have hβ_lo : 1 ≤ β := by linarith [(nibbleD0_ratio_bounds hq).1]
  have hβ_pos : 0 < β := by linarith
  have hβ_hi : β ≤ 1 + p.α / 4 := (nibbleD0_ratio_bounds hq).2
  have hterm_pos : ∀ i : ℕ, i ≤ nibbleJ p → p.α / 2 ≤ 1 - β * (i : ℝ) * nibbleDelta p := by
    intro i hi
    have hiJ : (i : ℝ) ≤ (nibbleJ p : ℝ) := Nat.cast_le.2 hi
    have hJd : (nibbleJ p : ℝ) * nibbleDelta p ≤ 1 - p.α := nibbleJ_mul_delta_le p
    have h1 : β * (i : ℝ) * nibbleDelta p ≤ (1 + p.α / 4) * (1 - p.α) := by
      calc
        β * (i : ℝ) * nibbleDelta p = β * ((i : ℝ) * nibbleDelta p) := by ring
        _ ≤ (1 + p.α / 4) * ((nibbleJ p : ℝ) * nibbleDelta p) :=
          mul_le_mul hβ_hi (mul_le_mul_of_nonneg_right hiJ hδ0.le) (by positivity) (by positivity)
        _ ≤ (1 + p.α / 4) * (1 - p.α) :=
          mul_le_mul_of_nonneg_left hJd (by positivity)
    have hquad : (1 + p.α / 4) * (1 - p.α) ≤ 1 - p.α / 2 := by nlinarith [sq_nonneg p.α]
    linarith
  have hstep : ∀ i ∈ Finset.range (nibbleJ p),
      nibbleDelta p * ((nibbleH q : ℝ) / nibbleL p q i) ≤
        (1 / β) * (-Real.log (1 - β * ((i + 1 : ℕ) : ℝ) * nibbleDelta p) -
                   (-Real.log (1 - β * (i : ℝ) * nibbleDelta p))) := by
    intro i hi
    have hi_lt : i < nibbleJ p := Finset.mem_range.1 hi
    have hL_ge := (nibbleL_lower_and_bounds hq i hi_lt.le).1
    have hL_pos : 0 < nibbleL p q i := lt_of_lt_of_le (by norm_num) (nibbleL_lower_and_bounds hq i hi_lt.le).2.2.1
    set a : ℝ := 1 - β * (i : ℝ) * nibbleDelta p
    set b : ℝ := 1 - β * ((i + 1 : ℕ) : ℝ) * nibbleDelta p
    have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) (hterm_pos i hi_lt.le)
    have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) (hterm_pos (i + 1) hi_lt)
    have hL_a : (nibbleH q : ℝ) * a ≤ nibbleL p q i := by
      have hEq : (nibbleH q : ℝ) * a = (nibbleH q : ℝ) - (i : ℝ) * (nibbleD0 p q : ℝ) := by
        dsimp [a, β]
        field_simp [hδ0.ne', hh0.ne']
      linarith
    have hratio : (nibbleH q : ℝ) / nibbleL p q i ≤ 1 / a := by
      rw [div_le_div_iff₀ hL_pos ha_pos]
      linarith
    have hlog_ineq : (a - b) / a ≤ Real.log a - Real.log b := by
      have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
      rw [Real.log_div hb_pos.ne' ha_pos.ne'] at h1
      have h2 : (a - b) / a = 1 - b / a := by field_simp [ha_pos.ne']
      linarith
    have hab : a - b = β * nibbleDelta p := by
      dsimp [a, b]
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [hab] at hlog_ineq
    calc
      nibbleDelta p * ((nibbleH q : ℝ) / nibbleL p q i)
          ≤ nibbleDelta p * (1 / a) := mul_le_mul_of_nonneg_left hratio hδ0.le
      _ = (1 / β) * (β * nibbleDelta p / a) := by field_simp [hβ_pos.ne']
      _ ≤ (1 / β) * (Real.log a - Real.log b) := mul_le_mul_of_nonneg_left hlog_ineq (by positivity)
      _ = (1 / β) * (-Real.log b - (-Real.log a)) := by ring
  rw [Finset.mul_sum]
  calc
    ∑ i ∈ Finset.range (nibbleJ p), nibbleDelta p * ((nibbleH q : ℝ) / nibbleL p q i)
        ≤ ∑ i ∈ Finset.range (nibbleJ p),
            (1 / β) * (-Real.log (1 - β * ((i + 1 : ℕ) : ℝ) * nibbleDelta p) -
                       (-Real.log (1 - β * (i : ℝ) * nibbleDelta p))) :=
      Finset.sum_le_sum hstep
    _ = (1 / β) * ∑ i ∈ Finset.range (nibbleJ p),
          (-Real.log (1 - β * ((i + 1 : ℕ) : ℝ) * nibbleDelta p) -
           (-Real.log (1 - β * (i : ℝ) * nibbleDelta p))) := (Finset.mul_sum _ _ _).symm
    _ = (1 / β) * (-Real.log (1 - β * (nibbleJ p : ℝ) * nibbleDelta p) - (-Real.log 1)) := by
      rw [Finset.sum_range_sub (fun i => -Real.log (1 - β * (i : ℝ) * nibbleDelta p)) (nibbleJ p)]
      simp
    _ = (1 / β) * Real.log (1 / (1 - β * (nibbleJ p : ℝ) * nibbleDelta p)) := by
      rw [Real.log_one, neg_zero, sub_zero, one_div (1 - β * (nibbleJ p : ℝ) * nibbleDelta p), Real.log_inv]
    _ ≤ 1 * Real.log (2 / p.α) := by
      have hpos : 0 < 1 - β * (nibbleJ p : ℝ) * nibbleDelta p :=
        lt_of_lt_of_le (by positivity) (hterm_pos (nibbleJ p) le_rfl)
      have hinv_le : 1 / (1 - β * (nibbleJ p : ℝ) * nibbleDelta p) ≤ 2 / p.α := by
        rw [div_le_div_iff₀ hpos hα0]
        linarith [hterm_pos (nibbleJ p) le_rfl]
      have hlog_le : Real.log (1 / (1 - β * (nibbleJ p : ℝ) * nibbleDelta p)) ≤ Real.log (2 / p.α) :=
        Real.log_le_log (one_div_pos.2 hpos) hinv_le
      have hlog_nn : 0 ≤ Real.log (2 / p.α) :=
        Real.log_nonneg (by rw [one_le_div hα0]; linarith [α_lt_half p])
      have h1β : 1 / β ≤ 1 := by rw [div_le_one hβ_pos]; exact hβ_lo
      have hlog_lhs_nn : 0 ≤ Real.log (1 / (1 - β * (nibbleJ p : ℝ) * nibbleDelta p)) := by
        apply Real.log_nonneg
        rw [one_le_div hpos]
        have : 0 ≤ β * (nibbleJ p : ℝ) * nibbleDelta p := by positivity
        linarith
      exact mul_le_mul h1β hlog_le hlog_lhs_nn zero_le_one
    _ = Real.log (2 / p.α) := one_mul _

/-! ### 2. Uniform Permutation Picker on `Fin h` -/

/-- Pick the element `r ∈ S` whose image `π r` is smallest in `Fin h`. -/
def pickFromPerm {h : ℕ} (π : Equiv.Perm (Fin h)) (S : Finset (Fin h)) : Option (Fin h) :=
  if hne : (Finset.univ.filter fun k : Fin h => π.symm k ∈ S).Nonempty then
    some (π.symm ((Finset.univ.filter fun k : Fin h => π.symm k ∈ S).min' hne))
  else none

lemma pickFromPerm_mem {h : ℕ} (π : Equiv.Perm (Fin h)) {S : Finset (Fin h)} {r : Fin h}
    (hr : pickFromPerm π S = some r) : r ∈ S := by
  unfold pickFromPerm at hr
  split_ifs at hr with hne
  · injection hr with hr'
    rw [← hr']
    exact (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2

lemma pickFromPerm_isSome_iff {h : ℕ} (π : Equiv.Perm (Fin h)) (S : Finset (Fin h)) :
    (pickFromPerm π S).isSome ↔ S.Nonempty := by
  unfold pickFromPerm
  split_ifs with hne
  · simp only [Option.isSome_some, true_iff]
    rcases hne with ⟨k, hk⟩
    exact ⟨π.symm k, (Finset.mem_filter.1 hk).2⟩
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨r, hr⟩
    exact hne ⟨π r, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hr⟩⟩

lemma pickFromPerm_mul_swap {h : ℕ} (π : Equiv.Perm (Fin h)) {S : Finset (Fin h)}
    {r₁ r₂ : Fin h} (hr₁ : r₁ ∈ S) (hr₂ : r₂ ∈ S) :
    pickFromPerm (π * Equiv.swap r₁ r₂) S = (pickFromPerm π S).map (Equiv.swap r₁ r₂) := by
  let τ := Equiv.swap r₁ r₂
  have hτ_mem : ∀ x : Fin h, τ x ∈ S ↔ x ∈ S := by
    intro x
    by_cases h1 : x = r₁
    · subst h1; simp [τ, hr₁, hr₂]
    · by_cases h2 : x = r₂
      · subst h2; simp [τ, hr₁, hr₂]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hfilt :
      (Finset.univ.filter fun k : Fin h => (π * τ).symm k ∈ S) =
        Finset.univ.filter fun k : Fin h => π.symm k ∈ S := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply]
    change (Equiv.swap r₁ r₂).symm (π.symm k) ∈ S ↔ π.symm k ∈ S
    rw [Equiv.symm_swap]
    exact hτ_mem (π.symm k)
  unfold pickFromPerm
  change (if hne : (Finset.univ.filter fun k : Fin h => (π * τ).symm k ∈ S).Nonempty then
      some ((π * τ).symm ((Finset.univ.filter fun k : Fin h => (π * τ).symm k ∈ S).min' hne))
    else none) = _
  simp only [hfilt]
  split_ifs with hne
  · simp only [Option.map_some, Equiv.Perm.mul_def, Equiv.symm_trans_apply, τ, Equiv.symm_swap]
  · simp

/-- Exact uniformity of `pickFromPerm`: under uniform `π : Equiv.Perm (Fin h)`,
every `r ∈ S` is chosen with exact probability `1 / S.card`. -/
theorem uniform_pickFromPerm_probOf {h : ℕ} (S : Finset (Fin h)) {r : Fin h} (hr : r ∈ S) :
    (FinDist.uniform (Equiv.Perm (Fin h))).probOf {π | pickFromPerm π S = some r} =
      1 / (S.card : ℝ) := by
  classical
  have hsame : ∀ r' ∈ S,
      (FinDist.uniform (Equiv.Perm (Fin h))).probOf {π | pickFromPerm π S = some r'} =
      (FinDist.uniform (Equiv.Perm (Fin h))).probOf {π | pickFromPerm π S = some r} := by
    intro r' hr'
    let τ := Equiv.swap r r'
    let e : Equiv.Perm (Fin h) ≃ Equiv.Perm (Fin h) := Equiv.mulRight τ
    have hcard :
        (Finset.univ.filter fun π : Equiv.Perm (Fin h) => pickFromPerm π S = some r').card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin h) => pickFromPerm π S = some r).card := by
      refine Finset.card_bij (fun π _ => π * τ) ?_ ?_ ?_
      · intro π hπ
        have h1 : pickFromPerm π S = some r' := (Finset.mem_filter.1 hπ).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [pickFromPerm_mul_swap π hr hr', h1]
        simp
      · intro π₁ _ π₂ _ h
        exact mul_right_cancel h
      · intro π hπ
        have h1 : pickFromPerm π S = some r := (Finset.mem_filter.1 hπ).2
        refine ⟨π * τ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [pickFromPerm_mul_swap π hr hr', h1]
          simp
        · simp [τ, mul_assoc]
    unfold FinDist.probOf FinDist.uniform
    simp only [Set.mem_ofPred_eq]
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, hcard]
  have hpart :
      ∑ r' ∈ S, (FinDist.uniform (Equiv.Perm (Fin h))).probOf {π | pickFromPerm π S = some r'} = 1 := by
    have hdisj : ∀ T : Finset (Fin h),
        (∑ r' ∈ T, (FinDist.uniform (Equiv.Perm (Fin h))).probOf {π | pickFromPerm π S = some r'}) =
          (FinDist.uniform (Equiv.Perm (Fin h))).probOf (⋃ r' ∈ T, {π | pickFromPerm π S = some r'}) := by
      intro T
      induction T using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.set_biUnion_insert,
          FinDist.probOf_union_eq_of_disjoint]
        · rw [ih]
        · rw [Set.disjoint_left]
          intro π hπ1 hπ2
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hπ1 hπ2
          rcases hπ2 with ⟨b, hb, hπb⟩
          rw [hπ1] at hπb
          injection hπb with hab
          exact ha (hab ▸ hb)
    rw [hdisj S]
    have huniv : (⋃ r' ∈ S, {π : Equiv.Perm (Fin h) | pickFromPerm π S = some r'}) = Set.univ := by
      ext π
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have his := (pickFromPerm_isSome_iff π S).2 ⟨r, hr⟩
      cases hopt : pickFromPerm π S with
      | none => simp [hopt] at his
      | some a => exact ⟨a, pickFromPerm_mem π hopt, rfl⟩
    rw [huniv, FinDist.probOf_univ]
  have hsum_const :
      ∑ r' ∈ S, (FinDist.uniform (Equiv.Perm (Fin h))).probOf {π | pickFromPerm π S = some r'} =
        (S.card : ℝ) *
          (FinDist.uniform (Equiv.Perm (Fin h))).probOf {π | pickFromPerm π S = some r} := by
    rw [Finset.sum_congr rfl hsame, Finset.sum_const, nsmul_eq_mul]
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 ⟨r, hr⟩)
  rw [hsum_const] at hpart
  rw [eq_div_iff hSpos.ne', mul_comm]
  exact hpart

/-! ### 3. Threshold Sets and Finite Product Probability Space for Lemma 5.2 -/

/-- Proposal threshold set `S_prop` containing `X / max(X, l_i)` for all `0 ≤ X ≤ h` and `i < J`. -/
def nibblePropThresholds (p : TCC4Params) (q : ℕ) : Finset ℝ := by
  classical
  exact ((Finset.range (nibbleJ p)) ×ˢ (Finset.range (nibbleH q + 1))).image fun ix =>
    (ix.2 : ℝ) / max (ix.2 : ℝ) (nibbleL p q ix.1)

lemma propThreshold_mem {p : TCC4Params} {q : ℕ} {i X : ℕ}
    (hi : i < nibbleJ p) (hX : X ≤ nibbleH q) :
    (X : ℝ) / max (X : ℝ) (nibbleL p q i) ∈ nibblePropThresholds p q := by
  classical
  unfold nibblePropThresholds
  refine Finset.mem_image.2 ⟨(i, X), ?_, rfl⟩
  exact Finset.mem_product.2 ⟨Finset.mem_range.2 hi, Finset.mem_range.2 (Nat.lt_succ_of_le hX)⟩

/-- Finite factor set `F_i = {1 - 1 / max(r, l_i) | 0 ≤ r ≤ h}` for thinning probability `P`. -/
def nibbleThinFactors (p : TCC4Params) (q : ℕ) (i : ℕ) : Finset ℝ := by
  classical
  exact (Finset.range (nibbleH q + 1)).image fun r : ℕ =>
    (1 : ℝ) - 1 / max (r : ℝ) (nibbleL p q i)

/-- Finite set of all products of up to `k` elements of `nibbleThinFactors p q i`. -/
def nibbleThinProds (p : TCC4Params) (q : ℕ) (i : ℕ) : ℕ → Finset ℝ
  | 0 => {1}
  | k + 1 => by
      classical
      let prev := nibbleThinProds p q i k
      exact prev ∪ (prev ×ˢ nibbleThinFactors p q i).image fun ab => ab.1 * ab.2

lemma prod_mem_nibbleThinProds {p : TCC4Params} {q : ℕ} {i : ℕ} {V : Type*} [DecidableEq V]
    {A : Finset V} {X : V → ℕ} (hX : ∀ u ∈ A, X u ≤ nibbleH q) :
    ∀ k : ℕ, A.card ≤ k →
      (∏ u ∈ A, ((1 : ℝ) - 1 / max (X u : ℝ) (nibbleL p q i))) ∈ nibbleThinProds p q i k := by
  classical
  intro k
  induction k generalizing A with
  | zero =>
    intro hcard
    have hA : A = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
    subst hA
    simp [nibbleThinProds]
  | succ k ih =>
    intro hcard
    rcases A.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp only [Finset.prod_empty]
      have h0 := ih (A := ∅) (fun _ h => absurd h (Finset.notMem_empty _)) (Nat.zero_le k)
      exact Finset.mem_union_left _ h0
    · have hcard' : (A.erase u).card ≤ k := by
        have := Finset.card_erase_add_one hu
        omega
      have hprev := ih (A := A.erase u) (fun w hw => hX w (Finset.mem_of_mem_erase hw)) hcard'
      have hfac : (1 : ℝ) - 1 / max (X u : ℝ) (nibbleL p q i) ∈ nibbleThinFactors p q i := by
        unfold nibbleThinFactors
        exact Finset.mem_image.2 ⟨X u, Finset.mem_range.2 (Nat.lt_succ_of_le (hX u hu)), rfl⟩
      rw [← Finset.mul_prod_erase A _ hu, mul_comm]
      exact Finset.mem_union_right _
        (Finset.mem_image.2 ⟨(_, _), Finset.mem_product.2 ⟨hprev, hfac⟩, rfl⟩)

/-- Finite thinning threshold set `S_thin(p, q, D)` containing `min 1 (s_i / P)` for all
possible escape products `P` of up to `D` neighbors. -/
def nibbleThinThresholds (p : TCC4Params) (q D : ℕ) : Finset ℝ := by
  classical
  exact (Finset.range (nibbleJ p)).biUnion fun i =>
    (nibbleThinProds p q i D).image fun P => min 1 (nibbleS p q i / P)

lemma thinThreshold_mem {p : TCC4Params} {q D i : ℕ} {V : Type*} [DecidableEq V]
    (hi : i < nibbleJ p) {A : Finset V} (hA : A.card ≤ D)
    {X : V → ℕ} (hX : ∀ u ∈ A, X u ≤ nibbleH q) :
    min 1 (nibbleS p q i / ∏ u ∈ A, ((1 : ℝ) - 1 / max (X u : ℝ) (nibbleL p q i))) ∈
      nibbleThinThresholds p q D := by
  classical
  unfold nibbleThinThresholds
  refine Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, ?_⟩
  exact Finset.mem_image.2 ⟨_, prod_mem_nibbleThinProds hX D hA, rfl⟩

/-- `r`-step reachability in a relation `R` on a finite type `V`. -/
def RelBall {V : Type*} [Fintype V] [DecidableEq V] (R : V → V → Prop) : ℕ → V → Finset V
  | 0, v => {v}
  | r + 1, v => by
      classical
      let prev := RelBall R r v
      exact prev ∪ prev.biUnion fun u => Finset.univ.filter (fun w => R u w)

lemma mem_relBall_self {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (r : ℕ) (v : V) :
    v ∈ RelBall R r v := by
  induction r with
  | zero => simp [RelBall]
  | succ k ih => exact Finset.mem_union_left _ ih

lemma relBall_mono {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (v : V) :
    RelBall R r₁ v ⊆ RelBall R r₂ v := by
  induction r₂ with
  | zero =>
    have : r₁ = 0 := Nat.le_zero.1 h
    subst this; exact Finset.Subset.rfl
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact Finset.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.1 hlt)).trans Finset.subset_union_left

lemma relBall_step {V : Type*} [Fintype V] [DecidableEq V]
    {R : V → V → Prop} {r : ℕ} {v u w : V}
    (hu : u ∈ RelBall R r v) (huw : R u w) : w ∈ RelBall R (r + 1) v := by
  classical
  unfold RelBall
  exact Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨Finset.mem_univ _, huw⟩⟩)

lemma relBall_trans {V : Type*} [Fintype V] [DecidableEq V]
    {R : V → V → Prop} {r₁ r₂ : ℕ} {v u w : V}
    (hu : u ∈ RelBall R r₁ v) (hw : w ∈ RelBall R r₂ u) :
    w ∈ RelBall R (r₁ + r₂) v := by
  induction r₂ generalizing w with
  | zero =>
    have hwu : w = u := Finset.mem_singleton.1 hw
    subst hwu; simpa using hu
  | succ k ih =>
    classical
    unfold RelBall at hw
    rcases Finset.mem_union.1 hw with h1 | h2
    · exact relBall_mono R (Nat.le_succ _) v (ih h1)
    · rcases Finset.mem_biUnion.1 h2 with ⟨x, hx, hxw⟩
      have hRxw : R x w := (Finset.mem_filter.1 hxw).2
      rw [← Nat.add_assoc]
      exact relBall_step (ih hx) hRxw

lemma relBall_symm {V : Type*} [Fintype V] [DecidableEq V]
    {R : V → V → Prop} (hsym : ∀ u v, R u v → R v u) (r : ℕ) {u v : V} :
    v ∈ RelBall R r u → u ∈ RelBall R r v := by
  induction r generalizing v with
  | zero =>
    intro h
    have heq : v = u := Finset.mem_singleton.1 h
    subst heq; exact mem_relBall_self R 0 v
  | succ k ih =>
    intro h
    classical
    unfold RelBall at h
    rcases Finset.mem_union.1 h with h1 | h2
    · exact relBall_mono R (Nat.le_succ k) v (ih h1)
    · rcases Finset.mem_biUnion.1 h2 with ⟨x, hx, hxv⟩
      have hRxv : R x v := (Finset.mem_filter.1 hxv).2
      have hvx : x ∈ RelBall R 1 v := relBall_step (mem_relBall_self R 0 v) (hsym x v hRxv)
      have hxu : u ∈ RelBall R k x := ih hx
      have h := relBall_trans hvx hxu
      rwa [Nat.add_comm] at h

/-- An instance of the frozen-list coloring problem (Lemma 5.2). -/
structure FrozenListData (p : TCC4Params) (q D L : ℕ) where
  V : Type
  fintypeV : Fintype V
  decEqV : DecidableEq V
  G₀ : SimpleGraph V
  decAdj : DecidableRel G₀.Adj
  Q : Type
  fintypeQ : Fintype Q
  linOrderQ : LinearOrder Q
  lists : V → Finset Q
  hdeg : ∀ v : V, (Finset.univ.filter fun u : V => G₀.Adj v u).card ≤ D
  hL_card : ∀ v : V, (lists v).card = L
  hcol_deg : ∀ v : V, ∀ c ∈ lists v,
    (Finset.univ.filter fun u : V => G₀.Adj v u ∧ c ∈ lists u).card ≤ L
  hh_le_L : nibbleH q ≤ L
  hlargeQ : NibbleLargeQ p q

attribute [instance] FrozenListData.fintypeV FrozenListData.decEqV
  FrozenListData.decAdj FrozenListData.fintypeQ FrozenListData.linOrderQ

namespace FrozenListData

variable {p : TCC4Params} {q D L : ℕ} (dat : FrozenListData p q D L)

/-- Type of `h`-element menu subsets of `dat.lists v`. -/
abbrev MenuType (v : dat.V) : Type :=
  {M : Finset dat.Q // M ⊆ dat.lists v ∧ M.card = nibbleH q}

instance instNonemptyMenuType (v : dat.V) : Nonempty (dat.MenuType v) := by
  have hle : nibbleH q ≤ (dat.lists v).card := by rw [dat.hL_card v]; exact dat.hh_le_L
  obtain ⟨M, hMsub, hMcard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨⟨M, hMsub, hMcard⟩⟩

/-- Layout component of a vertex's random input: `(menu, time)`. -/
abbrev LayoutInput (v : dat.V) : Type :=
  dat.MenuType v × Fin (nibbleT p)

/-- Online coin component of a vertex's random input: `(propPerm, propCoin, thinCoin)`. -/
abbrev OnlineInput : Type :=
  Equiv.Perm (Fin (nibbleH q)) ×
  Fin (thresholdBins (nibblePropThresholds p q)) ×
  (Fin (nibbleJ p) → Fin (nibbleH q) → Fin (thresholdBins (nibbleThinThresholds p q D)))

/-- Full independent random input at vertex `v : dat.V`. -/
abbrev VInput (v : dat.V) : Type :=
  dat.LayoutInput v × OnlineInput (p := p) (q := q) (D := D)

/-- Independent distribution of the layout input `(menu, time)` at vertex `v`. -/
def layoutDist (v : dat.V) : FinDist (dat.LayoutInput v) :=
  haveI : Nonempty (Fin (nibbleT p)) := ⟨⟨0, nibbleT_pos p⟩⟩
  (FinDist.uniform (dat.MenuType v)).prod (FinDist.uniform (Fin (nibbleT p)))

/-- Independent distribution of the online coins `(propPerm, propCoin, thinCoin)`. -/
def onlineDist : FinDist (OnlineInput (p := p) (q := q) (D := D)) :=
  (FinDist.uniform (Equiv.Perm (Fin (nibbleH q)))).prod
    ((thresholdDist (nibblePropThresholds p q)).prod
      (prodDist fun _ : Fin (nibbleJ p) =>
        prodDist fun _ : Fin (nibbleH q) =>
          thresholdDist (nibbleThinThresholds p q D)))

/-- Per-vertex independent distribution on `VInput v`. -/
def vertexDist (v : dat.V) : FinDist (dat.VInput v) :=
  (dat.layoutDist v).prod (onlineDist (p := p) (q := q) (D := D))

/-- Full product distribution on `∀ v : dat.V, dat.VInput v`. -/
def nibbleDist : FinDist (∀ v : dat.V, dat.VInput v) :=
  prodDist dat.vertexDist

/-- Accessors for a global outcome `ω : ∀ v, dat.VInput v`. -/
def menuOf (ω : ∀ v, dat.VInput v) (v : dat.V) : Finset dat.Q := (ω v).1.1.1
def timeOf (ω : ∀ v, dat.VInput v) (v : dat.V) : Fin (nibbleT p) := (ω v).1.2
def permOf (ω : ∀ v, dat.VInput v) (v : dat.V) : Equiv.Perm (Fin (nibbleH q)) := (ω v).2.1
def propCoinOf (ω : ∀ v, dat.VInput v) (v : dat.V) :
    Fin (thresholdBins (nibblePropThresholds p q)) := (ω v).2.2.1
def thinCoinOf (ω : ∀ v, dat.VInput v) (v : dat.V) (i : Fin (nibbleJ p)) (r : Fin (nibbleH q)) :
    Fin (thresholdBins (nibbleThinThresholds p q D)) := (ω v).2.2.2 i r

/-- The `r`-th color in `v`'s sorted sampled menu. -/
def menuColor (ω : ∀ v, dat.VInput v) (v : dat.V) (r : Fin (nibbleH q)) : dat.Q :=
  ((ω v).1.1.1.orderEmbOfFin (ω v).1.1.2.2) r

lemma menuColor_mem (ω : ∀ v, dat.VInput v) (v : dat.V) (r : Fin (nibbleH q)) :
    dat.menuColor ω v r ∈ dat.menuOf ω v :=
  Finset.orderEmbOfFin_mem (ω v).1.1.1 (ω v).1.1.2.2 r

lemma menuColor_injective (ω : ∀ v, dat.VInput v) (v : dat.V) :
    Function.Injective (dat.menuColor ω v) :=
  ((ω v).1.1.1.orderEmbOfFin (ω v).1.1.2.2).injective

lemma mem_menuOf_iff (ω : ∀ v, dat.VInput v) (v : dat.V) (c : dat.Q) :
    c ∈ dat.menuOf ω v ↔ ∃ r : Fin (nibbleH q), dat.menuColor ω v r = c := by
  have hrange := Finset.range_orderEmbOfFin (ω v).1.1.1 (ω v).1.1.2.2
  constructor
  · intro hc
    have hmem : c ∈ Set.range ((ω v).1.1.1.orderEmbOfFin (ω v).1.1.2.2) := by
      rw [hrange]; exact Finset.mem_coe.2 hc
    exact hmem
  · rintro ⟨r, rfl⟩
    exact dat.menuColor_mem ω v r

/-! ### 4. Parameterized Nibble Evolution (Full & Vertex-Deleted) -/

open Classical in
/-- Proposal of vertex `u` at interval `i < J` given current live set `liveU : Finset Q`
(returns `none` if `u` is inactive, `timeOf u ≠ i`, `liveU = ∅`, or `propCoin` rejects). -/
def propFromLive (active : dat.V → Bool) (ω : ∀ v, dat.VInput v) (i : Fin (nibbleJ p))
    (u : dat.V) (liveU : Finset dat.Q) : Option dat.Q :=
  if active u = true ∧ (dat.timeOf ω u).1 = i.1 then
    let liveIdx : Finset (Fin (nibbleH q)) :=
      Finset.univ.filter fun r => dat.menuColor ω u r ∈ liveU
    match pickFromPerm (dat.permOf ω u) liveIdx with
    | none => none
    | some r =>
        let X : ℕ := liveIdx.card
        if dat.propCoinOf ω u ∈
            thresholdEvent (nibblePropThresholds p q) ((X : ℝ) / max (X : ℝ) (nibbleL p q i.1))
        then some (dat.menuColor ω u r)
        else none
  else none

open Classical in
/-- Conditional escape probability `P(v, c, i)` computed from the active live sets at interval `i`. -/
def escapeProbFromLive (active : dat.V → Bool) (ω : ∀ v, dat.VInput v) (i : Fin (nibbleJ p))
    (liveAt : dat.V → Finset dat.Q) (v : dat.V) (c : dat.Q) : ℝ :=
  ∏ u ∈ Finset.univ.filter (fun u : dat.V =>
      active u = true ∧ dat.G₀.Adj v u ∧ (dat.timeOf ω u).1 = i.1 ∧ c ∈ liveAt u),
    ((1 : ℝ) - 1 / max ((liveAt u).card : ℝ) (nibbleL p q i.1))

open Classical in
/-- Recursive live sets `liveSetGen active ω i v` at the start of interval `i` (`0 ≤ i ≤ J`). -/
def liveSetGen (active : dat.V → Bool) (ω : ∀ v, dat.VInput v) : ℕ → dat.V → Finset dat.Q
  | 0 => fun v => if active v = true then dat.menuOf ω v else ∅
  | i + 1 => fun v =>
      let prev := liveSetGen active ω i
      if hi : i < nibbleJ p then
        if active v = true ∧ i < (dat.timeOf ω v).1 then
          (prev v).filter fun c =>
            (∀ u : dat.V, dat.G₀.Adj v u →
              dat.propFromLive active ω ⟨i, hi⟩ u (prev u) ≠ some c) ∧
            (∀ r : Fin (nibbleH q), dat.menuColor ω v r = c →
              dat.thinCoinOf ω v ⟨i, hi⟩ r ∈
                thresholdEvent (nibbleThinThresholds p q D)
                  (min 1 (nibbleS p q i / dat.escapeProbFromLive active ω ⟨i, hi⟩ prev v c)))
        else prev v
      else prev v

/-- Proposal at interval `i : Fin J` in the `active`-masked nibble. -/
def propChoiceGen (active : dat.V → Bool) (ω : ∀ v, dat.VInput v) (i : Fin (nibbleJ p))
    (u : dat.V) : Option dat.Q :=
  dat.propFromLive active ω i u (dat.liveSetGen active ω i.1 u)

open Classical in
/-- Final provisional coloring `nibbleColorGen active ω v` after same-interval collision erasure. -/
def nibbleColorGen (active : dat.V → Bool) (ω : ∀ v, dat.VInput v) (v : dat.V) : Option dat.Q :=
  if h : active v = true ∧ (dat.timeOf ω v).1 < nibbleJ p then
    let iFin : Fin (nibbleJ p) := ⟨(dat.timeOf ω v).1, h.2⟩
    match dat.propChoiceGen active ω iFin v with
    | none => none
    | some c =>
        if ∀ u : dat.V, dat.G₀.Adj v u → dat.propChoiceGen active ω iFin u ≠ some c
        then some c
        else none
  else none

/-- Full (unmasked) live sets, proposals, and provisional coloring. -/
def liveSet (ω : ∀ v, dat.VInput v) (i : ℕ) (v : dat.V) : Finset dat.Q :=
  dat.liveSetGen (fun _ => true) ω i v

def propChoice (ω : ∀ v, dat.VInput v) (i : Fin (nibbleJ p)) (u : dat.V) : Option dat.Q :=
  dat.propChoiceGen (fun _ => true) ω i u

def nibbleColor (ω : ∀ v, dat.VInput v) (v : dat.V) : Option dat.Q :=
  dat.nibbleColorGen (fun _ => true) ω v

/-- Vertex-deleted nibble (coordinate `w` completely removed: independent of `ω w`!). -/
def nibbleColorDel (w : dat.V) (ω : ∀ v, dat.VInput v) (v : dat.V) : Option dat.Q :=
  dat.nibbleColorGen (fun u => decide (u ≠ w)) ω v

/-! ### 5. Basic Deterministic Invariants: Monotonicity, Membership, Properness -/

def menuColorOfInput (v : dat.V) (x : dat.VInput v) (r : Fin (nibbleH q)) : dat.Q :=
  (x.1.1.1.orderEmbOfFin x.1.1.2.2) r

lemma menuColor_eq_of_input_eq {ω₁ ω₂ : ∀ v, dat.VInput v} {v : dat.V}
    (h : ω₁ v = ω₂ v) (r : Fin (nibbleH q)) :
    dat.menuColor ω₁ v r = dat.menuColor ω₂ v r :=
  congrArg (fun x => dat.menuColorOfInput v x r) h

lemma propFromLive_congr_active {act₁ act₂ : dat.V → Bool} {ω₁ ω₂ : ∀ v, dat.VInput v}
    {i : Fin (nibbleJ p)} {u : dat.V} {live₁ live₂ : Finset dat.Q}
    (ha : act₁ u = act₂ u) (hu : ω₁ u = ω₂ u) (hl : live₁ = live₂) :
    dat.propFromLive act₁ ω₁ i u live₁ = dat.propFromLive act₂ ω₂ i u live₂ := by
  classical
  subst hl
  unfold propFromLive
  have ht : dat.timeOf ω₁ u = dat.timeOf ω₂ u := congrArg (fun x => x.1.2) hu
  have hp : dat.permOf ω₁ u = dat.permOf ω₂ u := congrArg (fun x => x.2.1) hu
  have hc : dat.propCoinOf ω₁ u = dat.propCoinOf ω₂ u := congrArg (fun x => x.2.2.1) hu
  have hm : ∀ r, dat.menuColor ω₁ u r = dat.menuColor ω₂ u r := dat.menuColor_eq_of_input_eq hu
  simp only [ha, ht, hp, hc, hm]

lemma propFromLive_congr {active : dat.V → Bool} {ω₁ ω₂ : ∀ v, dat.VInput v}
    {i : Fin (nibbleJ p)} {u : dat.V} {live₁ live₂ : Finset dat.Q}
    (hu : ω₁ u = ω₂ u) (hl : live₁ = live₂) :
    dat.propFromLive active ω₁ i u live₁ = dat.propFromLive active ω₂ i u live₂ :=
  dat.propFromLive_congr_active rfl hu hl

lemma liveSetGen_zero (active : dat.V → Bool) (ω : ∀ v, dat.VInput v) (v : dat.V) :
    dat.liveSetGen active ω 0 v = if active v = true then dat.menuOf ω v else ∅ := rfl

open Classical in
lemma liveSetGen_succ (active : dat.V → Bool) (ω : ∀ v, dat.VInput v) (i : ℕ) (v : dat.V) :
    dat.liveSetGen active ω (i + 1) v =
      if hi : i < nibbleJ p then
        if active v = true ∧ i < (dat.timeOf ω v).1 then
          (dat.liveSetGen active ω i v).filter fun c =>
            (∀ u : dat.V, dat.G₀.Adj v u →
              dat.propFromLive active ω ⟨i, hi⟩ u (dat.liveSetGen active ω i u) ≠ some c) ∧
            (∀ r : Fin (nibbleH q), dat.menuColor ω v r = c →
              dat.thinCoinOf ω v ⟨i, hi⟩ r ∈
                thresholdEvent (nibbleThinThresholds p q D)
                  (min 1 (nibbleS p q i / dat.escapeProbFromLive active ω ⟨i, hi⟩ (dat.liveSetGen active ω i) v c)))
        else dat.liveSetGen active ω i v
      else dat.liveSetGen active ω i v := rfl

lemma liveSetGen_subset_succ (active : dat.V → Bool) (ω : ∀ v, dat.VInput v) (i : ℕ) (v : dat.V) :
    dat.liveSetGen active ω (i + 1) v ⊆ dat.liveSetGen active ω i v := by
  classical
  rw [dat.liveSetGen_succ]
  split_ifs
  · exact Finset.filter_subset _ _
  · exact Finset.Subset.rfl
  · exact Finset.Subset.rfl

lemma liveSetGen_subset_of_le (active : dat.V → Bool) (ω : ∀ v, dat.VInput v) {i j : ℕ}
    (hij : i ≤ j) (v : dat.V) :
    dat.liveSetGen active ω j v ⊆ dat.liveSetGen active ω i v := by
  induction j with
  | zero =>
    have hi : i = 0 := Nat.le_zero.1 hij
    subst hi; exact Finset.Subset.rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact Finset.Subset.rfl
    · exact (dat.liveSetGen_subset_succ active ω k v).trans (ih (Nat.lt_succ_iff.1 hlt))

lemma liveSetGen_subset_menu (active : dat.V → Bool) (ω : ∀ v, dat.VInput v) (i : ℕ) (v : dat.V) :
    dat.liveSetGen active ω i v ⊆ dat.menuOf ω v := by
  refine (dat.liveSetGen_subset_of_le active ω (Nat.zero_le i) v).trans ?_
  rw [dat.liveSetGen_zero]
  split_ifs
  · exact Finset.Subset.rfl
  · exact Finset.empty_subset _

lemma liveSetGen_card_le_h (active : dat.V → Bool) (ω : ∀ v, dat.VInput v) (i : ℕ) (v : dat.V) :
    (dat.liveSetGen active ω i v).card ≤ nibbleH q := by
  calc
    (dat.liveSetGen active ω i v).card ≤ (dat.menuOf ω v).card :=
      Finset.card_le_card (dat.liveSetGen_subset_menu active ω i v)
    _ = nibbleH q := (ω v).1.1.2.2

lemma propFromLive_mem {active : dat.V → Bool} {ω : ∀ v, dat.VInput v} {i : Fin (nibbleJ p)}
    {u : dat.V} {liveU : Finset dat.Q} {c : dat.Q}
    (h : dat.propFromLive active ω i u liveU = some c) :
    active u = true ∧ (dat.timeOf ω u).1 = i.1 ∧ c ∈ liveU ∧ c ∈ dat.menuOf ω u := by
  classical
  unfold propFromLive at h
  split_ifs at h with hact
  cases hpick : pickFromPerm (dat.permOf ω u) (Finset.univ.filter fun r => dat.menuColor ω u r ∈ liveU) with
  | none => simp [hpick] at h
  | some r =>
    simp only [hpick] at h
    split_ifs at h with hcoin
    injection h with hc
    rw [← hc]
    have hr := pickFromPerm_mem (dat.permOf ω u) hpick
    exact ⟨hact.1, hact.2, (Finset.mem_filter.1 hr).2, dat.menuColor_mem ω u r⟩

lemma nibbleColorGen_mem {active : dat.V → Bool} {ω : ∀ v, dat.VInput v} {v : dat.V} {c : dat.Q}
    (h : dat.nibbleColorGen active ω v = some c) :
    c ∈ dat.menuOf ω v ∧ c ∈ dat.lists v := by
  classical
  unfold nibbleColorGen at h
  split_ifs at h with hact
  cases hp : dat.propChoiceGen active ω ⟨(dat.timeOf ω v).1, hact.2⟩ v with
  | none => simp [hp] at h
  | some c' =>
    simp only [hp] at h
    split_ifs at h with hcoll
    injection h with hcc
    subst hcc
    have hmem := (dat.propFromLive_mem hp).2.2.2
    exact ⟨hmem, (ω v).1.1.2.1 hmem⟩

/-- **Deterministic properness** of `nibbleColorGen` (and hence `nibbleColor` and `nibbleColorDel`). -/
theorem nibbleColorGen_proper (active : dat.V → Bool) (ω : ∀ v, dat.VInput v)
    {u v : dat.V} (huv : dat.G₀.Adj u v) {c : dat.Q}
    (hu : dat.nibbleColorGen active ω u = some c) :
    dat.nibbleColorGen active ω v ≠ some c := by
  classical
  intro hv
  unfold nibbleColorGen at hu hv
  split_ifs at hu with hact_u
  split_ifs at hv with hact_v
  cases hpu : dat.propChoiceGen active ω ⟨(dat.timeOf ω u).1, hact_u.2⟩ u with
  | none => simp [hpu] at hu
  | some cu =>
    cases hpv : dat.propChoiceGen active ω ⟨(dat.timeOf ω v).1, hact_v.2⟩ v with
    | none => simp [hpv] at hv
    | some cv =>
      simp only [hpu] at hu
      simp only [hpv] at hv
      split_ifs at hu with hcol_u
      split_ifs at hv with hcol_v
      injection hu with hcu
      injection hv with hcv
      rw [hcu] at hpu hcol_u
      rw [hcv] at hpv hcol_v
      rcases lt_trichotomy (dat.timeOf ω u).1 (dat.timeOf ω v).1 with hlt | heq | hgt
      · have hcv_live : c ∈ dat.liveSetGen active ω (dat.timeOf ω v).1 v :=
          (dat.propFromLive_mem hpv).2.2.1
        have hcv_next : c ∈ dat.liveSetGen active ω ((dat.timeOf ω u).1 + 1) v :=
          dat.liveSetGen_subset_of_le active ω hlt v hcv_live
        rw [dat.liveSetGen_succ] at hcv_next
        have hhi : (dat.timeOf ω u).1 < nibbleJ p := hact_u.2
        simp only [dite_eq_left, hhi, hact_v.1, hlt, and_self, ite_true,
          Finset.mem_filter] at hcv_next
        exact hcv_next.2.1 u huv.symm hpu
      · have hfin : (⟨(dat.timeOf ω u).1, hact_u.2⟩ : Fin (nibbleJ p)) =
            ⟨(dat.timeOf ω v).1, hact_v.2⟩ := Fin.ext heq
        rw [hfin] at hcol_u
        exact hcol_u v huv hpv
      · have hcu_live : c ∈ dat.liveSetGen active ω (dat.timeOf ω u).1 u :=
          (dat.propFromLive_mem hpu).2.2.1
        have hcu_next : c ∈ dat.liveSetGen active ω ((dat.timeOf ω v).1 + 1) u :=
          dat.liveSetGen_subset_of_le active ω hgt u hcu_live
        rw [dat.liveSetGen_succ] at hcu_next
        have hhi : (dat.timeOf ω v).1 < nibbleJ p := hact_v.2
        simp only [dite_eq_left, hhi, hact_u.1, hgt, and_self, ite_true,
          Finset.mem_filter] at hcu_next
        exact hcu_next.2.1 v huv hpv

/-! ### 6. Graph-Ball Locality & Sampled-Graph Deletion Locality -/

/-- Sampled-graph adjacency: `G₀`-adjacent vertices whose sampled menus intersect! -/
def sampAdj (ω : ∀ v, dat.VInput v) (u v : dat.V) : Prop :=
  dat.G₀.Adj u v ∧ ¬ Disjoint (dat.menuOf ω u) (dat.menuOf ω v)

lemma sampAdj_symm (ω : ∀ v, dat.VInput v) (u v : dat.V) (h : dat.sampAdj ω u v) :
    dat.sampAdj ω v u :=
  ⟨h.1.symm, fun hd => h.2 hd.symm⟩

/-- Deterministic `G₀`-ball locality of `liveSetGen`: `liveSetGen active ω i v` depends only
on coordinates in `RelBall dat.G₀.Adj i v`. -/
lemma liveSetGen_dependsOn_ball (active : dat.V → Bool) :
    ∀ (i : ℕ) (v : dat.V),
      ProbTools.DependsOn (fun ω => dat.liveSetGen active ω i v) (RelBall dat.G₀.Adj i v)
  | 0, v => fun ω₁ ω₂ h => by
      dsimp only
      have hv : ω₁ v = ω₂ v := h v (mem_relBall_self _ 0 v)
      rw [dat.liveSetGen_zero, dat.liveSetGen_zero]
      have hm : dat.menuOf ω₁ v = dat.menuOf ω₂ v := congrArg (fun x => x.1.1.1) hv
      split_ifs <;> simp [hm]
  | i + 1, v => fun ω₁ ω₂ h => by
      classical
      dsimp only
      have hih_v : dat.liveSetGen active ω₁ i v = dat.liveSetGen active ω₂ i v :=
        liveSetGen_dependsOn_ball active i v ω₁ ω₂ fun u hu =>
          h u (relBall_mono dat.G₀.Adj (Nat.le_succ i) v hu)
      have hv : ω₁ v = ω₂ v := h v (mem_relBall_self _ (i + 1) v)
      have hih_nb : ∀ u : dat.V, dat.G₀.Adj v u →
          ω₁ u = ω₂ u ∧ dat.liveSetGen active ω₁ i u = dat.liveSetGen active ω₂ i u := by
        intro u huv
        refine ⟨h u (relBall_step (mem_relBall_self _ i v) huv), ?_⟩
        refine liveSetGen_dependsOn_ball active i u ω₁ ω₂ fun x hx => ?_
        have hstep : x ∈ RelBall dat.G₀.Adj (1 + i) v :=
          relBall_trans (relBall_step (mem_relBall_self _ 0 v) huv) hx
        rw [Nat.add_comm] at hstep
        exact h x hstep
      rw [dat.liveSetGen_succ, dat.liveSetGen_succ]
      by_cases hi : i < nibbleJ p
      · simp only [dite_eq_left, hi]
        have htv : dat.timeOf ω₁ v = dat.timeOf ω₂ v := congrArg (fun x => x.1.2) hv
        simp only [htv]
        split_ifs with hact
        · rw [hih_v]
          refine Finset.filter_congr fun c _ => ?_
          have hprop : ∀ u : dat.V, dat.G₀.Adj v u →
              dat.propFromLive active ω₁ ⟨i, hi⟩ u (dat.liveSetGen active ω₁ i u) =
              dat.propFromLive active ω₂ ⟨i, hi⟩ u (dat.liveSetGen active ω₂ i u) := by
            intro u huv
            obtain ⟨hu, hlu⟩ := hih_nb u huv
            exact dat.propFromLive_congr hu hlu
          have hesc : dat.escapeProbFromLive active ω₁ ⟨i, hi⟩ (dat.liveSetGen active ω₁ i) v c =
              dat.escapeProbFromLive active ω₂ ⟨i, hi⟩ (dat.liveSetGen active ω₂ i) v c := by
            unfold escapeProbFromLive
            have hfilt :
                (Finset.univ.filter fun u : dat.V =>
                  active u = true ∧ dat.G₀.Adj v u ∧ (dat.timeOf ω₁ u).1 = i ∧
                    c ∈ dat.liveSetGen active ω₁ i u) =
                (Finset.univ.filter fun u : dat.V =>
                  active u = true ∧ dat.G₀.Adj v u ∧ (dat.timeOf ω₂ u).1 = i ∧
                    c ∈ dat.liveSetGen active ω₂ i u) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases huv : dat.G₀.Adj v u
              · obtain ⟨hu, hlu⟩ := hih_nb u huv
                have htu : dat.timeOf ω₁ u = dat.timeOf ω₂ u := congrArg (fun x => x.1.2) hu
                simp only [huv, htu, hlu]
              · simp [huv]
            rw [hfilt]
            refine Finset.prod_congr rfl fun u hu => ?_
            have huv : dat.G₀.Adj v u := (Finset.mem_filter.1 hu).2.2.1
            rw [(hih_nb u huv).2]
          have hmc : ∀ r, dat.menuColor ω₁ v r = dat.menuColor ω₂ v r :=
            dat.menuColor_eq_of_input_eq hv
          have htc : ∀ r, dat.thinCoinOf ω₁ v ⟨i, hi⟩ r = dat.thinCoinOf ω₂ v ⟨i, hi⟩ r := fun r =>
            congrArg (fun x : dat.VInput v => x.2.2.2 ⟨i, hi⟩ r) hv
          constructor <;> rintro ⟨h1, h2⟩
          · refine ⟨fun u huv => by rw [← hprop u huv]; exact h1 u huv, fun r hr => ?_⟩
            rw [← hesc, ← htc r]
            exact h2 r (by rw [hmc r]; exact hr)
          · refine ⟨fun u huv => by rw [hprop u huv]; exact h1 u huv, fun r hr => ?_⟩
            rw [hesc, htc r]
            exact h2 r (by rw [← hmc r]; exact hr)
        · exact hih_v
      · simp only [hi, dite_false]
        exact hih_v

/-- `nibbleColorGen active ω v` depends ONLY on the deterministic `G₀`-ball of radius `J` around `v`. -/
theorem nibbleColorGen_dependsOn_ball (active : dat.V → Bool) (v : dat.V) :
    ProbTools.DependsOn (fun ω => dat.nibbleColorGen active ω v) (RelBall dat.G₀.Adj (nibbleJ p) v) := by
  classical
  intro ω₁ ω₂ h
  have hv : ω₁ v = ω₂ v := h v (mem_relBall_self _ _ v)
  have htv : dat.timeOf ω₁ v = dat.timeOf ω₂ v := congrArg (fun x => x.1.2) hv
  unfold nibbleColorGen
  simp only [htv]
  split_ifs with hact
  · have hlt : (dat.timeOf ω₂ v).1 < nibbleJ p := hact.2
    have hprop_v : dat.propChoiceGen active ω₁ ⟨(dat.timeOf ω₂ v).1, hlt⟩ v =
        dat.propChoiceGen active ω₂ ⟨(dat.timeOf ω₂ v).1, hlt⟩ v := by
      have hlv : dat.liveSetGen active ω₁ (dat.timeOf ω₂ v).1 v =
          dat.liveSetGen active ω₂ (dat.timeOf ω₂ v).1 v :=
        dat.liveSetGen_dependsOn_ball active _ v ω₁ ω₂ fun x hx =>
          h x (relBall_mono dat.G₀.Adj hlt.le v hx)
      exact dat.propFromLive_congr hv hlv
    have hprop_nb : ∀ u : dat.V, dat.G₀.Adj v u →
        dat.propChoiceGen active ω₁ ⟨(dat.timeOf ω₂ v).1, hlt⟩ u =
        dat.propChoiceGen active ω₂ ⟨(dat.timeOf ω₂ v).1, hlt⟩ u := by
      intro u huv
      have hu : ω₁ u = ω₂ u :=
        h u (relBall_mono dat.G₀.Adj (Nat.succ_le_of_lt (nibbleJ_pos p)) v
          (relBall_step (mem_relBall_self _ 0 v) huv))
      have hlu : dat.liveSetGen active ω₁ (dat.timeOf ω₂ v).1 u =
          dat.liveSetGen active ω₂ (dat.timeOf ω₂ v).1 u :=
        dat.liveSetGen_dependsOn_ball active _ u ω₁ ω₂ fun x hx => by
          have h1 : x ∈ RelBall dat.G₀.Adj (1 + (dat.timeOf ω₂ v).1) v :=
            relBall_trans (relBall_step (mem_relBall_self _ 0 v) huv) hx
          have hle : 1 + (dat.timeOf ω₂ v).1 ≤ nibbleJ p := by omega
          exact h x (relBall_mono dat.G₀.Adj hle v h1)
      exact dat.propFromLive_congr hu hlu
    rw [hprop_v]
    cases dat.propChoiceGen active ω₂ ⟨(dat.timeOf ω₂ v).1, hlt⟩ v with
    | none => rfl
    | some c =>
      have hiff :
          (∀ u : dat.V, dat.G₀.Adj v u → dat.propChoiceGen active ω₁ ⟨(dat.timeOf ω₂ v).1, hlt⟩ u ≠ some c) ↔
          (∀ u : dat.V, dat.G₀.Adj v u → dat.propChoiceGen active ω₂ ⟨(dat.timeOf ω₂ v).1, hlt⟩ u ≠ some c) := by
        constructor <;> intro ha u huv <;> [rw [← hprop_nb u huv]; rw [hprop_nb u huv]] <;> exact ha u huv
      simp [hiff]
  · rfl

/-- `nibbleColorDel w` is completely independent of coordinate `w`! -/
theorem nibbleColorDel_indep (w v : dat.V) (ω₁ ω₂ : ∀ u, dat.VInput u)
    (h : ∀ u, u ≠ w → ω₁ u = ω₂ u) :
    dat.nibbleColorDel w ω₁ v = dat.nibbleColorDel w ω₂ v := by
  classical
  let act : dat.V → Bool := fun u => decide (u ≠ w)
  have hlive : ∀ (i : ℕ) (u : dat.V),
      dat.liveSetGen act ω₁ i u = dat.liveSetGen act ω₂ i u := by
    intro i
    induction i with
    | zero =>
      intro u
      rw [dat.liveSetGen_zero, dat.liveSetGen_zero]
      by_cases huw : u = w
      · subst huw; simp [act]
      · have hm : dat.menuOf ω₁ u = dat.menuOf ω₂ u := congrArg (fun x => x.1.1.1) (h u huw)
        simp [act, huw, hm]
    | succ k ih =>
      intro u
      rw [dat.liveSetGen_succ, dat.liveSetGen_succ]
      by_cases hk : k < nibbleJ p
      · simp only [dite_eq_left, hk]
        by_cases huw : u = w
        · subst huw; simp only [act, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
            false_and, ite_false]; exact ih u
        · have hu := h u huw
          have htu : dat.timeOf ω₁ u = dat.timeOf ω₂ u := congrArg (fun x => x.1.2) hu
          simp only [act, huw, ne_eq, not_false_eq_true, decide_true, true_and, htu]
          split_ifs with hlt
          · rw [ih u]
            refine Finset.filter_congr fun c _ => ?_
            have hprop : ∀ x : dat.V,
                dat.propFromLive act ω₁ ⟨k, hk⟩ x (dat.liveSetGen act ω₁ k x) =
                dat.propFromLive act ω₂ ⟨k, hk⟩ x (dat.liveSetGen act ω₂ k x) := by
              intro x
              by_cases hxw : x = w
              · subst hxw; simp [propFromLive, act]
              · exact dat.propFromLive_congr (h x hxw) (ih x)
            have hesc :
                dat.escapeProbFromLive act ω₁ ⟨k, hk⟩ (dat.liveSetGen act ω₁ k) u c =
                dat.escapeProbFromLive act ω₂ ⟨k, hk⟩ (dat.liveSetGen act ω₂ k) u c := by
              unfold escapeProbFromLive
              have hfilt :
                  (Finset.univ.filter fun x : dat.V =>
                    act x = true ∧ dat.G₀.Adj u x ∧ (dat.timeOf ω₁ x).1 = k ∧
                      c ∈ dat.liveSetGen act ω₁ k x) =
                  (Finset.univ.filter fun x : dat.V =>
                    act x = true ∧ dat.G₀.Adj u x ∧ (dat.timeOf ω₂ x).1 = k ∧
                      c ∈ dat.liveSetGen act ω₂ k x) := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hxw : x = w
                · subst hxw; simp [act]
                · have htx : dat.timeOf ω₁ x = dat.timeOf ω₂ x := congrArg (fun y => y.1.2) (h x hxw)
                  simp only [htx, ih x]
              rw [hfilt]
              refine Finset.prod_congr rfl fun x _ => by rw [ih x]
            have hmc : ∀ r, dat.menuColor ω₁ u r = dat.menuColor ω₂ u r :=
              dat.menuColor_eq_of_input_eq hu
            have htc : ∀ r, dat.thinCoinOf ω₁ u ⟨k, hk⟩ r = dat.thinCoinOf ω₂ u ⟨k, hk⟩ r := fun r =>
              congrArg (fun x : dat.VInput u => x.2.2.2 ⟨k, hk⟩ r) hu
            constructor <;> rintro ⟨h1, h2⟩
            · refine ⟨fun x hux => by rw [← hprop x]; exact h1 x hux, fun r hr => ?_⟩
              rw [← hesc, ← htc r]; exact h2 r (by rw [hmc r]; exact hr)
            · refine ⟨fun x hux => by rw [hprop x]; exact h1 x hux, fun r hr => ?_⟩
              rw [hesc, htc r]; exact h2 r (by rw [← hmc r]; exact hr)
          · exact ih u
      · simp only [hk, dite_false]
        exact ih u
  have hprop_all : ∀ (i : Fin (nibbleJ p)) (x : dat.V),
      dat.propChoiceGen act ω₁ i x = dat.propChoiceGen act ω₂ i x := by
    intro i x
    by_cases hxw : x = w
    · subst hxw; simp [propChoiceGen, propFromLive, act]
    · exact dat.propFromLive_congr (h x hxw) (hlive i.1 x)
  unfold nibbleColorDel nibbleColorGen
  by_cases hvw : v = w
  · subst hvw; simp
  · have hv := h v hvw
    have htv : dat.timeOf ω₁ v = dat.timeOf ω₂ v := congrArg (fun x => x.1.2) hv
    simp only [hvw, ne_eq, not_false_eq_true, decide_true, true_and, htv]
    split_ifs with hlt
    · have hp_all := hprop_all ⟨(dat.timeOf ω₂ v).1, hlt⟩
      change (match dat.propChoiceGen act ω₁ ⟨(dat.timeOf ω₂ v).1, hlt⟩ v with
        | none => none
        | some c => if ∀ u : dat.V, dat.G₀.Adj v u → dat.propChoiceGen act ω₁ ⟨(dat.timeOf ω₂ v).1, hlt⟩ u ≠ some c
            then some c else none) =
        (match dat.propChoiceGen act ω₂ ⟨(dat.timeOf ω₂ v).1, hlt⟩ v with
        | none => none
        | some c => if ∀ u : dat.V, dat.G₀.Adj v u → dat.propChoiceGen act ω₂ ⟨(dat.timeOf ω₂ v).1, hlt⟩ u ≠ some c
            then some c else none)
      rw [hp_all v]
      cases dat.propChoiceGen act ω₂ ⟨(dat.timeOf ω₂ v).1, hlt⟩ v with
      | none => rfl
      | some c =>
        simp only [hp_all]
    · rfl

/-- **Sampled-graph deletion locality** (key to Lemma 3.1 / Efron–Stein!):
deleting vertex `w` leaves `liveSet ω i v` unchanged for every `v` outside the
sampled-intersection ball `RelBall (dat.sampAdj ω) i w`. -/
lemma liveSet_eq_del_outside_sampBall (w : dat.V) (ω : ∀ v, dat.VInput v) :
    ∀ (i : ℕ) (v : dat.V),
      v ∉ RelBall (dat.sampAdj ω) i w →
        dat.liveSet ω i v = dat.liveSetGen (fun u => decide (u ≠ w)) ω i v
  | 0, v => fun hnot => by
      have hvw : v ≠ w := by intro heq; subst heq; exact hnot (mem_relBall_self _ 0 v)
      unfold liveSet
      rw [dat.liveSetGen_zero, dat.liveSetGen_zero]
      simp [hvw]
  | i + 1, v => fun hnot => by
      classical
      have hvw : v ≠ w := by intro heq; subst heq; exact hnot (mem_relBall_self _ (i + 1) v)
      have hnot_i : v ∉ RelBall (dat.sampAdj ω) i w :=
        fun h => hnot (relBall_mono (dat.sampAdj ω) (Nat.le_succ i) w h)
      have hih_v := liveSet_eq_del_outside_sampBall w ω i v hnot_i
      have hih_samp : ∀ u : dat.V, dat.sampAdj ω v u →
          u ≠ w ∧ dat.liveSet ω i u = dat.liveSetGen (fun x => decide (x ≠ w)) ω i u := by
        intro u hvu
        have hu_not_i : u ∉ RelBall (dat.sampAdj ω) i w := by
          intro hu
          exact hnot (relBall_step hu (dat.sampAdj_symm ω v u hvu))
        have huw : u ≠ w := by intro heq; subst heq; exact hu_not_i (mem_relBall_self _ i u)
        exact ⟨huw, liveSet_eq_del_outside_sampBall w ω i u hu_not_i⟩
      unfold liveSet at hih_v ⊢
      rw [dat.liveSetGen_succ, dat.liveSetGen_succ]
      by_cases hi : i < nibbleJ p
      · simp only [dite_eq_left, hi, hvw, ne_eq, not_false_eq_true, decide_true, true_and]
        split_ifs with hlt
        · rw [hih_v]
          refine Finset.filter_congr fun c hc => ?_
          have hc_menu : c ∈ dat.menuOf ω v := dat.liveSetGen_subset_menu _ ω i v hc
          have hprop_eq : ∀ u : dat.V, dat.G₀.Adj v u →
              (dat.propFromLive (fun _ => true) ω ⟨i, hi⟩ u (dat.liveSetGen (fun _ => true) ω i u) ≠ some c ↔
               dat.propFromLive (fun x => decide (x ≠ w)) ω ⟨i, hi⟩ u
                 (dat.liveSetGen (fun x => decide (x ≠ w)) ω i u) ≠ some c) := by
            intro u huv
            by_cases hcu : c ∈ dat.menuOf ω u
            · have hsamp : dat.sampAdj ω v u :=
                ⟨huv, Finset.not_disjoint_iff.2 ⟨c, hc_menu, hcu⟩⟩
              obtain ⟨huw, hlu⟩ := hih_samp u hsamp
              have hpeq :
                  dat.propFromLive (fun _ => true) ω ⟨i, hi⟩ u (dat.liveSetGen (fun _ => true) ω i u) =
                  dat.propFromLive (fun x => decide (x ≠ w)) ω ⟨i, hi⟩ u
                    (dat.liveSetGen (fun x => decide (x ≠ w)) ω i u) := by
                unfold propFromLive
                simp only [huw, ne_eq, not_false_eq_true, decide_true]
                rw [show dat.liveSetGen (fun _ => true) ω i u =
                    dat.liveSetGen (fun x => decide (x ≠ w)) ω i u from hlu]
              rw [hpeq]
            · have h1 : dat.propFromLive (fun _ => true) ω ⟨i, hi⟩ u
                  (dat.liveSetGen (fun _ => true) ω i u) ≠ some c :=
                fun h => hcu (dat.propFromLive_mem h).2.2.2
              have h2 : dat.propFromLive (fun x => decide (x ≠ w)) ω ⟨i, hi⟩ u
                  (dat.liveSetGen (fun x => decide (x ≠ w)) ω i u) ≠ some c :=
                fun h => hcu (dat.propFromLive_mem h).2.2.2
              exact iff_of_true h1 h2
          have hesc_eq :
              dat.escapeProbFromLive (fun _ => true) ω ⟨i, hi⟩
                (dat.liveSetGen (fun _ => true) ω i) v c =
              dat.escapeProbFromLive (fun x => decide (x ≠ w)) ω ⟨i, hi⟩
                (dat.liveSetGen (fun x => decide (x ≠ w)) ω i) v c := by
            unfold escapeProbFromLive
            have hfilt :
                (Finset.univ.filter fun u : dat.V =>
                  true = true ∧ dat.G₀.Adj v u ∧ (dat.timeOf ω u).1 = i ∧
                    c ∈ dat.liveSetGen (fun _ => true) ω i u) =
                (Finset.univ.filter fun u : dat.V =>
                  decide (u ≠ w) = true ∧ dat.G₀.Adj v u ∧ (dat.timeOf ω u).1 = i ∧
                    c ∈ dat.liveSetGen (fun x => decide (x ≠ w)) ω i u) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hcu : c ∈ dat.menuOf ω u
              · by_cases huv : dat.G₀.Adj v u
                · have hsamp : dat.sampAdj ω v u :=
                    ⟨huv, Finset.not_disjoint_iff.2 ⟨c, hc_menu, hcu⟩⟩
                  obtain ⟨huw, hlu⟩ := hih_samp u hsamp
                  change (dat.G₀.Adj v u ∧ (dat.timeOf ω u).1 = i ∧ c ∈ dat.liveSet ω i u) ↔
                    (decide (u ≠ w) = true ∧ dat.G₀.Adj v u ∧ (dat.timeOf ω u).1 = i ∧
                      c ∈ dat.liveSetGen (fun x => decide (x ≠ w)) ω i u)
                  simp [huv, huw, hlu]
                · simp [huv]
              · have h1 : c ∉ dat.liveSetGen (fun _ => true) ω i u :=
                  fun h => hcu (dat.liveSetGen_subset_menu _ ω i u h)
                have h2 : c ∉ dat.liveSetGen (fun x => decide (x ≠ w)) ω i u :=
                  fun h => hcu (dat.liveSetGen_subset_menu _ ω i u h)
                simp only [h1, h2, and_false]
            rw [hfilt]
            refine Finset.prod_congr rfl fun u hu => ?_
            have hmem := (Finset.mem_filter.1 hu).2
            have hcu : c ∈ dat.menuOf ω u := dat.liveSetGen_subset_menu _ ω i u hmem.2.2.2
            have hsamp : dat.sampAdj ω v u :=
              ⟨hmem.2.1, Finset.not_disjoint_iff.2 ⟨c, hc_menu, hcu⟩⟩
            have hlu := (hih_samp u hsamp).2
            change 1 - 1 / max ((dat.liveSet ω i u).card : ℝ) (nibbleL p q i) =
              1 - 1 / max ((dat.liveSetGen (fun x => decide (x ≠ w)) ω i u).card : ℝ) (nibbleL p q i)
            rw [hlu]
          constructor <;> rintro ⟨h1, h2⟩
          · exact ⟨fun u huv => (hprop_eq u huv).1 (h1 u huv), by rw [← hesc_eq]; exact h2⟩
          · exact ⟨fun u huv => (hprop_eq u huv).2 (h1 u huv), by rw [hesc_eq]; exact h2⟩
        · exact hih_v
      · simp only [hi, dite_false]
        exact hih_v

/-- **Main sampled-graph deletion locality theorem**:
`nibbleColor ω v = nibbleColorDel w ω v` for every `v ∉ RelBall (dat.sampAdj ω) (nibbleJ p) w`! -/
theorem nibbleColor_eq_del_outside_sampBall (w : dat.V) (ω : ∀ v, dat.VInput v) (v : dat.V)
    (hnot : v ∉ RelBall (dat.sampAdj ω) (nibbleJ p) w) :
    dat.nibbleColor ω v = dat.nibbleColorDel w ω v := by
  classical
  have hvw : v ≠ w := by intro heq; subst heq; exact hnot (mem_relBall_self _ _ v)
  unfold nibbleColor nibbleColorDel nibbleColorGen
  simp only [hvw, ne_eq, not_false_eq_true, decide_true, true_and]
  split_ifs with hlt
  · have hnot_t : v ∉ RelBall (dat.sampAdj ω) (dat.timeOf ω v).1 w :=
      fun h => hnot (relBall_mono (dat.sampAdj ω) hlt.le w h)
    have hlv := dat.liveSet_eq_del_outside_sampBall w ω (dat.timeOf ω v).1 v hnot_t
    have hpv :
        dat.propChoiceGen (fun _ => true) ω ⟨(dat.timeOf ω v).1, hlt⟩ v =
        dat.propChoiceGen (fun u => decide (u ≠ w)) ω ⟨(dat.timeOf ω v).1, hlt⟩ v :=
      dat.propFromLive_congr_active (by simp [hvw]) rfl hlv
    rw [hpv]
    cases hpc : dat.propChoiceGen (fun u => decide (u ≠ w)) ω ⟨(dat.timeOf ω v).1, hlt⟩ v with
    | none => rfl
    | some c =>
      have hc_menu : c ∈ dat.menuOf ω v := (dat.propFromLive_mem hpc).2.2.2
      have hcoll :
          (∀ u : dat.V, dat.G₀.Adj v u →
            dat.propChoiceGen (fun _ => true) ω ⟨(dat.timeOf ω v).1, hlt⟩ u ≠ some c) ↔
          (∀ u : dat.V, dat.G₀.Adj v u →
            dat.propChoiceGen (fun x => decide (x ≠ w)) ω ⟨(dat.timeOf ω v).1, hlt⟩ u ≠ some c) := by
        constructor <;> intro ha u huv
        · by_cases hcu : c ∈ dat.menuOf ω u
          · have hsamp : dat.sampAdj ω v u :=
              ⟨huv, Finset.not_disjoint_iff.2 ⟨c, hc_menu, hcu⟩⟩
            have hu_not : u ∉ RelBall (dat.sampAdj ω) (dat.timeOf ω v).1 w := by
              intro hu
              have hstep : v ∈ RelBall (dat.sampAdj ω) ((dat.timeOf ω v).1 + 1) w :=
                relBall_step hu (dat.sampAdj_symm ω v u hsamp)
              exact hnot (relBall_mono (dat.sampAdj ω) hlt w hstep)
            have huw : u ≠ w := by intro heq; subst heq; exact hu_not (mem_relBall_self _ _ u)
            have hlu := dat.liveSet_eq_del_outside_sampBall w ω (dat.timeOf ω v).1 u hu_not
            have hpu :
                dat.propChoiceGen (fun _ => true) ω ⟨(dat.timeOf ω v).1, hlt⟩ u =
                dat.propChoiceGen (fun x => decide (x ≠ w)) ω ⟨(dat.timeOf ω v).1, hlt⟩ u :=
              dat.propFromLive_congr_active (by simp [huw]) rfl hlu
            rw [← hpu]; exact ha u huv
          · exact fun h => hcu (dat.propFromLive_mem h).2.2.2
        · by_cases hcu : c ∈ dat.menuOf ω u
          · have hsamp : dat.sampAdj ω v u :=
              ⟨huv, Finset.not_disjoint_iff.2 ⟨c, hc_menu, hcu⟩⟩
            have hu_not : u ∉ RelBall (dat.sampAdj ω) (dat.timeOf ω v).1 w := by
              intro hu
              have hstep : v ∈ RelBall (dat.sampAdj ω) ((dat.timeOf ω v).1 + 1) w :=
                relBall_step hu (dat.sampAdj_symm ω v u hsamp)
              exact hnot (relBall_mono (dat.sampAdj ω) hlt w hstep)
            have huw : u ≠ w := by intro heq; subst heq; exact hu_not (mem_relBall_self _ _ u)
            have hlu := dat.liveSet_eq_del_outside_sampBall w ω (dat.timeOf ω v).1 u hu_not
            have hpu :
                dat.propChoiceGen (fun _ => true) ω ⟨(dat.timeOf ω v).1, hlt⟩ u =
                dat.propChoiceGen (fun x => decide (x ≠ w)) ω ⟨(dat.timeOf ω v).1, hlt⟩ u :=
              dat.propFromLive_congr_active (by simp [huw]) rfl hlu
            rw [hpu]; exact ha u huv
          · exact fun h => hcu (dat.propFromLive_mem h).2.2.2
      simp [hcoll]
  · rfl

end FrozenListData

end

end TCC4.M3
