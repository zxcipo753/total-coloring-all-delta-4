module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Quantitative Parameters for `TCC4`

Exact Lean 4 definitions of the fixed parameter tuple `(eq:params)` from
Section 1 of *Total coloring with three colors above the chromatic index*,
parameterized by `ζ ∈ (0, 10⁻⁴]`, together with basic positivity and structural
inequalities shared across `M1`..`M5`.
-/

namespace TCC4

/-- Fixed parameter package determined by `0 < ζ ≤ 10⁻⁴` (Section 1, eq. `(1)`). -/
structure TCC4Params where
  ζ : ℝ
  hζ_pos : 0 < ζ
  hζ_le : ζ ≤ (1 : ℝ) / 10000

namespace TCC4Params

noncomputable section

def ε₀ (p : TCC4Params) : ℝ := p.ζ ^ 2 / 100

def a : ℝ := (9 : ℝ) / 10
def t : ℝ := 1 - a
def τ : ℝ := (1 : ℝ) / 20

def c₀ (p : TCC4Params) : ℝ := (p.ε₀ + (p.ε₀ / t) ^ 2) / (2 * t)
def t_e (p : TCC4Params) : ℝ := t + p.c₀
def K (p : TCC4Params) : ℝ := p.ε₀ + (2 * a - 1) * p.c₀
def Ustar (p : TCC4Params) : ℝ := max (a + p.ε₀ / a) (2 * p.t_e)

def F : ℝ := (925 : ℝ) / 1000
def b : ℝ := (2 : ℝ) / 10000
def κ : ℝ := (1 : ℝ) / (10 : ℝ) ^ 13
def θ : ℝ := κ / b ^ 2
def ν : ℝ := (1 : ℝ) / 100000

def D_e (p : TCC4Params) : ℝ := 2 * p.t_e + ν + θ

def r (p : TCC4Params) : ℝ := p.ε₀ / (10 : ℝ) ^ 8
def η (p : TCC4Params) : ℝ := p.r / 1000
def α (p : TCC4Params) : ℝ := p.η / 1000

def γ : ℝ := (1 : ℝ) / 100
def s : ℝ := Real.exp (-3 * γ)
def g : ℝ := γ * s

def σ (p : TCC4Params) : ℝ := (22 : ℝ) / 1000000 * p.ε₀
def C : ℝ := (1001 : ℝ) / 1000

def hstar (p : TCC4Params) : ℕ := Nat.floor ((5 : ℝ) / 100 / p.ζ)
def B (p : TCC4Params) : ℕ :=
  Nat.ceil ((10 : ℝ) ^ 8 * ((p.hstar : ℝ) ^ 2) / min p.η p.σ)

def Dstar (p : TCC4Params) : ℝ := (1 - p.r)⁻¹
def v₀ (p : TCC4Params) : ℝ := ((p.hstar : ℝ) ^ 2) / ((p.B : ℝ) ^ 2)

/-- Reserve bin size `r_q = ⌊r * q⌋`. -/
def rq (p : TCC4Params) (q : ℕ) : ℕ := Nat.floor (p.r * (q : ℝ))

/-- Main palette size `n = q - r_q`. -/
def mainN (p : TCC4Params) (q : ℕ) : ℕ := q - p.rq q

/-- Exact independent Bernoulli benchmark `(eq:benchmark)` in Section 5. -/
def π₁ : ℝ := (56 : ℝ) / 100
def π₂ : ℝ := (44 : ℝ) / 100

/-- Recursively defined benchmark state `(q0, q1)` representing
`Pr(X₀ + ... + X_j = 0)` and `Pr(X₀ + ... + X_j = 1)` after `j` stages. -/
def benchState (p : TCC4Params) : ℕ → ℝ × ℝ
  | 0 => (1 - γ, γ)
  | j + 1 =>
      let st := benchState p j
      let pj := st.1 + π₂ * st.2
      let uj := C / ((p.B : ℝ) * pj)
      (st.1 * (1 - uj), st.2 * (1 - uj) + st.1 * uj)

/-- Benchmark nonfull probability `p_{j+1}` before stage `j + 1` (0-indexed `j`). -/
def pBench (p : TCC4Params) (j : ℕ) : ℝ :=
  let st := benchState p j
  st.1 + π₂ * st.2

/-- Benchmark stage rate `u_{j+1} = C / (B * p_{j+1})` (0-indexed `j`). -/
def uBench (p : TCC4Params) (j : ℕ) : ℝ :=
  C / ((p.B : ℝ) * p.pBench j)

/-- Benchmark tail probability `Q_{j, l} = Pr(X₀ + ... + X_j ≥ l)`. -/
def QBench (p : TCC4Params) (j l : ℕ) : ℝ :=
  let st := benchState p j
  match l with
  | 0 => 1
  | 1 => 1 - st.1
  | _ => 1 - st.1 - st.2

/-! ### Basic Positivity and Bounds -/

lemma ε₀_pos (p : TCC4Params) : 0 < p.ε₀ := by
  unfold ε₀
  positivity [p.hζ_pos]

lemma ε₀_le (p : TCC4Params) : p.ε₀ ≤ (1 : ℝ) / (10 : ℝ) ^ 10 := by
  unfold ε₀
  have h1 : p.ζ ^ 2 ≤ ((1 : ℝ) / 10000) ^ 2 := by
    nlinarith [p.hζ_pos, p.hζ_le]
  norm_num at h1 ⊢
  linarith

lemma t_eq : t = (1 : ℝ) / 10 := by unfold t a; norm_num

lemma c₀_pos (p : TCC4Params) : 0 < p.c₀ := by
  unfold c₀
  rw [t_eq]
  have hε := p.ε₀_pos
  positivity

lemma K_pos (p : TCC4Params) : 0 < p.K := by
  unfold K a
  have hε := p.ε₀_pos
  have hc := p.c₀_pos
  linarith

lemma K_eq_scaled (p : TCC4Params) :
    p.K = ((5 : ℝ) / 100 + (4 : ℝ) / 100 * p.ζ ^ 2) * p.ζ ^ 2 := by
  unfold K c₀ ε₀ t a
  ring

lemma r_pos (p : TCC4Params) : 0 < p.r := by
  unfold r
  have hε := p.ε₀_pos
  positivity

lemma r_lt_half (p : TCC4Params) : p.r < (1 : ℝ) / 2 := by
  unfold r
  have hε := p.ε₀_le
  norm_num at hε ⊢
  linarith

lemma η_pos (p : TCC4Params) : 0 < p.η := by
  unfold η
  have hr := p.r_pos
  positivity

lemma α_pos (p : TCC4Params) : 0 < p.α := by
  unfold α
  have hη := p.η_pos
  positivity

lemma σ_pos (p : TCC4Params) : 0 < p.σ := by
  unfold σ
  have hε := p.ε₀_pos
  positivity

lemma hstar_ge_500 (p : TCC4Params) : 500 ≤ p.hstar := by
  unfold hstar
  apply Nat.le_floor
  have hpos := p.hζ_pos
  have hle := p.hζ_le
  rw [le_div_iff₀ hpos]
  norm_num
  linarith

lemma hstar_pos (p : TCC4Params) : 0 < p.hstar :=
  lt_of_lt_of_le (by norm_num) p.hstar_ge_500

lemma B_pos (p : TCC4Params) : 0 < p.B := by
  unfold B
  apply Nat.ceil_pos.2
  have hh : (0 : ℝ) < (p.hstar : ℝ) := Nat.cast_pos.2 p.hstar_pos
  have hm : 0 < min p.η p.σ := lt_min p.η_pos p.σ_pos
  positivity

lemma Dstar_gt_one (p : TCC4Params) : 1 < p.Dstar := by
  unfold Dstar
  have hr0 := p.r_pos
  have hr1 := p.r_lt_half
  exact one_lt_inv₀ (by linarith) |>.2 (by linarith)

lemma Dstar_pos (p : TCC4Params) : 0 < p.Dstar :=
  lt_trans zero_lt_one p.Dstar_gt_one

lemma s_pos : 0 < s := Real.exp_pos _

lemma g_pos : 0 < g := by
  unfold g γ
  exact mul_pos (by norm_num) s_pos

lemma g_lt_γ : g < γ := by
  unfold g s γ
  have h1 : Real.exp (-3 * ((1 : ℝ) / 100)) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  nlinarith

lemma θ_eq : θ = (1 : ℝ) / (400000 : ℝ) := by
  unfold θ κ b
  norm_num

lemma K_le_of_ζ (p : TCC4Params) : p.K ≤ (50001 : ℝ) / 1000000 * p.ζ ^ 2 := by
  rw [p.K_eq_scaled]
  have hz2 : p.ζ ^ 2 ≤ ((1 : ℝ) / 10000) ^ 2 := by nlinarith [p.hζ_pos, p.hζ_le]
  nlinarith [sq_nonneg p.ζ]

end

end TCC4Params

end TCC4
