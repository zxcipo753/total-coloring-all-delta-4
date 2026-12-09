module

public import TCC4.Contracts
public import TCC4.M4_EarlyLLLAndReserve.ParamBounds
public import TCC4.M4_EarlyLLLAndReserve.EarlyDefs
public import TCC4.M4_EarlyLLLAndReserve.EarlyPhase

@[expose] public section

/-!
# Reserve Counting Induction and Assembly of `SiteColoringOutput` (`ReserveInduction`)

Implements Section 7 of *Total coloring with three colors above the chromatic index*:
- Valid reserve assignments on any subset `X ⊆ U_unfin` satisfying `(R1)`–`(R5)`:
  properness on `H[X]`, no reserve sends to `cap = 1` heads, at most one reserve sender
  per head, small-cut dyadic color caps, and reserve incoming send cap `≤ (ζ / 2) q`.
- Hereditary counting induction `Z(X) ≥ (r_q / 25) Z(X \ {v})` via telescoping joint
  prescription bounds `Pr(∀ x ∈ T, g(x) = c_x) ≤ (25 / r_q)^|T|` and the exponential
  joint-bound MGF (`ExpJointTailStmt.2`) for `(R5)`.
- Assembly of the total coloring `f_site : s.Site → Fin s.q` and proof of all four
  fields of `SiteColoringOutput s` (`hproper`, `hload`, `hbad_cols`, `hincoming_sends`).
-/

namespace TCC4.M4

open scoped BigOperators
open TCC4 TCC4.SpecGate TCC4.ProbTools

/-! ### 1. Elementary Helpers (Dyadic Bracketing, Binomial Bound, Reserve Palette) -/

section Helpers

lemma rq_le_q (p : TCC4Params) (q : ℕ) : p.rq q ≤ q := by
  have h1 := rq_le_real p q
  have h2 := p.r_lt_half
  have hq : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hle : (p.rq q : ℝ) ≤ (q : ℝ) := by nlinarith
  exact_mod_cast hle

lemma block_card_factor_le (p : TCC4Params) :
    1 + p.ε₀ / TCC4Params.a ≤ (1001 : ℝ) / 1000 := by
  have hε := p.ε₀_le
  unfold TCC4Params.a
  norm_num at hε ⊢
  linarith

/-- Lift a reserve color `c : Fin (p.rq q)` into the top `r_q` colors of `Fin q`. -/
noncomputable def toResColor (p : TCC4Params) (q : ℕ) (c : Fin (p.rq q)) : Fin q :=
  ⟨p.mainN q + c.1, by
    have hle : p.rq q ≤ q := rq_le_q p q
    unfold TCC4Params.mainN
    omega⟩

lemma toResColor_ge_mainN (p : TCC4Params) (q : ℕ) (c : Fin (p.rq q)) :
    p.mainN q ≤ (toResColor p q c).1 :=
  Nat.le_add_right _ _

lemma toResColor_injective (p : TCC4Params) (q : ℕ) :
    Function.Injective (toResColor p q) := by
  intro c₁ c₂ h
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp [toResColor] at hv
  omega

lemma toResColor_ne_main (p : TCC4Params) (q : ℕ) (c₁ : Fin (p.mainN q)) (c₂ : Fin (p.rq q)) :
    Fin.castLE (Nat.sub_le q _) c₁ ≠ toResColor p q c₂ := by
  intro h
  have hv := congrArg Fin.val h
  change c₁.1 = p.mainN q + c₂.1 at hv
  have := c₁.2
  omega

/-- Every positive integer `m ≥ 1` lies in `[2^j, 2^(j+1))` for some `j : ℕ`. -/
lemma exists_pow_two_bracket {m : ℕ} (hm : 1 ≤ m) :
    ∃ j : ℕ, 2 ^ j ≤ m ∧ m < 2 ^ (j + 1) := by
  induction m using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst h1; exact ⟨0, by norm_num, by norm_num⟩
    · have hhalf : 1 ≤ n / 2 := by omega
      have hlt : n / 2 < n := by omega
      obtain ⟨j, hj1, hj2⟩ := ih (n / 2) hlt hhalf
      refine ⟨j + 1, ?_, ?_⟩
      · rw [pow_succ]; omega
      · rw [pow_succ]; omega

/-- Every real weight `0 < w ≤ b` lies in `(b / 2^(j+1), b / 2^j]` for some `j : ℕ`. -/
lemma exists_dyadic_bracket {w : ℝ} (hpos : 0 < w) (hle : w ≤ TCC4Params.b) :
    ∃ j : ℕ, TCC4Params.b / (2 : ℝ) ^ (j + 1) < w ∧ w ≤ TCC4Params.b / (2 : ℝ) ^ j := by
  have hb_pos : (0 : ℝ) < TCC4Params.b := by unfold TCC4Params.b; norm_num
  have hrat_ge : (1 : ℝ) ≤ TCC4Params.b / w := (one_le_div hpos).2 hle
  have hm_ge : 1 ≤ Nat.floor (TCC4Params.b / w) := Nat.le_floor (by simpa using hrat_ge)
  obtain ⟨j, hj1, hj2⟩ := exists_pow_two_bracket hm_ge
  refine ⟨j, ?_, ?_⟩
  · have hlt_m : TCC4Params.b / w < (Nat.floor (TCC4Params.b / w) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hm_le : (Nat.floor (TCC4Params.b / w) : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by
      exact_mod_cast (show Nat.floor (TCC4Params.b / w) + 1 ≤ 2 ^ (j + 1) by omega)
    have hlt_pow : TCC4Params.b / w < (2 : ℝ) ^ (j + 1) := lt_of_lt_of_le hlt_m hm_le
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hpos] at hlt_pow
    linarith
  · have hpow_le : (2 : ℝ) ^ j ≤ (Nat.floor (TCC4Params.b / w) : ℝ) := by exact_mod_cast hj1
    have hfl_le : (Nat.floor (TCC4Params.b / w) : ℝ) ≤ TCC4Params.b / w :=
      Nat.floor_le (by positivity)
    have hle_pow : (2 : ℝ) ^ j ≤ TCC4Params.b / w := hpow_le.trans hfl_le
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hpos] at hle_pow
    linarith

/-- Unique dyadic shell index `j` such that `b / 2^(j+1) < w ≤ b / 2^j` (for `0 < w ≤ b`). -/
noncomputable def dyadicIndex (w : ℝ) : ℕ := by
  classical
  exact if h : 0 < w ∧ w ≤ TCC4Params.b then Classical.choose (exists_dyadic_bracket h.1 h.2) else 0

lemma dyadicIndex_spec {w : ℝ} (hpos : 0 < w) (hle : w ≤ TCC4Params.b) :
    TCC4Params.b / (2 : ℝ) ^ (dyadicIndex w + 1) < w ∧
      w ≤ TCC4Params.b / (2 : ℝ) ^ (dyadicIndex w) := by
  classical
  unfold dyadicIndex
  have h : 0 < w ∧ w ≤ TCC4Params.b := ⟨hpos, hle⟩
  simp only [h]
  exact Classical.choose_spec (exists_dyadic_bracket h.1 h.2)

lemma dyadicIndex_unique {w : ℝ} {j : ℕ}
    (h1 : TCC4Params.b / (2 : ℝ) ^ (j + 1) < w)
    (h2 : w ≤ TCC4Params.b / (2 : ℝ) ^ j) :
    dyadicIndex w = j := by
  have hb_pos : (0 : ℝ) < TCC4Params.b := by unfold TCC4Params.b; norm_num
  have hpos : 0 < w := lt_trans (by positivity) h1
  have hle : w ≤ TCC4Params.b := h2.trans (div_le_self hb_pos.le (one_le_pow₀ (by norm_num)))
  obtain ⟨hs1, hs2⟩ := dyadicIndex_spec hpos hle
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : (2 : ℝ) ^ (dyadicIndex w + 1) ≤ (2 : ℝ) ^ j :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : TCC4Params.b / (2 : ℝ) ^ j ≤ TCC4Params.b / (2 : ℝ) ^ (dyadicIndex w + 1) :=
      div_le_div_of_nonneg_left hb_pos.le (by positivity) hpow
    linarith
  · have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (dyadicIndex w) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hdiv : TCC4Params.b / (2 : ℝ) ^ (dyadicIndex w) ≤ TCC4Params.b / (2 : ℝ) ^ (j + 1) :=
      div_le_div_of_nonneg_left hb_pos.le (by positivity) hpow
    linarith

/-- Elementary binomial upper bound `C(n, k) ≤ (e * n / k)^k` for all `k > 0`. -/
lemma choose_le_exp_div_pow (n k : ℕ) (hk : 0 < k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  by_cases hkn : k ≤ n
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le hk hkn)
    let x : ℝ := (k : ℝ) / (n : ℝ)
    have hx_pos : 0 < x := div_pos hk_pos hn_pos
    have hbin : (n.choose k : ℝ) * x ^ k ≤ (1 + x) ^ n := by
      have hpow : (x + 1) ^ n = ∑ i ∈ Finset.range (n + 1), x ^ i * (1 : ℝ) ^ (n - i) * (n.choose i : ℝ) :=
        add_pow x 1 n
      rw [add_comm (1 : ℝ) x, hpow]
      have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hkn)
      calc
        (n.choose k : ℝ) * x ^ k
            = x ^ k * (1 : ℝ) ^ (n - k) * (n.choose k : ℝ) := by simp [mul_comm]
        _ ≤ ∑ i ∈ Finset.range (n + 1), x ^ i * (1 : ℝ) ^ (n - i) * (n.choose i : ℝ) :=
          Finset.single_le_sum (f := fun i => x ^ i * (1 : ℝ) ^ (n - i) * (n.choose i : ℝ))
            (fun i _ => by positivity) hmem
    have hexp : (1 + x) ^ n ≤ (Real.exp 1) ^ k := by
      have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      calc
        (1 + x) ^ n ≤ (Real.exp x) ^ n := pow_le_pow_left₀ (by positivity) h1 n
        _ = Real.exp ((n : ℝ) * x) := (Real.exp_nat_mul x n).symm
        _ = Real.exp (k : ℝ) := by
          congr 1; dsimp [x]; field_simp [hn_pos.ne']
        _ = (Real.exp 1) ^ k := by
          rw [← Real.exp_nat_mul]; simp
    have hprod : (n.choose k : ℝ) * x ^ k ≤ (Real.exp 1) ^ k := hbin.trans hexp
    have hdiv : (n.choose k : ℝ) ≤ (Real.exp 1) ^ k / x ^ k :=
      (le_div_iff₀ (pow_pos hx_pos k)).2 hprod
    refine hdiv.trans_eq ?_
    rw [← div_pow]
    congr 1
    dsimp [x]
    field_simp [hn_pos.ne', hk_pos.ne']
  · have hzero : n.choose k = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)
    rw [hzero, Nat.cast_zero]
    positivity

end Helpers

/-! ### 2. Reserve Structures, Hereditariness, and Site-Level Bounds -/

section ReserveDefs

variable {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)
  (eo : EarlyOutput s st)

/-- Combined main-phase partial assignment on `s.Site`. -/
def fMain (x : s.Site) : Option (Fin (p.mainN s.q)) :=
  match x with
  | .inl u => st.f_ord u
  | .inr e => eo.f_early e

/-- Unfinished sites after the ordinary and early phases. -/
noncomputable def Uunfin : Finset s.Site := by
  classical
  exact Finset.univ.filter fun x : s.Site => fMain s st eo x = none

/-- Reserve send relation: site `x` with reserve color `c` sends to real head `w`. -/
def resSendsTo (x : s.Site) (c : Fin (p.rq s.q)) (w : Fin s.N) : Prop :=
  ∃ u ∈ s.siteMembers x, ∃ hadj : s.G.Adj u w,
    s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some (toResColor p s.q c)

/-- Number of vertices in block `i` receiving a reserve send of color `c` from an exterior
member of site `x`. -/
noncomputable def resSendMult (i : Fin s.numBlocks) (x : s.Site) (c : Fin (p.rq s.q)) : ℕ := by
  classical
  exact ((s.blockVerts i).filter fun w =>
    ∃ u ∈ s.siteMembers x, u ∉ s.blockVerts i ∧
      ∃ hadj : s.G.Adj u w,
        s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some (toResColor p s.q c)).card

/-- Dyadic weight class `j` of unfinished sites at block `i`. -/
noncomputable def dyadicClass (i : Fin s.numBlocks) (j : ℕ) : Finset s.Site := by
  classical
  exact (Uunfin s st eo).filter fun x =>
    TCC4Params.b / (2 : ℝ) ^ (j + 1) < s.blockWeight i x ∧
      s.blockWeight i x ≤ TCC4Params.b / (2 : ℝ) ^ j

/-- Small-cut dyadic color cap `k_{i,j} = ⌊5000 |U_{i,j}| / r_q⌋ + 5 + j`. -/
noncomputable def dyadicCap (i : Fin s.numBlocks) (j : ℕ) : ℕ :=
  Nat.floor (5000 * ((dyadicClass s st eo i j).card : ℝ) / (p.rq s.q : ℝ)) + 5 + j

/-- Every site has at most 2 vertex members. -/
lemma siteMembers_card_le_two (x : s.Site) : (s.siteMembers x).card ≤ 2 := by
  cases x with
  | inl u => simp [SiteSetup.siteMembers]
  | inr e => exact s.hearly_card_hi e

open Classical in
/-- A fixed `(x, c)` sends to at most 2 real heads `w`. -/
lemma resSendsTo_heads_card_le_two (x : s.Site) (c : Fin (p.rq s.q)) :
    (Finset.univ.filter fun w : Fin s.N => resSendsTo s x c w).card ≤ 2 := by
  classical
  let T : Finset (Fin s.N) := (s.siteMembers x).biUnion fun u =>
    match s.realHead u (toResColor p s.q c) with
    | some w => {w}
    | none => ∅
  have hsub : (Finset.univ.filter fun w : Fin s.N => resSendsTo s x c w) ⊆ T := by
    intro w hw
    rcases (Finset.mem_filter.1 hw).2 with ⟨u, hu, hadj, hφ⟩
    have hrh : s.realHead u (toResColor p s.q c) = some w :=
      (realHead_eq_some_iff s u w (toResColor p s.q c)).2 ⟨hadj, hφ⟩
    refine Finset.mem_biUnion.2 ⟨u, hu, ?_⟩
    simp [hrh]
  calc
    (Finset.univ.filter fun w : Fin s.N => resSendsTo s x c w).card ≤ T.card :=
      Finset.card_le_card hsub
    _ ≤ ∑ u ∈ s.siteMembers x, (match s.realHead u (toResColor p s.q c) with
          | some w => ({w} : Finset (Fin s.N))
          | none => ∅).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ s.siteMembers x, 1 := by
      refine Finset.sum_le_sum fun u _ => ?_
      cases s.realHead u (toResColor p s.q c) <;> simp
    _ = (s.siteMembers x).card := by simp
    _ ≤ 2 := siteMembers_card_le_two s x

/-- Multiplicity `resSendMult i x c ≤ 2`. -/
lemma resSendMult_le_two (i : Fin s.numBlocks) (x : s.Site) (c : Fin (p.rq s.q)) :
    resSendMult s i x c ≤ 2 := by
  classical
  unfold resSendMult
  have hsub : ((s.blockVerts i).filter fun w =>
      ∃ u ∈ s.siteMembers x, u ∉ s.blockVerts i ∧
        ∃ hadj : s.G.Adj u w,
          s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some (toResColor p s.q c)) ⊆
      Finset.univ.filter fun w : Fin s.N => resSendsTo s x c w := by
    intro w hw
    rcases (Finset.mem_filter.1 hw).2 with ⟨u, hu, _, hadj, hφ⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, u, hu, hadj, hφ⟩
  exact (Finset.card_le_card hsub).trans (resSendsTo_heads_card_le_two s x c)

/-- Blocks into which site `x` has at least one reserve send. -/
noncomputable def activeBlocks (x : s.Site) : Finset (Fin s.numBlocks) := by
  classical
  exact Finset.univ.filter fun i : Fin s.numBlocks =>
    ∃ c : Fin (p.rq s.q), 0 < resSendMult s i x c

/-- Each site has reserve sends into at most `2 * s.q` blocks. -/
lemma activeBlocks_card_le (x : s.Site) : (activeBlocks s x).card ≤ 2 * s.q := by
  classical
  let Nset : Finset (Fin s.N) :=
    (s.siteMembers x).biUnion fun u => Finset.univ.filter fun w : Fin s.N => s.G.Adj u w
  have hex : ∀ i ∈ activeBlocks s x, ∃ w ∈ Nset, w ∈ s.blockVerts i := by
    intro i hi
    rcases (Finset.mem_filter.1 hi).2 with ⟨c, hpos⟩
    unfold resSendMult at hpos
    obtain ⟨w, hw⟩ := Finset.card_pos.1 hpos
    rcases Finset.mem_filter.1 hw with ⟨hwb, u, hu, _, hadj, _⟩
    exact ⟨w, Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩⟩, hwb⟩
  have hcard_le : (activeBlocks s x).card ≤ Nset.card := by
    have hinj : Function.Injective (fun i : {i : Fin s.numBlocks // i ∈ activeBlocks s x} =>
        (⟨Classical.choose (hex i.1 i.2), (Classical.choose_spec (hex i.1 i.2)).1⟩ :
          {w : Fin s.N // w ∈ Nset})) := by
      intro i₁ i₂ h
      have hw : Classical.choose (hex i₁.1 i₁.2) = Classical.choose (hex i₂.1 i₂.2) :=
        congrArg Subtype.val h
      have h1 : Classical.choose (hex i₁.1 i₁.2) ∈ s.blockVerts i₁.1 :=
        (Classical.choose_spec (hex i₁.1 i₁.2)).2
      have h2 : Classical.choose (hex i₁.1 i₁.2) ∈ s.blockVerts i₂.1 :=
        hw ▸ (Classical.choose_spec (hex i₂.1 i₂.2)).2
      apply Subtype.ext
      by_contra hne
      exact Finset.disjoint_left.1 (s.hblocks_disj hne) h1 h2
    have hft := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_coe] using hft
  have hNset_le : Nset.card ≤ 2 * s.q := by
    calc
      Nset.card ≤ ∑ u ∈ s.siteMembers x, (Finset.univ.filter fun w : Fin s.N => s.G.Adj u w).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ s.siteMembers x, s.d := by
        refine Finset.sum_le_sum fun u _ => ?_
        have hdeg := s.hreg u
        have heq : (Finset.univ.filter fun w : Fin s.N => s.G.Adj u w).card =
            @SimpleGraph.degree _ s.G u (by classical infer_instance) := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
        rw [heq, hdeg]
      _ = (s.siteMembers x).card * s.d := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * s.q := Nat.mul_le_mul (siteMembers_card_le_two s x) (by have := s.hq_lo; omega)
  exact hcard_le.trans hNset_le

/-- Hereditary validity predicate `(R1)`–`(R5)` for a reserve assignment on `X ⊆ Uunfin`. -/
def IsValidReserve (X : Finset s.Site) (g : {x : s.Site // x ∈ X} → Fin (p.rq s.q)) : Prop :=
  -- (R1) Proper on `H[X]`
  (∀ x₁ x₂ : {x : s.Site // x ∈ X}, s.H.Adj x₁.1 x₂.1 → g x₁ ≠ g x₂) ∧
  -- (R2) No reserve sends to any head with `cap = 1`
  (∀ (x : {x : s.Site // x ∈ X}) (w : Fin s.N),
    resSendsTo s x.1 (g x) w → st.cap (.inl w) ≠ 1) ∧
  -- (R3) At most one reserve sender per head `w`
  (∀ (x₁ x₂ : {x : s.Site // x ∈ X}) (w : Fin s.N),
    x₁ ≠ x₂ → resSendsTo s x₁.1 (g x₁) w → ¬ resSendsTo s x₂.1 (g x₂) w) ∧
  -- (R4) Small-cut dyadic color caps
  (∀ (i : Fin s.numBlocks), s.cutRatio i < TCC4Params.κ →
    ∀ (j : ℕ) (c : Fin (p.rq s.q)),
      ((Finset.univ.filter fun x : {x : s.Site // x ∈ X} =>
        x.1 ∈ dyadicClass s st eo i j ∧ g x = c).card) ≤ dyadicCap s st eo i j) ∧
  -- (R5) Reserve incoming send cap per block
  (∀ i : Fin s.numBlocks,
    ((∑ x : {x : s.Site // x ∈ X}, resSendMult s i x.1 (g x) : ℕ) : ℝ) ≤
      p.ζ / 2 * (s.q : ℝ))

/-- Finset of all valid reserve assignments on `X`. -/
noncomputable def validAssign (X : Finset s.Site) :
    Finset ({x : s.Site // x ∈ X} → Fin (p.rq s.q)) := by
  classical
  exact Finset.univ.filter fun g => IsValidReserve s st eo X g

/-- Number `Z(X)` of valid reserve assignments on `X`. -/
noncomputable def Zcount (X : Finset s.Site) : ℕ :=
  (validAssign s st eo X).card

/-- Restrict a reserve assignment along `Y ⊆ X`. -/
def restrictAssign {X Y : Finset s.Site} (hYX : Y ⊆ X)
    (g : {x : s.Site // x ∈ X} → Fin (p.rq s.q)) :
    {x : s.Site // x ∈ Y} → Fin (p.rq s.q) :=
  fun x => g ⟨x.1, hYX x.2⟩

/-- Hereditariness: restricting a valid assignment from `X` to `Y ⊆ X` stays valid. -/
lemma isValidReserve_restrict {X Y : Finset s.Site} (hYX : Y ⊆ X)
    {g : {x : s.Site // x ∈ X} → Fin (p.rq s.q)}
    (hg : IsValidReserve s st eo X g) :
    IsValidReserve s st eo Y (restrictAssign s hYX g) := by
  classical
  rcases hg with ⟨hR1, hR2, hR3, hR4, hR5⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ hadj
    exact hR1 ⟨x₁.1, hYX x₁.2⟩ ⟨x₂.1, hYX x₂.2⟩ hadj
  · intro x w hs
    exact hR2 ⟨x.1, hYX x.2⟩ w hs
  · intro x₁ x₂ w hne hs
    exact hR3 ⟨x₁.1, hYX x₁.2⟩ ⟨x₂.1, hYX x₂.2⟩ w
      (fun heq => hne (Subtype.ext (congrArg (Subtype.val : {x : s.Site // x ∈ X} → s.Site) heq))) hs
  · intro i hsmall j c
    have hinj : (Finset.univ.filter fun x : {x : s.Site // x ∈ Y} =>
        x.1 ∈ dyadicClass s st eo i j ∧ restrictAssign s hYX g x = c).card ≤
        (Finset.univ.filter fun x : {x : s.Site // x ∈ X} =>
        x.1 ∈ dyadicClass s st eo i j ∧ g x = c).card := by
      refine Finset.card_le_card_of_injOn (fun x => ⟨x.1, hYX x.2⟩) ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx
      · intro a _ b _ h; exact Subtype.ext (congrArg (Subtype.val : {x : s.Site // x ∈ X} → s.Site) h)
    exact hinj.trans (hR4 i hsmall j c)
  · intro i
    have hsum_le : (∑ x : {x : s.Site // x ∈ Y}, resSendMult s i x.1 (restrictAssign s hYX g x)) ≤
        ∑ x : {x : s.Site // x ∈ X}, resSendMult s i x.1 (g x) := by
      let emb : {x : s.Site // x ∈ Y} ↪ {x : s.Site // x ∈ X} :=
        ⟨fun x => ⟨x.1, hYX x.2⟩, fun _ _ h => Subtype.ext (congrArg (Subtype.val : {x : s.Site // x ∈ X} → s.Site) h)⟩
      calc
        ∑ x : {x : s.Site // x ∈ Y}, resSendMult s i x.1 (g ⟨x.1, hYX x.2⟩)
            = ∑ x ∈ (Finset.univ : Finset {x : s.Site // x ∈ Y}).map emb,
                resSendMult s i x.1 (g x) := by
          rw [Finset.sum_map]; rfl
        _ ≤ ∑ x : {x : s.Site // x ∈ X}, resSendMult s i x.1 (g x) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    exact (Nat.cast_le.2 hsum_le).trans (hR5 i)

/-- Base case: `Z(∅) = 1`. -/
lemma Zcount_empty : Zcount s st eo ∅ = 1 := by
  classical
  unfold Zcount validAssign
  have hall : (Finset.univ.filter fun g : {x : s.Site // x ∈ (∅ : Finset s.Site)} → Fin (p.rq s.q) =>
      IsValidReserve s st eo ∅ g) = Finset.univ := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x₁; exact nomatch x₁.2
    · intro x; exact nomatch x.2
    · intro x₁; exact nomatch x₁.2
    · intro i _ j c
      have hempty : (Finset.univ.filter fun x : {x : s.Site // x ∈ (∅ : Finset s.Site)} =>
          x.1 ∈ dyadicClass s st eo i j ∧ g x = c) = ∅ := by
        ext x; exact nomatch x.2
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · intro i
      have hzero : (∑ x : {x : s.Site // x ∈ (∅ : Finset s.Site)}, resSendMult s i x.1 (g x)) = 0 :=
        Finset.sum_eq_zero fun x _ => nomatch x.2
      rw [hzero, Nat.cast_zero]
      have hq : (0 : ℝ) ≤ (s.q : ℝ) := Nat.cast_nonneg _
      positivity [p.hζ_pos]
  rw [hall, Finset.card_univ, Fintype.card_pi]
  simp

/-- Extend a reserve assignment `g` on `X.erase v` to `X` by assigning color `c` to `v`. -/
noncomputable def extendAssign {X : Finset s.Site} {v : s.Site}
    (g : {x : s.Site // x ∈ X.erase v} → Fin (p.rq s.q)) (c : Fin (p.rq s.q)) :
    {x : s.Site // x ∈ X} → Fin (p.rq s.q) := by
  classical
  exact fun x => if h : x.1 = v then c else g ⟨x.1, Finset.mem_erase.2 ⟨h, x.2⟩⟩

lemma extendAssign_self {X : Finset s.Site} {v : s.Site} (hv : v ∈ X)
    (g : {x : s.Site // x ∈ X.erase v} → Fin (p.rq s.q)) (c : Fin (p.rq s.q)) :
    extendAssign s g c ⟨v, hv⟩ = c := by
  classical
  simp [extendAssign]

lemma extendAssign_ne {X : Finset s.Site} {v : s.Site}
    (g : {x : s.Site // x ∈ X.erase v} → Fin (p.rq s.q)) (c : Fin (p.rq s.q))
    (x : {x : s.Site // x ∈ X}) (hne : x.1 ≠ v) :
    extendAssign s g c x = g ⟨x.1, Finset.mem_erase.2 ⟨hne, x.2⟩⟩ := by
  classical
  simp [extendAssign, hne]

lemma extendAssign_injective {X : Finset s.Site} {v : s.Site} (hv : v ∈ X) :
    Function.Injective (fun gc : ({x : s.Site // x ∈ X.erase v} → Fin (p.rq s.q)) × Fin (p.rq s.q) =>
      extendAssign s gc.1 gc.2) := by
  rintro ⟨g₁, c₁⟩ ⟨g₂, c₂⟩ h
  have hc : c₁ = c₂ := by
    have h1 := congrFun h ⟨v, hv⟩
    dsimp only at h1
    rwa [extendAssign_self s hv g₁ c₁, extendAssign_self s hv g₂ c₂] at h1
  have hg : g₁ = g₂ := by
    funext ⟨x, hx⟩
    rcases Finset.mem_erase.1 hx with ⟨hne, hxX⟩
    have h1 := congrFun h ⟨x, hxX⟩
    dsimp only at h1
    rwa [extendAssign_ne s g₁ c₁ ⟨x, hxX⟩ hne, extendAssign_ne s g₂ c₂ ⟨x, hxX⟩ hne] at h1
  exact Prod.ext hg hc

end ReserveDefs

/-! ### 3. Telescoping Joint Prescription Bound and Extension Step -/

section ReserveStep

variable {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)
  (eo : EarlyOutput s st)

/-- Telescoping lower bound: if every subset `Y ⊆ X'` satisfies the 1-vertex extension ratio
`(r_q / 25) Z(Y \ {u}) ≤ Z(Y)`, then for every `S ⊆ X'`, `(r_q / 25)^|S| Z(X' \ S) ≤ Z(X')`. -/
lemma Zcount_telescope {X' : Finset s.Site}
    (hstep : ∀ Y : Finset s.Site, Y ⊆ X' → ∀ u ∈ Y,
      (p.rq s.q : ℝ) / 25 * (Zcount s st eo (Y.erase u) : ℝ) ≤ (Zcount s st eo Y : ℝ))
    (S : Finset s.Site) (hSX : S ⊆ X') :
    ((p.rq s.q : ℝ) / 25) ^ S.card * (Zcount s st eo (X' \ S) : ℝ) ≤
      (Zcount s st eo X' : ℝ) := by
  classical
  revert X'
  induction S using Finset.induction with
  | empty =>
    intro X' _ _
    simp
  | @insert u S' hu ih =>
    intro X' hstep hSX
    have huX : u ∈ X' := hSX (Finset.mem_insert_self u S')
    have hS'sub : S' ⊆ X'.erase u := by
      intro y hy
      exact Finset.mem_erase.2 ⟨fun heq => hu (heq ▸ hy), hSX (Finset.mem_insert_of_mem hy)⟩
    have hstep' : ∀ Y : Finset s.Site, Y ⊆ X'.erase u → ∀ w ∈ Y,
        (p.rq s.q : ℝ) / 25 * (Zcount s st eo (Y.erase w) : ℝ) ≤ (Zcount s st eo Y : ℝ) :=
      fun Y hY => hstep Y (hY.trans (Finset.erase_subset u X'))
    have hih := ih hstep' hS'sub
    have hsdiff : X' \ insert u S' = (X'.erase u) \ S' := by
      ext y; simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
    rw [Finset.card_insert_of_notMem hu, pow_succ', hsdiff, mul_assoc]
    have hbase := hstep X' Finset.Subset.rfl u huX
    have hr_nn : 0 ≤ (p.rq s.q : ℝ) / 25 := by positivity
    calc
      (p.rq s.q : ℝ) / 25 * (((p.rq s.q : ℝ) / 25) ^ S'.card * (Zcount s st eo ((X'.erase u) \ S') : ℝ))
          ≤ (p.rq s.q : ℝ) / 25 * (Zcount s st eo (X'.erase u) : ℝ) :=
        mul_le_mul_of_nonneg_left hih hr_nn
      _ ≤ (Zcount s st eo X' : ℝ) := hbase

/-- Subtype of valid reserve assignments on `X'`. -/
abbrev validSub (X' : Finset s.Site) : Type :=
  {g : ({x : s.Site // x ∈ X'} → Fin (p.rq s.q)) // g ∈ validAssign s st eo X'}

lemma validSub_nonempty {X' : Finset s.Site} (hZpos : 0 < Zcount s st eo X') :
    Nonempty (validSub s st eo X') := by
  obtain ⟨g, hg⟩ := Finset.card_pos.1 hZpos
  exact ⟨⟨g, hg⟩⟩

/-- Uniform `FinDist` on valid reserve assignments `validSub X'`. -/
noncomputable def uniformValid {X' : Finset s.Site} (hZpos : 0 < Zcount s st eo X') :
    FinDist (validSub s st eo X') := by
  classical
  have : Nonempty (validSub s st eo X') := validSub_nonempty s st eo hZpos
  exact FinDist.uniform (validSub s st eo X')

open Classical in
/-- Helper: uniform probability of a set equals `(filtered card : ℝ) / (Fintype.card Ω : ℝ)`. -/
private lemma uniform_probOf_eq_card_div {Ω : Type*} [Fintype Ω] [Nonempty Ω] (A : Set Ω) :
    (FinDist.uniform Ω).probOf A =
      (((Finset.univ.filter fun ω : Ω => ω ∈ A).card : ℕ) : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  unfold FinDist.probOf FinDist.uniform
  dsimp only
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Joint prescription bound under `uniformValid`:
`Pr(∀ x ∈ T, g(x) = col(x)) ≤ (25 / r_q)^|T|`. -/
lemma uniform_valid_joint_bound {X' : Finset s.Site}
    (hrq_pos : 0 < p.rq s.q)
    (hZpos : 0 < Zcount s st eo X')
    (hstep : ∀ Y : Finset s.Site, Y ⊆ X' → ∀ u ∈ Y,
      (p.rq s.q : ℝ) / 25 * (Zcount s st eo (Y.erase u) : ℝ) ≤ (Zcount s st eo Y : ℝ))
    (T : Finset {x : s.Site // x ∈ X'})
    (col : {x : s.Site // x ∈ X'} → Fin (p.rq s.q)) :
    (uniformValid s st eo hZpos).probOf (⋂ x ∈ T, {g : validSub s st eo X' | g.1 x = col x}) ≤
      ((25 : ℝ) / (p.rq s.q : ℝ)) ^ T.card := by
  classical
  let Ω := validSub s st eo X'
  have : Nonempty Ω := validSub_nonempty s st eo hZpos
  let μ := uniformValid s st eo hZpos
  let Tsite : Finset s.Site := T.image Subtype.val
  have hTcard : Tsite.card = T.card :=
    Finset.card_image_of_injective T Subtype.val_injective
  have hTsub : Tsite ⊆ X' := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨x, _, rfl⟩
    exact x.2
  have hsub_sdiff : X' \ Tsite ⊆ X' := Finset.sdiff_subset
  let A : Finset Ω := Finset.univ.filter fun g : Ω => ∀ x ∈ T, g.1 x = col x
  have hprob_eq : μ.probOf (⋂ x ∈ T, {g : Ω | g.1 x = col x}) =
      (A.card : ℝ) / (Zcount s st eo X' : ℝ) := by
    have hcardΩ : (Fintype.card Ω : ℝ) = (Zcount s st eo X' : ℝ) := by
      dsimp [Ω, validSub, Zcount]
      rw [Fintype.card_coe]
    rw [show μ = FinDist.uniform Ω from rfl, uniform_probOf_eq_card_div, hcardΩ]
    congr 3; ext ω
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iInter]
    exact Iff.rfl
  -- Inject `A` into `validAssign (X' \ Tsite)` via restriction
  have hA_le : A.card ≤ Zcount s st eo (X' \ Tsite) := by
    refine Finset.card_le_card_of_injOn
      (fun g : Ω => restrictAssign s hsub_sdiff g.1) ?_ ?_
    · intro g _
      have hg_valid : IsValidReserve s st eo X' g.1 := (Finset.mem_filter.1 g.2).2
      exact Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_univ _, isValidReserve_restrict s st eo hsub_sdiff hg_valid⟩)
    · intro g₁ hg₁ g₂ hg₂ heq
      have h1 : ∀ x ∈ T, g₁.1 x = col x := (Finset.mem_filter.1 (Finset.mem_coe.1 hg₁)).2
      have h2 : ∀ x ∈ T, g₂.1 x = col x := (Finset.mem_filter.1 (Finset.mem_coe.1 hg₂)).2
      apply Subtype.ext
      funext x
      by_cases hxT : x ∈ T
      · rw [h1 x hxT, h2 x hxT]
      · have hxnot : x.1 ∉ Tsite := by
          intro hmem
          rcases Finset.mem_image.1 hmem with ⟨y, hyT, hyx⟩
          have hxy : y = x := Subtype.ext hyx
          exact hxT (hxy ▸ hyT)
        have hxs : x.1 ∈ X' \ Tsite := Finset.mem_sdiff.2 ⟨x.2, hxnot⟩
        exact congrFun heq ⟨x.1, hxs⟩
  have htele := Zcount_telescope s st eo hstep Tsite hTsub
  rw [hTcard] at htele
  have hZpos_r : (0 : ℝ) < (Zcount s st eo X' : ℝ) := Nat.cast_pos.2 hZpos
  have hrq_r : (0 : ℝ) < (p.rq s.q : ℝ) := Nat.cast_pos.2 hrq_pos
  rw [hprob_eq]
  have h1 : (A.card : ℝ) / (Zcount s st eo X' : ℝ) ≤
      (Zcount s st eo (X' \ Tsite) : ℝ) / (Zcount s st eo X' : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.2 hA_le) hZpos_r.le
  refine h1.trans ?_
  rw [div_le_iff₀ hZpos_r]
  have hinv : ((25 : ℝ) / (p.rq s.q : ℝ)) ^ T.card * ((p.rq s.q : ℝ) / 25) ^ T.card = 1 := by
    rw [← mul_pow]
    have : (25 : ℝ) / (p.rq s.q : ℝ) * ((p.rq s.q : ℝ) / 25) = 1 := by field_simp [hrq_r.ne']
    rw [this, one_pow]
  calc
    (Zcount s st eo (X' \ Tsite) : ℝ)
        = ((25 : ℝ) / (p.rq s.q : ℝ)) ^ T.card *
            (((p.rq s.q : ℝ) / 25) ^ T.card * (Zcount s st eo (X' \ Tsite) : ℝ)) := by
      rw [← mul_assoc, hinv, one_mul]
    _ ≤ ((25 : ℝ) / (p.rq s.q : ℝ)) ^ T.card * (Zcount s st eo X' : ℝ) :=
      mul_le_mul_of_nonneg_left htele (by positivity)

/-- Markov bound on reserve sends into a single block `i` using `ExpJointTailStmt.2`. -/
lemma reserve_block_send_tail (hExp : ExpJointTailStmt)
    {X' : Finset s.Site} (hX'sub : X' ⊆ Uunfin s st eo)
    (hrq_pos : 0 < p.rq s.q)
    (hZpos : 0 < Zcount s st eo X')
    (hstep : ∀ Y : Finset s.Site, Y ⊆ X' → ∀ u ∈ Y,
      (p.rq s.q : ℝ) / 25 * (Zcount s st eo (Y.erase u) : ℝ) ≤ (Zcount s st eo Y : ℝ))
    (hshift : (1 : ℝ) / 2 ≤
      (p.ζ / 8 - (((25 : ℝ) * ((1001 : ℝ) / 1000) * p.η) / 3 + p.ζ / 10)) * (s.q : ℝ))
    (i : Fin s.numBlocks) :
    (uniformValid s st eo hZpos).probOf {g : validSub s st eo X' | p.ζ / 2 * (s.q : ℝ) - 2 <
        ((∑ x : {x : s.Site // x ∈ X'}, resSendMult s i x.1 (g.1 x) : ℕ) : ℝ)} ≤
      Real.exp (- p.ζ / 10 * (s.q : ℝ)) := by
  classical
  let Ω := validSub s st eo X'
  let μ := uniformValid s st eo hZpos
  let ι := {x : s.Site // x ∈ X'}
  let κ := Fin (p.rq s.q)
  let choose : ι → κ → Set Ω := fun x c => {g : Ω | g.1 x = c}
  let k : ι → κ → ℕ := fun x c => resSendMult s i x.1 c
  let β : ℝ := (25 : ℝ) / (p.rq s.q : ℝ)
  have hβ_nn : 0 ≤ β := by positivity
  have hdisj : ∀ x ∈ (Finset.univ : Finset ι), ∀ c₁ ∈ (Finset.univ : Finset κ),
      ∀ c₂ ∈ (Finset.univ : Finset κ), c₁ ≠ c₂ → Disjoint (choose x c₁) (choose x c₂) := by
    intro x _ c₁ _ c₂ _ hne
    rw [Set.disjoint_left]
    intro g h1 h2
    exact hne (h1.symm.trans h2)
  have hk_le : ∀ x ∈ (Finset.univ : Finset ι), ∀ c ∈ (Finset.univ : Finset κ), k x c ≤ 2 :=
    fun x _ c _ => resSendMult_le_two s i x.1 c
  have hjoint : ∀ (T : Finset ι) (col : ι → κ), T ⊆ Finset.univ → (∀ x ∈ T, col x ∈ Finset.univ) →
      μ.probOf (⋂ x ∈ T, choose x (col x)) ≤ β ^ T.card :=
    fun T col _ _ => uniform_valid_joint_bound s st eo hrq_pos hZpos hstep T col
  have hmgf := hExp.2 μ Finset.univ Finset.univ choose k β hβ_nn hdisj hk_le hjoint
  have hY_eq : ∀ g : Ω,
      (∑ x : ι, ∑ c : κ, if g ∈ choose x c then (k x c : ℝ) else 0) =
      ((∑ x : ι, resSendMult s i x.1 (g.1 x) : ℕ) : ℝ) := by
    intro g
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (g.1 x)]
    · simp [choose, k]
    · intro c _ hne
      have hnot : g ∉ choose x c := fun h => hne h.symm
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlam_le : β * (∑ x : ι, ∑ c : κ, (k x c : ℝ)) ≤
      (25 : ℝ) * ((1001 : ℝ) / 1000) * p.η * (s.q : ℝ) := by
    have hsum_bound : (∑ x : ι, ∑ c : κ, (k x c : ℝ)) ≤
        ((1001 : ℝ) / 1000) * p.η * (s.q : ℝ) * (p.rq s.q : ℝ) := by
      have hswap : (∑ x : ι, ∑ c : κ, (k x c : ℝ)) =
          ∑ w ∈ s.blockVerts i, ∑ x : ι,
            ((Finset.univ.filter fun c : κ =>
              ∃ u ∈ s.siteMembers x.1, u ∉ s.blockVerts i ∧
                ∃ hadj : s.G.Adj u w,
                  s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some (toResColor p s.q c)).card : ℝ) := by
        have hnat : (∑ x : ι, ∑ c : κ, k x c) =
            ∑ w ∈ s.blockVerts i, ∑ x : ι,
              (Finset.univ.filter fun c : κ =>
                ∃ u ∈ s.siteMembers x.1, u ∉ s.blockVerts i ∧
                  ∃ hadj : s.G.Adj u w,
                    s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some (toResColor p s.q c)).card := by
          trans ∑ x : ι, ∑ w ∈ s.blockVerts i,
              (Finset.univ.filter fun c : κ =>
                ∃ u ∈ s.siteMembers x.1, u ∉ s.blockVerts i ∧
                  ∃ hadj : s.G.Adj u w,
                    s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some (toResColor p s.q c)).card
          · refine Finset.sum_congr rfl fun x _ => ?_
            dsimp only [k, resSendMult]
            simp_rw [Finset.card_filter]
            exact Finset.sum_comm
          · exact Finset.sum_comm
        have hcast : ((∑ x : ι, ∑ c : κ, k x c : ℕ) : ℝ) =
            ∑ x : ι, ∑ c : κ, (k x c : ℝ) := by
          simp_rw [Nat.cast_sum]
        rw [← hcast, hnat]
        simp_rw [Nat.cast_sum]
      rw [hswap]
      have hper_w : ∀ w ∈ s.blockVerts i,
          (∑ x : ι,
            ((Finset.univ.filter fun c : κ =>
              ∃ u ∈ s.siteMembers x.1, u ∉ s.blockVerts i ∧
                ∃ hadj : s.G.Adj u w,
                  s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some (toResColor p s.q c)).card : ℝ)) ≤
            p.η * (p.rq s.q : ℝ) := by
        intro w _
        have h1 : (∑ x : ι,
            ((Finset.univ.filter fun c : κ =>
              ∃ u ∈ s.siteMembers x.1, u ∉ s.blockVerts i ∧
                ∃ hadj : s.G.Adj u w,
                  s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some (toResColor p s.q c)).card : ℝ)) ≤
            ∑ x ∈ X',
              ((Finset.univ.filter fun c : Fin s.q =>
                p.mainN s.q ≤ c.1 ∧ ∃ u ∈ s.siteMembers x, ∃ hadj : s.G.Adj u w,
                  s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c).card : ℝ) := by
          rw [← Finset.sum_attach X']
          refine Finset.sum_le_sum fun x _ => ?_
          have hcard : (Finset.univ.filter fun c : κ =>
              ∃ u ∈ s.siteMembers x.1, u ∉ s.blockVerts i ∧
                ∃ hadj : s.G.Adj u w,
                  s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some (toResColor p s.q c)).card ≤
              (Finset.univ.filter fun c : Fin s.q =>
                p.mainN s.q ≤ c.1 ∧ ∃ u ∈ s.siteMembers x.1, ∃ hadj : s.G.Adj u w,
                  s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c).card := by
            refine Finset.card_le_card_of_injOn (toResColor p s.q) ?_
              (fun _ _ _ _ h => toResColor_injective p s.q h)
            intro c hc
            rcases (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2 with ⟨u, hu, _, hadj, hφ⟩
            exact Finset.mem_coe.2 (Finset.mem_filter.2
              ⟨Finset.mem_univ _, toResColor_ge_mainN p s.q c, u, hu, hadj, hφ⟩)
          exact_mod_cast hcard
        have h2 : (∑ x ∈ X',
            ((Finset.univ.filter fun c : Fin s.q =>
              p.mainN s.q ≤ c.1 ∧ ∃ u ∈ s.siteMembers x, ∃ hadj : s.G.Adj u w,
                s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c).card : ℝ)) ≤
            ∑ x ∈ Uunfin s st eo,
              ((Finset.univ.filter fun c : Fin s.q =>
                p.mainN s.q ≤ c.1 ∧ ∃ u ∈ s.siteMembers x, ∃ hadj : s.G.Adj u w,
                  s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hX'sub fun _ _ _ => Nat.cast_nonneg _
        have h3 := eo.hunfin_res_head w
        refine (h1.trans h2).trans (le_trans (le_of_eq ?_) h3)
        refine Finset.sum_congr ?_ fun x _ => by congr 2
        ext x
        exact ⟨fun hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩,
          fun hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩⟩
      calc
        ∑ w ∈ s.blockVerts i, _ ≤ ∑ _w ∈ s.blockVerts i, (p.η * (p.rq s.q : ℝ)) :=
          Finset.sum_le_sum hper_w
        _ = ((s.blockVerts i).card : ℝ) * (p.η * (p.rq s.q : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((1 + p.ε₀ / TCC4Params.a) * (s.q : ℝ)) * (p.η * (p.rq s.q : ℝ)) :=
          mul_le_mul_of_nonneg_right (s.hblock_card_hi i) (by positivity [p.η_pos])
        _ ≤ ((1001 : ℝ) / 1000 * (s.q : ℝ)) * (p.η * (p.rq s.q : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (block_card_factor_le p) (Nat.cast_nonneg _))
            (by positivity [p.η_pos])
        _ = ((1001 : ℝ) / 1000) * p.η * (s.q : ℝ) * (p.rq s.q : ℝ) := by ring
    have hrq_r : (0 : ℝ) < (p.rq s.q : ℝ) := Nat.cast_pos.2 hrq_pos
    calc
      β * (∑ x : ι, ∑ c : κ, (k x c : ℝ))
          ≤ β * (((1001 : ℝ) / 1000) * p.η * (s.q : ℝ) * (p.rq s.q : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_bound hβ_nn
      _ = (25 : ℝ) * ((1001 : ℝ) / 1000) * p.η * (s.q : ℝ) := by
        dsimp [β]; field_simp [hrq_r.ne']
  let thr : ℝ := p.ζ / 2 * (s.q : ℝ) - 2
  let E : Set Ω := {g : Ω | thr < ((∑ x : ι, resSendMult s i x.1 (g.1 x) : ℕ) : ℝ)}
  have hmarkov : Real.exp (thr / 4) * μ.probOf E ≤
      μ.expect (fun g : Ω => Real.exp (((∑ x : ι, resSendMult s i x.1 (g.1 x) : ℕ) : ℝ) / 4)) := by
    rw [← FinDist.expect_ind, ← FinDist.expect_const_mul]
    refine μ.expect_mono fun g => ?_
    by_cases hg : g ∈ E
    · rw [FinDist.ind_apply_mem hg, mul_one]
      apply Real.exp_le_exp.2
      have hgt : thr < ((∑ x : ι, resSendMult s i x.1 (g.1 x) : ℕ) : ℝ) := hg
      linarith
    · rw [FinDist.ind_apply_notMem hg, mul_zero]
      exact (Real.exp_pos _).le
  have hexp_bd : μ.expect (fun g : Ω =>
      Real.exp (((∑ x : ι, resSendMult s i x.1 (g.1 x) : ℕ) : ℝ) / 4)) ≤
      Real.exp (((25 : ℝ) * ((1001 : ℝ) / 1000) * p.η * (s.q : ℝ)) / 3) := by
    have hcongr : μ.expect (fun g : Ω => Real.exp (((∑ x : ι, resSendMult s i x.1 (g.1 x) : ℕ) : ℝ) / 4)) =
        μ.expect (fun ω : Ω => Real.exp ((∑ v : ι, ∑ c : κ, @ite _ (ω ∈ choose v c) (Classical.propDecidable _) (k v c : ℝ) 0) / 4)) := by
      congr 1; ext g
      rw [← hY_eq g]
      congr 2
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun c _ => ?_
      by_cases h : g ∈ choose x c <;> simp [h]
    rw [hcongr]
    exact hmgf.trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hlam_le (by norm_num)))
  have hfinal : μ.probOf E ≤
      Real.exp (((25 : ℝ) * ((1001 : ℝ) / 1000) * p.η * (s.q : ℝ)) / 3 - thr / 4) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hmarkov.trans hexp_bd
  refine hfinal.trans (Real.exp_le_exp.2 ?_)
  dsimp [thr]
  linarith

/-- Single-dyadic-class overflow tail `(R4)` for fixed `(i, j, c)`. -/
lemma reserve_dyadic_tail {X' : Finset s.Site} (_hX'sub : X' ⊆ Uunfin s st eo)
    (hrq_pos : 0 < p.rq s.q) (hZpos : 0 < Zcount s st eo X')
    (hstep : ∀ Y : Finset s.Site, Y ⊆ X' → ∀ u ∈ Y,
      (p.rq s.q : ℝ) / 25 * (Zcount s st eo (Y.erase u) : ℝ) ≤ (Zcount s st eo Y : ℝ))
    (i : Fin s.numBlocks) (j : ℕ) (c : Fin (p.rq s.q)) :
    (uniformValid s st eo hZpos).probOf {g : validSub s st eo X' | dyadicCap s st eo i j ≤
        (Finset.univ.filter fun x : {x : s.Site // x ∈ X'} =>
          x.1 ∈ dyadicClass s st eo i j ∧ g.1 x = c).card} ≤
      ((25 : ℝ) * Real.exp 1 / 5000) ^ (5 + j) := by
  classical
  let Ω := validSub s st eo X'
  let μ := uniformValid s st eo hZpos
  let k := dyadicCap s st eo i j
  let nj := (dyadicClass s st eo i j).card
  let S : Finset {x : s.Site // x ∈ X'} := Finset.univ.filter fun x => x.1 ∈ dyadicClass s st eo i j
  have hk_ge : 5 + j ≤ k := by dsimp [k, dyadicCap]; omega
  have hk_pos : 0 < k := by omega
  have hS_card_le : S.card ≤ nj := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
    intro x hx
    exact Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
  -- Event inclusion into union over `T ∈ S.powersetCard k`
  have hsub : {g : Ω | k ≤ (Finset.univ.filter fun x : {x : s.Site // x ∈ X'} =>
        x.1 ∈ dyadicClass s st eo i j ∧ g.1 x = c).card} ⊆
      ⋃ T ∈ S.powersetCard k, ⋂ x ∈ T, {g : Ω | g.1 x = c} := by
    intro g hg
    let Fg := Finset.univ.filter fun x : {x : s.Site // x ∈ X'} =>
      x.1 ∈ dyadicClass s st eo i j ∧ g.1 x = c
    have hFg_sub : Fg ⊆ S := fun x hx =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2.1⟩
    obtain ⟨T, hTFg, hTcard⟩ := Finset.exists_subset_card_eq (s := Fg) (n := k) hg
    refine Set.mem_biUnion (Finset.mem_powersetCard.2 ⟨hTFg.trans hFg_sub, hTcard⟩) ?_
    refine Set.mem_iInter₂.2 fun x hxT => ?_
    exact (Finset.mem_filter.1 (hTFg hxT)).2.2
  have hprob_le : μ.probOf {g : Ω | k ≤ (Finset.univ.filter fun x : {x : s.Site // x ∈ X'} =>
        x.1 ∈ dyadicClass s st eo i j ∧ g.1 x = c).card} ≤
      (nj.choose k : ℝ) * ((25 : ℝ) / (p.rq s.q : ℝ)) ^ k := by
    calc
      μ.probOf _ ≤ μ.probOf (⋃ T ∈ S.powersetCard k, ⋂ x ∈ T, {g : Ω | g.1 x = c}) :=
        μ.probOf_mono hsub
      _ ≤ ∑ T ∈ S.powersetCard k, μ.probOf (⋂ x ∈ T, {g : Ω | g.1 x = c}) :=
        μ.probOf_biUnion_le _ _
      _ ≤ ∑ T ∈ S.powersetCard k, ((25 : ℝ) / (p.rq s.q : ℝ)) ^ k := by
        refine Finset.sum_le_sum fun T hT => ?_
        have hTcard : T.card = k := (Finset.mem_powersetCard.1 hT).2
        have hb := uniform_valid_joint_bound s st eo hrq_pos hZpos hstep T (fun _ => c)
        rwa [hTcard] at hb
      _ = ((S.powersetCard k).card : ℝ) * ((25 : ℝ) / (p.rq s.q : ℝ)) ^ k := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = (S.card.choose k : ℝ) * ((25 : ℝ) / (p.rq s.q : ℝ)) ^ k := by
        rw [Finset.card_powersetCard]
      _ ≤ (nj.choose k : ℝ) * ((25 : ℝ) / (p.rq s.q : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.choose_le_choose k hS_card_le)) (by positivity)
  have hrq_r : (0 : ℝ) < (p.rq s.q : ℝ) := Nat.cast_pos.2 hrq_pos
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk_pos
  have hbase_le : Real.exp 1 * (nj : ℝ) / (k : ℝ) * ((25 : ℝ) / (p.rq s.q : ℝ)) ≤
      (25 : ℝ) * Real.exp 1 / 5000 := by
    have hk_lower : 5000 * (nj : ℝ) / (p.rq s.q : ℝ) ≤ (k : ℝ) := by
      have h1 : 5000 * (nj : ℝ) / (p.rq s.q : ℝ) <
          (Nat.floor (5000 * (nj : ℝ) / (p.rq s.q : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (Nat.floor (5000 * (nj : ℝ) / (p.rq s.q : ℝ)) : ℝ) + 1 ≤ (k : ℝ) := by
        dsimp [k, dyadicCap, nj]; push_cast; linarith
      linarith
    have hmul : 5000 * (nj : ℝ) ≤ (k : ℝ) * (p.rq s.q : ℝ) := by
      rwa [div_le_iff₀ hrq_r] at hk_lower
    have hdiv_nj : (nj : ℝ) / ((k : ℝ) * (p.rq s.q : ℝ)) ≤ (1 : ℝ) / 5000 := by
      rw [div_le_iff₀ (mul_pos hk_r hrq_r)]
      linarith
    calc
      Real.exp 1 * (nj : ℝ) / (k : ℝ) * ((25 : ℝ) / (p.rq s.q : ℝ))
          = (25 : ℝ) * Real.exp 1 * ((nj : ℝ) / ((k : ℝ) * (p.rq s.q : ℝ))) := by
        field_simp [hk_r.ne', hrq_r.ne']
      _ ≤ (25 : ℝ) * Real.exp 1 * ((1 : ℝ) / 5000) :=
        mul_le_mul_of_nonneg_left hdiv_nj (by positivity [Real.exp_pos 1])
      _ = (25 : ℝ) * Real.exp 1 / 5000 := by ring
  have hbase_lt1 : (25 : ℝ) * Real.exp 1 / 5000 ≤ 1 := by
    have := reserve_dyadic_base_lt; linarith
  calc
    μ.probOf _ ≤ (nj.choose k : ℝ) * ((25 : ℝ) / (p.rq s.q : ℝ)) ^ k := hprob_le
    _ ≤ (Real.exp 1 * (nj : ℝ) / (k : ℝ)) ^ k * ((25 : ℝ) / (p.rq s.q : ℝ)) ^ k :=
      mul_le_mul_of_nonneg_right (choose_le_exp_div_pow nj k hk_pos) (by positivity)
    _ = (Real.exp 1 * (nj : ℝ) / (k : ℝ) * ((25 : ℝ) / (p.rq s.q : ℝ))) ^ k := (mul_pow _ _ _).symm
    _ ≤ ((25 : ℝ) * Real.exp 1 / 5000) ^ k :=
      pow_le_pow_left₀ (by positivity [Real.exp_pos 1]) hbase_le k
    _ ≤ ((25 : ℝ) * Real.exp 1 / 5000) ^ (5 + j) :=
      pow_le_pow_of_le_one (by positivity [Real.exp_pos 1]) hbase_lt1 hk_ge

/-- One-vertex hereditary reserve extension step:
`(r_q / 25) * Z(X \ {v}) ≤ Z(X)` for every `v ∈ X ⊆ Uunfin`. -/
lemma reserve_extension_step (hExp : ExpJointTailStmt)
    {X : Finset s.Site} (hXsub : X ⊆ Uunfin s st eo) {v : s.Site} (hv : v ∈ X)
    (hrq99 : (99 : ℝ) / 100 * p.r * (s.q : ℝ) ≤ (p.rq s.q : ℝ))
    (hsend_lin : 2 * (s.q : ℝ) * Real.exp (- p.ζ / 10 * (s.q : ℝ)) ≤ (1 : ℝ) / 1000)
    (hshift : (1 : ℝ) / 2 ≤
      (p.ζ / 8 - (((25 : ℝ) * ((1001 : ℝ) / 1000) * p.η) / 3 + p.ζ / 10)) * (s.q : ℝ))
    (hZpos : 0 < Zcount s st eo (X.erase v))
    (hstep : ∀ Y : Finset s.Site, Y ⊆ X.erase v → ∀ u ∈ Y,
      (p.rq s.q : ℝ) / 25 * (Zcount s st eo (Y.erase u) : ℝ) ≤ (Zcount s st eo Y : ℝ)) :
    (p.rq s.q : ℝ) / 25 * (Zcount s st eo (X.erase v) : ℝ) ≤ (Zcount s st eo X : ℝ) := by
  classical
  let X' := X.erase v
  have hX'sub : X' ⊆ Uunfin s st eo := (Finset.erase_subset v X).trans hXsub
  have hq_pos : (0 : ℝ) < (s.q : ℝ) := by
    have : 0 < s.q := by have := s.hq_lo; omega
    exact_mod_cast this
  have hrq_pos_r : (0 : ℝ) < (p.rq s.q : ℝ) := lt_of_lt_of_le (by positivity [p.r_pos]) hrq99
  have hrq_pos : 0 < p.rq s.q := by exact_mod_cast hrq_pos_r
  have hZpos_r : (0 : ℝ) < (Zcount s st eo X' : ℝ) := Nat.cast_pos.2 hZpos
  let Ω := validSub s st eo X'
  have : Nonempty Ω := validSub_nonempty s st eo hZpos
  let μ : FinDist Ω := uniformValid s st eo hZpos
  have hμ_eq : μ = FinDist.uniform Ω := by rfl
  have hcardΩ : (Fintype.card Ω : ℝ) = (Zcount s st eo X' : ℝ) := by
    dsimp [Ω, validSub, Zcount]; rw [Fintype.card_coe]
  let Bad1 : Ω → Fin (p.rq s.q) → Prop := fun g c =>
    ∃ x : {x : s.Site // x ∈ X'}, s.H.Adj v x.1 ∧ g.1 x = c
  let Bad2 : Fin (p.rq s.q) → Prop := fun c =>
    ∃ w : Fin s.N, resSendsTo s v c w ∧ st.cap (.inl w) = 1
  let Bad3 : Ω → Fin (p.rq s.q) → Prop := fun g c =>
    ∃ w : Fin s.N, resSendsTo s v c w ∧ ∃ x : {x : s.Site // x ∈ X'}, resSendsTo s x.1 (g.1 x) w
  let Bad4 : Ω → Fin (p.rq s.q) → Prop := fun g c =>
    ∃ i : Fin s.numBlocks, s.cutRatio i < TCC4Params.κ ∧
      ∃ j : ℕ, v ∈ dyadicClass s st eo i j ∧
        dyadicCap s st eo i j ≤
          (Finset.univ.filter fun x : {x : s.Site // x ∈ X'} =>
            x.1 ∈ dyadicClass s st eo i j ∧ g.1 x = c).card
  let Bad5 : Ω → Prop := fun g =>
    ∃ i ∈ activeBlocks s v,
      p.ζ / 2 * (s.q : ℝ) - 2 <
        ((∑ x : {x : s.Site // x ∈ X'}, resSendMult s i x.1 (g.1 x) : ℕ) : ℝ)
  -- Deterministic validity of `extendAssign` outside `Bad1..Bad5`
  have hext_valid : ∀ (g : Ω) (c : Fin (p.rq s.q)),
      ¬ Bad1 g c → ¬ Bad2 c → ¬ Bad3 g c → ¬ Bad4 g c → ¬ Bad5 g →
      IsValidReserve s st eo X (extendAssign s g.1 c) := by
    intro g c h1 h2 h3 h4 h5
    rcases (Finset.mem_filter.1 g.2).2 with ⟨hR1, hR2, hR3, hR4, hR5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x₁ x₂ hadj
      by_cases hx1 : x₁.1 = v
      · have hx2 : x₂.1 ≠ v := fun h2' => by
          rw [hx1, h2'] at hadj
          exact s.H.loopless.irrefl v hadj
        rw [show x₁ = ⟨v, hv⟩ from Subtype.ext hx1, extendAssign_self s hv,
          extendAssign_ne s g.1 c x₂ hx2]
        intro heq
        exact h1 ⟨⟨x₂.1, Finset.mem_erase.2 ⟨hx2, x₂.2⟩⟩, hx1 ▸ hadj, heq.symm⟩
      · by_cases hx2 : x₂.1 = v
        · rw [extendAssign_ne s g.1 c x₁ hx1, show x₂ = ⟨v, hv⟩ from Subtype.ext hx2,
            extendAssign_self s hv]
          intro heq
          exact h1 ⟨⟨x₁.1, Finset.mem_erase.2 ⟨hx1, x₁.2⟩⟩, (hx2 ▸ hadj).symm, heq⟩
        · rw [extendAssign_ne s g.1 c x₁ hx1, extendAssign_ne s g.1 c x₂ hx2]
          exact hR1 ⟨x₁.1, Finset.mem_erase.2 ⟨hx1, x₁.2⟩⟩
            ⟨x₂.1, Finset.mem_erase.2 ⟨hx2, x₂.2⟩⟩ hadj
    · intro x w hs
      by_cases hx : x.1 = v
      · rw [show x = ⟨v, hv⟩ from Subtype.ext hx, extendAssign_self s hv] at hs
        intro hcap; exact h2 ⟨w, hs, hcap⟩
      · rw [extendAssign_ne s g.1 c x hx] at hs
        exact hR2 ⟨x.1, Finset.mem_erase.2 ⟨hx, x.2⟩⟩ w hs
    · intro x₁ x₂ w hne hs1 hs2
      by_cases hx1 : x₁.1 = v
      · have hx2 : x₂.1 ≠ v := fun h => hne (Subtype.ext (hx1.trans h.symm))
        rw [show x₁ = ⟨v, hv⟩ from Subtype.ext hx1, extendAssign_self s hv] at hs1
        rw [extendAssign_ne s g.1 c x₂ hx2] at hs2
        exact h3 ⟨w, hs1, ⟨x₂.1, Finset.mem_erase.2 ⟨hx2, x₂.2⟩⟩, hs2⟩
      · by_cases hx2 : x₂.1 = v
        · rw [extendAssign_ne s g.1 c x₁ hx1] at hs1
          rw [show x₂ = ⟨v, hv⟩ from Subtype.ext hx2, extendAssign_self s hv] at hs2
          exact h3 ⟨w, hs2, ⟨x₁.1, Finset.mem_erase.2 ⟨hx1, x₁.2⟩⟩, hs1⟩
        · rw [extendAssign_ne s g.1 c x₁ hx1] at hs1
          rw [extendAssign_ne s g.1 c x₂ hx2] at hs2
          exact hR3 ⟨x₁.1, Finset.mem_erase.2 ⟨hx1, x₁.2⟩⟩
            ⟨x₂.1, Finset.mem_erase.2 ⟨hx2, x₂.2⟩⟩ w
            (fun heq => hne (Subtype.ext (congrArg (Subtype.val : {x : s.Site // x ∈ X'} → s.Site) heq))) hs1 hs2
    · intro i hsmall j c'
      let S_X := Finset.univ.filter fun x : {x : s.Site // x ∈ X} =>
        x.1 ∈ dyadicClass s st eo i j ∧ extendAssign s g.1 c x = c'
      let S_X' := Finset.univ.filter fun x : {x : s.Site // x ∈ X'} =>
        x.1 ∈ dyadicClass s st eo i j ∧ g.1 x = c'
      change S_X.card ≤ dyadicCap s st eo i j
      have hcard_erase : (S_X.erase ⟨v, hv⟩).card ≤ S_X'.card := by
        have hsub : S_X.erase ⟨v, hv⟩ ⊆ S_X'.image (fun x => ⟨x.1, Finset.mem_of_mem_erase x.2⟩) := by
          intro x hx
          rcases Finset.mem_erase.1 hx with ⟨hne, hxS⟩
          have hne_val : x.1 ≠ v := fun h => hne (Subtype.ext h)
          rcases (Finset.mem_filter.1 hxS).2 with ⟨hdy, hext⟩
          rw [extendAssign_ne s g.1 c x hne_val] at hext
          exact Finset.mem_image.2 ⟨⟨x.1, Finset.mem_erase.2 ⟨hne_val, x.2⟩⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hdy, hext⟩, Subtype.ext rfl⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      by_cases hv_mem : ⟨v, hv⟩ ∈ S_X
      · have hv_prop := (Finset.mem_filter.1 hv_mem).2
        rw [extendAssign_self s hv] at hv_prop
        have hc' : c' = c := hv_prop.2.symm
        subst hc'
        have hlt : S_X'.card < dyadicCap s st eo i j :=
          lt_of_not_ge fun hge => h4 ⟨i, hsmall, j, hv_prop.1, hge⟩
        have hsucc : S_X.card = (S_X.erase ⟨v, hv⟩).card + 1 :=
          (Finset.card_erase_add_one hv_mem).symm
        omega
      · have heq : S_X.erase ⟨v, hv⟩ = S_X := Finset.erase_eq_of_notMem hv_mem
        rw [← heq]
        exact hcard_erase.trans (hR4 i hsmall j c')
    · intro i
      have hsum_split : (∑ x : {x : s.Site // x ∈ X}, resSendMult s i x.1 (extendAssign s g.1 c x)) =
          resSendMult s i v c + ∑ x : {x : s.Site // x ∈ X'}, resSendMult s i x.1 (g.1 x) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨v, hv⟩ : {x : s.Site // x ∈ X})),
          extendAssign_self s hv]
        congr 1
        symm
        refine Finset.sum_bij (fun (x : {x : s.Site // x ∈ X'}) _ =>
            (⟨x.1, Finset.mem_of_mem_erase x.2⟩ : {x : s.Site // x ∈ X})) ?_ ?_ ?_ ?_
        · intro x _
          exact Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 x.2).1 (congrArg Subtype.val h),
            Finset.mem_univ _⟩
        · intro x₁ _ x₂ _ h
          exact Subtype.ext (congrArg (Subtype.val : {x : s.Site // x ∈ X} → s.Site) h)
        · intro y hy
          rcases Finset.mem_erase.1 hy with ⟨hne, _⟩
          have hne_val : y.1 ≠ v := fun h => hne (Subtype.ext h)
          exact ⟨⟨y.1, Finset.mem_erase.2 ⟨hne_val, y.2⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩
        · intro x _
          have hne_val : x.1 ≠ v := (Finset.mem_erase.1 x.2).1
          rw [extendAssign_ne s g.1 c ⟨x.1, Finset.mem_of_mem_erase x.2⟩ hne_val]
      rw [hsum_split, Nat.cast_add]
      by_cases hm0 : resSendMult s i v c = 0
      · rw [hm0, Nat.cast_zero, zero_add]
        exact hR5 i
      · have hact : i ∈ activeBlocks s v :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, c, Nat.pos_of_ne_zero hm0⟩
        have hnot_hi : ((∑ x : {x : s.Site // x ∈ X'}, resSendMult s i x.1 (g.1 x) : ℕ) : ℝ) ≤
            p.ζ / 2 * (s.q : ℝ) - 2 :=
          le_of_not_gt fun hgt => h5 ⟨i, hact, hgt⟩
        have hm2 : (resSendMult s i v c : ℝ) ≤ 2 := by exact_mod_cast resSendMult_le_two s i v c
        linarith
  -- Now bound the 5 average bad-pair counts over `Ω × Fin (p.rq s.q)`!
  let N1 : ℝ := ((Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad1 gc.1 gc.2).card : ℝ)
  let N2 : ℝ := ((Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad2 gc.2).card : ℝ)
  let N3 : ℝ := ((Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad3 gc.1 gc.2).card : ℝ)
  let N4 : ℝ := ((Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad4 gc.1 gc.2).card : ℝ)
  let N5 : ℝ := ((Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad5 gc.1).card : ℝ)
  -- Bound 1: `N1 ≤ (2 / 1000) * Z(X') * r_q`
  have hN1 : N1 ≤ (2 : ℝ) / 1000 * ((Zcount s st eo X' : ℝ) * (p.rq s.q : ℝ)) := by
    have hper_g : ∀ g : Ω,
        ((Finset.univ.filter fun c : Fin (p.rq s.q) => Bad1 g c).card : ℝ) ≤ p.η * (s.q : ℝ) := by
      intro g
      have hsub : (Finset.univ.filter fun c : Fin (p.rq s.q) => Bad1 g c) ⊆
          (Finset.univ.filter fun x : {x : s.Site // x ∈ X'} => s.H.Adj v x.1).image g.1 := by
        intro c hc
        rcases (Finset.mem_filter.1 hc).2 with ⟨x, hadj, hgc⟩
        exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩, hgc⟩
      have hcard_le : (Finset.univ.filter fun c : Fin (p.rq s.q) => Bad1 g c).card ≤
          (Finset.univ.filter fun y : s.Site => s.H.Adj v y ∧ fMain s st eo y = none).card := by
        calc
          _ ≤ ((Finset.univ.filter fun x : {x : s.Site // x ∈ X'} => s.H.Adj v x.1).image g.1).card :=
            Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter fun x : {x : s.Site // x ∈ X'} => s.H.Adj v x.1).card :=
            Finset.card_image_le
          _ ≤ (Finset.univ.filter fun y : s.Site => s.H.Adj v y ∧ fMain s st eo y = none).card := by
            refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
            intro x hx
            have hadj := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
            have hunf := (Finset.mem_filter.1 (hX'sub x.2)).2
            exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj, hunf⟩)
      exact (Nat.cast_le.2 hcard_le).trans (eo.hunfin_deg v)
    have hN1_eq : N1 = ∑ g : Ω, ((Finset.univ.filter fun c : Fin (p.rq s.q) => Bad1 g c).card : ℝ) := by
      dsimp [N1]
      rw [← Nat.cast_sum]
      congr 1
      simp_rw [Finset.card_filter]
      rw [Fintype.sum_prod_type]
    have hη_le : p.η * (s.q : ℝ) ≤ (2 : ℝ) / 1000 * (p.rq s.q : ℝ) := by
      have hdiv := η_div_r p
      have hη_eq : p.η = (1 : ℝ) / 1000 * p.r := by
        have hr := p.r_pos.ne'
        rw [div_eq_iff hr] at hdiv
        linarith
      rw [hη_eq]
      nlinarith [hrq99, p.r_pos, hq_pos]
    rw [hN1_eq]
    calc
      ∑ g : Ω, ((Finset.univ.filter fun c : Fin (p.rq s.q) => Bad1 g c).card : ℝ)
          ≤ ∑ _g : Ω, ((2 : ℝ) / 1000 * (p.rq s.q : ℝ)) :=
        Finset.sum_le_sum fun g _ => (hper_g g).trans hη_le
      _ = (Fintype.card Ω : ℝ) * ((2 : ℝ) / 1000 * (p.rq s.q : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (2 : ℝ) / 1000 * ((Zcount s st eo X' : ℝ) * (p.rq s.q : ℝ)) := by rw [hcardΩ]; ring
  -- Bound 2: `N2 ≤ (9 / 10) * Z(X') * r_q`
  have hN2 : N2 ≤ (9 : ℝ) / 10 * ((Zcount s st eo X' : ℝ) * (p.rq s.q : ℝ)) := by
    have hbad2_card : ((Finset.univ.filter fun c : Fin (p.rq s.q) => Bad2 c).card : ℝ) ≤
        (9 : ℝ) / 10 * (p.rq s.q : ℝ) := by
      have hsub : (Finset.univ.filter fun c : Fin (p.rq s.q) => Bad2 c) ⊆
          (s.siteMembers v).biUnion fun u =>
            Finset.univ.filter fun c : Fin (p.rq s.q) =>
              ∃ w : Fin s.N, s.realHead u (toResColor p s.q c) = some w ∧ st.cap (.inl w) = 1 := by
        intro c hc
        rcases (Finset.mem_filter.1 hc).2 with ⟨w, ⟨u, hu, hadj, hφ⟩, hcap⟩
        exact Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2
          ⟨Finset.mem_univ _, w, (realHead_eq_some_iff s u w _).2 ⟨hadj, hφ⟩, hcap⟩⟩
      have hper_u : ∀ u ∈ s.siteMembers v,
          ((Finset.univ.filter fun c : Fin (p.rq s.q) =>
            ∃ w : Fin s.N, s.realHead u (toResColor p s.q c) = some w ∧ st.cap (.inl w) = 1).card : ℝ) ≤
          (45 : ℝ) / 100 * (p.rq s.q : ℝ) := by
        intro u _
        have hinj : (Finset.univ.filter fun c : Fin (p.rq s.q) =>
            ∃ w : Fin s.N, s.realHead u (toResColor p s.q c) = some w ∧ st.cap (.inl w) = 1).card ≤
            (Finset.univ.filter fun c : Fin s.q =>
              p.mainN s.q ≤ c.1 ∧ ∃ w : Fin s.N, s.realHead u c = some w ∧ st.cap (.inl w) = 1).card := by
          refine Finset.card_le_card_of_injOn (toResColor p s.q) ?_
            (fun _ _ _ _ h => toResColor_injective p s.q h)
          intro c hc
          rcases (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2 with ⟨w, hrh, hcap⟩
          exact Finset.mem_coe.2 (Finset.mem_filter.2
            ⟨Finset.mem_univ _, toResColor_ge_mainN p s.q c, w, hrh, hcap⟩)
        exact (Nat.cast_le.2 hinj).trans (st.hreserve_flags u)
      calc
        ((Finset.univ.filter fun c : Fin (p.rq s.q) => Bad2 c).card : ℝ)
            ≤ ∑ u ∈ s.siteMembers v, ((Finset.univ.filter fun c : Fin (p.rq s.q) =>
                ∃ w : Fin s.N, s.realHead u (toResColor p s.q c) = some w ∧ st.cap (.inl w) = 1).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ s.siteMembers v, ((45 : ℝ) / 100 * (p.rq s.q : ℝ)) := Finset.sum_le_sum hper_u
        _ = ((s.siteMembers v).card : ℝ) * ((45 : ℝ) / 100 * (p.rq s.q : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * ((45 : ℝ) / 100 * (p.rq s.q : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast siteMembers_card_le_two s v) (by positivity)
        _ = (9 : ℝ) / 10 * (p.rq s.q : ℝ) := by ring
    have hN2_eq : N2 = (Zcount s st eo X' : ℝ) *
        ((Finset.univ.filter fun c : Fin (p.rq s.q) => Bad2 c).card : ℝ) := by
      dsimp [N2]
      rw [← hcardΩ, ← Nat.cast_mul]
      congr 1
      have hset : (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad2 gc.2) =
          (Finset.univ : Finset Ω) ×ˢ (Finset.univ.filter fun c : Fin (p.rq s.q) => Bad2 c) := by
        ext ⟨g, c⟩; simp
      rw [hset, Finset.card_product, Finset.card_univ]
    rw [hN2_eq]
    calc
      (Zcount s st eo X' : ℝ) * ((Finset.univ.filter fun c : Fin (p.rq s.q) => Bad2 c).card : ℝ)
          ≤ (Zcount s st eo X' : ℝ) * ((9 : ℝ) / 10 * (p.rq s.q : ℝ)) :=
        mul_le_mul_of_nonneg_left hbad2_card hZpos_r.le
      _ = (9 : ℝ) / 10 * ((Zcount s st eo X' : ℝ) * (p.rq s.q : ℝ)) := by ring
  -- Bound 3: `N3 ≤ (50 * p.η) * Z(X') * r_q`
  have hN3 : N3 ≤ 50 * p.η * ((Zcount s st eo X' : ℝ) * (p.rq s.q : ℝ)) := by
    have hper_c : ∀ c : Fin (p.rq s.q), μ.probOf {g : Ω | Bad3 g c} ≤ 50 * p.η := by
      intro c
      let Wc := Finset.univ.filter fun w : Fin s.N => resSendsTo s v c w
      have hsub : {g : Ω | Bad3 g c} ⊆
          ⋃ w ∈ Wc, {g : Ω | ∃ x : {x : s.Site // x ∈ X'}, resSendsTo s x.1 (g.1 x) w} := by
        intro g hg
        rcases hg with ⟨w, hvw, x, hxw⟩
        exact Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvw⟩) ⟨x, hxw⟩
      have hper_w : ∀ w : Fin s.N,
          μ.probOf {g : Ω | ∃ x : {x : s.Site // x ∈ X'}, resSendsTo s x.1 (g.1 x) w} ≤
            25 * p.η := by
        intro w
        have hsubw : {g : Ω | ∃ x : {x : s.Site // x ∈ X'}, resSendsTo s x.1 (g.1 x) w} ⊆
            ⋃ x : {x : s.Site // x ∈ X'},
              ⋃ c' ∈ Finset.univ.filter (fun c' : Fin (p.rq s.q) => resSendsTo s x.1 c' w),
                {g : Ω | g.1 x = c'} := by
          intro g hg
          rcases hg with ⟨x, hxw⟩
          exact Set.mem_iUnion.2 ⟨x, Set.mem_biUnion
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxw⟩) rfl⟩
        have hprob_w : μ.probOf {g : Ω | ∃ x : {x : s.Site // x ∈ X'}, resSendsTo s x.1 (g.1 x) w} ≤
            ∑ x : {x : s.Site // x ∈ X'},
              ∑ c' ∈ Finset.univ.filter (fun c' : Fin (p.rq s.q) => resSendsTo s x.1 c' w),
                ((25 : ℝ) / (p.rq s.q : ℝ)) := by
          calc
            μ.probOf _ ≤ μ.probOf (⋃ x ∈ (Finset.univ : Finset {x : s.Site // x ∈ X'}),
                ⋃ c' ∈ Finset.univ.filter (fun c' : Fin (p.rq s.q) => resSendsTo s x.1 c' w),
                  {g : Ω | g.1 x = c'}) := by
              refine μ.probOf_mono fun g hg => ?_
              rcases hg with ⟨x, hxw⟩
              exact Set.mem_biUnion (Finset.mem_univ x)
                (Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxw⟩) rfl)
            _ ≤ ∑ x : {x : s.Site // x ∈ X'}, μ.probOf (⋃ c' ∈ Finset.univ.filter
                (fun c' : Fin (p.rq s.q) => resSendsTo s x.1 c' w), {g : Ω | g.1 x = c'}) :=
              μ.probOf_biUnion_le _ _
            _ ≤ ∑ x : {x : s.Site // x ∈ X'},
                ∑ c' ∈ Finset.univ.filter (fun c' : Fin (p.rq s.q) => resSendsTo s x.1 c' w),
                  μ.probOf {g : Ω | g.1 x = c'} :=
              Finset.sum_le_sum fun x _ => μ.probOf_biUnion_le _ _
            _ ≤ ∑ x : {x : s.Site // x ∈ X'},
                ∑ c' ∈ Finset.univ.filter (fun c' : Fin (p.rq s.q) => resSendsTo s x.1 c' w),
                  ((25 : ℝ) / (p.rq s.q : ℝ)) := by
              refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun c' _ => ?_
              have hb := uniform_valid_joint_bound s st eo hrq_pos hZpos hstep {x} (fun _ => c')
              simpa using hb
        have hsum_res : (∑ x : {x : s.Site // x ∈ X'},
            ((Finset.univ.filter fun c' : Fin (p.rq s.q) => resSendsTo s x.1 c' w).card : ℝ)) ≤
            p.η * (p.rq s.q : ℝ) := by
          have h1 : (∑ x : {x : s.Site // x ∈ X'},
              ((Finset.univ.filter fun c' : Fin (p.rq s.q) => resSendsTo s x.1 c' w).card : ℝ)) ≤
              ∑ x ∈ X', ((Finset.univ.filter fun c' : Fin s.q =>
                p.mainN s.q ≤ c'.1 ∧ ∃ u ∈ s.siteMembers x, ∃ hadj : s.G.Adj u w,
                  s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c').card : ℝ) := by
            rw [← Finset.sum_attach X']
            refine Finset.sum_le_sum fun x _ => ?_
            have hinj : (Finset.univ.filter fun c' : Fin (p.rq s.q) => resSendsTo s x.1 c' w).card ≤
                (Finset.univ.filter fun c' : Fin s.q =>
                  p.mainN s.q ≤ c'.1 ∧ ∃ u ∈ s.siteMembers x.1, ∃ hadj : s.G.Adj u w,
                    s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c').card := by
              refine Finset.card_le_card_of_injOn (toResColor p s.q) ?_
                (fun _ _ _ _ h => toResColor_injective p s.q h)
              intro c' hc'
              rcases (Finset.mem_filter.1 (Finset.mem_coe.1 hc')).2 with ⟨u, hu, hadj, hφ⟩
              exact Finset.mem_coe.2 (Finset.mem_filter.2
                ⟨Finset.mem_univ _, toResColor_ge_mainN p s.q c', u, hu, hadj, hφ⟩)
            exact_mod_cast hinj
          have h2 : (∑ x ∈ X', ((Finset.univ.filter fun c' : Fin s.q =>
              p.mainN s.q ≤ c'.1 ∧ ∃ u ∈ s.siteMembers x, ∃ hadj : s.G.Adj u w,
                s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c').card : ℝ)) ≤
              ∑ x ∈ Uunfin s st eo, ((Finset.univ.filter fun c' : Fin s.q =>
                p.mainN s.q ≤ c'.1 ∧ ∃ u ∈ s.siteMembers x, ∃ hadj : s.G.Adj u w,
                  s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c').card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hX'sub fun _ _ _ => Nat.cast_nonneg _
          have h3 := eo.hunfin_res_head w
          refine (h1.trans h2).trans (le_trans (le_of_eq ?_) h3)
          refine Finset.sum_congr ?_ fun x _ => by congr 2
          ext x
          exact ⟨fun hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩,
            fun hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩⟩
        calc
          μ.probOf _ ≤ ∑ x : {x : s.Site // x ∈ X'},
              ((Finset.univ.filter fun c' : Fin (p.rq s.q) => resSendsTo s x.1 c' w).card : ℝ) *
                ((25 : ℝ) / (p.rq s.q : ℝ)) := by
            refine hprob_w.trans_eq (Finset.sum_congr rfl fun x _ => ?_)
            rw [Finset.sum_const, nsmul_eq_mul]
          _ = (∑ x : {x : s.Site // x ∈ X'},
              ((Finset.univ.filter fun c' : Fin (p.rq s.q) => resSendsTo s x.1 c' w).card : ℝ)) *
                ((25 : ℝ) / (p.rq s.q : ℝ)) := (Finset.sum_mul _ _ _).symm
          _ ≤ (p.η * (p.rq s.q : ℝ)) * ((25 : ℝ) / (p.rq s.q : ℝ)) :=
            mul_le_mul_of_nonneg_right hsum_res (by positivity)
          _ = 25 * p.η := by field_simp [hrq_pos_r.ne']
      calc
        μ.probOf {g : Ω | Bad3 g c}
            ≤ μ.probOf (⋃ w ∈ Wc, {g : Ω | ∃ x : {x : s.Site // x ∈ X'}, resSendsTo s x.1 (g.1 x) w}) :=
          μ.probOf_mono hsub
        _ ≤ ∑ w ∈ Wc, μ.probOf {g : Ω | ∃ x : {x : s.Site // x ∈ X'}, resSendsTo s x.1 (g.1 x) w} :=
          μ.probOf_biUnion_le _ _
        _ ≤ ∑ _w ∈ Wc, (25 * p.η) := Finset.sum_le_sum fun w _ => hper_w w
        _ = (Wc.card : ℝ) * (25 * p.η) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (25 * p.η) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast resSendsTo_heads_card_le_two s v c) (by positivity [p.η_pos])
        _ = 50 * p.η := by ring
    have hN3_eq : N3 = (Zcount s st eo X' : ℝ) * ∑ c : Fin (p.rq s.q), μ.probOf {g : Ω | Bad3 g c} := by
      have hcard_c : ∀ c : Fin (p.rq s.q),
          ((Finset.univ.filter fun g : Ω => Bad3 g c).card : ℝ) =
          (Zcount s st eo X' : ℝ) * μ.probOf {g : Ω | Bad3 g c} := by
        intro c
        rw [hμ_eq, uniform_probOf_eq_card_div, hcardΩ, mul_div_cancel₀ _ hZpos_r.ne']
        congr 2; ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      rw [Finset.mul_sum]
      simp_rw [← hcard_c]
      dsimp [N3]
      rw [← Nat.cast_sum]
      congr 1
      simp_rw [Finset.card_filter]
      rw [Fintype.sum_prod_type_right]
    rw [hN3_eq]
    calc
      (Zcount s st eo X' : ℝ) * ∑ c : Fin (p.rq s.q), μ.probOf {g : Ω | Bad3 g c}
          ≤ (Zcount s st eo X' : ℝ) * ∑ _c : Fin (p.rq s.q), (50 * p.η) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hper_c c) hZpos_r.le
      _ = 50 * p.η * ((Zcount s st eo X' : ℝ) * (p.rq s.q : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Bound 4: `N4 ≤ (2 * (25 * e / 5000)^5 / b) * Z(X') * r_q`
  have hN4 : N4 ≤
      (2 * ((25 : ℝ) * Real.exp 1 / 5000) ^ 5 / TCC4Params.b) *
        ((Zcount s st eo X' : ℝ) * (p.rq s.q : ℝ)) := by
    have hb_pos : (0 : ℝ) < TCC4Params.b := by unfold TCC4Params.b; norm_num
    have hbase_le_half : (25 : ℝ) * Real.exp 1 / 5000 ≤ (1 : ℝ) / 2 := by
      have := reserve_dyadic_base_lt; linarith
    have hper_c : ∀ c : Fin (p.rq s.q),
        μ.probOf {g : Ω | Bad4 g c} ≤
          2 * ((25 : ℝ) * Real.exp 1 / 5000) ^ 5 / TCC4Params.b := by
      intro c
      let Ib := Finset.univ.filter fun i : Fin s.numBlocks =>
        s.cutRatio i < TCC4Params.κ ∧ 0 < s.blockWeight i v ∧ s.blockWeight i v ≤ TCC4Params.b
      have hsub : {g : Ω | Bad4 g c} ⊆
          ⋃ i ∈ Ib, {g : Ω | dyadicCap s st eo i (dyadicIndex (s.blockWeight i v)) ≤
            (Finset.univ.filter fun x : {x : s.Site // x ∈ X'} =>
              x.1 ∈ dyadicClass s st eo i (dyadicIndex (s.blockWeight i v)) ∧ g.1 x = c).card} := by
        intro g hg
        rcases hg with ⟨i, hsmall, j, hvj, hcap⟩
        rcases (Finset.mem_filter.1 hvj).2 with ⟨hlo, hhi⟩
        have hj_eq : dyadicIndex (s.blockWeight i v) = j := dyadicIndex_unique hlo hhi
        have hpos : 0 < s.blockWeight i v := lt_trans (by positivity) hlo
        have hle : s.blockWeight i v ≤ TCC4Params.b :=
          hhi.trans (div_le_self hb_pos.le (one_le_pow₀ (by norm_num)))
        refine Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsmall, hpos, hle⟩) ?_
        simpa [hj_eq] using hcap
      calc
        μ.probOf {g : Ω | Bad4 g c}
            ≤ ∑ i ∈ Ib, μ.probOf {g : Ω | dyadicCap s st eo i (dyadicIndex (s.blockWeight i v)) ≤
                (Finset.univ.filter fun x : {x : s.Site // x ∈ X'} =>
                  x.1 ∈ dyadicClass s st eo i (dyadicIndex (s.blockWeight i v)) ∧ g.1 x = c).card} :=
          (μ.probOf_mono hsub).trans (μ.probOf_biUnion_le _ _)
        _ ≤ ∑ i ∈ Ib, ((25 : ℝ) * Real.exp 1 / 5000) ^ (5 + dyadicIndex (s.blockWeight i v)) :=
          Finset.sum_le_sum fun i _ =>
            reserve_dyadic_tail s st eo hX'sub hrq_pos hZpos hstep i _ c
        _ ≤ ∑ i ∈ Ib, (2 * ((25 : ℝ) * Real.exp 1 / 5000) ^ 5 / TCC4Params.b) * s.blockWeight i v := by
          refine Finset.sum_le_sum fun i hi => ?_
          rcases (Finset.mem_filter.1 hi).2 with ⟨_, hpos, hle⟩
          set j := dyadicIndex (s.blockWeight i v)
          have hspec := (dyadicIndex_spec hpos hle).1
          have hhalf_pow : ((25 : ℝ) * Real.exp 1 / 5000) ^ j ≤ ((1 : ℝ) / 2) ^ j :=
            pow_le_pow_left₀ (by positivity [Real.exp_pos 1]) hbase_le_half j
          have h2j : ((1 : ℝ) / 2) ^ j ≤ 2 * s.blockWeight i v / TCC4Params.b := by
            rw [one_div, inv_pow]
            have h1 : TCC4Params.b / ((2 : ℝ) ^ j * 2) < s.blockWeight i v := by
              rwa [pow_succ] at hspec
            rw [div_lt_iff₀ (by positivity)] at h1
            rw [le_div_iff₀ hb_pos, inv_mul_le_iff₀ (by positivity)]
            linarith
          calc
            ((25 : ℝ) * Real.exp 1 / 5000) ^ (5 + j)
                = ((25 : ℝ) * Real.exp 1 / 5000) ^ 5 * ((25 : ℝ) * Real.exp 1 / 5000) ^ j := pow_add _ 5 j
            _ ≤ ((25 : ℝ) * Real.exp 1 / 5000) ^ 5 * (2 * s.blockWeight i v / TCC4Params.b) :=
              mul_le_mul_of_nonneg_left (hhalf_pow.trans h2j) (by positivity [Real.exp_pos 1])
            _ = (2 * ((25 : ℝ) * Real.exp 1 / 5000) ^ 5 / TCC4Params.b) * s.blockWeight i v := by ring
        _ = (2 * ((25 : ℝ) * Real.exp 1 / 5000) ^ 5 / TCC4Params.b) * ∑ i ∈ Ib, s.blockWeight i v :=
          (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * ((25 : ℝ) * Real.exp 1 / 5000) ^ 5 / TCC4Params.b) * ∑ i : Fin s.numBlocks, s.blockWeight i v :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_univ_sum_of_nonneg fun i => s.hweight_nonneg i v)
            (by positivity [Real.exp_pos 1])
        _ ≤ (2 * ((25 : ℝ) * Real.exp 1 / 5000) ^ 5 / TCC4Params.b) * 1 :=
          mul_le_mul_of_nonneg_left (s.hweight_sum_blocks v) (by positivity [Real.exp_pos 1])
        _ = 2 * ((25 : ℝ) * Real.exp 1 / 5000) ^ 5 / TCC4Params.b := mul_one _
    have hN4_eq : N4 = (Zcount s st eo X' : ℝ) * ∑ c : Fin (p.rq s.q), μ.probOf {g : Ω | Bad4 g c} := by
      have hcard_c : ∀ c : Fin (p.rq s.q),
          ((Finset.univ.filter fun g : Ω => Bad4 g c).card : ℝ) =
          (Zcount s st eo X' : ℝ) * μ.probOf {g : Ω | Bad4 g c} := by
        intro c
        rw [hμ_eq, uniform_probOf_eq_card_div, hcardΩ, mul_div_cancel₀ _ hZpos_r.ne']
        congr 2; ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      rw [Finset.mul_sum]
      simp_rw [← hcard_c]
      dsimp [N4]
      rw [← Nat.cast_sum]
      congr 1
      simp_rw [Finset.card_filter]
      rw [Fintype.sum_prod_type_right]
    rw [hN4_eq]
    calc
      (Zcount s st eo X' : ℝ) * ∑ c : Fin (p.rq s.q), μ.probOf {g : Ω | Bad4 g c}
          ≤ (Zcount s st eo X' : ℝ) * ∑ _c : Fin (p.rq s.q),
              (2 * ((25 : ℝ) * Real.exp 1 / 5000) ^ 5 / TCC4Params.b) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hper_c c) hZpos_r.le
      _ = (2 * ((25 : ℝ) * Real.exp 1 / 5000) ^ 5 / TCC4Params.b) *
            ((Zcount s st eo X' : ℝ) * (p.rq s.q : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Bound 5: `N5 ≤ (1 / 1000) * Z(X') * r_q`
  have hN5 : N5 ≤ (1 : ℝ) / 1000 * ((Zcount s st eo X' : ℝ) * (p.rq s.q : ℝ)) := by
    have hprob5 : μ.probOf {g : Ω | Bad5 g} ≤ (1 : ℝ) / 1000 := by
      have hsub : {g : Ω | Bad5 g} ⊆
          ⋃ i ∈ activeBlocks s v, {g : Ω | p.ζ / 2 * (s.q : ℝ) - 2 <
            ((∑ x : {x : s.Site // x ∈ X'}, resSendMult s i x.1 (g.1 x) : ℕ) : ℝ)} := by
        intro g hg
        rcases hg with ⟨i, hi, hgt⟩
        exact Set.mem_biUnion hi hgt
      calc
        μ.probOf {g : Ω | Bad5 g}
            ≤ ∑ i ∈ activeBlocks s v, μ.probOf {g : Ω | p.ζ / 2 * (s.q : ℝ) - 2 <
                ((∑ x : {x : s.Site // x ∈ X'}, resSendMult s i x.1 (g.1 x) : ℕ) : ℝ)} :=
          (μ.probOf_mono hsub).trans (μ.probOf_biUnion_le _ _)
        _ ≤ ∑ _i ∈ activeBlocks s v, Real.exp (- p.ζ / 10 * (s.q : ℝ)) :=
          Finset.sum_le_sum fun i _ =>
            reserve_block_send_tail s st eo hExp hX'sub hrq_pos hZpos hstep hshift i
        _ = ((activeBlocks s v).card : ℝ) * Real.exp (- p.ζ / 10 * (s.q : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (s.q : ℝ)) * Real.exp (- p.ζ / 10 * (s.q : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast activeBlocks_card_le s v) (Real.exp_pos _).le
        _ ≤ (1 : ℝ) / 1000 := hsend_lin
    have hN5_eq : N5 = (p.rq s.q : ℝ) * ((Zcount s st eo X' : ℝ) * μ.probOf {g : Ω | Bad5 g}) := by
      have hcard5 : ((Finset.univ.filter fun g : Ω => Bad5 g).card : ℝ) =
          (Zcount s st eo X' : ℝ) * μ.probOf {g : Ω | Bad5 g} := by
        rw [hμ_eq, uniform_probOf_eq_card_div, hcardΩ, mul_div_cancel₀ _ hZpos_r.ne']
        congr 2; ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      rw [← hcard5]
      dsimp [N5]
      rw [← Nat.cast_mul]
      congr 1
      have hset : (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad5 gc.1) =
          (Finset.univ.filter fun g : Ω => Bad5 g) ×ˢ (Finset.univ : Finset (Fin (p.rq s.q))) := by
        ext ⟨g, c⟩; simp
      rw [hset, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    rw [hN5_eq]
    calc
      (p.rq s.q : ℝ) * ((Zcount s st eo X' : ℝ) * μ.probOf {g : Ω | Bad5 g})
          ≤ (p.rq s.q : ℝ) * ((Zcount s st eo X' : ℝ) * ((1 : ℝ) / 1000)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprob5 hZpos_r.le) hrq_pos_r.le
      _ = (1 : ℝ) / 1000 * ((Zcount s st eo X' : ℝ) * (p.rq s.q : ℝ)) := by ring
  -- Combine all 5 bounds and inject `GoodPairs` into `validAssign X`
  let GoodPairs := Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) =>
    ¬ Bad1 gc.1 gc.2 ∧ ¬ Bad2 gc.2 ∧ ¬ Bad3 gc.1 gc.2 ∧ ¬ Bad4 gc.1 gc.2 ∧ ¬ Bad5 gc.1
  have hGood_le_Z : GoodPairs.card ≤ Zcount s st eo X := by
    refine Finset.card_le_card_of_injOn (fun gc : Ω × Fin (p.rq s.q) => extendAssign s gc.1.1 gc.2) ?_ ?_
    · intro gc hgc
      rcases (Finset.mem_filter.1 (Finset.mem_coe.1 hgc)).2 with ⟨h1, h2, h3, h4, h5⟩
      exact Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_univ _, hext_valid gc.1 gc.2 h1 h2 h3 h4 h5⟩)
    · intro a _ b _ heq
      dsimp only at heq
      have hprod := extendAssign_injective s hv (a₁ := (a.1.1, a.2)) (a₂ := (b.1.1, b.2)) heq
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hprod))
        (congrArg (Prod.snd : ({x : s.Site // x ∈ X.erase v} → Fin (p.rq s.q)) × Fin (p.rq s.q) → Fin (p.rq s.q)) hprod)
  have hcover : (Zcount s st eo X' : ℝ) * (p.rq s.q : ℝ) ≤
      (GoodPairs.card : ℝ) + N1 + N2 + N3 + N4 + N5 := by
    have hnat : Fintype.card (Ω × Fin (p.rq s.q)) ≤
        GoodPairs.card +
        (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad1 gc.1 gc.2).card +
        (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad2 gc.2).card +
        (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad3 gc.1 gc.2).card +
        (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad4 gc.1 gc.2).card +
        (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad5 gc.1).card := by
      have hsub : (Finset.univ : Finset (Ω × Fin (p.rq s.q))) ⊆
          GoodPairs ∪
          (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad1 gc.1 gc.2) ∪
          (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad2 gc.2) ∪
          (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad3 gc.1 gc.2) ∪
          (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad4 gc.1 gc.2) ∪
          (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad5 gc.1) := by
        intro gc _
        by_cases h1 : Bad1 gc.1 gc.2
        · simp [h1]
        · by_cases h2 : Bad2 gc.2
          · simp [h2]
          · by_cases h3 : Bad3 gc.1 gc.2
            · simp [h3]
            · by_cases h4 : Bad4 gc.1 gc.2
              · simp [h4]
              · by_cases h5 : Bad5 gc.1
                · simp [h5]
                · simp [GoodPairs, h1, h2, h3, h4, h5]
      have hc := Finset.card_le_card hsub
      rw [Finset.card_univ] at hc
      have hu1 := Finset.card_union_le
        (GoodPairs ∪
          (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad1 gc.1 gc.2) ∪
          (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad2 gc.2) ∪
          (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad3 gc.1 gc.2) ∪
          (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad4 gc.1 gc.2))
        (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad5 gc.1)
      have hu2 := Finset.card_union_le
        (GoodPairs ∪
          (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad1 gc.1 gc.2) ∪
          (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad2 gc.2) ∪
          (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad3 gc.1 gc.2))
        (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad4 gc.1 gc.2)
      have hu3 := Finset.card_union_le
        (GoodPairs ∪
          (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad1 gc.1 gc.2) ∪
          (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad2 gc.2))
        (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad3 gc.1 gc.2)
      have hu4 := Finset.card_union_le
        (GoodPairs ∪ (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad1 gc.1 gc.2))
        (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad2 gc.2)
      have hu5 := Finset.card_union_le GoodPairs
        (Finset.univ.filter fun gc : Ω × Fin (p.rq s.q) => Bad1 gc.1 gc.2)
      omega
    have hprod : ((Fintype.card (Ω × Fin (p.rq s.q)) : ℕ) : ℝ) =
        (Zcount s st eo X' : ℝ) * (p.rq s.q : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, hcardΩ]
    rw [← hprod]
    dsimp [N1, N2, N3, N4, N5]
    exact_mod_cast hnat
  have hmargin := reserve_extension_margin p
  have hMpos : 0 < (Zcount s st eo X' : ℝ) * (p.rq s.q : ℝ) := mul_pos hZpos_r hrq_pos_r
  have hGood_ge : (1 : ℝ) / 25 * ((Zcount s st eo X' : ℝ) * (p.rq s.q : ℝ)) ≤ (GoodPairs.card : ℝ) := by
    have hmul : ((1 : ℝ) / 25 + (2 : ℝ) / 1000 + (9 : ℝ) / 10 + 50 * p.η +
        2 * ((25 : ℝ) * Real.exp 1 / 5000) ^ 5 / TCC4Params.b + (1 : ℝ) / 1000) *
        ((Zcount s st eo X' : ℝ) * (p.rq s.q : ℝ)) ≤
        1 * ((Zcount s st eo X' : ℝ) * (p.rq s.q : ℝ)) :=
      mul_le_mul_of_nonneg_right hmargin.le hMpos.le
    linarith
  have hZ_ge : (GoodPairs.card : ℝ) ≤ (Zcount s st eo X : ℝ) := Nat.cast_le.2 hGood_le_Z
  linarith

/-- Full strong induction: `0 < Z(X)` and `(r_q / 25) Z(X \ {v}) ≤ Z(X)` for all `X ⊆ Uunfin`. -/
theorem reserve_counting_induction (hExp : ExpJointTailStmt)
    (hrq99 : (99 : ℝ) / 100 * p.r * (s.q : ℝ) ≤ (p.rq s.q : ℝ))
    (hsend_lin : 2 * (s.q : ℝ) * Real.exp (- p.ζ / 10 * (s.q : ℝ)) ≤ (1 : ℝ) / 1000)
    (hshift : (1 : ℝ) / 2 ≤
      (p.ζ / 8 - (((25 : ℝ) * ((1001 : ℝ) / 1000) * p.η) / 3 + p.ζ / 10)) * (s.q : ℝ)) :
    ∀ n : ℕ, ∀ X : Finset s.Site, X ⊆ Uunfin s st eo → X.card ≤ n →
      0 < Zcount s st eo X ∧
      ∀ v ∈ X, (p.rq s.q : ℝ) / 25 * (Zcount s st eo (X.erase v) : ℝ) ≤ (Zcount s st eo X : ℝ) := by
  have hq_pos : (0 : ℝ) < (s.q : ℝ) := by
    have : 0 < s.q := by have := s.hq_lo; omega
    exact_mod_cast this
  have hrq_pos_r : (0 : ℝ) < (p.rq s.q : ℝ) := lt_of_lt_of_le (by positivity [p.r_pos]) hrq99
  intro n
  induction n with
  | zero =>
    intro X _ hcard
    have hX : X = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    subst hX
    refine ⟨?_, fun v hv => nomatch hv⟩
    rw [Zcount_empty]; norm_num
  | succ k ih =>
    intro X hXsub hcard
    by_cases hle : X.card ≤ k
    · exact ih X hXsub hle
    · have hne : X.Nonempty := Finset.card_pos.1 (by omega)
      have hstep_all : ∀ v ∈ X,
          (p.rq s.q : ℝ) / 25 * (Zcount s st eo (X.erase v) : ℝ) ≤ (Zcount s st eo X : ℝ) := by
        intro v hv
        have herase_card : (X.erase v).card ≤ k := by
          rw [Finset.card_erase_of_mem hv]; omega
        have hih_erase := ih (X.erase v) ((Finset.erase_subset v X).trans hXsub) herase_card
        refine reserve_extension_step s st eo hExp hXsub hv hrq99 hsend_lin hshift hih_erase.1 ?_
        intro Y hY u hu
        have hYcard : Y.card ≤ k := (Finset.card_le_card hY).trans herase_card
        exact (ih Y (hY.trans ((Finset.erase_subset v X).trans hXsub)) hYcard).2 u hu
      obtain ⟨v₀, hv₀⟩ := hne
      have herase_card : (X.erase v₀).card ≤ k := by
        rw [Finset.card_erase_of_mem hv₀]; omega
      have hZ_erase : 0 < Zcount s st eo (X.erase v₀) :=
        (ih (X.erase v₀) ((Finset.erase_subset v₀ X).trans hXsub) herase_card).1
      have hZ_pos : 0 < Zcount s st eo X := by
        have h1 := hstep_all v₀ hv₀
        have hpos_l : (0 : ℝ) < (p.rq s.q : ℝ) / 25 * (Zcount s st eo (X.erase v₀) : ℝ) := by
          have : (0 : ℝ) < (Zcount s st eo (X.erase v₀) : ℝ) := Nat.cast_pos.2 hZ_erase
          positivity
        have hpos_r : (0 : ℝ) < (Zcount s st eo X : ℝ) := lt_of_lt_of_le hpos_l h1
        exact_mod_cast hpos_r
      exact ⟨hZ_pos, hstep_all⟩

end ReserveStep

/-! ### 4. Assembly of `SiteColoringOutput s` -/

section Assembly

variable {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)
  (eo : EarlyOutput s st)

/-- Total site coloring assembled from `st.f_ord`, `eo.f_early`, and a valid reserve coloring
`g_res` on `Uunfin`. -/
noncomputable def totalSiteColoring
    (g_res : {x : s.Site // x ∈ Uunfin s st eo} → Fin (p.rq s.q)) : s.Site → Fin s.q :=
  fun x =>
    match hf : fMain s st eo x with
    | some c => Fin.castLE (Nat.sub_le s.q _) c
    | none => toResColor p s.q (g_res ⟨x, by
        classical
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩⟩)

lemma totalSiteColoring_of_some
    (g_res : {x : s.Site // x ∈ Uunfin s st eo} → Fin (p.rq s.q))
    {x : s.Site} {c : Fin (p.mainN s.q)} (hf : fMain s st eo x = some c) :
    totalSiteColoring s st eo g_res x = Fin.castLE (Nat.sub_le s.q _) c := by
  dsimp only [totalSiteColoring]
  split
  · rename_i c' h'
    rw [hf] at h'
    rw [Option.some.inj h']
  · rename_i h'
    rw [hf] at h'
    cases h'

lemma totalSiteColoring_of_none
    (g_res : {x : s.Site // x ∈ Uunfin s st eo} → Fin (p.rq s.q))
    {x : s.Site} (hf : fMain s st eo x = none) :
    totalSiteColoring s st eo g_res x =
      toResColor p s.q (g_res ⟨x, by classical exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩⟩) := by
  dsimp only [totalSiteColoring]
  split
  · rename_i c' h'
    rw [hf] at h'
    cases h'
  · rfl

/-- Field 1 (`hproper`): `totalSiteColoring` is a proper coloring of `s.H`. -/
lemma reserve_proper
    {g_res : {x : s.Site // x ∈ Uunfin s st eo} → Fin (p.rq s.q)}
    (hg : IsValidReserve s st eo (Uunfin s st eo) g_res) :
    IsProperVertexColoring s.H s.q (totalSiteColoring s st eo g_res) := by
  intro x y hadj
  cases hx : fMain s st eo x with
  | some cx =>
    cases hy : fMain s st eo y with
    | some cy =>
      rw [totalSiteColoring_of_some s st eo g_res hx, totalSiteColoring_of_some s st eo g_res hy]
      intro hcol
      have hce : cx = cy := Fin.ext (congrArg (Fin.val : Fin s.q → ℕ) hcol)
      subst hce
      cases x with
      | inl ux =>
        cases y with
        | inl uy => exact st.hf_proper ux uy hadj cx hx hy
        | inr ey => exact eo.hf_early_vs_ord ey ux hadj.symm cx hy hx
      | inr ex =>
        cases y with
        | inl uy => exact eo.hf_early_vs_ord ex uy hadj cx hx hy
        | inr ey => exact eo.hf_early_proper ex ey hadj cx hx hy
    | none =>
      rw [totalSiteColoring_of_some s st eo g_res hx, totalSiteColoring_of_none s st eo g_res hy]
      exact toResColor_ne_main p s.q cx _
  | none =>
    cases hy : fMain s st eo y with
    | some cy =>
      rw [totalSiteColoring_of_none s st eo g_res hx, totalSiteColoring_of_some s st eo g_res hy]
      exact (toResColor_ne_main p s.q cy _).symm
    | none =>
      rw [totalSiteColoring_of_none s st eo g_res hx, totalSiteColoring_of_none s st eo g_res hy]
      intro hcol
      exact hg.1 ⟨x, by classical exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
        ⟨y, by classical exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩⟩
        hadj (toResColor_injective p s.q hcol)

/-- Field 2 (`hload`): every real head `w` has `siteRealLoad ≤ 2`. -/
lemma reserve_load
    {g_res : {x : s.Site // x ∈ Uunfin s st eo} → Fin (p.rq s.q)}
    (hg : IsValidReserve s st eo (Uunfin s st eo) g_res) (w : Fin s.N) :
    s.siteRealLoad (totalSiteColoring s st eo g_res) w ≤ 2 := by
  classical
  let f := totalSiteColoring s st eo g_res
  let All := Finset.univ.filter fun x : s.Site =>
    ∃ u ∈ s.siteMembers x, ∃ hadj : s.G.Adj u w,
      s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some (f x)
  let Ord := All.filter fun x => ∃ u : {v : Fin s.N // v ∈ s.S}, x = .inl u ∧ (st.f_ord u).isSome
  let Res := All.filter fun x => fMain s st eo x = none
  have hsub : All ⊆ Ord ∪ Res := by
    intro x hx
    rcases (Finset.mem_filter.1 hx).2 with ⟨u, hu, hadj, hφ⟩
    cases hf : fMain s st eo x with
    | none => exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, hf⟩)
    | some c =>
      cases x with
      | inl ux =>
        exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, ux, rfl, by simp [fMain] at hf; simp [hf]⟩)
      | inr ex =>
        dsimp only [f] at hφ
        rw [totalSiteColoring_of_some s st eo g_res hf] at hφ
        exact absurd hφ (eo.hf_early_zero_send ex c hf u hu w hadj)
  have hOrd_le : Ord.card ≤ s.partialOrdRealLoad st.f_ord w := by
    unfold SiteSetup.partialOrdRealLoad
    have hinj : Ord.card ≤ (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
        ∃ c : Fin (p.mainN s.q), st.f_ord u = some c ∧
          ∃ hadj : s.G.Adj u.1 w,
            s.φ_ext ⟨s(u.1, w), s.G.mem_edgeSet.2 hadj⟩ = some (Fin.castLE (Nat.sub_le s.q _) c)).card := by
      have hsub_img : Ord ⊆ (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
          ∃ c : Fin (p.mainN s.q), st.f_ord u = some c ∧
            ∃ hadj : s.G.Adj u.1 w,
              s.φ_ext ⟨s(u.1, w), s.G.mem_edgeSet.2 hadj⟩ = some (Fin.castLE (Nat.sub_le s.q _) c)).image
            (Sum.inl : {v : Fin s.N // v ∈ s.S} → s.Site) := by
        intro x hx
        rcases Finset.mem_filter.1 hx with ⟨hxA, ux, rfl, hsome⟩
        rcases Option.isSome_iff_exists.1 hsome with ⟨c, hc⟩
        rcases (Finset.mem_filter.1 hxA).2 with ⟨u, hu, hadj, hφ⟩
        simp only [SiteSetup.siteMembers, Finset.mem_singleton] at hu
        subst hu
        have hf : fMain s st eo (.inl ux) = some c := hc
        rw [show f (.inl ux) = Fin.castLE (Nat.sub_le s.q _) c from
          totalSiteColoring_of_some s st eo g_res hf] at hφ
        exact Finset.mem_image.2 ⟨ux, Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hc, hadj, hφ⟩, rfl⟩
      exact (Finset.card_le_card hsub_img).trans Finset.card_image_le
    exact hinj
  have hOrd_cap : Ord.card ≤ headCapVal (st.cap (.inl w)) :=
    hOrd_le.trans ((st.hload_le_aux w).trans (st.haux_le_cap (.inl w)))
  have hcap_cases : st.cap (.inl w) = 0 ∨ st.cap (.inl w) = 1 := by
    have hlt := (st.cap (.inl w)).2
    have hval := (st.cap (.inl w)).1
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h0 | h1
    · exact Or.inl (Fin.ext (by omega))
    · exact Or.inr (Fin.ext h1)
  have hAll_le : All.card ≤ Ord.card + Res.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rcases hcap_cases with hcap0 | hcap1
  · have hOrd1 : Ord.card ≤ 1 := by
      simpa [headCapVal, hcap0] using hOrd_cap
    have hRes1 : Res.card ≤ 1 := by
      refine Finset.card_le_one.2 fun x₁ hx₁ x₂ hx₂ => ?_
      rcases Finset.mem_filter.1 hx₁ with ⟨hx1A, hnone1⟩
      rcases Finset.mem_filter.1 hx₂ with ⟨hx2A, hnone2⟩
      rcases (Finset.mem_filter.1 hx1A).2 with ⟨u₁, hu₁, hadj₁, hφ₁⟩
      rcases (Finset.mem_filter.1 hx2A).2 with ⟨u₂, hu₂, hadj₂, hφ₂⟩
      rw [show f x₁ = toResColor p s.q (g_res ⟨x₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hnone1⟩⟩) from
        totalSiteColoring_of_none s st eo g_res hnone1] at hφ₁
      rw [show f x₂ = toResColor p s.q (g_res ⟨x₂, Finset.mem_filter.2 ⟨Finset.mem_univ _, hnone2⟩⟩) from
        totalSiteColoring_of_none s st eo g_res hnone2] at hφ₂
      by_contra hne
      exact hg.2.2.1
        ⟨x₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hnone1⟩⟩
        ⟨x₂, Finset.mem_filter.2 ⟨Finset.mem_univ _, hnone2⟩⟩ w
        (fun h => hne (congrArg Subtype.val h))
        ⟨u₁, hu₁, hadj₁, hφ₁⟩ ⟨u₂, hu₂, hadj₂, hφ₂⟩
    exact hAll_le.trans (by omega)
  · have hOrd2 : Ord.card ≤ 2 := by
      simpa [headCapVal, hcap1] using hOrd_cap
    have hRes0 : Res.card = 0 := by
      rw [Finset.card_eq_zero]
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      rcases Finset.mem_filter.1 hx with ⟨hxA, hnone⟩
      rcases (Finset.mem_filter.1 hxA).2 with ⟨u, hu, hadj, hφ⟩
      rw [show f x = toResColor p s.q (g_res ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hnone⟩⟩) from
        totalSiteColoring_of_none s st eo g_res hnone] at hφ
      exact hg.2.1 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hnone⟩⟩ w ⟨u, hu, hadj, hφ⟩ hcap1
    exact hAll_le.trans (by omega)

/-- Field 3 (`hbad_cols`): bad column count at every block `i` is `≤ C_i * q`. -/
lemma reserve_bad_cols
    {g_res : {x : s.Site // x ∈ Uunfin s st eo} → Fin (p.rq s.q)}
    (hg : IsValidReserve s st eo (Uunfin s st eo) g_res)
    (hrq99 : (99 : ℝ) / 100 * p.r * (s.q : ℝ) ≤ (p.rq s.q : ℝ))
    (hlog_pos : 0 < Real.log (s.q : ℝ))
    (hlarge_log : ((3 * p.B + 2 : ℕ) : ℝ) / (gF p * Real.log (s.q : ℝ)) ≤ TCC4Params.κ / 4)
    (i : Fin s.numBlocks) :
    (s.badColumnCount (totalSiteColoring s st eo g_res) i : ℝ) ≤ s.cutRatio i * (s.q : ℝ) := by
  classical
  let f := totalSiteColoring s st eo g_res
  have hprop := reserve_proper s st eo hg
  have hq_pos : (0 : ℝ) < (s.q : ℝ) := by
    have : 0 < s.q := by have := s.hq_lo; omega
    exact_mod_cast this
  have hrq_pos_r : (0 : ℝ) < (p.rq s.q : ℝ) := lt_of_lt_of_le (by positivity [p.r_pos]) hrq99
  by_cases hsmall : s.cutRatio i < TCC4Params.κ
  · -- Small cut: every column has weight ≤ F, so `badColumnCount = 0`!
    have hzero : s.badColumnCount f i = 0 := by
      unfold SiteSetup.badColumnCount
      rw [Finset.card_eq_zero]
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt]
      let Cc := Finset.univ.filter fun x : s.Site => f x = c
      let Heavy := Cc.filter fun x => TCC4Params.b < s.blockWeight i x
      let Light := Cc.filter fun x => s.blockWeight i x ≤ TCC4Params.b
      have hsplit : ∑ x ∈ Cc, s.blockWeight i x =
          (∑ x ∈ Heavy, s.blockWeight i x) + ∑ x ∈ Light, s.blockWeight i x := by
        rw [← Finset.sum_union]
        · congr 1; ext x; simp only [Heavy, Light, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hx
            rcases lt_or_ge TCC4Params.b (s.blockWeight i x) with h | h
            · exact Or.inl ⟨hx, h⟩
            · exact Or.inr ⟨hx, h⟩
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · rw [Finset.disjoint_left]
          intro x h1 h2
          linarith [(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2]
      have hHeavy_le : ∑ x ∈ Heavy, s.blockWeight i x ≤ p.Ustar := by
        have hcard1 : Heavy.card ≤ 1 := by
          refine Finset.card_le_one.2 fun x hx y hy => ?_
          by_contra hne
          have hadj := s.hheavy_clique i hsmall x y hne
            (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2
          exact hprop x y hadj
            ((Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2.trans
              (Finset.mem_filter.1 (Finset.mem_filter.1 hy).1).2.symm)
        calc
          ∑ x ∈ Heavy, s.blockWeight i x ≤ ∑ _x ∈ Heavy, p.Ustar :=
            Finset.sum_le_sum fun x _ => s.hweight_le_U i x
          _ = (Heavy.card : ℝ) * p.Ustar := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * p.Ustar := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard1) (Ustar_pos p).le
          _ = p.Ustar := one_mul _
      rw [hsplit]
      by_cases hmain : c.1 < p.mainN s.q
      · -- Main color `c₀`
        let c₀ : Fin (p.mainN s.q) := ⟨c.1, hmain⟩
        have hLight_le : ∑ x ∈ Light, s.blockWeight i x ≤ (18 : ℝ) / 1000 := by
          have h1 : (∑ x ∈ Light, s.blockWeight i x) =
              (∑ u ∈ Finset.univ.filter (fun u : {v : Fin s.N // v ∈ s.S} =>
                  st.f_ord u = some c₀ ∧ s.blockWeight i (.inl u) ≤ TCC4Params.b),
                s.blockWeight i (.inl u)) +
              (∑ e ∈ Finset.univ.filter (fun e : Fin s.numEarly =>
                  eo.f_early e = some c₀ ∧ s.blockWeight i (.inr e) ≤ TCC4Params.b),
                s.blockWeight i (.inr e)) := by
            have hLight_eq : Light = Finset.univ.filter fun x : s.Site =>
                f x = c ∧ s.blockWeight i x ≤ TCC4Params.b := by
              ext x; simp [Light, Cc]
            rw [hLight_eq]
            simp_rw [Finset.sum_filter]
            rw [Fintype.sum_sum_type]
            congr 1
            · refine Finset.sum_congr rfl fun u _ => ?_
              have hiff : (f (.inl u) = c ∧ s.blockWeight i (.inl u) ≤ TCC4Params.b) ↔
                  (st.f_ord u = some c₀ ∧ s.blockWeight i (.inl u) ≤ TCC4Params.b) := by
                constructor
                · rintro ⟨hfc, hw⟩
                  cases hfu : st.f_ord u with
                  | none =>
                    have hfn : fMain s st eo (.inl u) = none := hfu
                    rw [show f (.inl u) = toResColor p s.q _ from
                      totalSiteColoring_of_none s st eo g_res hfn] at hfc
                    have hv := congrArg Fin.val hfc
                    dsimp [toResColor] at hv; omega
                  | some c' =>
                    have hfs : fMain s st eo (.inl u) = some c' := hfu
                    rw [show f (.inl u) = Fin.castLE (Nat.sub_le s.q _) c' from
                      totalSiteColoring_of_some s st eo g_res hfs] at hfc
                    exact ⟨congrArg some (Fin.ext (congrArg (Fin.val : Fin s.q → ℕ) hfc)), hw⟩
                · rintro ⟨hfu, hw⟩
                  refine ⟨?_, hw⟩
                  have hfs : fMain s st eo (.inl u) = some c₀ := hfu
                  rw [show f (.inl u) = Fin.castLE (Nat.sub_le s.q _) c₀ from
                    totalSiteColoring_of_some s st eo g_res hfs]
                  exact Fin.ext rfl
              exact if_congr hiff rfl rfl
            · refine Finset.sum_congr rfl fun e _ => ?_
              have hiff : (f (.inr e) = c ∧ s.blockWeight i (.inr e) ≤ TCC4Params.b) ↔
                  (eo.f_early e = some c₀ ∧ s.blockWeight i (.inr e) ≤ TCC4Params.b) := by
                constructor
                · rintro ⟨hfc, hw⟩
                  cases hfe : eo.f_early e with
                  | none =>
                    have hfn : fMain s st eo (.inr e) = none := hfe
                    rw [show f (.inr e) = toResColor p s.q _ from
                      totalSiteColoring_of_none s st eo g_res hfn] at hfc
                    have hv := congrArg Fin.val hfc
                    dsimp [toResColor] at hv; omega
                  | some c' =>
                    have hfs : fMain s st eo (.inr e) = some c' := hfe
                    rw [show f (.inr e) = Fin.castLE (Nat.sub_le s.q _) c' from
                      totalSiteColoring_of_some s st eo g_res hfs] at hfc
                    exact ⟨congrArg some (Fin.ext (congrArg (Fin.val : Fin s.q → ℕ) hfc)), hw⟩
                · rintro ⟨hfe, hw⟩
                  refine ⟨?_, hw⟩
                  have hfs : fMain s st eo (.inr e) = some c₀ := hfe
                  rw [show f (.inr e) = Fin.castLE (Nat.sub_le s.q _) c₀ from
                    totalSiteColoring_of_some s st eo g_res hfs]
                  exact Fin.ext rfl
              exact if_congr hiff rfl rfl
          have hord_part : (∑ u ∈ Finset.univ.filter (fun u : {v : Fin s.N // v ∈ s.S} =>
                st.f_ord u = some c₀ ∧ s.blockWeight i (.inl u) ≤ TCC4Params.b),
              s.blockWeight i (.inl u)) ≤ (12 : ℝ) / 1000 := by
            let A := Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
              st.f_pilot u = some c₀ ∧ s.blockWeight i (.inl u) ≤ TCC4Params.b
            let B := Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
              u ∈ st.V_rem ∧ st.f_ord u = some c₀ ∧ s.blockWeight i (.inl u) ≤ TCC4Params.b
            have hsub : (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
                st.f_ord u = some c₀ ∧ s.blockWeight i (.inl u) ≤ TCC4Params.b) ⊆ A ∪ B := by
              intro u hu
              rcases (Finset.mem_filter.1 hu).2 with ⟨hfo, hw⟩
              rcases st.hf_dom u c₀ hfo with hp | ⟨hV, _, _⟩
              · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp, hw⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hV, hfo, hw⟩)
            have hle_ab : (∑ u ∈ A ∪ B, s.blockWeight i (.inl u)) ≤
                (∑ u ∈ A, s.blockWeight i (.inl u)) + ∑ u ∈ B, s.blockWeight i (.inl u) := by
              have hui := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun u => s.blockWeight i (.inl u))
              linarith [hui, Finset.sum_nonneg fun u (_ : u ∈ A ∩ B) => s.hweight_nonneg i (.inl u)]
            have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
              fun u _ _ => s.hweight_nonneg i (.inl u)
            linarith [hle1.trans hle_ab, st.hsmall_pilot_light i hsmall c₀, st.hsmall_ord_light i hsmall c₀]
          have hear_part := eo.hsmall_early_light i hsmall c₀
          linarith
        linarith [small_cut_main_col_lt p]
      · -- Reserve color `c_res`
        have hge : p.mainN s.q ≤ c.1 := Nat.le_of_not_lt hmain
        let cres : Fin (p.rq s.q) := ⟨c.1 - p.mainN s.q, by
          have := rq_le_q p s.q; unfold TCC4Params.mainN at hge ⊢; omega⟩
        have hc_eq : toResColor p s.q cres = c := by
          apply Fin.ext; dsimp [toResColor, cres]; omega
        let M : ℕ := 1 + (Uunfin s st eo).sup fun x => dyadicIndex (s.blockWeight i x)
        have hLight_le : ∑ x ∈ Light, s.blockWeight i x ≤
            10000 * (p.η * TCC4Params.κ / p.r) + 12 * TCC4Params.b := by
          let LightPos := Light.filter fun x => 0 < s.blockWeight i x
          have hpos_eq : ∑ x ∈ Light, s.blockWeight i x = ∑ x ∈ LightPos, s.blockWeight i x := by
            refine (Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxNot => ?_).symm
            have h0 : ¬ 0 < s.blockWeight i x := fun hp => hxNot (Finset.mem_filter.2 ⟨hx, hp⟩)
            linarith [s.hweight_nonneg i x]
          have hsub_bi : LightPos ⊆ (Finset.range M).biUnion fun j =>
              (dyadicClass s st eo i j).filter fun x => f x = c := by
            intro x hx
            rcases Finset.mem_filter.1 hx with ⟨hxL, hpos⟩
            rcases Finset.mem_filter.1 hxL with ⟨hxC, hle⟩
            have hfc : f x = c := (Finset.mem_filter.1 hxC).2
            have hxU : x ∈ Uunfin s st eo := by
              cases hf : fMain s st eo x with
              | none => exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩
              | some c₀ =>
                rw [show f x = Fin.castLE (Nat.sub_le s.q _) c₀ from
                  totalSiteColoring_of_some s st eo g_res hf] at hfc
                have hv := congrArg Fin.val hfc; change c₀.1 = c.1 at hv; have := c₀.2; omega
            have hjlt : dyadicIndex (s.blockWeight i x) < M := by
              have hle_sup : dyadicIndex (s.blockWeight i x) ≤
                  (Uunfin s st eo).sup (fun y => dyadicIndex (s.blockWeight i y)) :=
                Finset.le_sup (f := fun y => dyadicIndex (s.blockWeight i y)) hxU
              dsimp [M]; omega
            obtain ⟨h1, h2⟩ := dyadicIndex_spec hpos hle
            exact Finset.mem_biUnion.2 ⟨dyadicIndex (s.blockWeight i x), Finset.mem_range.2 hjlt,
              Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hxU, h1, h2⟩, hfc⟩⟩
          have hper_j : ∀ j ∈ Finset.range M,
              (∑ x ∈ (dyadicClass s st eo i j).filter (fun x => f x = c), s.blockWeight i x) ≤
              (TCC4Params.b / (2 : ℝ) ^ j) * (dyadicCap s st eo i j : ℝ) := by
            intro j _
            have hcard_cap : ((dyadicClass s st eo i j).filter (fun x => f x = c)).card ≤
                dyadicCap s st eo i j := by
              have hinj : ((dyadicClass s st eo i j).filter (fun x => f x = c)).card ≤
                  (Finset.univ.filter fun x : {x : s.Site // x ∈ Uunfin s st eo} =>
                    x.1 ∈ dyadicClass s st eo i j ∧ g_res x = cres).card := by
                have hsub_u : ((dyadicClass s st eo i j).filter (fun x => f x = c)) ⊆
                    (Finset.univ.filter fun x : {x : s.Site // x ∈ Uunfin s st eo} =>
                      x.1 ∈ dyadicClass s st eo i j ∧ g_res x = cres).image Subtype.val := by
                  intro x hx
                  rcases Finset.mem_filter.1 hx with ⟨hxD, hfc⟩
                  have hxU : x ∈ Uunfin s st eo := (Finset.mem_filter.1 hxD).1
                  have hnone : fMain s st eo x = none := (Finset.mem_filter.1 hxU).2
                  rw [show f x = toResColor p s.q (g_res ⟨x, hxU⟩) from
                    totalSiteColoring_of_none s st eo g_res hnone, ← hc_eq] at hfc
                  have hg_eq : g_res ⟨x, hxU⟩ = cres := toResColor_injective p s.q hfc
                  exact Finset.mem_image.2 ⟨⟨x, hxU⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxD, hg_eq⟩, rfl⟩
                exact (Finset.card_le_card hsub_u).trans Finset.card_image_le
              exact hinj.trans (hg.2.2.2.1 i hsmall j cres)
            calc
              ∑ x ∈ (dyadicClass s st eo i j).filter (fun x => f x = c), s.blockWeight i x
                  ≤ ∑ _x ∈ (dyadicClass s st eo i j).filter (fun x => f x = c), (TCC4Params.b / (2 : ℝ) ^ j) :=
                Finset.sum_le_sum fun x hx => (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2.2
              _ = (((dyadicClass s st eo i j).filter (fun x => f x = c)).card : ℝ) *
                    (TCC4Params.b / (2 : ℝ) ^ j) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (dyadicCap s st eo i j : ℝ) * (TCC4Params.b / (2 : ℝ) ^ j) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard_cap) (by unfold TCC4Params.b; positivity)
              _ = (TCC4Params.b / (2 : ℝ) ^ j) * (dyadicCap s st eo i j : ℝ) := mul_comm _ _
          have hbi_sum : (∑ x ∈ LightPos, s.blockWeight i x) ≤
              ∑ j ∈ Finset.range M, (TCC4Params.b / (2 : ℝ) ^ j) * (dyadicCap s st eo i j : ℝ) := by
            calc
              ∑ x ∈ LightPos, s.blockWeight i x
                  ≤ ∑ x ∈ (Finset.range M).biUnion (fun j => (dyadicClass s st eo i j).filter fun x => f x = c),
                      s.blockWeight i x :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_bi fun x _ _ => s.hweight_nonneg i x
              _ = ∑ j ∈ Finset.range M, ∑ x ∈ (dyadicClass s st eo i j).filter (fun x => f x = c),
                    s.blockWeight i x := by
                rw [Finset.sum_biUnion]
                intro j₁ _ j₂ _ hne
                dsimp only [Function.onFun]; rw [Finset.disjoint_left]
                intro x h1 h2
                have hd1 := (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2
                have hd2 := (Finset.mem_filter.1 (Finset.mem_filter.1 h2).1).2
                exact hne ((dyadicIndex_unique hd1.1 hd1.2).symm.trans (dyadicIndex_unique hd2.1 hd2.2))
              _ ≤ ∑ j ∈ Finset.range M, (TCC4Params.b / (2 : ℝ) ^ j) * (dyadicCap s st eo i j : ℝ) :=
                Finset.sum_le_sum hper_j
          -- Split `dyadicCap i j ≤ 5000 * n_j / r_q + (5 + j)`
          have hcap_le : ∀ j : ℕ, (dyadicCap s st eo i j : ℝ) ≤
              5000 * ((dyadicClass s st eo i j).card : ℝ) / (p.rq s.q : ℝ) + ((5 + j : ℕ) : ℝ) := by
            intro j
            unfold dyadicCap
            have hfl : (Nat.floor (5000 * ((dyadicClass s st eo i j).card : ℝ) / (p.rq s.q : ℝ)) : ℝ) ≤
                5000 * ((dyadicClass s st eo i j).card : ℝ) / (p.rq s.q : ℝ) :=
              Nat.floor_le (by positivity)
            push_cast
            linarith
          have hsum_nj : ∑ j ∈ Finset.range M,
              (TCC4Params.b / (2 : ℝ) ^ j) * ((dyadicClass s st eo i j).card : ℝ) ≤
              (102 : ℝ) / 100 * p.η * TCC4Params.κ * (s.q : ℝ) := by
            have hper : ∀ j ∈ Finset.range M,
                (TCC4Params.b / (2 : ℝ) ^ j) * ((dyadicClass s st eo i j).card : ℝ) ≤
                2 * ∑ x ∈ dyadicClass s st eo i j, s.blockWeight i x := by
              intro j _
              rw [Finset.mul_sum]
              calc
                (TCC4Params.b / (2 : ℝ) ^ j) * ((dyadicClass s st eo i j).card : ℝ)
                    = ∑ _x ∈ dyadicClass s st eo i j, (TCC4Params.b / (2 : ℝ) ^ j) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
                _ ≤ ∑ x ∈ dyadicClass s st eo i j, (2 * s.blockWeight i x) := by
                  refine Finset.sum_le_sum fun x hx => ?_
                  have hlo := (Finset.mem_filter.1 hx).2.1
                  rw [pow_succ] at hlo
                  have h2 : TCC4Params.b / (2 : ℝ) ^ j = 2 * (TCC4Params.b / ((2 : ℝ) ^ j * 2)) := by
                    have hne : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
                    field_simp [hne]
                  linarith
            have hdisj_dy : (Finset.range M : Set ℕ).PairwiseDisjoint (dyadicClass s st eo i) := by
              intro j₁ _ j₂ _ hne
              dsimp only [Function.onFun]; rw [Finset.disjoint_left]
              intro x h1 h2
              have hd1 := (Finset.mem_filter.1 h1).2
              have hd2 := (Finset.mem_filter.1 h2).2
              exact hne ((dyadicIndex_unique hd1.1 hd1.2).symm.trans (dyadicIndex_unique hd2.1 hd2.2))
            have hsub_U : (Finset.range M).biUnion (dyadicClass s st eo i) ⊆ Uunfin s st eo := by
              intro x hx
              rcases Finset.mem_biUnion.1 hx with ⟨_, _, hxD⟩
              exact (Finset.mem_filter.1 hxD).1
            have hunf := eo.hunfin_block i
            have hunf_small : ∑ x ∈ Uunfin s st eo, s.blockWeight i x ≤
                (51 : ℝ) / 100 * p.η * TCC4Params.κ * (s.q : ℝ) := by
              have hle1 : ∑ x ∈ Uunfin s st eo, s.blockWeight i x ≤
                  (1 : ℝ) / 2 * p.η * s.cutRatio i * (s.q : ℝ) +
                    (1 : ℝ) / 100 * p.η * TCC4Params.κ * (s.q : ℝ) := by
                refine le_trans (le_of_eq ?_) hunf
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext x
                exact ⟨fun hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩,
                  fun hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩⟩
              have hC_lt : (1 : ℝ) / 2 * p.η * s.cutRatio i * (s.q : ℝ) ≤
                  (1 : ℝ) / 2 * p.η * TCC4Params.κ * (s.q : ℝ) := by
                have hpos : 0 ≤ (1 : ℝ) / 2 * p.η * (s.q : ℝ) := by positivity [p.η_pos]
                nlinarith
              linarith
            calc
              ∑ j ∈ Finset.range M, (TCC4Params.b / (2 : ℝ) ^ j) * ((dyadicClass s st eo i j).card : ℝ)
                  ≤ ∑ j ∈ Finset.range M, (2 * ∑ x ∈ dyadicClass s st eo i j, s.blockWeight i x) :=
                Finset.sum_le_sum hper
              _ = 2 * ∑ j ∈ Finset.range M, ∑ x ∈ dyadicClass s st eo i j, s.blockWeight i x :=
                (Finset.mul_sum _ _ _).symm
              _ = 2 * ∑ x ∈ (Finset.range M).biUnion (dyadicClass s st eo i), s.blockWeight i x := by
                rw [Finset.sum_biUnion hdisj_dy]
              _ ≤ 2 * ∑ x ∈ Uunfin s st eo, s.blockWeight i x :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg hsub_U fun x _ _ => s.hweight_nonneg i x)
                  (by norm_num)
              _ ≤ 2 * ((51 : ℝ) / 100 * p.η * TCC4Params.κ * (s.q : ℝ)) :=
                mul_le_mul_of_nonneg_left hunf_small (by norm_num)
              _ = (102 : ℝ) / 100 * p.η * TCC4Params.κ * (s.q : ℝ) := by ring
          have hfirst_le : (5000 / (p.rq s.q : ℝ)) *
              ((102 : ℝ) / 100 * p.η * TCC4Params.κ * (s.q : ℝ)) ≤
              10000 * (p.η * TCC4Params.κ / p.r) := by
            have hκ0 : (0 : ℝ) ≤ TCC4Params.κ := by unfold TCC4Params.κ; norm_num
            have hnum_nn : 0 ≤ p.η * TCC4Params.κ * (s.q : ℝ) := by positivity [p.η_pos]
            rw [div_mul_eq_mul_div, div_le_iff₀ hrq_pos_r]
            have hcoef : (5000 : ℝ) * ((102 : ℝ) / 100) ≤ 10000 * ((99 : ℝ) / 100) := by norm_num
            calc
              5000 * ((102 : ℝ) / 100 * p.η * TCC4Params.κ * (s.q : ℝ))
                  = (5000 * ((102 : ℝ) / 100)) * (p.η * TCC4Params.κ * (s.q : ℝ)) := by ring
              _ ≤ (10000 * ((99 : ℝ) / 100)) * (p.η * TCC4Params.κ * (s.q : ℝ)) :=
                mul_le_mul_of_nonneg_right hcoef hnum_nn
              _ = 10000 * (p.η * TCC4Params.κ / p.r) * ((99 : ℝ) / 100 * p.r * (s.q : ℝ)) := by
                field_simp [p.r_pos.ne']
              _ ≤ 10000 * (p.η * TCC4Params.κ / p.r) * (p.rq s.q : ℝ) :=
                mul_le_mul_of_nonneg_left hrq99 (by positivity [p.η_pos, p.r_pos])
          rw [hpos_eq]
          calc
            ∑ x ∈ LightPos, s.blockWeight i x
                ≤ ∑ j ∈ Finset.range M, (TCC4Params.b / (2 : ℝ) ^ j) * (dyadicCap s st eo i j : ℝ) := hbi_sum
            _ ≤ ∑ j ∈ Finset.range M, (TCC4Params.b / (2 : ℝ) ^ j) *
                  (5000 * ((dyadicClass s st eo i j).card : ℝ) / (p.rq s.q : ℝ) + ((5 + j : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hcap_le j) (by unfold TCC4Params.b; positivity)
            _ = (5000 / (p.rq s.q : ℝ)) *
                  (∑ j ∈ Finset.range M, (TCC4Params.b / (2 : ℝ) ^ j) * ((dyadicClass s st eo i j).card : ℝ)) +
                TCC4Params.b * (∑ j ∈ Finset.range M, ((5 + j : ℕ) : ℝ) / (2 : ℝ) ^ j) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
            _ ≤ (5000 / (p.rq s.q : ℝ)) * ((102 : ℝ) / 100 * p.η * TCC4Params.κ * (s.q : ℝ)) +
                TCC4Params.b * 12 :=
              add_le_add (mul_le_mul_of_nonneg_left hsum_nj (by positivity))
                (mul_le_mul_of_nonneg_left (dyadic_tail_sum_le M) (by unfold TCC4Params.b; norm_num))
            _ ≤ 10000 * (p.η * TCC4Params.κ / p.r) + 12 * TCC4Params.b := by linarith
        linarith [small_cut_res_col_lt p]
    rw [hzero, Nat.cast_zero]
    exact mul_nonneg (s.hcut_nonneg i) hq_pos.le
  · -- Large cut (`κ ≤ s.cutRatio i`): split bad columns into main and reserve!
    have hlarge : TCC4Params.κ ≤ s.cutRatio i := le_of_not_gt hsmall
    have hgF_pos : 0 < gF p := lt_of_lt_of_le (by norm_num) (gF_ge p)
    have hF_pos : (0 : ℝ) < TCC4Params.F := by unfold TCC4Params.F; norm_num
    let BadAll := Finset.univ.filter fun c : Fin s.q =>
      TCC4Params.F < ∑ x ∈ Finset.univ.filter (fun x : s.Site => f x = c), s.blockWeight i x
    let BadMain := BadAll.filter fun c => c.1 < p.mainN s.q
    let BadRes := BadAll.filter fun c => p.mainN s.q ≤ c.1
    have hBad_split : (s.badColumnCount f i : ℝ) = (BadMain.card : ℝ) + (BadRes.card : ℝ) := by
      unfold SiteSetup.badColumnCount
      have hnat : BadAll.card = BadMain.card + BadRes.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext c; simp only [BadMain, BadRes, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hc; rcases lt_or_ge c.1 (p.mainN s.q) with h | h <;> [exact Or.inl ⟨hc, h⟩; exact Or.inr ⟨hc, h⟩]
          · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
        · rw [Finset.disjoint_left]
          intro c h1 h2
          have hlt := (Finset.mem_filter.1 h1).2
          have hge := (Finset.mem_filter.1 h2).2
          omega
      exact_mod_cast hnat
    -- Bound `BadMain` via `bad_col_pair_lower_bound` + `eo.hlarge_prod_all`
    have hBadMain_le : (BadMain.card : ℝ) ≤
        (Jconst p * p.K / gF p + (1 : ℝ) / 4) * s.cutRatio i * (s.q : ℝ) := by
      let BadMain₀ : Finset (Fin (p.mainN s.q)) := Finset.univ.filter fun c₀ : Fin (p.mainN s.q) =>
        Fin.castLE (Nat.sub_le s.q _) c₀ ∈ BadMain
      have hcard_eq : BadMain.card = BadMain₀.card := by
        refine Finset.card_bij (fun c hc => ⟨c.1, (Finset.mem_filter.1 hc).2⟩) ?_ ?_ ?_
        · intro c hc
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          have heq : Fin.castLE (Nat.sub_le s.q _) (⟨c.1, (Finset.mem_filter.1 hc).2⟩ : Fin (p.mainN s.q)) = c :=
            Fin.ext rfl
          exact heq.symm ▸ hc
        · intro c₁ _ c₂ _ h
          exact Fin.ext (congrArg (Fin.val : Fin (p.mainN s.q) → ℕ) h)
        · intro c₀ hc₀
          exact ⟨Fin.castLE (Nat.sub_le s.q _) c₀, (Finset.mem_filter.1 hc₀).2, Fin.ext rfl⟩
      have hper_c₀ : ∀ c₀ ∈ BadMain₀,
          gF p ≤ ∑ x ∈ Finset.univ.filter (fun x : s.Site => fMain s st eo x = some c₀),
            ∑ y ∈ (Finset.univ.filter (fun x : s.Site => fMain s st eo x = some c₀)).erase x,
              s.blockWeight i x * s.blockWeight i y := by
        intro c₀ hc₀
        have hc_bad : Fin.castLE (Nat.sub_le s.q _) c₀ ∈ BadAll :=
          (Finset.mem_filter.1 (Finset.mem_filter.1 hc₀).2).1
        let Sc := Finset.univ.filter fun x : s.Site => fMain s st eo x = some c₀
        have hSc_eq : (Finset.univ.filter fun x : s.Site => f x = Fin.castLE (Nat.sub_le s.q _) c₀) = Sc := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sc]
          constructor
          · intro hfx
            cases hfm : fMain s st eo x with
            | none =>
              rw [show f x = toResColor p s.q _ from totalSiteColoring_of_none s st eo g_res hfm] at hfx
              exact absurd hfx.symm (toResColor_ne_main p s.q c₀ _)
            | some c' =>
              rw [show f x = Fin.castLE (Nat.sub_le s.q _) c' from
                totalSiteColoring_of_some s st eo g_res hfm] at hfx
              exact congrArg some (Fin.ext (congrArg (Fin.val : Fin s.q → ℕ) hfx))
          · intro hfm
            exact totalSiteColoring_of_some s st eo g_res hfm
        have hgt : TCC4Params.F < ∑ x ∈ Sc, s.blockWeight i x := by
          have := (Finset.mem_filter.1 hc_bad).2
          rwa [hSc_eq] at this
        have hpair : gF p ≤ (∑ x ∈ Sc, s.blockWeight i x) ^ 2 - ∑ x ∈ Sc, (s.blockWeight i x) ^ 2 := by
          unfold gF
          exact bad_col_pair_lower_bound Sc (fun x => s.blockWeight i x)
            (Ustar_pos p)
            (by unfold TCC4Params.F; linarith [Ustar_le p])
            (by unfold TCC4Params.F; linarith [Ustar_ge p])
            (fun x _ => s.hweight_nonneg i x) (fun x _ => s.hweight_le_U i x) hgt
        have hoff : (∑ x ∈ Sc, s.blockWeight i x) ^ 2 - ∑ x ∈ Sc, (s.blockWeight i x) ^ 2 =
            ∑ x ∈ Sc, ∑ y ∈ Sc.erase x, s.blockWeight i x * s.blockWeight i y := by
          rw [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [← Finset.add_sum_erase _ _ hx, sq]
          ring
        linarith
      have hsum_all : (∑ c₀ : Fin (p.mainN s.q),
            ∑ x ∈ Finset.univ.filter (fun x : s.Site => fMain s st eo x = some c₀),
              ∑ y ∈ (Finset.univ.filter (fun x : s.Site => fMain s st eo x = some c₀)).erase x,
                s.blockWeight i x * s.blockWeight i y) =
          ∑ x : s.Site, ∑ y ∈ Finset.univ.filter (fun y : s.Site =>
              y ≠ x ∧ ∃ c₀, fMain s st eo x = some c₀ ∧ fMain s st eo y = some c₀),
            s.blockWeight i x * s.blockWeight i y := by
        have hlhs : (∑ c₀ : Fin (p.mainN s.q),
              ∑ x ∈ Finset.univ.filter (fun x : s.Site => fMain s st eo x = some c₀),
                ∑ y ∈ (Finset.univ.filter (fun x : s.Site => fMain s st eo x = some c₀)).erase x,
                  s.blockWeight i x * s.blockWeight i y) =
            ∑ c₀ : Fin (p.mainN s.q), ∑ x : s.Site, ∑ y : s.Site,
              if y ≠ x ∧ fMain s st eo x = some c₀ ∧ fMain s st eo y = some c₀ then
                s.blockWeight i x * s.blockWeight i y
              else 0 := by
          refine Finset.sum_congr rfl fun c₀ _ => ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : fMain s st eo x = some c₀
          · simp only [hx, ↓reduceIte, true_and]
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext y; simp [Finset.mem_erase]
          · simp only [hx, ↓reduceIte, false_and, and_false, Finset.sum_const_zero]
        rw [hlhs, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        cases hfx : fMain s st eo x with
        | none =>
          simp only [reduceCtorEq, false_and, and_false, ↓reduceIte, Finset.sum_const_zero, exists_false]
        | some cx =>
          rw [Finset.sum_eq_single cx]
          · by_cases hcond : y ≠ x ∧ fMain s st eo y = some cx
            · simp [hcond.1, hcond.2]
            · simp [hcond]
          · intro c₀ _ hne
            have : ¬ (some cx = some c₀) := fun h => hne (Option.some.inj h).symm
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hmul_gF : (BadMain.card : ℝ) * gF p ≤
          Jconst p * (s.cutRatio i) ^ 2 * (s.q : ℝ) +
            ((3 * p.B + 2 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) := by
        calc
          (BadMain.card : ℝ) * gF p = (BadMain₀.card : ℝ) * gF p := by rw [hcard_eq]
          _ = ∑ _c₀ ∈ BadMain₀, gF p := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ c₀ ∈ BadMain₀,
                ∑ x ∈ Finset.univ.filter (fun x : s.Site => fMain s st eo x = some c₀),
                  ∑ y ∈ (Finset.univ.filter (fun x : s.Site => fMain s st eo x = some c₀)).erase x,
                    s.blockWeight i x * s.blockWeight i y :=
            Finset.sum_le_sum hper_c₀
          _ ≤ ∑ c₀ : Fin (p.mainN s.q),
                ∑ x ∈ Finset.univ.filter (fun x : s.Site => fMain s st eo x = some c₀),
                  ∑ y ∈ (Finset.univ.filter (fun x : s.Site => fMain s st eo x = some c₀)).erase x,
                    s.blockWeight i x * s.blockWeight i y :=
            Finset.sum_le_univ_sum_of_nonneg fun _ =>
              Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
                mul_nonneg (s.hweight_nonneg i x) (s.hweight_nonneg i y)
          _ = ∑ x : s.Site, ∑ y ∈ Finset.univ.filter (fun y : s.Site =>
                y ≠ x ∧ ∃ c₀, fMain s st eo x = some c₀ ∧ fMain s st eo y = some c₀),
              s.blockWeight i x * s.blockWeight i y := hsum_all
          _ ≤ Jconst p * (s.cutRatio i) ^ 2 * (s.q : ℝ) +
                ((3 * p.B + 2 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) := by
            refine le_trans (le_of_eq ?_) (eo.hlarge_prod_all i hlarge)
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr ?_ fun _ _ => rfl
            ext y
            exact ⟨fun hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2⟩,
              fun hy => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2⟩⟩
      have hdiv_gF : (BadMain.card : ℝ) ≤
          Jconst p * (s.cutRatio i) ^ 2 * (s.q : ℝ) / gF p +
            ((3 * p.B + 2 : ℕ) : ℝ) / (gF p * Real.log (s.q : ℝ)) * (s.q : ℝ) := by
        rw [← le_div_iff₀ hgF_pos] at hmul_gF
        refine hmul_gF.trans_eq ?_
        field_simp [hgF_pos.ne', hlog_pos.ne']
      have hterm1 : Jconst p * (s.cutRatio i) ^ 2 * (s.q : ℝ) / gF p ≤
          (Jconst p * p.K / gF p) * s.cutRatio i * (s.q : ℝ) := by
        have hJ_nn : 0 ≤ Jconst p := by unfold Jconst; positivity
        have hC_le : s.cutRatio i ≤ p.K := s.hcut_le i
        calc
          Jconst p * (s.cutRatio i) ^ 2 * (s.q : ℝ) / gF p
              = (Jconst p * s.cutRatio i / gF p) * s.cutRatio i * (s.q : ℝ) := by ring
          _ ≤ (Jconst p * p.K / gF p) * s.cutRatio i * (s.q : ℝ) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (s.hcut_nonneg i)) hq_pos.le
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC_le hJ_nn) hgF_pos.le
      have hterm2 : ((3 * p.B + 2 : ℕ) : ℝ) / (gF p * Real.log (s.q : ℝ)) * (s.q : ℝ) ≤
          (1 : ℝ) / 4 * s.cutRatio i * (s.q : ℝ) := by
        have h1 : ((3 * p.B + 2 : ℕ) : ℝ) / (gF p * Real.log (s.q : ℝ)) ≤ (1 : ℝ) / 4 * s.cutRatio i := by
          linarith
        calc
          ((3 * p.B + 2 : ℕ) : ℝ) / (gF p * Real.log (s.q : ℝ)) * (s.q : ℝ)
              ≤ ((1 : ℝ) / 4 * s.cutRatio i) * (s.q : ℝ) := mul_le_mul_of_nonneg_right h1 hq_pos.le
          _ = (1 : ℝ) / 4 * s.cutRatio i * (s.q : ℝ) := by ring
      linarith
    -- Bound `BadRes` via `eo.hunfin_block`
    have hBadRes_le : (BadRes.card : ℝ) ≤ (p.η / TCC4Params.F) * s.cutRatio i * (s.q : ℝ) := by
      have hmul_F : (BadRes.card : ℝ) * TCC4Params.F ≤ p.η * s.cutRatio i * (s.q : ℝ) := by
        have hfib : (∑ c ∈ BadRes, ∑ x ∈ Finset.univ.filter (fun x : s.Site => f x = c), s.blockWeight i x) ≤
            ∑ x ∈ Uunfin s st eo, s.blockWeight i x := by
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => s.hweight_nonneg i x)
            intro x hx
            rcases Finset.mem_biUnion.1 hx with ⟨c, hc, hxC⟩
            have hge : p.mainN s.q ≤ c.1 := (Finset.mem_filter.1 hc).2
            have hfx : f x = c := (Finset.mem_filter.1 hxC).2
            cases hfm : fMain s st eo x with
            | none => exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hfm⟩
            | some c₀ =>
              rw [show f x = Fin.castLE (Nat.sub_le s.q _) c₀ from
                totalSiteColoring_of_some s st eo g_res hfm] at hfx
              have hv := congrArg Fin.val hfx; change c₀.1 = c.1 at hv; have := c₀.2; omega
          · intro c₁ _ c₂ _ hne
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro x h1 h2
            exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
        have hunf : ∑ x ∈ Uunfin s st eo, s.blockWeight i x ≤
            (1 : ℝ) / 2 * p.η * s.cutRatio i * (s.q : ℝ) +
              (1 : ℝ) / 100 * p.η * TCC4Params.κ * (s.q : ℝ) := by
          refine le_trans (le_of_eq ?_) (eo.hunfin_block i)
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext x
          exact ⟨fun hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩,
            fun hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩⟩
        calc
          (BadRes.card : ℝ) * TCC4Params.F
              = ∑ _c ∈ BadRes, TCC4Params.F := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ c ∈ BadRes, ∑ x ∈ Finset.univ.filter (fun x : s.Site => f x = c), s.blockWeight i x :=
            Finset.sum_le_sum fun c hc => ((Finset.mem_filter.1 (Finset.mem_filter.1 hc).1).2).le
          _ ≤ ∑ x ∈ Uunfin s st eo, s.blockWeight i x := hfib
          _ ≤ (1 : ℝ) / 2 * p.η * s.cutRatio i * (s.q : ℝ) +
                (1 : ℝ) / 100 * p.η * TCC4Params.κ * (s.q : ℝ) := hunf
          _ ≤ p.η * s.cutRatio i * (s.q : ℝ) := by
            have hηq : 0 ≤ p.η * (s.q : ℝ) := by positivity [p.η_pos]
            have hstep : p.η * TCC4Params.κ * (s.q : ℝ) ≤ p.η * s.cutRatio i * (s.q : ℝ) := by
              nlinarith only [hlarge, hηq]
            linarith only [hstep, hηq, s.hcut_nonneg i, show 0 ≤ p.η * s.cutRatio i * (s.q : ℝ) by
              exact mul_nonneg (mul_nonneg p.η_pos.le (s.hcut_nonneg i)) hq_pos.le]
      rw [← le_div_iff₀ hF_pos] at hmul_F
      refine hmul_F.trans_eq (by ring)
    have hmargin := large_cut_bad_col_margin p
    have hCq_nn : 0 ≤ s.cutRatio i * (s.q : ℝ) := mul_nonneg (s.hcut_nonneg i) hq_pos.le
    rw [hBad_split]
    calc
      (BadMain.card : ℝ) + (BadRes.card : ℝ)
          ≤ (Jconst p * p.K / gF p + p.η / TCC4Params.F + (1 : ℝ) / 4) * (s.cutRatio i * (s.q : ℝ)) := by
        linarith
      _ ≤ 1 * (s.cutRatio i * (s.q : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hCq_nn
      _ = s.cutRatio i * (s.q : ℝ) := one_mul _

/-- Field 4 (`hincoming_sends`): total incoming sends into block `i` is `≤ (2 * K + ζ) * q`. -/
lemma reserve_incoming_sends
    {g_res : {x : s.Site // x ∈ Uunfin s st eo} → Fin (p.rq s.q)}
    (hg : IsValidReserve s st eo (Uunfin s st eo) g_res)
    (hcut_log : (4 : ℝ) / 3 * (p.hstar : ℝ) / Real.log (s.q : ℝ) ≤ (1 : ℝ) / 10 * p.ζ)
    (i : Fin s.numBlocks) :
    (s.blockIncomingSends (totalSiteColoring s st eo g_res) i : ℝ) ≤
      (2 * p.K + p.ζ) * (s.q : ℝ) := by
  classical
  let f := totalSiteColoring s st eo g_res
  have hq_pos : (0 : ℝ) < (s.q : ℝ) := by
    have : 0 < s.q := by have := s.hq_lo; omega
    exact_mod_cast this
  -- Split `blockIncomingSends` into ordinary main sends + reserve sends (early main sends = 0!)
  have hsplit : s.blockIncomingSends f i ≤
      (∑ w ∈ s.blockVerts i,
        (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
          ∃ c, st.f_ord u = some c ∧ s.targetHead u c = .inl w).card) +
      (∑ x : {x : s.Site // x ∈ Uunfin s st eo}, resSendMult s i x.1 (g_res x)) := by
    have hres_swap : (∑ x : {x : s.Site // x ∈ Uunfin s st eo}, resSendMult s i x.1 (g_res x)) =
        ∑ w ∈ s.blockVerts i,
          (Finset.univ.filter fun x : {x : s.Site // x ∈ Uunfin s st eo} =>
            ∃ u ∈ s.siteMembers x.1, u ∉ s.blockVerts i ∧
              ∃ hadj : s.G.Adj u w,
                s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some (toResColor p s.q (g_res x))).card := by
      unfold resSendMult
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hres_swap, ← Finset.sum_add_distrib]
    unfold SiteSetup.blockIncomingSends
    refine Finset.sum_le_sum fun w _ => ?_
    let S_w := Finset.univ.filter fun x : s.Site =>
      ∃ u ∈ s.siteMembers x, u ∉ s.blockVerts i ∧
        ∃ hadj : s.G.Adj u w,
          s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some (f x)
    let Ord_w := Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
      ∃ c, st.f_ord u = some c ∧ s.targetHead u c = .inl w
    let Res_w := Finset.univ.filter fun x : {x : s.Site // x ∈ Uunfin s st eo} =>
      ∃ u ∈ s.siteMembers x.1, u ∉ s.blockVerts i ∧
        ∃ hadj : s.G.Adj u w,
          s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some (toResColor p s.q (g_res x))
    have hsub_w : S_w ⊆ Ord_w.image (Sum.inl : {v : Fin s.N // v ∈ s.S} → s.Site) ∪
        Res_w.image Subtype.val := by
      intro x hx
      rcases (Finset.mem_filter.1 hx).2 with ⟨u, hu, huNot, hadj, hφ⟩
      cases hfm : fMain s st eo x with
      | none =>
        have hxU : x ∈ Uunfin s st eo := Finset.mem_filter.2 ⟨Finset.mem_univ _, hfm⟩
        rw [show f x = toResColor p s.q (g_res ⟨x, hxU⟩) from
          totalSiteColoring_of_none s st eo g_res hfm] at hφ
        exact Finset.mem_union_right _ (Finset.mem_image.2
          ⟨⟨x, hxU⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, u, hu, huNot, hadj, hφ⟩, rfl⟩)
      | some c =>
        cases x with
        | inl ux =>
          simp only [SiteSetup.siteMembers, Finset.mem_singleton] at hu
          subst hu
          rw [show f (.inl ux) = Fin.castLE (Nat.sub_le s.q _) c from
            totalSiteColoring_of_some s st eo g_res hfm] at hφ
          have hth : s.targetHead ux c = .inl w := by
            unfold SiteSetup.targetHead
            rw [(realHead_eq_some_iff s ux.1 w _).2 ⟨hadj, hφ⟩]
          exact Finset.mem_union_left _ (Finset.mem_image.2
            ⟨ux, Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hfm, hth⟩, rfl⟩)
        | inr ex =>
          rw [show f (.inr ex) = Fin.castLE (Nat.sub_le s.q _) c from
            totalSiteColoring_of_some s st eo g_res hfm] at hφ
          exact absurd hφ (eo.hf_early_zero_send ex c hfm u hu w hadj)
    calc
      S_w.card ≤ (Ord_w.image (Sum.inl : _ → s.Site) ∪ Res_w.image Subtype.val).card :=
        Finset.card_le_card hsub_w
      _ ≤ (Ord_w.image (Sum.inl : _ → s.Site)).card + (Res_w.image Subtype.val).card :=
        Finset.card_union_le _ _
      _ ≤ Ord_w.card + Res_w.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
  -- Bound ordinary sends via `st.hcut_traffic i` + `st.hcut_layout_E i` + `cut_traffic_ord_margin`
  have hord_le : ((∑ w ∈ s.blockVerts i,
      (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
        ∃ c, st.f_ord u = some c ∧ s.targetHead u c = .inl w).card : ℕ) : ℝ) ≤
      p.ζ / 2 * (s.q : ℝ) := by
    have htr := st.hcut_traffic i
    have hlay := st.hcut_layout_E i
    have hfilt_univ : (Finset.univ.filter fun k : Fin p.B => k.1 < p.B) = Finset.univ := by
      ext k; simp
    have hsum_E : (∑ k ∈ Finset.univ.filter (fun k : Fin p.B => k.1 < p.B),
          (p.hstar : ℝ) *
            ((∑ u ∈ Finset.univ.filter (fun u : {x : Fin s.N // x ∈ s.S} => st.ordStage u = k),
              ((colorBin p s.q k).filter fun c =>
                ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℕ) : ℝ) /
            (binSize p s.q k : ℝ)) ≤
        (p.hstar : ℝ) * (p.Dstar * p.K * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ)) := by
      rw [hfilt_univ]
      calc
        ∑ k : Fin p.B, (p.hstar : ℝ) *
            ((∑ u ∈ Finset.univ.filter (fun u : {x : Fin s.N // x ∈ s.S} => st.ordStage u = k),
              ((colorBin p s.q k).filter fun c =>
                ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℕ) : ℝ) /
            (binSize p s.q k : ℝ)
            = (p.hstar : ℝ) * ∑ k : Fin p.B,
                ((∑ u ∈ Finset.univ.filter (fun u : {x : Fin s.N // x ∈ s.S} => st.ordStage u = k),
                  ((colorBin p s.q k).filter fun c =>
                    ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w).card : ℕ) : ℝ) /
                (binSize p s.q k : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ (p.hstar : ℝ) * (p.Dstar * p.K * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ)) :=
          mul_le_mul_of_nonneg_left hlay (Nat.cast_nonneg _)
    have hB_frac : ((p.B + 1 : ℕ) : ℝ) * (p.ζ * (s.q : ℝ) / (4 * ((1 + 2 * p.B : ℕ) : ℝ))) ≤
        p.ζ / 4 * (s.q : ℝ) := by
      have hden_pos : (0 : ℝ) < ((1 + 2 * p.B : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < 1 + 2 * p.B by omega)
      have hle_B : ((p.B + 1 : ℕ) : ℝ) ≤ ((1 + 2 * p.B : ℕ) : ℝ) := by
        exact_mod_cast (show p.B + 1 ≤ 1 + 2 * p.B by omega)
      have hrat : ((p.B + 1 : ℕ) : ℝ) / ((1 + 2 * p.B : ℕ) : ℝ) ≤ 1 :=
        (div_le_one hden_pos).2 hle_B
      calc
        ((p.B + 1 : ℕ) : ℝ) * (p.ζ * (s.q : ℝ) / (4 * ((1 + 2 * p.B : ℕ) : ℝ)))
            = (((p.B + 1 : ℕ) : ℝ) / ((1 + 2 * p.B : ℕ) : ℝ)) * (p.ζ / 4 * (s.q : ℝ)) := by ring
        _ ≤ 1 * (p.ζ / 4 * (s.q : ℝ)) := mul_le_mul_of_nonneg_right hrat (by positivity [p.hζ_pos])
        _ = p.ζ / 4 * (s.q : ℝ) := one_mul _
    have hlog_q : (4 : ℝ) / 3 * (p.hstar : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) ≤
        (1 : ℝ) / 10 * p.ζ * (s.q : ℝ) := by
      calc
        (4 : ℝ) / 3 * (p.hstar : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ))
            = ((4 : ℝ) / 3 * (p.hstar : ℝ) / Real.log (s.q : ℝ)) * (s.q : ℝ) := by ring
        _ ≤ ((1 : ℝ) / 10 * p.ζ) * (s.q : ℝ) := mul_le_mul_of_nonneg_right hcut_log hq_pos.le
        _ = (1 : ℝ) / 10 * p.ζ * (s.q : ℝ) := by ring
    have hord_m := cut_traffic_ord_margin p
    have hord_mul : ((4 : ℝ) / 3 * p.Dstar * p.K * (TCC4Params.γ + (p.hstar : ℝ)) + p.ζ / 4) * (s.q : ℝ) ≤
        ((4 : ℝ) / 10 * p.ζ) * (s.q : ℝ) :=
      mul_le_mul_of_nonneg_right hord_m.le hq_pos.le
    calc
      ((∑ w ∈ s.blockVerts i,
          (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
            ∃ c, st.f_ord u = some c ∧ s.targetHead u c = .inl w).card : ℕ) : ℝ)
          ≤ (4 : ℝ) / 3 * (TCC4Params.γ * p.Dstar * p.K * (s.q : ℝ) +
              (p.hstar : ℝ) * (p.Dstar * p.K * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ))) +
              p.ζ / 4 * (s.q : ℝ) := by
        linarith [htr, hsum_E, hB_frac]
      _ = ((4 : ℝ) / 3 * p.Dstar * p.K * (TCC4Params.γ + (p.hstar : ℝ)) + p.ζ / 4) * (s.q : ℝ) +
            (4 : ℝ) / 3 * (p.hstar : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ)) := by ring
      _ ≤ (4 : ℝ) / 10 * p.ζ * (s.q : ℝ) + (1 : ℝ) / 10 * p.ζ * (s.q : ℝ) := by linarith
      _ = p.ζ / 2 * (s.q : ℝ) := by ring
  have hres_le := hg.2.2.2.2 i
  have hsplit_r : (s.blockIncomingSends f i : ℝ) ≤
      ((∑ w ∈ s.blockVerts i,
        (Finset.univ.filter fun u : {v : Fin s.N // v ∈ s.S} =>
          ∃ c, st.f_ord u = some c ∧ s.targetHead u c = .inl w).card : ℕ) : ℝ) +
      ((∑ x : {x : s.Site // x ∈ Uunfin s st eo}, resSendMult s i x.1 (g_res x) : ℕ) : ℝ) := by
    exact_mod_cast hsplit
  have hKq : 0 ≤ 2 * p.K * (s.q : ℝ) := by positivity [p.K_pos]
  linarith

end Assembly

/-! ### 5. Main Reserve-Phase Theorem -/

/-- Main Reserve-Phase theorem: for all `p : TCC4Params`, there exists `d₀` such that any
`OrdinaryStageState s p.B` together with an `EarlyOutput s st` (for `d₀ ≤ s.d`) yields
a complete `SiteColoringOutput s`. -/
theorem reserve_phase_exists (hExp : ExpJointTailStmt) (p : TCC4Params) :
    ∃ d₀ : ℕ, ∀ (s : SiteSetup p), d₀ ≤ s.d →
      ∀ (st : OrdinaryStageState s p.B), EarlyOutput s st → Nonempty (SiteColoringOutput s) := by
  obtain ⟨N_rq, hN_rq⟩ := exists_rq_ge_99 p
  obtain ⟨N_lin, hN_lin⟩ := exists_pow_mul_exp_neg_lin_le 1
    (c := p.ζ / 10) (C := (1 : ℝ) / 2000) (by positivity [p.hζ_pos]) (by norm_num)
  have hgap_pos : 0 < p.ζ / 8 - (((25 : ℝ) * ((1001 : ℝ) / 1000) * p.η) / 3 + p.ζ / 10) := by
    linarith [reserve_send_mgf_margin p]
  let N_shift : ℕ := Nat.ceil (((1 : ℝ) / 2) /
    (p.ζ / 8 - (((25 : ℝ) * ((1001 : ℝ) / 1000) * p.η) / 3 + p.ζ / 10))) + 1
  have hgF_pos : 0 < gF p := lt_of_lt_of_le (by norm_num) (gF_ge p)
  have hκ_pos : (0 : ℝ) < TCC4Params.κ := by unfold TCC4Params.κ; norm_num
  let L_thr : ℝ := max 2 (max
    (((3 * p.B + 2 : ℕ) : ℝ) / (gF p * (TCC4Params.κ / 4)))
    ((4 : ℝ) / 3 * (p.hstar : ℝ) / ((1 : ℝ) / 10 * p.ζ)))
  obtain ⟨N_log, hN_log⟩ := exists_log_ge L_thr
  refine ⟨max N_rq (max N_lin (max N_shift N_log)), fun s hd st eo => ?_⟩
  have hq_ge_d : s.d ≤ s.q := by have := s.hq_lo; omega
  have hq_all : max N_rq (max N_lin (max N_shift N_log)) ≤ s.q := hd.trans hq_ge_d
  have hq_rq : N_rq ≤ s.q := le_trans (le_max_left _ _) hq_all
  have hq_lin : N_lin ≤ s.q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq_all
  have hq_shift : N_shift ≤ s.q :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hq_all
  have hq_log : N_log ≤ s.q :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hq_all
  have hrq99 : (99 : ℝ) / 100 * p.r * (s.q : ℝ) ≤ (p.rq s.q : ℝ) := hN_rq s.q hq_rq
  have hsend_lin : 2 * (s.q : ℝ) * Real.exp (- p.ζ / 10 * (s.q : ℝ)) ≤ (1 : ℝ) / 1000 := by
    have h1 := hN_lin s.q hq_lin
    have heq : -(p.ζ / 10) * (s.q : ℝ) = - p.ζ / 10 * (s.q : ℝ) := by ring
    rw [pow_one, heq] at h1
    linarith
  have hshift : (1 : ℝ) / 2 ≤
      (p.ζ / 8 - (((25 : ℝ) * ((1001 : ℝ) / 1000) * p.η) / 3 + p.ζ / 10)) * (s.q : ℝ) := by
    let target : ℝ := ((1 : ℝ) / 2) /
      (p.ζ / 8 - (((25 : ℝ) * ((1001 : ℝ) / 1000) * p.η) / 3 + p.ζ / 10))
    have h1 : target ≤ (s.q : ℝ) := by
      have ha : target ≤ (Nat.ceil target : ℝ) := Nat.le_ceil target
      have hb : (Nat.ceil target : ℝ) ≤ (s.q : ℝ) := by
        exact_mod_cast (show Nat.ceil target ≤ s.q by dsimp [N_shift, target] at hq_shift ⊢; omega)
      exact ha.trans hb
    dsimp [target] at h1
    rw [div_le_iff₀ hgap_pos] at h1
    linarith
  have hlog_all := hN_log s.q hq_log
  have hlog2 : 2 ≤ Real.log (s.q : ℝ) := le_trans (le_max_left _ _) hlog_all
  have hlog_pos : 0 < Real.log (s.q : ℝ) := by linarith
  have hlarge_log : ((3 * p.B + 2 : ℕ) : ℝ) / (gF p * Real.log (s.q : ℝ)) ≤ TCC4Params.κ / 4 := by
    have h1 : ((3 * p.B + 2 : ℕ) : ℝ) / (gF p * (TCC4Params.κ / 4)) ≤ Real.log (s.q : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlog_all
    rw [div_le_iff₀ (mul_pos hgF_pos hlog_pos)]
    rw [div_le_iff₀ (mul_pos hgF_pos (by positivity))] at h1
    linarith
  have hcut_log : (4 : ℝ) / 3 * (p.hstar : ℝ) / Real.log (s.q : ℝ) ≤ (1 : ℝ) / 10 * p.ζ := by
    have h1 : (4 : ℝ) / 3 * (p.hstar : ℝ) / ((1 : ℝ) / 10 * p.ζ) ≤ Real.log (s.q : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlog_all
    rw [div_le_iff₀ hlog_pos]
    rw [div_le_iff₀ (by positivity [p.hζ_pos])] at h1
    linarith
  -- Run the hereditary counting induction on `Uunfin`!
  have hind := reserve_counting_induction s st eo hExp hrq99 hsend_lin hshift
    (Uunfin s st eo).card (Uunfin s st eo) Finset.Subset.rfl le_rfl
  obtain ⟨g_res, hg_mem⟩ := Finset.card_pos.1 hind.1
  have hg_valid : IsValidReserve s st eo (Uunfin s st eo) g_res := by
    classical
    exact (Finset.mem_filter.1 hg_mem).2
  exact ⟨{
    f_site := totalSiteColoring s st eo g_res
    hproper := reserve_proper s st eo hg_valid
    hload := reserve_load s st eo hg_valid
    hbad_cols := reserve_bad_cols s st eo hg_valid hrq99 hlog_pos hlarge_log
    hincoming_sends := reserve_incoming_sends s st eo hg_valid hcut_log
  }⟩

end TCC4.M4
