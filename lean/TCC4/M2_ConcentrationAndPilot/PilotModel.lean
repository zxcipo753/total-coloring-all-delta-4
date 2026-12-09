module

public import TCC4.M2_ConcentrationAndPilot.BasicSetup

@[expose] public section

/-!
# Equalized Pilot Probability Space and Deterministic Invariants (Section 4)

Constructs the Step-1 independent product distribution `pilotDist s hd` over:
- Ordinary vertex coordinates `OrdV s := {v : Fin s.N // v ∈ s.S}`, each taking values in
  `Option (Fin (p.mainN s.q) × Bool)` (encoding both the raw categorical offer `γ/n` and
  the equalized thinning coin `s / P(u, c)`).
- Head coordinates `s.Head`, carrying the independent ghost Bernoulli coin `(γ - r_w) / (1 - r_w)`
  at real heads and independent `Bernoulli(γ)` at virtual heads.

Proves all deterministic Stage-0 pilot invariants (`hpilot_proper`, `hpilot_dom`,
`hpilot_blanks_*`, `hL_rem_def`, `hload_le_aux`, `haux_le_cap`, nontiny small-cut prefix cap)
and exact marginals (`Pr(R*(u, c)) = g / n`, `Pr(u ∈ V_rem) = 1 - g`, `Pr(J h = true) = γ`).
-/

namespace TCC4.M2

open scoped BigOperators
open TCC4.SpecGate TCC4.ProbTools

section PilotSpace

variable {p : TCC4Params} (s : SiteSetup p)

/-- Shorthand for the ordinary vertex subtype `S`. -/
abbrev OrdV := {v : Fin s.N // v ∈ s.S}

/-- Configuration space for ordinary vertex pilot draws `(raw offer, thinning bit)`. -/
abbrev OfferSpace := OrdV s → Option (Fin (p.mainN s.q) × Bool)

/-- Extract the raw pilot color offer of ordinary vertex `u`. -/
def rawOffer (ω : OfferSpace s) (u : OrdV s) : Option (Fin (p.mainN s.q)) :=
  (ω u).map Prod.fst

/-- Extract the thinning coin of ordinary vertex `u`. -/
def thinCoin (ω : OfferSpace s) (u : OrdV s) : Bool :=
  match ω u with
  | some (_, b) => b
  | none => false

open Classical in
/-- Colors at vertex `z` whose raw offer blocks the offer `(u, c)`. -/
noncomputable def forbiddenColors (u : OrdV s) (c : Fin (p.mainN s.q)) (z : OrdV s) :
    Finset (Fin (p.mainN s.q)) :=
  Finset.univ.filter fun c' =>
    (s.Ho.Adj u z ∧ c' = c) ∨
    (∃ w : Fin s.N, s.targetHead u c = .inl w ∧ s.targetHead z c' = .inl w)

lemma card_forbiddenColors_le_two (u : OrdV s) (c : Fin (p.mainN s.q)) (z : OrdV s) :
    (forbiddenColors s u c z).card ≤ 2 := by
  classical
  let A : Finset (Fin (p.mainN s.q)) := Finset.univ.filter fun c' => s.Ho.Adj u z ∧ c' = c
  let B : Finset (Fin (p.mainN s.q)) := Finset.univ.filter fun c' =>
    ∃ w : Fin s.N, s.targetHead u c = .inl w ∧ s.targetHead z c' = .inl w
  have hsub : forbiddenColors s u c z ⊆ A ∪ B := by
    intro c' hc'
    simp only [forbiddenColors, Finset.mem_filter, Finset.mem_univ, true_and] at hc'
    rw [Finset.mem_union]
    rcases hc' with h1 | h2
    · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)
  have hA : A.card ≤ 1 := by
    have hAs : A ⊆ {c} := fun c' hc' => by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      exact Finset.mem_singleton.2 hc'.2
    exact (Finset.card_le_card hAs).trans (by simp)
  have hB : B.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro c₁ hc₁ c₂ hc₂
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    rcases hc₁ with ⟨w₁, hu₁, hz₁⟩
    rcases hc₂ with ⟨w₂, hu₂, hz₂⟩
    have hw : w₁ = w₂ := Sum.inl.inj (hu₁.symm.trans hu₂)
    subst hw
    exact targetHead_injective_color s z (hz₁.trans hz₂.symm)
  calc
    (forbiddenColors s u c z).card ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ ≤ 1 + 1 := add_le_add hA hB

lemma sum_card_forbiddenColors_le (u : OrdV s) (c : Fin (p.mainN s.q)) :
    ∑ z ∈ Finset.univ.erase u, (forbiddenColors s u c z).card ≤ 2 * s.d := by
  classical
  let A : OrdV s → Finset (Fin (p.mainN s.q)) := fun z =>
    Finset.univ.filter fun c' => s.Ho.Adj u z ∧ c' = c
  let B : OrdV s → Finset (Fin (p.mainN s.q)) := fun z =>
    Finset.univ.filter fun c' =>
      ∃ w : Fin s.N, s.targetHead u c = .inl w ∧ s.targetHead z c' = .inl w
  have hterm : ∀ z : OrdV s, (forbiddenColors s u c z).card ≤ (A z).card + (B z).card := by
    intro z
    have hsub : forbiddenColors s u c z ⊆ A z ∪ B z := by
      intro c' hc'
      simp only [forbiddenColors, Finset.mem_filter, Finset.mem_univ, true_and] at hc'
      rw [Finset.mem_union]
      rcases hc' with h1 | h2
      · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
      · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hsumA : ∑ z ∈ Finset.univ.erase u, (A z).card ≤ s.d := by
    have h1 : ∀ z : OrdV s, (A z).card ≤ if s.Ho.Adj u z then 1 else 0 := by
      intro z
      split_ifs with hadj
      · have hsub : A z ⊆ {c} := fun c' hc' =>
          Finset.mem_singleton.2 (Finset.mem_filter.1 hc').2.2
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hemp : A z = ∅ := by
          ext c'
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          intro h; exact hadj h.1
        simp [hemp]
    calc
      ∑ z ∈ Finset.univ.erase u, (A z).card ≤
          ∑ z ∈ Finset.univ.erase u, (if s.Ho.Adj u z then 1 else 0) :=
        Finset.sum_le_sum fun z _ => h1 z
      _ ≤ ∑ z : OrdV s, (if s.Ho.Adj u z then 1 else 0) :=
        Finset.sum_le_univ_sum_of_nonneg fun z => Nat.zero_le _
      _ = (Finset.univ.filter fun z : OrdV s => s.Ho.Adj u z).card := by
        rw [Finset.card_filter]
      _ ≤ s.d := card_Ho_neighbors_le s u
  have hsumB : ∑ z ∈ Finset.univ.erase u, (B z).card ≤ s.d := by
    cases hT : s.targetHead u c with
    | inr uc =>
      have hzero : ∀ z : OrdV s, (B z).card = 0 := by
        intro z
        rw [Finset.card_eq_zero]
        ext c'
        simp [B, hT]
      simp [hzero]
    | inl w =>
      have h1 : ∀ z : OrdV s, (B z).card ≤ if s.G.Adj w z.1 then 1 else 0 := by
        intro z
        split_ifs with hadj
        · rw [Finset.card_le_one]
          intro c₁ hc₁ c₂ hc₂
          simp only [B, hT, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
          rcases hc₁ with ⟨w₁, hw₁, hz₁⟩
          rcases hc₂ with ⟨w₂, hw₂, hz₂⟩
          have hw1 : w = w₁ := Sum.inl.inj hw₁
          have hw2 : w = w₂ := Sum.inl.inj hw₂
          subst hw1; subst hw2
          exact targetHead_injective_color s z (hz₁.trans hz₂.symm)
        · have hemp : B z = ∅ := by
            ext c'
            simp only [B, hT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            rintro ⟨w', hw', hz'⟩
            have hw1 : w = w' := Sum.inl.inj hw'
            subst hw1
            rw [targetHead_eq_inl_iff] at hz'
            rcases realHead_spec s hz' with ⟨hzadj, _⟩
            exact hadj hzadj.symm
          simp [hemp]
      calc
        ∑ z ∈ Finset.univ.erase u, (B z).card ≤
            ∑ z ∈ Finset.univ.erase u, (if s.G.Adj w z.1 then 1 else 0) :=
          Finset.sum_le_sum fun z _ => h1 z
        _ ≤ ∑ z : OrdV s, (if s.G.Adj w z.1 then 1 else 0) :=
          Finset.sum_le_univ_sum_of_nonneg fun z => Nat.zero_le _
        _ = (Finset.univ.filter fun z : OrdV s => s.G.Adj w z.1).card := by
          rw [Finset.card_filter]
        _ ≤ (Finset.univ.filter fun v : Fin s.N => s.G.Adj w v).card := by
          refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
          · intro z hz
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            exact hz
          · intro z₁ _ z₂ _ h; exact Subtype.ext h
        _ = s.d := card_G_neighbors_eq s w
  calc
    ∑ z ∈ Finset.univ.erase u, (forbiddenColors s u c z).card ≤
        ∑ z ∈ Finset.univ.erase u, ((A z).card + (B z).card) :=
      Finset.sum_le_sum fun z _ => hterm z
    _ = (∑ z ∈ Finset.univ.erase u, (A z).card) + ∑ z ∈ Finset.univ.erase u, (B z).card :=
      Finset.sum_add_distrib
    _ ≤ s.d + s.d := add_le_add hsumA hsumB
    _ = 2 * s.d := by omega

/-- Exact escape probability `P(u, c)` of offer `(u, c)`. -/
noncomputable def escapeProb (u : OrdV s) (c : Fin (p.mainN s.q)) : ℝ :=
  ∏ z ∈ Finset.univ.erase u,
    (1 - ((forbiddenColors s u c z).card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)))

/-- Elementary log lower bound: for `0 ≤ x ≤ 1 / 10`, `-(10 / 9) * x ≤ log (1 - x)`. -/
lemma neg_ten_ninths_mul_le_log_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ (1 : ℝ) / 10) :
    -((10 : ℝ) / 9) * x ≤ Real.log (1 - x) := by
  have h1x : 0 < 1 - x := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 h1x)
  rw [Real.log_inv] at hlog
  have hdiv : (1 - x)⁻¹ - 1 ≤ (10 : ℝ) / 9 * x := by
    have hrew : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1x.ne']; ring
    rw [hrew, div_le_iff₀ h1x]
    nlinarith
  linarith

/-- Product lower bound: if `0 ≤ a z ≤ 1 / 10` on `T`, then
`exp (-(10 / 9) * ∑ z ∈ T, a z) ≤ ∏ z ∈ T, (1 - a z)`. -/
lemma exp_neg_ten_ninths_sum_le_prod_one_sub {ι : Type*} (T : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ z ∈ T, 0 ≤ a z) (ha1 : ∀ z ∈ T, a z ≤ (1 : ℝ) / 10) :
    Real.exp (-((10 : ℝ) / 9) * ∑ z ∈ T, a z) ≤ ∏ z ∈ T, (1 - a z) := by
  have h1 : Real.exp (-((10 : ℝ) / 9) * ∑ z ∈ T, a z) =
      ∏ z ∈ T, Real.exp (-((10 : ℝ) / 9) * a z) := by
    rw [Finset.mul_sum, Real.exp_sum]
  rw [h1]
  refine Finset.prod_le_prod₀ (fun z _ => (Real.exp_pos _).le) fun z hz => ?_
  have hpos : 0 < 1 - a z := by linarith [ha1 z hz]
  calc
    Real.exp (-((10 : ℝ) / 9) * a z) ≤ Real.exp (Real.log (1 - a z)) :=
      Real.exp_le_exp.2 (neg_ten_ninths_mul_le_log_one_sub (ha0 z hz) (ha1 z hz))
    _ = 1 - a z := Real.exp_log hpos

/-- For `s.d ≥ 20`, every escape probability strictly exceeds `TCC4Params.s = exp (-3 γ)`
and is at most `1`. -/
lemma escapeProb_gt_s (hd : 20 ≤ s.d) (u : OrdV s) (c : Fin (p.mainN s.q)) :
    TCC4Params.s < escapeProb s u c ∧ escapeProb s u c ≤ 1 := by
  have hq : 21 ≤ s.q := by have := s.hq_lo; omega
  have hn_ge : (10 : ℝ) ≤ (p.mainN s.q : ℝ) := by
    have h1 := mainN_ge_half_q p s.q
    have h2 : (21 : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast hq
    linarith
  have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) := by linarith
  let a : OrdV s → ℝ := fun z =>
    ((forbiddenColors s u c z).card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ))
  have ha0 : ∀ z ∈ Finset.univ.erase u, 0 ≤ a z := fun z _ => by
    dsimp [a]; have := γ_pos; positivity
  have ha1 : ∀ z ∈ Finset.univ.erase u, a z ≤ (1 : ℝ) / 10 := fun z _ => by
    dsimp [a]
    have h2 : ((forbiddenColors s u c z).card : ℝ) ≤ 2 := by
      exact_mod_cast card_forbiddenColors_le_two s u c z
    rw [γ_eq]
    have hdiv : ((1 : ℝ) / 100) / (p.mainN s.q : ℝ) ≤ (1 : ℝ) / 1000 := by
      rw [div_le_iff₀ hn_pos]; linarith
    nlinarith
  have hle1 : escapeProb s u c ≤ 1 := by
    unfold escapeProb
    refine Finset.prod_le_one₀ (fun z hz => by linarith [ha1 z hz])
      (fun z hz => by linarith [ha0 z hz])
  have hsum_le : ∑ z ∈ Finset.univ.erase u, a z ≤ 2 * p.Dstar * TCC4Params.γ := by
    dsimp [a]
    rw [← Finset.sum_mul]
    have hcard : (∑ z ∈ Finset.univ.erase u, ((forbiddenColors s u c z).card : ℝ)) ≤ 2 * (s.d : ℝ) := by
      exact_mod_cast sum_card_forbiddenColors_le s u c
    have hd_div : (s.d : ℝ) / (p.mainN s.q : ℝ) ≤ p.Dstar := d_div_mainN_le_Dstar p s.hq_lo
    calc
      (∑ z ∈ Finset.univ.erase u, ((forbiddenColors s u c z).card : ℝ)) *
          (TCC4Params.γ / (p.mainN s.q : ℝ)) ≤
        (2 * (s.d : ℝ)) * (TCC4Params.γ / (p.mainN s.q : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg γ_pos.le hn_pos.le)
      _ = 2 * ((s.d : ℝ) / (p.mainN s.q : ℝ)) * TCC4Params.γ := by ring
      _ ≤ 2 * p.Dstar * TCC4Params.γ := by
        have := γ_pos; nlinarith
  have hD_le : p.Dstar ≤ (101 : ℝ) / 100 := by
    have h1 := Dstar_le_bound p
    have h2 : p.r ≤ (1 : ℝ) / (10 : ℝ) ^ 18 := by
      unfold TCC4Params.r
      have hε := p.ε₀_le
      norm_num at hε ⊢; linarith
    linarith
  have hexp_lt : TCC4Params.s < Real.exp (-((10 : ℝ) / 9) * ∑ z ∈ Finset.univ.erase u, a z) := by
    unfold TCC4Params.s
    rw [Real.exp_lt_exp]
    have hγ := γ_pos
    nlinarith
  exact ⟨lt_of_lt_of_le hexp_lt (exp_neg_ten_ninths_sum_le_prod_one_sub _ ha0 ha1), hle1⟩

/-- Equalized thinning probability `s / P(u, c)`. -/
noncomputable def thinProb (u : OrdV s) (c : Fin (p.mainN s.q)) : ℝ :=
  TCC4Params.s / escapeProb s u c

lemma thinProb_bounds (hd : 20 ≤ s.d) (u : OrdV s) (c : Fin (p.mainN s.q)) :
    TCC4Params.s ≤ thinProb s u c ∧ thinProb s u c < 1 := by
  obtain ⟨hgt, hle⟩ := escapeProb_gt_s s hd u c
  have hP_pos : 0 < escapeProb s u c := lt_trans TCC4Params.s_pos hgt
  unfold thinProb
  refine ⟨?_, (div_lt_one hP_pos).2 hgt⟩
  rw [le_div_iff₀ hP_pos]
  nlinarith [TCC4Params.s_pos]

/-- Per-vertex distribution on `Option (Fin (p.mainN s.q) × Bool)`. -/
noncomputable def vertexOfferDist (hd : 20 ≤ s.d) (u : OrdV s) :
    FinDist (Option (Fin (p.mainN s.q) × Bool)) where
  prob x := match x with
    | none => 1 - TCC4Params.γ
    | some (c, true) => (TCC4Params.γ / (p.mainN s.q : ℝ)) * thinProb s u c
    | some (c, false) => (TCC4Params.γ / (p.mainN s.q : ℝ)) * (1 - thinProb s u c)
  nonneg x := by
    have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) :=
      Nat.cast_pos.2 (mainN_pos_of_pos p (by have := s.hq_lo; omega))
    cases x with
    | none => linarith [γ_lt_one]
    | some cb =>
      rcases cb with ⟨c, b⟩
      obtain ⟨hlo, hhi⟩ := thinProb_bounds s hd u c
      have hs_pos := TCC4Params.s_pos
      have hγ_pos := γ_pos
      cases b
      · dsimp only; exact mul_nonneg (div_nonneg hγ_pos.le hn_pos.le) (by linarith)
      · dsimp only; exact mul_nonneg (div_nonneg hγ_pos.le hn_pos.le) (by linarith)
  sum_eq_one := by
    have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) :=
      Nat.cast_pos.2 (mainN_pos_of_pos p (by have := s.hq_lo; omega))
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    have hinner : ∀ c : Fin (p.mainN s.q),
        (∑ b : Bool,
          match (some (c, b) : Option (Fin (p.mainN s.q) × Bool)) with
          | none => 1 - TCC4Params.γ
          | some (c', true) => (TCC4Params.γ / (p.mainN s.q : ℝ)) * thinProb s u c'
          | some (c', false) => (TCC4Params.γ / (p.mainN s.q : ℝ)) * (1 - thinProb s u c')) =
          TCC4Params.γ / (p.mainN s.q : ℝ) := by
      intro c
      simp
      ring
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
    ring

/-- Product distribution over all ordinary vertex pilot draws. -/
noncomputable def offerDist (hd : 20 ≤ s.d) : FinDist (OfferSpace s) :=
  prodDist (vertexOfferDist s hd)

lemma vertexOfferDist_probOf_rawOffer_some (hd : 20 ≤ s.d) (u : OrdV s) (c : Fin (p.mainN s.q)) :
    (vertexOfferDist s hd u).probOf {x | x.map Prod.fst = some c} =
      TCC4Params.γ / (p.mainN s.q : ℝ) := by
  classical
  unfold FinDist.probOf
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Set.mem_ofPred_eq, Option.map_none, reduceCtorEq, ↓reduceIte, zero_add]
  rw [Finset.sum_eq_single c]
  · simp [vertexOfferDist]
    ring
  · intro c' _ hne
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [hne]
  · intro hnot; exact absurd (Finset.mem_univ c) hnot

lemma vertexOfferDist_probOf_rawOffer_mem (hd : 20 ≤ s.d) (u : OrdV s)
    (C : Finset (Fin (p.mainN s.q))) :
    (vertexOfferDist s hd u).probOf {x | ∃ c ∈ C, x.map Prod.fst = some c} =
      (C.card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)) := by
  classical
  induction C using Finset.induction with
  | empty => simp
  | @insert c C hc ih =>
    have hEq : {x : Option (Fin (p.mainN s.q) × Bool) | ∃ c' ∈ insert c C, x.map Prod.fst = some c'} =
        {x | x.map Prod.fst = some c} ∪ {x | ∃ c' ∈ C, x.map Prod.fst = some c'} := by
      ext x; simp
    have hdisj : Disjoint
        {x : Option (Fin (p.mainN s.q) × Bool) | x.map Prod.fst = some c}
        {x | ∃ c' ∈ C, x.map Prod.fst = some c'} := by
      rw [Set.disjoint_left]
      rintro x hx ⟨c', hc', hx'⟩
      have hcc' : c = c' := Option.some.inj (hx.symm.trans hx')
      exact hc (hcc' ▸ hc')
    rw [hEq, FinDist.probOf_union_eq_of_disjoint _ hdisj,
      vertexOfferDist_probOf_rawOffer_some s hd u c, ih, Finset.card_insert_of_notMem hc]
    push_cast; ring

lemma offerDist_probOf_rawOffer_eq (hd : 20 ≤ s.d) (u : OrdV s) (c : Fin (p.mainN s.q)) :
    (offerDist s hd).probOf {ω | rawOffer s ω u = some c} =
      TCC4Params.γ / (p.mainN s.q : ℝ) := by
  unfold offerDist rawOffer
  simpa using prodDist_probOf_coord (vertexOfferDist s hd) u {x | x.map Prod.fst = some c} |>.trans
    (vertexOfferDist_probOf_rawOffer_some s hd u c)

lemma offerDist_probOf_rawOffer_mem (hd : 20 ≤ s.d) (u : OrdV s)
    (C : Finset (Fin (p.mainN s.q))) :
    (offerDist s hd).probOf {ω | ∃ c ∈ C, rawOffer s ω u = some c} =
      (C.card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)) := by
  unfold offerDist rawOffer
  simpa using prodDist_probOf_coord (vertexOfferDist s hd) u
    {x | ∃ c ∈ C, x.map Prod.fst = some c} |>.trans
    (vertexOfferDist_probOf_rawOffer_mem s hd u C)

lemma offerDist_probOf_some_true (hd : 20 ≤ s.d) (u : OrdV s) (c : Fin (p.mainN s.q)) :
    (offerDist s hd).probOf {ω | ω u = some (c, true)} =
      (TCC4Params.γ / (p.mainN s.q : ℝ)) * thinProb s u c := by
  classical
  unfold offerDist
  have h1 : (prodDist (vertexOfferDist s hd)).probOf {ω | ω u = some (c, true)} =
      (vertexOfferDist s hd u).probOf {x | x = some (c, true)} :=
    prodDist_probOf_coord (vertexOfferDist s hd) u {x | x = some (c, true)}
  rw [h1]
  unfold FinDist.probOf
  simp [vertexOfferDist]

end PilotSpace

section PilotEventsAndPrefix

variable {p : TCC4Params} (s : SiteSetup p)

/-- Escape event for `(u, c)`: no `z ≠ u` offers any color in `forbiddenColors s u c z`. -/
def escapes (u : OrdV s) (c : Fin (p.mainN s.q)) (ω : OfferSpace s) : Prop :=
  ∀ z : OrdV s, z ≠ u → ∀ c' ∈ forbiddenColors s u c z, rawOffer s ω z ≠ some c'

/-- Pre-prefix retention `R*(u, c)`: `u` offers `c`, its thinning coin is `true`, and `(u, c)` escapes. -/
def preRetains (u : OrdV s) (c : Fin (p.mainN s.q)) (ω : OfferSpace s) : Prop :=
  ω u = some (c, true) ∧ escapes s u c ω

/-- Remaining ordinary vertex predicate `u ∈ V_rem`: no pre-prefix retention `R*(u, c)` occurs. -/
def inVrem (ω : OfferSpace s) (u : OrdV s) : Prop :=
  ∀ c : Fin (p.mainN s.q), ¬ preRetains s u c ω

lemma escapes_eventDependsOn (u : OrdV s) (c : Fin (p.mainN s.q)) :
    EventDependsOn {ω : OfferSpace s | escapes s u c ω} (Finset.univ.erase u) := by
  intro ω₁ ω₂ hEq
  simp only [Set.mem_ofPred_eq, escapes, rawOffer]
  refine forall₂_congr fun z hz => ?_
  have hzm : z ∈ Finset.univ.erase u := Finset.mem_erase.2 ⟨hz, Finset.mem_univ z⟩
  rw [hEq z hzm]

lemma offerDist_probOf_escapes (hd : 20 ≤ s.d) (u : OrdV s) (c : Fin (p.mainN s.q)) :
    (offerDist s hd).probOf {ω | escapes s u c ω} = escapeProb s u c := by
  classical
  let E : OrdV s → Set (OfferSpace s) := fun z =>
    {ω | ∀ c' ∈ forbiddenColors s u c z, rawOffer s ω z ≠ some c'}
  have hEq : {ω : OfferSpace s | escapes s u c ω} = ⋂ z ∈ Finset.univ.erase u, E z := by
    ext ω
    simp [escapes, E]
  rw [hEq]
  have hdep : ∀ z ∈ Finset.univ.erase u, EventDependsOn (E z) {z} := by
    intro z _ ω₁ ω₂ h
    have hz := h z (Finset.mem_singleton_self z)
    simp [E, rawOffer, hz]
  have hdisj : ((Finset.univ.erase u : Finset (OrdV s)) : Set (OrdV s)).PairwiseDisjoint
      (fun z => ({z} : Finset (OrdV s))) := by
    intro z₁ _ z₂ _ hne
    exact Finset.disjoint_singleton.2 hne
  unfold offerDist
  rw [prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint _ _ E (fun z => {z}) hdep hdisj]
  unfold escapeProb
  refine Finset.prod_congr rfl fun z _ => ?_
  have hcompl : E z = ({ω : OfferSpace s | ∃ c' ∈ forbiddenColors s u c z, rawOffer s ω z = some c'})ᶜ := by
    ext ω; simp [E]
  rw [hcompl, FinDist.probOf_compl]
  have hm := offerDist_probOf_rawOffer_mem s hd z (forbiddenColors s u c z)
  unfold offerDist at hm
  rw [hm]

/-- Exact pre-prefix retention probability: `Pr(R*(u, c)) = g / n`. -/
lemma offerDist_probOf_preRetains (hd : 20 ≤ s.d) (u : OrdV s) (c : Fin (p.mainN s.q)) :
    (offerDist s hd).probOf {ω | preRetains s u c ω} = TCC4Params.g / (p.mainN s.q : ℝ) := by
  have hEq : {ω : OfferSpace s | preRetains s u c ω} =
      {ω | ω u = some (c, true)} ∩ {ω | escapes s u c ω} := by
    ext ω; rfl
  rw [hEq]
  have hdep1 : EventDependsOn {ω : OfferSpace s | ω u = some (c, true)} {u} := by
    intro ω₁ ω₂ h; simp [h u (Finset.mem_singleton_self u)]
  have hdisj : Disjoint ({u} : Finset (OrdV s)) (Finset.univ.erase u) :=
    Finset.disjoint_singleton_left.2 (Finset.notMem_erase u Finset.univ)
  unfold offerDist
  rw [prodDist_probOf_inter_eq_mul_of_disjoint _ hdep1 (escapes_eventDependsOn s u c) hdisj]
  change (offerDist s hd).probOf {ω | ω u = some (c, true)} *
      (offerDist s hd).probOf {ω | escapes s u c ω} = _
  rw [offerDist_probOf_some_true s hd u c, offerDist_probOf_escapes s hd u c]
  have hP_pos : 0 < escapeProb s u c := lt_trans TCC4Params.s_pos (escapeProb_gt_s s hd u c).1
  unfold thinProb TCC4Params.g
  field_simp [hP_pos.ne']

/-- Exact remaining-vertex probability: `Pr(u ∈ V_rem) = 1 - g`. -/
lemma offerDist_probOf_inVrem (hd : 20 ≤ s.d) (u : OrdV s) :
    (offerDist s hd).probOf {ω | inVrem s ω u} = 1 - TCC4Params.g := by
  classical
  have hcompl : {ω : OfferSpace s | inVrem s ω u} =
      (⋃ c ∈ (Finset.univ : Finset (Fin (p.mainN s.q))), {ω | preRetains s u c ω})ᶜ := by
    ext ω; simp [inVrem]
  rw [hcompl, FinDist.probOf_compl]
  have hdisj : ∀ (C : Finset (Fin (p.mainN s.q))),
      (offerDist s hd).probOf (⋃ c ∈ C, {ω | preRetains s u c ω}) =
        ∑ c ∈ C, (offerDist s hd).probOf {ω | preRetains s u c ω} := by
    intro C
    induction C using Finset.induction with
    | empty => simp
    | @insert c C hc ih =>
      have hU : (⋃ c' ∈ insert c C, {ω | preRetains s u c' ω}) =
          {ω | preRetains s u c ω} ∪ ⋃ c' ∈ C, {ω | preRetains s u c' ω} := by
        ext ω; simp
      have hd' : Disjoint {ω | preRetains s u c ω} (⋃ c' ∈ C, {ω | preRetains s u c' ω}) := by
        rw [Set.disjoint_left]
        intro ω h1 h2
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at h1 h2
        rcases h2 with ⟨c', hc', h2'⟩
        have hEq : some (c, true) = some (c', true) := h1.1.symm.trans h2'.1
        have hcc' : c = c' := congrArg Prod.fst (Option.some.inj hEq)
        exact hc (hcc' ▸ hc')
      rw [hU, FinDist.probOf_union_eq_of_disjoint _ hd', ih, Finset.sum_insert hc]
  rw [hdisj]
  have hsum : (∑ c : Fin (p.mainN s.q), (offerDist s hd).probOf {ω | preRetains s u c ω}) =
      TCC4Params.g := by
    simp_rw [offerDist_probOf_preRetains s hd u]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) :=
      Nat.cast_pos.2 (mainN_pos_of_pos p (by have := s.hq_lo; omega))
    field_simp [hn_pos.ne']
  rw [hsum]

/-- Tiny weight threshold `1 / (log q)^2`. -/
noncomputable def tinyThresh : ℝ := ((Real.log (s.q : ℝ)) ^ 2)⁻¹

lemma tinyThresh_pos (hq : 3 ≤ s.q) : 0 < tinyThresh s := by
  unfold tinyThresh
  have hq3 : (3 : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast hq
  have hlog : 0 < Real.log (s.q : ℝ) := Real.log_pos (by linarith)
  positivity

/-- Nontiny light site at block `i`: `1 / (log q)^2 ≤ blockWeight i (.inl u) ≤ b`. -/
def isNontinyLight (i : Fin s.numBlocks) (u : OrdV s) : Prop :=
  tinyThresh s ≤ s.blockWeight i (.inl u) ∧ s.blockWeight i (.inl u) ≤ TCC4Params.b

/-- Strict linear order on ordinary sites by increasing `blockWeight i`, ties broken by vertex index. -/
def precedes (i : Fin s.numBlocks) (v u : OrdV s) : Prop :=
  s.blockWeight i (.inl v) < s.blockWeight i (.inl u) ∨
  (s.blockWeight i (.inl v) = s.blockWeight i (.inl u) ∧ v.1.1 < u.1.1)

lemma precedes_irrefl (i : Fin s.numBlocks) (u : OrdV s) : ¬ precedes s i u u := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

lemma precedes_trans (i : Fin s.numBlocks) {u v w : OrdV s}
    (h1 : precedes s i u v) (h2 : precedes s i v w) : precedes s i u w := by
  rcases h1 with h1 | ⟨he1, hl1⟩ <;> rcases h2 with h2 | ⟨he2, hl2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1.symm ▸ h2)
  · exact Or.inr ⟨he1.trans he2, lt_trans hl1 hl2⟩

lemma precedes_total (i : Fin s.numBlocks) {u v : OrdV s} (hne : u ≠ v) :
    precedes s i u v ∨ precedes s i v u := by
  rcases lt_trichotomy (s.blockWeight i (.inl u)) (s.blockWeight i (.inl v)) with h | h | h
  · exact Or.inl (Or.inl h)
  · have hval_ne : u.1.1 ≠ v.1.1 := fun hEq => hne (Subtype.ext (Fin.ext hEq))
    rcases lt_or_gt_of_ne hval_ne with hl | hg
    · exact Or.inl (Or.inr ⟨h, hl⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hg⟩)
  · exact Or.inr (Or.inl h)

lemma weight_le_of_precedes {i : Fin s.numBlocks} {v u : OrdV s} (h : precedes s i v u) :
    s.blockWeight i (.inl v) ≤ s.blockWeight i (.inl u) := by
  rcases h with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

open Classical in
/-- Pilot small-cut nontiny prefix failure for `(u, c)` at block `i`. -/
def prefixFailAt (i : Fin s.numBlocks) (u : OrdV s) (c : Fin (p.mainN s.q))
    (ω : OfferSpace s) : Prop :=
  isNontinyLight s i u ∧
    (6 : ℝ) / 1000 - TCC4Params.b <
      s.blockWeight i (.inl u) +
        ∑ v ∈ Finset.univ.filter (fun v : OrdV s =>
          isNontinyLight s i v ∧ precedes s i v u ∧ rawOffer s ω v = some c),
        s.blockWeight i (.inl v)

/-- Pilot small-cut prefix acceptance for `(u, c)`. -/
def prefixOK (u : OrdV s) (c : Fin (p.mainN s.q)) (ω : OfferSpace s) : Prop :=
  ∀ i : Fin s.numBlocks, s.cutRatio i < TCC4Params.κ → ¬ prefixFailAt s i u c ω

lemma prefixOK_eventDependsOn (u : OrdV s) (c : Fin (p.mainN s.q)) :
    EventDependsOn {ω : OfferSpace s | prefixOK s u c ω} (Finset.univ.erase u) := by
  classical
  intro ω₁ ω₂ hEq
  simp only [Set.mem_ofPred_eq, prefixOK, prefixFailAt]
  refine forall₂_congr fun i _ => not_congr (and_congr_right fun _ => ?_)
  have hfilt :
      (Finset.univ.filter fun v : OrdV s =>
        isNontinyLight s i v ∧ precedes s i v u ∧ rawOffer s ω₁ v = some c) =
      (Finset.univ.filter fun v : OrdV s =>
        isNontinyLight s i v ∧ precedes s i v u ∧ rawOffer s ω₂ v = some c) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun _ => and_congr_right fun hprec => ?_
    have hne : v ≠ u := fun hv => precedes_irrefl s i u (hv ▸ hprec)
    have hmem : v ∈ Finset.univ.erase u := Finset.mem_erase.2 ⟨hne, Finset.mem_univ v⟩
    simp [rawOffer, hEq v hmem]
  rw [hfilt]

/-- Final pilot retention `R(u, c)` after both escape thinning and small-cut prefix filtering. -/
def retains (u : OrdV s) (c : Fin (p.mainN s.q)) (ω : OfferSpace s) : Prop :=
  preRetains s u c ω ∧ prefixOK s u c ω

open Classical in
/-- Final partial pilot coloring `f_pilot` extracted from `ω : OfferSpace s`. -/
noncomputable def fPilot (ω : OfferSpace s) (u : OrdV s) : Option (Fin (p.mainN s.q)) :=
  match ω u with
  | some (c, true) => if escapes s u c ω ∧ prefixOK s u c ω then some c else none
  | _ => none

lemma fPilot_eq_some_iff (ω : OfferSpace s) (u : OrdV s) (c : Fin (p.mainN s.q)) :
    fPilot s ω u = some c ↔ retains s u c ω := by
  classical
  unfold fPilot retains preRetains
  cases h : ω u with
  | none => simp
  | some cb =>
    rcases cb with ⟨c', b⟩
    cases b
    · simp
    · simp only [Option.some.injEq, Prod.mk.injEq, and_true]
      split_ifs with hok
      · constructor
        · intro hc
          have hc' : c' = c := Option.some.inj hc
          subst hc'
          exact ⟨⟨rfl, hok.1⟩, hok.2⟩
        · rintro ⟨⟨hc, _⟩, _⟩
          exact congrArg some hc
      · constructor
        · intro hno; exact absurd hno (by simp)
        · rintro ⟨⟨hc, hesc⟩, hpref⟩
          subst hc
          exact absurd ⟨hesc, hpref⟩ hok

lemma fPilot_implies_rawOffer {ω : OfferSpace s} {u : OrdV s} {c : Fin (p.mainN s.q)}
    (h : fPilot s ω u = some c) : rawOffer s ω u = some c := by
  have hr := (fPilot_eq_some_iff s ω u c).1 h
  simp [rawOffer, hr.1.1]

open Classical in
/-- Remaining ordinary vertex set `V_rem`. -/
noncomputable def VremSet (ω : OfferSpace s) : Finset (OrdV s) :=
  Finset.univ.filter fun u => inVrem s ω u

open Classical in
/-- Remaining list `L_rem(v)` of main colors not retained at any `H_o`-neighbor of `v`. -/
noncomputable def LremSet (ω : OfferSpace s) (v : OrdV s) : Finset (Fin (p.mainN s.q)) :=
  Finset.univ.filter fun c => ∀ u : OrdV s, s.Ho.Adj v u → fPilot s ω u ≠ some c

open Classical in
/-- Pilot prefix blanks: sites where `R*(u, c)` occurred (`u ∉ V_rem`) yet `f_pilot u = none`. -/
noncomputable def pilotBlanksSet (ω : OfferSpace s) : Finset (OrdV s) :=
  Finset.univ.filter fun u => u ∉ VremSet s ω ∧ fPilot s ω u = none

lemma fPilot_proper (ω : OfferSpace s) :
    ∀ u v : OrdV s, s.Ho.Adj u v → ∀ c, fPilot s ω u = some c → fPilot s ω v ≠ some c := by
  intro u v hadj c hu hv
  have hru := (fPilot_eq_some_iff s ω u c).1 hu
  have hne : v ≠ u := fun hEq => s.Ho.loopless.irrefl u (hEq ▸ hadj)
  have hmem : c ∈ forbiddenColors s u c v := by
    classical
    exact Finset.mem_filter.2 ⟨Finset.mem_univ c, Or.inl ⟨hadj, rfl⟩⟩
  exact hru.1.2 v hne c hmem (fPilot_implies_rawOffer s hv)

lemma fPilot_dom (ω : OfferSpace s) :
    ∀ u c, fPilot s ω u = some c → u ∉ VremSet s ω := by
  classical
  intro u c h hmem
  have hr := (fPilot_eq_some_iff s ω u c).1 h
  have hin : inVrem s ω u := (Finset.mem_filter.1 hmem).2
  exact hin c hr.1

lemma fPilot_at_most_one_send (ω : OfferSpace s) {u₁ u₂ : OrdV s} {c₁ c₂ : Fin (p.mainN s.q)}
    {w : Fin s.N} (h₁ : fPilot s ω u₁ = some c₁) (h₂ : fPilot s ω u₂ = some c₂)
    (ht₁ : s.targetHead u₁ c₁ = .inl w) (ht₂ : s.targetHead u₂ c₂ = .inl w) :
    u₁ = u₂ := by
  by_contra hne
  have hr₁ := (fPilot_eq_some_iff s ω u₁ c₁).1 h₁
  have hmem : c₂ ∈ forbiddenColors s u₁ c₁ u₂ := by
    classical
    exact Finset.mem_filter.2 ⟨Finset.mem_univ c₂, Or.inr ⟨w, ht₁, ht₂⟩⟩
  exact hr₁.1.2 u₂ (Ne.symm hne) c₂ hmem (fPilot_implies_rawOffer s h₂)

/-- Real pilot hit indicator at real head `w`. -/
def realHit (ω : OfferSpace s) (w : Fin s.N) : Prop :=
  ∃ u : OrdV s, ∃ c : Fin (p.mainN s.q), fPilot s ω u = some c ∧ s.targetHead u c = .inl w

open Classical in
lemma partialOrdRealLoad_fPilot_le_realHit (ω : OfferSpace s) (w : Fin s.N) :
    s.partialOrdRealLoad (fPilot s ω) w ≤ if realHit s ω w then 1 else 0 := by
  unfold SiteSetup.partialOrdRealLoad
  split_ifs with hhit
  · rw [Finset.card_le_one]
    intro u₁ hu₁ u₂ hu₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    rcases hu₁ with ⟨c₁, hf₁, hadj₁, hφ₁⟩
    rcases hu₂ with ⟨c₂, hf₂, hadj₂, hφ₂⟩
    have ht₁ : s.targetHead u₁ c₁ = .inl w :=
      (targetHead_eq_inl_iff s u₁ c₁ w).2 ((realHead_eq_some_iff s).2 ⟨hadj₁, hφ₁⟩)
    have ht₂ : s.targetHead u₂ c₂ = .inl w :=
      (targetHead_eq_inl_iff s u₂ c₂ w).2 ((realHead_eq_some_iff s).2 ⟨hadj₂, hφ₂⟩)
    exact fPilot_at_most_one_send s ω hf₁ hf₂ ht₁ ht₂
  · rw [Nat.le_zero, Finset.card_eq_zero]
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨c, hf, hadj, hφ⟩
    have ht : s.targetHead u c = .inl w :=
      (targetHead_eq_inl_iff s u c w).2 ((realHead_eq_some_iff s).2 ⟨hadj, hφ⟩)
    exact hhit ⟨u, c, hf, ht⟩

open Classical in
/-- Deterministic nontiny light cap at small-cut blocks:
`∑_{u : f_pilot u = some c ∧ isNontinyLight s i u} w_{i, u} ≤ 0.006 - b`. -/
lemma nontiny_pilot_light_sum_le (ω : OfferSpace s) {i : Fin s.numBlocks}
    (hcut : s.cutRatio i < TCC4Params.κ) (c : Fin (p.mainN s.q)) :
    (∑ u ∈ Finset.univ.filter (fun u : OrdV s => fPilot s ω u = some c ∧ isNontinyLight s i u),
      s.blockWeight i (.inl u)) ≤ (6 : ℝ) / 1000 - TCC4Params.b := by
  classical
  let T : Finset (OrdV s) := Finset.univ.filter fun u : OrdV s =>
    fPilot s ω u = some c ∧ isNontinyLight s i u
  rcases T.eq_empty_or_nonempty with hT | hTne
  · change (∑ u ∈ T, s.blockWeight i (.inl u)) ≤ _
    rw [hT, Finset.sum_empty]
    rw [b_eq]; norm_num
  · -- Extract maximum element of `T` under the strict linear order `precedes s i`.
    have hex_max : ∀ (A : Finset (OrdV s)), A.Nonempty →
        ∃ m ∈ A, ∀ v ∈ A, v ≠ m → precedes s i v m := by
      intro A
      induction A using Finset.induction with
      | empty => rintro ⟨x, hx⟩; exact absurd hx (Finset.notMem_empty x)
      | @insert a A ha ih =>
        intro _
        rcases A.eq_empty_or_nonempty with rfl | hAne
        · exact ⟨a, Finset.mem_singleton_self a, fun v hv hne =>
            absurd (Finset.mem_singleton.1 hv) hne⟩
        · obtain ⟨m, hmA, hmax⟩ := ih hAne
          have hne_am : a ≠ m := fun hEq => ha (hEq ▸ hmA)
          rcases precedes_total s i hne_am with ham | hma
          · refine ⟨m, Finset.mem_insert_of_mem hmA, fun v hv hvm => ?_⟩
            rcases Finset.mem_insert.1 hv with rfl | hvA
            · exact ham
            · exact hmax v hvA hvm
          · refine ⟨a, Finset.mem_insert_self a A, fun v hv hva => ?_⟩
            rcases Finset.mem_insert.1 hv with rfl | hvA
            · exact absurd rfl hva
            · by_cases hvm : v = m
              · exact hvm ▸ hma
              · exact precedes_trans s i (hmax v hvA hvm) hma
    obtain ⟨m, hmT, hm_max⟩ := hex_max T hTne
    have hm_spec := (Finset.mem_filter.1 hmT).2
    have hrm := (fPilot_eq_some_iff s ω m c).1 hm_spec.1
    have hnotfail : ¬ prefixFailAt s i m c ω := hrm.2 i hcut
    unfold prefixFailAt at hnotfail
    have hle : s.blockWeight i (.inl m) +
        ∑ v ∈ Finset.univ.filter (fun v : OrdV s =>
          isNontinyLight s i v ∧ precedes s i v m ∧ rawOffer s ω v = some c),
          s.blockWeight i (.inl v) ≤ (6 : ℝ) / 1000 - TCC4Params.b := by
      by_contra hgt
      push Not at hgt
      exact hnotfail ⟨hm_spec.2, hgt⟩
    have hsub : T.erase m ⊆ Finset.univ.filter (fun v : OrdV s =>
        isNontinyLight s i v ∧ precedes s i v m ∧ rawOffer s ω v = some c) := by
      intro v hv
      rcases Finset.mem_erase.1 hv with ⟨hne, hvT⟩
      have hv_spec := (Finset.mem_filter.1 hvT).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ v,
        hv_spec.2, hm_max v hvT hne, fPilot_implies_rawOffer s hv_spec.1⟩
    have hsum_eq : ∑ u ∈ T, s.blockWeight i (.inl u) =
        s.blockWeight i (.inl m) + ∑ v ∈ T.erase m, s.blockWeight i (.inl v) :=
      (Finset.add_sum_erase T (fun u => s.blockWeight i (.inl u)) hmT).symm
    have hsum_le : ∑ v ∈ T.erase m, s.blockWeight i (.inl v) ≤
        ∑ v ∈ Finset.univ.filter (fun v : OrdV s =>
          isNontinyLight s i v ∧ precedes s i v m ∧ rawOffer s ω v = some c),
          s.blockWeight i (.inl v) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => s.hweight_nonneg i (.inl v)
    change ∑ u ∈ T, s.blockWeight i (.inl u) ≤ _
    linarith

lemma realHitProb_le_g (hd : 20 ≤ s.d) (w : Fin s.N) :
    (offerDist s hd).probOf {ω | realHit s ω w} ≤ TCC4Params.g := by
  classical
  let C : Finset (Fin (p.mainN s.q)) :=
    Finset.univ.filter fun c => ∃ u : OrdV s, s.targetHead u c = .inl w
  let sender : Fin (p.mainN s.q) → Set (OfferSpace s) := fun c =>
    {ω | ∃ u : OrdV s, preRetains s u c ω ∧ s.targetHead u c = .inl w}
  have hsub : {ω | realHit s ω w} ⊆ ⋃ c ∈ C, sender c := by
    intro ω ⟨u, c, hf, ht⟩
    have hr := (fPilot_eq_some_iff s ω u c).1 hf
    exact Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ c, ⟨u, ht⟩⟩) ⟨u, hr.1, ht⟩
  have hterm : ∀ c ∈ C, (offerDist s hd).probOf (sender c) ≤ TCC4Params.g / (p.mainN s.q : ℝ) := by
    intro c hc
    obtain ⟨u₀, hu₀⟩ := (Finset.mem_filter.1 hc).2
    have hsub_c : sender c ⊆ {ω | preRetains s u₀ c ω} := by
      rintro ω ⟨u, hpre, hu⟩
      have huEq : u = u₀ := targetHead_injective_tail s c (hu.trans hu₀.symm)
      exact huEq ▸ hpre
    exact ((offerDist s hd).probOf_mono hsub_c).trans
      (le_of_eq (offerDist_probOf_preRetains s hd u₀ c))
  have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) :=
    Nat.cast_pos.2 (mainN_pos_of_pos p (by have := s.hq_lo; omega))
  calc
    (offerDist s hd).probOf {ω | realHit s ω w} ≤
        (offerDist s hd).probOf (⋃ c ∈ C, sender c) := (offerDist s hd).probOf_mono hsub
    _ ≤ ∑ c ∈ C, (offerDist s hd).probOf (sender c) := (offerDist s hd).probOf_biUnion_le C sender
    _ ≤ ∑ _c ∈ C, (TCC4Params.g / (p.mainN s.q : ℝ)) := Finset.sum_le_sum hterm
    _ = (C.card : ℝ) * (TCC4Params.g / (p.mainN s.q : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (p.mainN s.q : ℝ) * (TCC4Params.g / (p.mainN s.q : ℝ)) := by
        have hC_le : (C.card : ℝ) ≤ (p.mainN s.q : ℝ) := by
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
        exact mul_le_mul_of_nonneg_right hC_le (div_nonneg TCC4Params.g_pos.le hn_pos.le)
    _ = TCC4Params.g := by field_simp [hn_pos.ne']

end PilotEventsAndPrefix

section FullStep1Space

variable {p : TCC4Params} (s : SiteSetup p)

/-- Full Step-1 coordinate index: ordinary sites plus all heads (real and virtual). -/
abbrev PilotCoord := OrdV s ⊕ s.Head

/-- Value type at each Step-1 coordinate. -/
abbrev PilotVal : PilotCoord s → Type
  | .inl _ => Option (Fin (p.mainN s.q) × Bool)
  | .inr _ => Bool

noncomputable instance (x : PilotCoord s) : Fintype (PilotVal s x) := by
  cases x <;> dsimp [PilotVal] <;> infer_instance

/-- Full Step-1 sample space. -/
abbrev PilotSpace := ∀ x : PilotCoord s, PilotVal s x

/-- Extract the ordinary-offer component from a Step-1 outcome. -/
def toOffer (ω : PilotSpace s) : OfferSpace s := fun u => ω (.inl u)

/-- Ghost probability at head `h`: `(γ - r_w) / (1 - r_w)` at real head `w`, `γ` at virtual heads. -/
noncomputable def ghostProb (hd : 20 ≤ s.d) (h : s.Head) : ℝ :=
  match h with
  | .inl w =>
    let rw := (offerDist s hd).probOf {ω | realHit s ω w}
    (TCC4Params.γ - rw) / (1 - rw)
  | .inr _ => TCC4Params.γ

lemma ghostProb_bounds (hd : 20 ≤ s.d) (h : s.Head) :
    0 ≤ ghostProb s hd h ∧ ghostProb s hd h ≤ 1 := by
  cases h with
  | inl w =>
    dsimp [ghostProb]
    set rw := (offerDist s hd).probOf {ω | realHit s ω w}
    have hrw0 : 0 ≤ rw := (offerDist s hd).probOf_nonneg _
    have hrw_le : rw ≤ TCC4Params.g := realHitProb_le_g s hd w
    have hg_lt : TCC4Params.g < TCC4Params.γ := TCC4Params.g_lt_γ
    have hγ1 : TCC4Params.γ < 1 := γ_lt_one
    have hden : 0 < 1 - rw := by linarith
    refine ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 (by linarith)⟩
  | inr _ =>
    dsimp [ghostProb]
    exact ⟨γ_pos.le, γ_lt_one.le⟩

/-- Coordinate distribution for Step 1. -/
noncomputable def pilotCoordDist (hd : 20 ≤ s.d) : ∀ x : PilotCoord s, FinDist (PilotVal s x)
  | .inl u => vertexOfferDist s hd u
  | .inr h => FinDist.bernoulli (ghostProb s hd h)
      (ghostProb_bounds s hd h).1 (ghostProb_bounds s hd h).2

/-- Full Step-1 product distribution (`OfferSpace × GhostSpace`). -/
noncomputable def pilotDist (hd : 20 ≤ s.d) : FinDist (PilotSpace s) :=
  prodDist (pilotCoordDist s hd)

open Classical in
/-- Initial Stage-0 occupancy bit `J_h`: real pilot hit OR real ghost coin (at real heads),
independent `Bernoulli(γ)` (at virtual heads). -/
noncomputable def JBit (ω : PilotSpace s) (h : s.Head) : Bool :=
  match h with
  | .inl w => decide (realHit s (toOffer s ω) w) || ω (.inr (.inl w))
  | .inr uc => ω (.inr (.inr uc))

/-- Initial auxiliary load `I_aux(h) ∈ {0, 1}`. -/
noncomputable def Iaux0 (ω : PilotSpace s) (h : s.Head) : ℕ :=
  if JBit s ω h then 1 else 0

lemma partialOrdRealLoad_le_Iaux0 (ω : PilotSpace s) (w : Fin s.N) :
    s.partialOrdRealLoad (fPilot s (toOffer s ω)) w ≤ Iaux0 s ω (.inl w) := by
  classical
  have h1 := partialOrdRealLoad_fPilot_le_realHit s (toOffer s ω) w
  unfold Iaux0 JBit
  by_cases hh : realHit s (toOffer s ω) w
  · simp only [hh, decide_true, ↓reduceIte] at h1 ⊢
    exact h1
  · simp only [hh, ↓reduceIte] at h1
    omega

lemma Iaux0_le_headCapVal (ω : PilotSpace s) (h : s.Head) (b : Fin 2) :
    Iaux0 s ω h ≤ headCapVal b := by
  unfold Iaux0 headCapVal
  split_ifs <;> omega

/-- Marginal pushforward of `pilotDist` to `OfferSpace` equals `offerDist`: for any event
`A : Set (OfferSpace s)`, `(pilotDist s hd).probOf {ω | toOffer s ω ∈ A} = (offerDist s hd).probOf A`. -/
lemma pilotDist_probOf_toOffer (hd : 20 ≤ s.d) (A : Set (OfferSpace s)) :
    (pilotDist s hd).probOf {ω | toOffer s ω ∈ A} = (offerDist s hd).probOf A := by
  classical
  let S_ord : Finset (PilotCoord s) := Finset.univ.image Sum.inl
  let eOrd : {x : PilotCoord s // x ∈ S_ord} ≃ OrdV s :=
    { toFun := fun x => match h : x.1 with
        | .inl u => u
        | .inr h' => by
          have hm := x.2
          rw [h] at hm
          simp [S_ord] at hm
      invFun := fun u => ⟨.inl u, Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩⟩
      left_inv := fun x => by
        rcases x with ⟨x, hx⟩
        cases x with
        | inl u => rfl
        | inr h' => simp [S_ord] at hx
      right_inv := fun _ => rfl }
  have hdep : ProbTools.DependsOn (FinDist.ind {ω : PilotSpace s | toOffer s ω ∈ A}) S_ord := by
    intro ω₁ ω₂ hEq
    have hto : toOffer s ω₁ = toOffer s ω₂ := funext fun u =>
      hEq (.inl u) (Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩)
    unfold FinDist.ind
    simp [hto]
  let y₀ : (i : {i : PilotCoord s // i ∉ S_ord}) → PilotVal s i.1 := fun i =>
    Classical.choice (FinDist.nonempty (pilotCoordDist s hd i.1))
  rw [← FinDist.expect_ind, ← FinDist.expect_ind]
  unfold pilotDist offerDist
  rw [prodDist_expect_eq_marginal (pilotCoordDist s hd) hdep y₀]
  let ePi : ((i : {i : PilotCoord s // i ∈ S_ord}) → PilotVal s i.1) ≃ OfferSpace s :=
    { toFun := fun f u => f (eOrd.symm u)
      invFun := fun g x => by
        rcases x with ⟨x, hx⟩
        cases x with
        | inl u => exact g u
        | inr h' => exfalso; simp [S_ord] at hx
      left_inv := fun f => by
        ext ⟨x, hx⟩
        cases x with
        | inl u => rfl
        | inr h' => exfalso; simp [S_ord] at hx
      right_inv := fun g => by ext u; rfl }
  unfold FinDist.expect
  refine Fintype.sum_equiv ePi _ _ fun f => ?_
  have hprob :
      (prodDist (fun i : {i : PilotCoord s // i ∈ S_ord} => pilotCoordDist s hd i.1)).prob f =
        (prodDist (vertexOfferDist s hd)).prob (ePi f) := by
    dsimp [prodDist]
    refine Fintype.prod_equiv eOrd _ _ fun x => ?_
    rcases x with ⟨x, hx⟩
    cases x with
    | inl u => rfl
    | inr h' => exfalso; simp [S_ord] at hx
  have hto : toOffer s (combine S_ord f y₀) = ePi f := funext fun u => by
    have hu : (Sum.inl u : PilotCoord s) ∈ S_ord := Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩
    simp only [toOffer, combine, dite_eq_left hu]
    rfl
  dsimp only
  rw [hprob]
  congr 1
  unfold FinDist.ind
  simp [hto]

lemma pilotDist_expect_toOffer (hd : 20 ≤ s.d) (X : OfferSpace s → ℝ) :
    (pilotDist s hd).expect (fun ω => X (toOffer s ω)) = (offerDist s hd).expect X := by
  classical
  let S_ord : Finset (PilotCoord s) := Finset.univ.image Sum.inl
  let eOrd : {x : PilotCoord s // x ∈ S_ord} ≃ OrdV s :=
    { toFun := fun x => match h : x.1 with
        | .inl u => u
        | .inr h' => by
          have hm := x.2; rw [h] at hm; simp [S_ord] at hm
      invFun := fun u => ⟨.inl u, Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩⟩
      left_inv := fun ⟨x, hx⟩ => by cases x with | inl u => rfl | inr _ => simp [S_ord] at hx
      right_inv := fun _ => rfl }
  have hdep : ProbTools.DependsOn (fun ω : PilotSpace s => X (toOffer s ω)) S_ord := by
    intro ω₁ ω₂ hEq
    have hto : toOffer s ω₁ = toOffer s ω₂ := funext fun u =>
      hEq (.inl u) (Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩)
    dsimp only
    rw [hto]
  let y₀ : (i : {i : PilotCoord s // i ∉ S_ord}) → PilotVal s i.1 := fun i =>
    Classical.choice (FinDist.nonempty (pilotCoordDist s hd i.1))
  unfold pilotDist offerDist
  rw [prodDist_expect_eq_marginal (pilotCoordDist s hd) hdep y₀]
  let ePi : ((i : {i : PilotCoord s // i ∈ S_ord}) → PilotVal s i.1) ≃ OfferSpace s :=
    { toFun := fun f u => f (eOrd.symm u)
      invFun := fun g ⟨x, hx⟩ => by
        cases x with | inl u => exact g u | inr _ => exfalso; simp [S_ord] at hx
      left_inv := fun f => by
        ext ⟨x, hx⟩; cases x with | inl u => rfl | inr _ => exfalso; simp [S_ord] at hx
      right_inv := fun g => by ext u; rfl }
  unfold FinDist.expect
  refine Fintype.sum_equiv ePi _ _ fun f => ?_
  have hprob :
      (prodDist (fun i : {i : PilotCoord s // i ∈ S_ord} => pilotCoordDist s hd i.1)).prob f =
        (prodDist (vertexOfferDist s hd)).prob (ePi f) := by
    dsimp [prodDist]
    refine Fintype.prod_equiv eOrd _ _ fun ⟨x, hx⟩ => ?_
    cases x with | inl u => rfl | inr _ => exfalso; simp [S_ord] at hx
  have hto : toOffer s (combine S_ord f y₀) = ePi f := funext fun u => by
    have hu : (Sum.inl u : PilotCoord s) ∈ S_ord := Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩
    simp only [toOffer, combine, dite_eq_left hu]
    rfl
  dsimp only
  rw [hprob, hto]

/-- Exact marginal of `JBit`: `Pr(J_h = true) = γ` for every real and virtual head `h`. -/
lemma pilotDist_probOf_JBit (hd : 20 ≤ s.d) (h : s.Head) :
    (pilotDist s hd).probOf {ω | JBit s ω h = true} = TCC4Params.γ := by
  classical
  cases h with
  | inr uc =>
    unfold JBit pilotDist
    have h1 := prodDist_probOf_coord (pilotCoordDist s hd) (.inr (.inr uc)) ({true} : Set Bool)
    have hset : {ω : PilotSpace s | ω (.inr (.inr uc)) = true} =
        {z : PilotSpace s | z (.inr (.inr uc)) ∈ ({true} : Set Bool)} := rfl
    change (prodDist (pilotCoordDist s hd)).probOf {ω : PilotSpace s | ω (.inr (.inr uc)) = true} =
      TCC4Params.γ
    rw [hset]
    exact h1.trans (FinDist.bernoulli_probOf_true TCC4Params.γ
      (ghostProb_bounds s hd (.inr uc)).1 (ghostProb_bounds s hd (.inr uc)).2)
  | inl w =>
    let S_ord : Finset (PilotCoord s) := Finset.univ.image Sum.inl
    have hcompl : {ω : PilotSpace s | JBit s ω (.inl w) = true} =
        ({ω | ¬ realHit s (toOffer s ω) w} ∩ {ω | ω (.inr (.inl w)) = false})ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_inter_iff, JBit]
      by_cases h1 : realHit s (toOffer s ω) w <;> cases ω (.inr (.inl w)) <;> simp [h1]
    rw [hcompl, FinDist.probOf_compl]
    have hdep1 : EventDependsOn {ω : PilotSpace s | ¬ realHit s (toOffer s ω) w} S_ord := by
      intro ω₁ ω₂ hEq
      have hto : toOffer s ω₁ = toOffer s ω₂ := funext fun u =>
        hEq (.inl u) (Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩)
      simp [hto]
    have hdep2 : EventDependsOn {ω : PilotSpace s | ω (.inr (.inl w)) = false} {.inr (.inl w)} := by
      intro ω₁ ω₂ hEq
      have h2 := hEq (.inr (.inl w)) (Finset.mem_singleton_self _)
      simp [h2]
    have hdisj : Disjoint S_ord {.inr (.inl w)} := by
      rw [Finset.disjoint_singleton_right]
      simp [S_ord]
    unfold pilotDist
    rw [prodDist_probOf_inter_eq_mul_of_disjoint _ hdep1 hdep2 hdisj]
    have hp1 : (prodDist (pilotCoordDist s hd)).probOf
        {ω : PilotSpace s | ¬ realHit s (toOffer s ω) w} =
        1 - (offerDist s hd).probOf {ω | realHit s ω w} := by
      have hc : {ω : PilotSpace s | ¬ realHit s (toOffer s ω) w} =
          ({ω : PilotSpace s | realHit s (toOffer s ω) w})ᶜ := rfl
      rw [hc, FinDist.probOf_compl]
      have hm := pilotDist_probOf_toOffer s hd {ω | realHit s ω w}
      unfold pilotDist at hm
      have hset : {ω : PilotSpace s | toOffer s ω ∈ {ω' | realHit s ω' w}} =
          {ω : PilotSpace s | realHit s (toOffer s ω) w} := rfl
      rw [hset] at hm
      rw [hm]
    have hp2 : (prodDist (pilotCoordDist s hd)).probOf
        {ω : PilotSpace s | ω (.inr (.inl w)) = false} =
        1 - ghostProb s hd (.inl w) := by
      have h2 := prodDist_probOf_coord (pilotCoordDist s hd) (.inr (.inl w)) ({false} : Set Bool)
      have hset : {ω : PilotSpace s | ω (.inr (.inl w)) = false} =
          {z : PilotSpace s | z (.inr (.inl w)) ∈ ({false} : Set Bool)} := rfl
      rw [hset]
      exact h2.trans (FinDist.bernoulli_probOf_false (ghostProb s hd (.inl w))
        (ghostProb_bounds s hd (.inl w)).1 (ghostProb_bounds s hd (.inl w)).2)
    rw [hp1, hp2]
    dsimp [ghostProb]
    set rw := (offerDist s hd).probOf {ω | realHit s ω w}
    have hrw_le : rw ≤ TCC4Params.g := realHitProb_le_g s hd w
    have hden : 1 - rw ≠ 0 := by linarith [TCC4Params.g_lt_γ, γ_lt_one]
    field_simp [hden]
    ring

end FullStep1Space

end TCC4.M2
