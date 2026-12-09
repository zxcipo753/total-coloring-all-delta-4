module

public import TCC4.M2_ConcentrationAndPilot.PilotOutcomeTails

@[expose] public section

/-!
# Step-1 Pilot Symmetric LLL (`PilotStep1Result`)

Combines all 13 Step-1 bad-event families (`Raw-1`..`Raw-5` and `E1`..`E8`, each with
probability `≤ 1 / q^100`, support size `≤ 11 q^5`, and coordinate incidence `≤ (20 B + 40) q^7`)
via `prodDist_symmetric_lll_four_add_one`, yielding a deterministic `PilotStep1Result s`
for every `s : SiteSetup p` with `d₀(p) ≤ s.d`.
-/

namespace TCC4.M2

open scoped BigOperators
open TCC4 TCC4.ProbTools

section LLLHelpers

/-- Generic dependency-degree bound from support size `≤ S_max` and coordinate incidence `≤ D_max`. -/
lemma card_overlapping_supp_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (supp : ι → Finset κ) (i : ι) {S_max D_max : ℕ}
    (hS : (supp i).card ≤ S_max)
    (hD : ∀ k ∈ supp i, (Finset.univ.filter fun j : ι => k ∈ supp j).card ≤ D_max) :
    (Finset.univ.filter fun j : ι => j ≠ i ∧ ¬ Disjoint (supp i) (supp j)).card ≤ S_max * D_max := by
  classical
  have hsub : (Finset.univ.filter fun j : ι => j ≠ i ∧ ¬ Disjoint (supp i) (supp j)) ⊆
      (supp i).biUnion fun k => Finset.univ.filter fun j : ι => k ∈ supp j := by
    intro j hj
    have hnd : ¬ Disjoint (supp i) (supp j) := (Finset.mem_filter.1 hj).2.2
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨k, hki, hkj⟩
    exact Finset.mem_biUnion.2 ⟨k, hki, Finset.mem_filter.2 ⟨Finset.mem_univ j, hkj⟩⟩
  calc
    (Finset.univ.filter fun j : ι => j ≠ i ∧ ¬ Disjoint (supp i) (supp j)).card ≤
        ∑ k ∈ supp i, (Finset.univ.filter fun j : ι => k ∈ supp j).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ supp i, D_max := Finset.sum_le_sum hD
    _ = (supp i).card * D_max := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ S_max * D_max := Nat.mul_le_mul_right D_max hS

/-- Filter cardinality splits additively across a `Sum` index type. -/
lemma card_filter_sum {α β : Type*} [Fintype α] [Fintype β]
    (P : α ⊕ β → Prop) [DecidablePred P]
    [DecidablePred (fun a => P (.inl a))] [DecidablePred (fun b => P (.inr b))] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun a : α => P (.inl a)).card +
      (Finset.univ.filter fun b : β => P (.inr b)).card := by
  simp_rw [Finset.card_filter, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl

/-- Filter cardinality on a product when the predicate ignores the second coordinate. -/
lemma card_filter_prod_fst {α β : Type*} [Fintype α] [Fintype β]
    (P : α → Prop) [DecidablePred P] [DecidablePred (fun ab : α × β => P ab.1)] :
    (Finset.univ.filter fun ab : α × β => P ab.1).card =
      (Finset.univ.filter P).card * Fintype.card β := by
  simp_rw [Finset.card_filter, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : P a <;> simp [h]

/-- Number of sites `x : s.Site` adjacent in `H` to an ordinary vertex `u` is at most `s.d`. -/
lemma card_H_neighbors_of_ord_le {p : TCC4Params} (s : SiteSetup p) (u : OrdV s) :
    (Finset.univ.filter fun x : s.Site => s.H.Adj (.inl u) x).card ≤ s.d := by
  classical
  have hdeg : (Finset.univ.filter fun x : s.Site => s.H.Adj (.inl u) x).card =
      @SimpleGraph.degree _ s.H (.inl u) (by classical infer_instance) := by
    have h1 := @SimpleGraph.card_neighborFinset_eq_degree _ s.H (.inl u) (by classical infer_instance)
    rw [← h1]
    congr 1; ext x; simp [SimpleGraph.mem_neighborFinset]
  rw [hdeg]
  exact s.hH_deg_ord u

end LLLHelpers

section Step1ResultStruct

open Classical in
/-- Deterministic Step-1 Pilot output packaged for Steps 2–4 (`StageLayout.lean`). -/
structure PilotStep1Result {p : TCC4Params} (s : SiteSetup p) where
  z : PilotSpace s
  hlist_credit : ∀ v (k : Fin p.B),
    (1 - TCC4Params.g + p.σ) * (binSize p s.q k : ℝ) ≤
      (((LremSet s (toOffer s z) v ∩ colorBin p s.q k).card : ℕ) : ℝ)
  hdeg_credit_pre : ∀ v : OrdV s,
    (((Finset.univ.filter fun u : OrdV s =>
      s.Ho.Adj v u ∧ u ∈ VremSet s (toOffer s z)).card : ℕ) : ℝ) ≤
      (1 - TCC4Params.g) * (s.d : ℝ) + (s.q : ℝ) / (4 * Real.log (s.q : ℝ))
  haligned_head_pre : ∀ (w : Fin s.N) (k : Fin p.B),
    (((Finset.univ.filter fun u : OrdV s =>
      u ∈ VremSet s (toOffer s z) ∧
        ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w).card : ℕ) : ℝ) ≤
      (1 - TCC4Params.g) * (binSize p s.q k : ℝ) + (s.q : ℝ) / (4 * Real.log (s.q : ℝ))
  hpilot_bin_mass : ∀ (i : Fin s.numBlocks) (k : Fin p.B),
    (∑ u ∈ Finset.univ.filter (fun u : OrdV s =>
        ∃ c ∈ colorBin p s.q k, fPilot s (toOffer s z) u = some c),
        s.blockWeight i (.inl u)) ≤
      (101 : ℝ) / 100 * p.Dstar *
        (if TCC4Params.κ ≤ s.cutRatio i then s.cutRatio i else p.K) *
        (binSize p s.q k : ℝ)
  hpilot_blank_deg : ∀ x : s.Site,
    ((((pilotBlanksSet s (toOffer s z)).filter fun u => s.H.Adj x (.inl u)).card : ℕ) : ℝ) ≤
      (1 : ℝ) / 1000 * p.η * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ)
  hpilot_blank_res_head : ∀ w : Fin s.N,
    ((((pilotBlanksSet s (toOffer s z)).filter fun u =>
        ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w).card : ℕ) : ℝ) ≤
      (1 : ℝ) / 1000 * p.η * (p.rq s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ)
  hpilot_blank_block : ∀ i : Fin s.numBlocks,
    (∑ u ∈ pilotBlanksSet s (toOffer s z), s.blockWeight i (.inl u)) ≤
      (1 : ℝ) / 1000 * p.η * s.cutRatio i * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ)
  htails_W_pre : ∀ v (k : Fin p.B),
    |∑ c ∈ colorBin p s.q k,
      if c ∈ LremSet s (toOffer s z) v then
        (if JBit s z (s.targetHead v c) then (1 : ℝ) else 0) - TCC4Params.γ
      else 0| ≤
      (s.q : ℝ) / (4 * Real.log (s.q : ℝ))
  htails_U_pre : ∀ v (c : Fin (p.mainN s.q)),
    |∑ u ∈ Finset.univ.filter (fun u : OrdV s => s.Ho.Adj v u),
      if u ∈ VremSet s (toOffer s z) then
        (if JBit s z (s.targetHead u c) then (1 : ℝ) else 0) - TCC4Params.γ
      else 0| ≤
      (s.q : ℝ) / (8 * Real.log (s.q : ℝ))
  hsmall_pilot_light : ∀ (i : Fin s.numBlocks), s.cutRatio i < TCC4Params.κ →
    ∀ c : Fin (p.mainN s.q),
      (∑ u ∈ Finset.univ.filter (fun u : OrdV s =>
          fPilot s (toOffer s z) u = some c ∧ s.blockWeight i (.inl u) ≤ TCC4Params.b),
        s.blockWeight i (.inl u)) ≤ (6 : ℝ) / 1000
  hpilot_large_col_mass : ∀ (i : Fin s.numBlocks), TCC4Params.κ ≤ s.cutRatio i →
    ∀ c : Fin (p.mainN s.q),
      (∑ u ∈ Finset.univ.filter (fun u : OrdV s => fPilot s (toOffer s z) u = some c),
        s.blockWeight i (.inl u)) ≤ (Real.log (s.q : ℝ)) ^ 10
  hlarge_prod_0 : ∀ (i : Fin s.numBlocks), TCC4Params.κ ≤ s.cutRatio i →
    (∑ u : OrdV s,
      ∑ v ∈ Finset.univ.filter (fun v : OrdV s =>
          v ≠ u ∧ ∃ c, fPilot s (toOffer s z) u = some c ∧ fPilot s (toOffer s z) v = some c),
        s.blockWeight i (.inl u) * s.blockWeight i (.inl v)) ≤
      (s.cutRatio i) ^ 2 * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ)
  hcut_traffic_0 : ∀ i : Fin s.numBlocks,
    ((∑ w ∈ s.blockVerts i,
      (Finset.univ.filter fun u : OrdV s =>
        ∃ c, fPilot s (toOffer s z) u = some c ∧ s.targetHead u c = .inl w).card : ℕ) : ℝ) ≤
      (4 : ℝ) / 3 * (TCC4Params.γ * p.Dstar * p.K * (s.q : ℝ)) +
        p.ζ * (s.q : ℝ) / (4 * ((1 + 2 * p.B : ℕ) : ℝ))

end Step1ResultStruct

section Step1LLLConstruction

variable {p : TCC4Params} (s : SiteSetup p)

/-- Index type for the 5 Raw-Offer bad-event families. -/
abbrev Step1RawIdx :=
  (Fin s.numBlocks × Fin p.B) ⊕
  (Fin s.numBlocks × Fin (p.mainN s.q)) ⊕
  (Fin s.numBlocks × Fin (p.mainN s.q)) ⊕
  Fin s.numBlocks ⊕
  Fin s.numBlocks

/-- Index type for the 8 Pilot-Outcome bad-event families. -/
abbrev Step1OutIdx :=
  (OrdV s × Fin p.B) ⊕
  OrdV s ⊕
  (Fin s.N × Fin p.B) ⊕
  s.Site ⊕
  Fin s.N ⊕
  Fin s.numBlocks ⊕
  (OrdV s × Fin p.B) ⊕
  (OrdV s × Fin (p.mainN s.q))

/-- Combined finite index type for all 13 Step-1 bad-event families. -/
abbrev Step1BadIdx := Step1RawIdx s ⊕ Step1OutIdx s

open Classical in
/-- Support of each Step-1 bad event on `PilotCoord s = OrdV s ⊕ s.Head`. -/
noncomputable def step1Supp : Step1BadIdx s → Finset (PilotCoord s)
  -- Raw-1..Raw-4: `{u : 0 < w_i(u)}`
  | .inl (.inl (i, _)) =>
      (Finset.univ.filter fun u : OrdV s => 0 < s.blockWeight i (.inl u)).image Sum.inl
  | .inl (.inr (.inl (i, _))) =>
      (Finset.univ.filter fun u : OrdV s => 0 < s.blockWeight i (.inl u)).image Sum.inl
  | .inl (.inr (.inr (.inl (i, _)))) =>
      (Finset.univ.filter fun u : OrdV s => 0 < s.blockWeight i (.inl u)).image Sum.inl
  | .inl (.inr (.inr (.inr (.inl i)))) =>
      (Finset.univ.filter fun u : OrdV s => 0 < s.blockWeight i (.inl u)).image Sum.inl
  -- Raw-5: `{u : ∃ w ∈ blockVerts i, G.Adj u.1 w}`
  | .inl (.inr (.inr (.inr (.inr i)))) =>
      (Finset.univ.filter fun u : OrdV s => ∃ w ∈ s.blockVerts i, s.G.Adj u.1 w).image Sum.inl
  -- E1: `N_{Ho}(v).biUnion retNbrs`
  | .inr (.inl (v, _)) =>
      ((Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u).biUnion (retNbrs s)).image Sum.inl
  -- E2: `N_{Ho}(v).biUnion retNbrs`
  | .inr (.inr (.inl v)) =>
      ((Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u).biUnion (retNbrs s)).image Sum.inl
  -- E3: `{u : ∃ c ∈ Q_k, T_c(u) = .inl w}.biUnion retNbrs`
  | .inr (.inr (.inr (.inl (w, k)))) =>
      ((Finset.univ.filter fun u : OrdV s =>
        ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w).biUnion (retNbrs s)).image Sum.inl
  -- E4: `{u : H.Adj x (.inl u)}.biUnion retNbrs`
  | .inr (.inr (.inr (.inr (.inl x)))) =>
      ((Finset.univ.filter fun u : OrdV s => s.H.Adj x (.inl u)).biUnion (retNbrs s)).image Sum.inl
  -- E5: `{u : ∃ c ≥ n, realHead u c = some w}.biUnion retNbrs`
  | .inr (.inr (.inr (.inr (.inr (.inl w))))) =>
      ((Finset.univ.filter fun u : OrdV s =>
        ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w).biUnion (retNbrs s)).image Sum.inl
  -- E6: `{u : 0 < w_i(u)}.biUnion retNbrs`
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))) =>
      ((Finset.univ.filter fun u : OrdV s => 0 < s.blockWeight i (.inl u)).biUnion (retNbrs s)).image Sum.inl
  -- E7: `N_{Ho}(v).biUnion retNbrs ∪ W_watch(v, k).biUnion hitSupp` + ghost heads `Q_k.image (targetHead v ·)`
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (v, k)))))))) =>
      let A := Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u
      let Qk := colorBin p s.q k
      let W := Finset.univ.filter fun w : Fin s.N => ∃ c ∈ Qk, s.targetHead v c = .inl w
      (A.biUnion (retNbrs s) ∪ W.biUnion (hitSupp s)).image Sum.inl ∪
        (Qk.image fun c => s.targetHead v c).image Sum.inr
  -- E8: `N_{Ho}(v).biUnion retNbrs ∪ W_watch(v, c).biUnion hitSupp` + ghost heads `N_{Ho}(v).image (targetHead · c)`
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (v, c)))))))) =>
      let A := Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u
      let W := Finset.univ.filter fun w : Fin s.N => ∃ u ∈ A, s.targetHead u c = .inl w
      (A.biUnion (retNbrs s) ∪ W.biUnion (hitSupp s)).image Sum.inl ∪
        (A.image fun u => s.targetHead u c).image Sum.inr

open Classical in
/-- The 13 Step-1 bad events on `PilotSpace s`. -/
def step1BadEvent : Step1BadIdx s → Set (PilotSpace s)
  -- Raw-1 (`hpilot_bin_mass`)
  | .inl (.inl (i, k)) =>
      {z | (101 : ℝ) / 100 * p.Dstar *
          (if TCC4Params.κ ≤ s.cutRatio i then s.cutRatio i else p.K) *
          (binSize p s.q k : ℝ) <
        ∑ u ∈ Finset.univ.filter (fun u : OrdV s =>
          ∃ c ∈ colorBin p s.q k, rawOffer s (toOffer s z) u = some c),
          s.blockWeight i (.inl u)}
  -- Raw-2 (`hsmall_pilot_light` tiny part; empty when `κ ≤ cutRatio i`)
  | .inl (.inr (.inl (i, c))) =>
      if s.cutRatio i < TCC4Params.κ then
        {z | TCC4Params.b <
          ∑ u ∈ Finset.univ.filter (fun u : OrdV s =>
            s.blockWeight i (.inl u) < tinyThresh s ∧ rawOffer s (toOffer s z) u = some c),
            s.blockWeight i (.inl u)}
      else ∅
  -- Raw-3 (`hpilot_large_col_mass`)
  | .inl (.inr (.inr (.inl (i, c)))) =>
      {z | (Real.log (s.q : ℝ)) ^ 10 <
        ∑ u ∈ Finset.univ.filter (fun u : OrdV s => rawOffer s (toOffer s z) u = some c),
          s.blockWeight i (.inl u)}
  -- Raw-4 (`hlarge_prod` at `j = 0`)
  | .inl (.inr (.inr (.inr (.inl i)))) =>
      {z | (s.cutRatio i) ^ 2 * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) <
        rawLargeProd s i (toOffer s z)}
  -- Raw-5 (`hcut_traffic` at `j = 0`)
  | .inl (.inr (.inr (.inr (.inr i)))) =>
      {z | (4 : ℝ) / 3 * (TCC4Params.γ * p.Dstar * p.K * (s.q : ℝ)) +
          p.ζ * (s.q : ℝ) / (4 * ((1 + 2 * p.B : ℕ) : ℝ)) <
        rawCutSends s i (toOffer s z)}
  -- E1 (`hlist_credit`)
  | .inr (.inl (v, k)) =>
      {z | (((LremSet s (toOffer s z) v ∩ colorBin p s.q k).card : ℕ) : ℝ) <
        (1 - TCC4Params.g + p.σ) * (binSize p s.q k : ℝ)}
  -- E2 (pre-stage `hdeg_credit`)
  | .inr (.inr (.inl v)) =>
      {z | (1 - TCC4Params.g) * (s.d : ℝ) + (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) <
        (((Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ inVrem s (toOffer s z) u).card : ℕ) : ℝ)}
  -- E3 (pre-stage `haligned_head`)
  | .inr (.inr (.inr (.inl (w, k)))) =>
      {z | (1 - TCC4Params.g) * (binSize p s.q k : ℝ) + (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) <
        (((Finset.univ.filter fun u : OrdV s =>
          inVrem s (toOffer s z) u ∧ ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w).card : ℕ) : ℝ)}
  -- E4 (`hpilot_blank_deg`)
  | .inr (.inr (.inr (.inr (.inl x)))) =>
      {z | (1 : ℝ) / 1000 * p.η * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) <
        ((((pilotBlanksSet s (toOffer s z)).filter fun u => s.H.Adj x (.inl u)).card : ℕ) : ℝ)}
  -- E5 (`hpilot_blank_res_head`)
  | .inr (.inr (.inr (.inr (.inr (.inl w))))) =>
      {z | (1 : ℝ) / 1000 * p.η * (p.rq s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) <
        ((((pilotBlanksSet s (toOffer s z)).filter fun u =>
          ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w).card : ℕ) : ℝ)}
  -- E6 (`hpilot_blank_block`)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))) =>
      {z | (1 : ℝ) / 1000 * p.η * s.cutRatio i * (s.q : ℝ) + (s.q : ℝ) / Real.log (s.q : ℝ) <
        ∑ u ∈ pilotBlanksSet s (toOffer s z), s.blockWeight i (.inl u)}
  -- E7 (pre-cap `htails_W`)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (v, k)))))))) =>
      {z | (s.q : ℝ) / (4 * Real.log (s.q : ℝ)) <
        |∑ c ∈ colorBin p s.q k,
          if c ∈ LremSet s (toOffer s z) v then
            (if JBit s z (s.targetHead v c) then (1 : ℝ) else 0) - TCC4Params.γ
          else 0|}
  -- E8 (pre-stage `htails_U`)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (v, c)))))))) =>
      {z | (s.q : ℝ) / (8 * Real.log (s.q : ℝ)) <
        |∑ u ∈ Finset.univ.filter (fun u : OrdV s => s.Ho.Adj v u),
          if u ∈ VremSet s (toOffer s z) then
            (if JBit s z (s.targetHead u c) then (1 : ℝ) else 0) - TCC4Params.γ
          else 0|}

/-- Every Step-1 bad event depends only on its declared support `step1Supp s idx`. -/
lemma step1BadEvent_dependsOn (hd : 20 ≤ s.d) (idx : Step1BadIdx s) :
    EventDependsOn (step1BadEvent s idx) (step1Supp s idx) := by
  classical
  have hsum_pos_eq : ∀ (i : Fin s.numBlocks) (P₁ P₂ : OrdV s → Prop)
      [DecidablePred P₁] [DecidablePred P₂],
      (∀ u : OrdV s, 0 < s.blockWeight i (.inl u) → (P₁ u ↔ P₂ u)) →
      (∑ u ∈ Finset.univ.filter P₁, s.blockWeight i (.inl u)) =
      (∑ u ∈ Finset.univ.filter P₂, s.blockWeight i (.inl u)) := by
    intro i P₁ P₂ _ _ hiff
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hw : 0 < s.blockWeight i (.inl u)
    · by_cases h1 : P₁ u
      · simp only [h1, (hiff u hw).1 h1, ↓reduceIte]
      · simp only [h1, mt (hiff u hw).2 h1, ↓reduceIte]
    · have h0 : s.blockWeight i (.inl u) = 0 :=
        le_antisymm (not_lt.1 hw) (s.hweight_nonneg i (.inl u))
      simp [h0]
  have hloc := pilotBlanks_local s hd
  rcases idx with (⟨i, k⟩ | ⟨i, c⟩ | ⟨i, c⟩ | i | i) |
      (⟨v, k⟩ | v | ⟨w, k⟩ | x | w | i | ⟨v, k⟩ | ⟨v, c⟩)
  · -- Raw-1
    intro z₁ z₂ hEq
    simp only [step1BadEvent, Set.mem_ofPred_eq]
    have hsum := hsum_pos_eq i
      (fun u => ∃ c ∈ colorBin p s.q k, rawOffer s (toOffer s z₁) u = some c)
      (fun u => ∃ c ∈ colorBin p s.q k, rawOffer s (toOffer s z₂) u = some c) fun u hu => by
      have hu' : .inl u ∈ step1Supp s (.inl (.inl (i, k))) :=
        Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩, rfl⟩
      have hzu := hEq (.inl u) hu'
      simp only [toOffer, rawOffer, hzu]
    rw [hsum]
  · -- Raw-2
    intro z₁ z₂ hEq
    dsimp only [step1BadEvent]
    split_ifs with hcut
    · simp only [Set.mem_ofPred_eq]
      have hsum := hsum_pos_eq i
        (fun u => s.blockWeight i (.inl u) < tinyThresh s ∧ rawOffer s (toOffer s z₁) u = some c)
        (fun u => s.blockWeight i (.inl u) < tinyThresh s ∧ rawOffer s (toOffer s z₂) u = some c)
        fun u hu => by
          have hu' : .inl u ∈ step1Supp s (.inl (.inr (.inl (i, c)))) :=
            Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩, rfl⟩
          have hzu := hEq (.inl u) hu'
          simp only [toOffer, rawOffer, hzu]
      rw [hsum]
    · simp
  · -- Raw-3
    intro z₁ z₂ hEq
    simp only [step1BadEvent, Set.mem_ofPred_eq]
    have hsum := hsum_pos_eq i
      (fun u => rawOffer s (toOffer s z₁) u = some c)
      (fun u => rawOffer s (toOffer s z₂) u = some c) fun u hu => by
      have hu' : .inl u ∈ step1Supp s (.inl (.inr (.inr (.inl (i, c))))) :=
        Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩, rfl⟩
      have hzu := hEq (.inl u) hu'
      simp only [toOffer, rawOffer, hzu]
    rw [hsum]
  · -- Raw-4
    intro z₁ z₂ hEq
    simp only [step1BadEvent, Set.mem_ofPred_eq]
    have hraw_eq : rawLargeProd s i (toOffer s z₁) = rawLargeProd s i (toOffer s z₂) := by
      unfold rawLargeProd
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hu : 0 < s.blockWeight i (.inl u)
      · by_cases hv : 0 < s.blockWeight i (.inl v)
        · have hzu := hEq (.inl u) (Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩, rfl⟩)
          have hzv := hEq (.inl v) (Finset.mem_image.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩, rfl⟩)
          simp only [toOffer, rawOffer, hzu, hzv]
          by_cases hc : v ≠ u ∧ ∃ c, Option.map Prod.fst (z₂ (.inl u)) = some c ∧ Option.map Prod.fst (z₂ (.inl v)) = some c <;>
            simp only [hc, ↓reduceIte]
        · have hv0 : s.blockWeight i (.inl v) = 0 :=
            le_antisymm (not_lt.1 hv) (s.hweight_nonneg i (.inl v))
          simp [hv0]
      · have hu0 : s.blockWeight i (.inl u) = 0 :=
          le_antisymm (not_lt.1 hu) (s.hweight_nonneg i (.inl u))
        simp [hu0]
    rw [hraw_eq]
  · -- Raw-5
    intro z₁ z₂ hEq
    simp only [step1BadEvent, Set.mem_ofPred_eq]
    have hcut_eq : rawCutSends s i (toOffer s z₁) = rawCutSends s i (toOffer s z₂) := by
      unfold rawCutSends
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun c _ => ?_
      by_cases hex : ∃ w ∈ s.blockVerts i, s.targetHead u c = .inl w
      · rcases hex with ⟨w, hw, ht⟩
        have hadj : s.G.Adj u.1 w := by
          have hr : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c) = some w := by
            unfold SiteSetup.targetHead at ht
            cases hrh : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c) with
            | none => simp [hrh] at ht
            | some w' => simp [hrh] at ht; exact congrArg some ht
          exact ((realHead_eq_some_iff s).1 hr).1
        have hu' : .inl u ∈ step1Supp s (.inl (.inr (.inr (.inr (.inr i))))) :=
          Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, w, hw, hadj⟩, rfl⟩
        have hzu := hEq (.inl u) hu'
        simp only [toOffer, rawOffer, hzu]
        by_cases hc : Option.map Prod.fst (z₂ (.inl u)) = some c <;> simp only [hc, ↓reduceIte]
      · simp [hex]
    rw [hcut_eq]
  · -- E1
    intro z₁ z₂ hEq
    simp only [step1BadEvent, Set.mem_ofPred_eq]
    have hL : LremSet s (toOffer s z₁) v = LremSet s (toOffer s z₂) v := by
      ext c
      simp only [LremSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine forall₂_congr fun u hadj => ?_
      have hf := fPilot_dependsOn_retNbrs s hd u (ω₁ := toOffer s z₁) (ω₂ := toOffer s z₂) fun u' hu' =>
        hEq (.inl u') (Finset.mem_image.2 ⟨u', Finset.mem_biUnion.2
          ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hadj⟩, hu'⟩, rfl⟩)
      rw [hf]
    rw [hL]
  · -- E2
    intro z₁ z₂ hEq
    simp only [step1BadEvent, Set.mem_ofPred_eq]
    have hfilt : (Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ inVrem s (toOffer s z₁) u) =
        Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ inVrem s (toOffer s z₂) u := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun hadj => ?_
      have hv := inVrem_eventDependsOn_escNbrs s u (toOffer s z₁) (toOffer s z₂) fun u' hu' =>
        hEq (.inl u') (Finset.mem_image.2 ⟨u', Finset.mem_biUnion.2
          ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hadj⟩, Finset.mem_union_left _ hu'⟩, rfl⟩)
      simpa [Set.mem_ofPred_eq] using hv
    rw [hfilt]
  · -- E3
    intro z₁ z₂ hEq
    simp only [step1BadEvent, Set.mem_ofPred_eq]
    have hfilt : (Finset.univ.filter fun u : OrdV s =>
          inVrem s (toOffer s z₁) u ∧ ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w) =
        Finset.univ.filter fun u : OrdV s =>
          inVrem s (toOffer s z₂) u ∧ ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_left fun hex => ?_
      have hv := inVrem_eventDependsOn_escNbrs s u (toOffer s z₁) (toOffer s z₂) fun u' hu' =>
        hEq (.inl u') (Finset.mem_image.2 ⟨u', Finset.mem_biUnion.2
          ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hex⟩, Finset.mem_union_left _ hu'⟩, rfl⟩)
      simpa [Set.mem_ofPred_eq] using hv
    rw [hfilt]
  · -- E4
    intro z₁ z₂ hEq
    simp only [step1BadEvent, Set.mem_ofPred_eq]
    have hfilt : (pilotBlanksSet s (toOffer s z₁)).filter (fun u => s.H.Adj x (.inl u)) =
        (pilotBlanksSet s (toOffer s z₂)).filter (fun u => s.H.Adj x (.inl u)) := by
      ext u
      simp only [Finset.mem_filter]
      refine and_congr_left fun hadj => hloc.1 u (toOffer s z₁) (toOffer s z₂) fun u' hu' =>
        hEq (.inl u') (Finset.mem_image.2 ⟨u', Finset.mem_biUnion.2
          ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hadj⟩, hu'⟩, rfl⟩)
    rw [hfilt]
  · -- E5
    intro z₁ z₂ hEq
    simp only [step1BadEvent, Set.mem_ofPred_eq]
    have hfilt : (pilotBlanksSet s (toOffer s z₁)).filter (fun u =>
          ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w) =
        (pilotBlanksSet s (toOffer s z₂)).filter (fun u =>
          ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w) := by
      ext u
      simp only [Finset.mem_filter]
      refine and_congr_left fun hex => hloc.1 u (toOffer s z₁) (toOffer s z₂) fun u' hu' =>
        hEq (.inl u') (Finset.mem_image.2 ⟨u', Finset.mem_biUnion.2
          ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hex⟩, hu'⟩, rfl⟩)
    rw [hfilt]
  · -- E6
    intro z₁ z₂ hEq
    simp only [step1BadEvent, Set.mem_ofPred_eq]
    have hsum : (∑ u ∈ pilotBlanksSet s (toOffer s z₁), s.blockWeight i (.inl u)) =
        ∑ u ∈ pilotBlanksSet s (toOffer s z₂), s.blockWeight i (.inl u) := by
      have hf1 : pilotBlanksSet s (toOffer s z₁) = Finset.univ.filter (· ∈ pilotBlanksSet s (toOffer s z₁)) := by
        ext u; simp
      have hf2 : pilotBlanksSet s (toOffer s z₂) = Finset.univ.filter (· ∈ pilotBlanksSet s (toOffer s z₂)) := by
        ext u; simp
      rw [hf1, hf2]
      exact hsum_pos_eq i _ _ fun u hu => hloc.1 u (toOffer s z₁) (toOffer s z₂) fun u' hu' =>
        hEq (.inl u') (Finset.mem_image.2 ⟨u', Finset.mem_biUnion.2
          ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩, hu'⟩, rfl⟩)
    rw [hsum]
  · -- E7
    intro z₁ z₂ hEq
    simp only [step1BadEvent, Set.mem_ofPred_eq]
    have hsum : (∑ c ∈ colorBin p s.q k,
          if c ∈ LremSet s (toOffer s z₁) v then
            (if JBit s z₁ (s.targetHead v c) then (1 : ℝ) else 0) - TCC4Params.γ else 0) =
        ∑ c ∈ colorBin p s.q k,
          if c ∈ LremSet s (toOffer s z₂) v then
            (if JBit s z₂ (s.targetHead v c) then (1 : ℝ) else 0) - TCC4Params.γ else 0 := by
      refine Finset.sum_congr rfl fun c hc => ?_
      have hL : c ∈ LremSet s (toOffer s z₁) v ↔ c ∈ LremSet s (toOffer s z₂) v := by
        simp only [LremSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine forall₂_congr fun u hadj => ?_
        have hf := fPilot_dependsOn_retNbrs s hd u (ω₁ := toOffer s z₁) (ω₂ := toOffer s z₂) fun u' hu' =>
          hEq (.inl u') (Finset.mem_union_left _ (Finset.mem_image.2
            ⟨u', Finset.mem_union_left _ (Finset.mem_biUnion.2
              ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hadj⟩, hu'⟩), rfl⟩))
        rw [hf]
      have hJ : JBit s z₁ (s.targetHead v c) = JBit s z₂ (s.targetHead v c) := by
        have hh : s.targetHead v c ∈ (colorBin p s.q k).image (fun c' => s.targetHead v c') :=
          Finset.mem_image.2 ⟨c, hc, rfl⟩
        unfold JBit
        cases hth : s.targetHead v c with
        | inr uc =>
          exact hEq (.inr (.inr uc)) (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hth ▸ hh, rfl⟩))
        | inl w =>
          have hgh : z₁ (.inr (.inl w)) = z₂ (.inr (.inl w)) :=
            hEq (.inr (.inl w)) (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hth ▸ hh, rfl⟩))
          have hhit := realHit_eventDependsOn_hitSupp s hd w (toOffer s z₁) (toOffer s z₂) fun u' hu' =>
            hEq (.inl u') (Finset.mem_union_left _ (Finset.mem_image.2
              ⟨u', Finset.mem_union_right _ (Finset.mem_biUnion.2
                ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, c, hc, hth⟩, hu'⟩), rfl⟩))
          simp only [Set.mem_ofPred_eq] at hhit
          simp only [hgh, hhit]
      by_cases h1 : c ∈ LremSet s (toOffer s z₁) v
      · simp only [h1, hL.1 h1, hJ, ↓reduceIte]
      · simp only [h1, mt hL.2 h1, ↓reduceIte]
    rw [hsum]
  · -- E8
    intro z₁ z₂ hEq
    simp only [step1BadEvent, Set.mem_ofPred_eq]
    have hsum : (∑ u ∈ Finset.univ.filter (fun u : OrdV s => s.Ho.Adj v u),
          if u ∈ VremSet s (toOffer s z₁) then
            (if JBit s z₁ (s.targetHead u c) then (1 : ℝ) else 0) - TCC4Params.γ else 0) =
        ∑ u ∈ Finset.univ.filter (fun u : OrdV s => s.Ho.Adj v u),
          if u ∈ VremSet s (toOffer s z₂) then
            (if JBit s z₂ (s.targetHead u c) then (1 : ℝ) else 0) - TCC4Params.γ else 0 := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hV : u ∈ VremSet s (toOffer s z₁) ↔ u ∈ VremSet s (toOffer s z₂) := by
        simp only [VremSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have hv := inVrem_eventDependsOn_escNbrs s u (toOffer s z₁) (toOffer s z₂) fun u' hu' =>
          hEq (.inl u') (Finset.mem_union_left _ (Finset.mem_image.2
            ⟨u', Finset.mem_union_left _ (Finset.mem_biUnion.2
              ⟨u, hu, Finset.mem_union_left _ hu'⟩), rfl⟩))
        simpa [Set.mem_ofPred_eq] using hv
      have hJ : JBit s z₁ (s.targetHead u c) = JBit s z₂ (s.targetHead u c) := by
        have hh : s.targetHead u c ∈ (Finset.univ.filter (fun u' : OrdV s => s.Ho.Adj v u')).image (fun u' => s.targetHead u' c) :=
          Finset.mem_image.2 ⟨u, hu, rfl⟩
        unfold JBit
        cases hth : s.targetHead u c with
        | inr uc =>
          exact hEq (.inr (.inr uc)) (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hth ▸ hh, rfl⟩))
        | inl w =>
          have hgh : z₁ (.inr (.inl w)) = z₂ (.inr (.inl w)) :=
            hEq (.inr (.inl w)) (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hth ▸ hh, rfl⟩))
          have hhit := realHit_eventDependsOn_hitSupp s hd w (toOffer s z₁) (toOffer s z₂) fun u' hu' =>
            hEq (.inl u') (Finset.mem_union_left _ (Finset.mem_image.2
              ⟨u', Finset.mem_union_right _ (Finset.mem_biUnion.2
                ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ w, u, hu, hth⟩, hu'⟩), rfl⟩))
          simp only [Set.mem_ofPred_eq] at hhit
          simp only [hgh, hhit]
      by_cases h1 : u ∈ VremSet s (toOffer s z₁)
      · simp only [h1, hV.1 h1, hJ, ↓reduceIte]
      · simp only [h1, mt hV.2 h1, ↓reduceIte]
    rw [hsum]

/-- Every Step-1 support has cardinality `≤ 11 * q^5`. -/
lemma card_step1Supp_le (idx : Step1BadIdx s) : (step1Supp s idx).card ≤ 11 * s.q ^ 5 := by
  classical
  have hq1 : 1 ≤ s.q := by have := s.hq_lo; omega
  have hq15 : s.q ≤ s.q ^ 5 := by simpa using pow_le_pow_right₀ hq1 (by omega : 1 ≤ 5)
  have hq25 : s.q ^ 2 ≤ s.q ^ 5 := pow_le_pow_right₀ hq1 (by omega : 2 ≤ 5)
  have hq45 : s.q ^ 4 ≤ s.q ^ 5 := pow_le_pow_right₀ hq1 (by omega : 4 ≤ 5)
  have hbi_ret : ∀ (A : Finset (OrdV s)), A.card ≤ s.q → (A.biUnion (retNbrs s)).card ≤ 5 * s.q ^ 4 := by
    intro A hA
    calc
      (A.biUnion (retNbrs s)).card ≤ ∑ u ∈ A, (retNbrs s u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ A, 5 * s.q ^ 3 := Finset.sum_le_sum fun u _ => card_retNbrs_le s u
      _ = A.card * (5 * s.q ^ 3) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ s.q * (5 * s.q ^ 3) := Nat.mul_le_mul_right _ hA
      _ = 5 * s.q ^ 4 := by ring
  have hbi_hit : ∀ (W : Finset (Fin s.N)), W.card ≤ s.q → (W.biUnion (hitSupp s)).card ≤ 5 * s.q ^ 5 := by
    intro W hW
    calc
      (W.biUnion (hitSupp s)).card ≤ ∑ w ∈ W, (hitSupp s w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ W, 5 * s.q ^ 4 := Finset.sum_le_sum fun w _ => card_hitSupp_le s w
      _ = W.card * (5 * s.q ^ 4) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ s.q * (5 * s.q ^ 4) := Nat.mul_le_mul_right _ hW
      _ = 5 * s.q ^ 5 := by ring
  rcases idx with (⟨i, _⟩ | ⟨i, _⟩ | ⟨i, _⟩ | i | i) |
      (⟨v, _⟩ | v | ⟨w, k⟩ | x | w | i | ⟨v, k⟩ | ⟨v, c⟩)
  · dsimp only [step1Supp]
    exact Finset.card_image_le.trans ((card_ord_pos_blockWeight_le_two_q_sq s i).trans (by omega))
  · dsimp only [step1Supp]
    exact Finset.card_image_le.trans ((card_ord_pos_blockWeight_le_two_q_sq s i).trans (by omega))
  · dsimp only [step1Supp]
    exact Finset.card_image_le.trans ((card_ord_pos_blockWeight_le_two_q_sq s i).trans (by omega))
  · dsimp only [step1Supp]
    exact Finset.card_image_le.trans ((card_ord_pos_blockWeight_le_two_q_sq s i).trans (by omega))
  · dsimp only [step1Supp]
    exact Finset.card_image_le.trans ((card_ord_adj_block_le_two_q_sq s i).trans (by omega))
  · dsimp only [step1Supp]
    have hA : (Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u).card ≤ s.q :=
      (card_Ho_neighbors_le s v).trans (by have := s.hq_lo; omega)
    exact Finset.card_image_le.trans ((hbi_ret _ hA).trans (by omega))
  · dsimp only [step1Supp]
    have hA : (Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u).card ≤ s.q :=
      (card_Ho_neighbors_le s v).trans (by have := s.hq_lo; omega)
    exact Finset.card_image_le.trans ((hbi_ret _ hA).trans (by omega))
  · dsimp only [step1Supp]
    have hA : (Finset.univ.filter fun u : OrdV s =>
        ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w).card ≤ s.q :=
      (card_ord_sending_to_head_le_bin s w (colorBin p s.q k)).trans
        (((Finset.card_le_univ _).trans (by simp)).trans (mainN_le_q p s.q))
    exact Finset.card_image_le.trans ((hbi_ret _ hA).trans (by omega))
  · dsimp only [step1Supp]
    exact Finset.card_image_le.trans ((hbi_ret _ (card_H_ord_neighbors_le s x)).trans (by omega))
  · dsimp only [step1Supp]
    have hA : (Finset.univ.filter fun u : OrdV s =>
        ∃ c : Fin s.q, p.mainN s.q ≤ c.1 ∧ s.realHead u.1 c = some w).card ≤ s.q :=
      (card_ord_reserve_to_head_le s w).trans (rq_le_q p s.q)
    exact Finset.card_image_le.trans ((hbi_ret _ hA).trans (by omega))
  · dsimp only [step1Supp]
    have h1 : ((Finset.univ.filter fun u : OrdV s => 0 < s.blockWeight i (.inl u)).biUnion (retNbrs s)).card ≤
        10 * s.q ^ 5 := by
      calc
        _ ≤ ∑ u ∈ Finset.univ.filter (fun u : OrdV s => 0 < s.blockWeight i (.inl u)), (retNbrs s u).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ Finset.univ.filter (fun u : OrdV s => 0 < s.blockWeight i (.inl u)), 5 * s.q ^ 3 :=
          Finset.sum_le_sum fun u _ => card_retNbrs_le s u
        _ = (Finset.univ.filter fun u : OrdV s => 0 < s.blockWeight i (.inl u)).card * (5 * s.q ^ 3) := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (2 * s.q ^ 2) * (5 * s.q ^ 3) := Nat.mul_le_mul_right _ (card_ord_pos_blockWeight_le_two_q_sq s i)
        _ = 10 * s.q ^ 5 := by ring
    exact Finset.card_image_le.trans (h1.trans (by omega))
  · -- E7
    dsimp only [step1Supp]
    let A := Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u
    let Qk := colorBin p s.q k
    let W := Finset.univ.filter fun w : Fin s.N => ∃ c ∈ Qk, s.targetHead v c = .inl w
    have hA : A.card ≤ s.q := (card_Ho_neighbors_le s v).trans (by have := s.hq_lo; omega)
    have hQk : Qk.card ≤ s.q := ((Finset.card_le_univ Qk).trans (by simp)).trans (mainN_le_q p s.q)
    have hW : W.card ≤ s.q := by
      have hinj : W.card ≤ Qk.card := by
        refine Finset.card_le_card_of_injOn
          (fun w => if h : ∃ c ∈ Qk, s.targetHead v c = .inl w then Classical.choose h else
            ⟨0, mainN_pos_of_pos p (by omega)⟩) ?_ ?_
        · intro w hw
          have hex : ∃ c ∈ Qk, s.targetHead v c = .inl w := (Finset.mem_filter.1 hw).2
          simp only [Finset.mem_coe, dite_eq_left hex]; exact (Classical.choose_spec hex).1
        · intro w₁ hw₁ w₂ hw₂ hEq
          have hex₁ : ∃ c ∈ Qk, s.targetHead v c = .inl w₁ := (Finset.mem_filter.1 hw₁).2
          have hex₂ : ∃ c ∈ Qk, s.targetHead v c = .inl w₂ := (Finset.mem_filter.1 hw₂).2
          simp only [dite_eq_left hex₁, dite_eq_left hex₂] at hEq
          have ht₁ := (Classical.choose_spec hex₁).2
          have ht₂ := (Classical.choose_spec hex₂).2
          rw [hEq] at ht₁
          exact Sum.inl.inj (ht₁.symm.trans ht₂)
      exact hinj.trans hQk
    have h1 := Finset.card_union_le
      ((A.biUnion (retNbrs s) ∪ W.biUnion (hitSupp s)).image (Sum.inl : OrdV s → PilotCoord s))
      ((Qk.image fun c => s.targetHead v c).image (Sum.inr : s.Head → PilotCoord s))
    have h2 : ((A.biUnion (retNbrs s) ∪ W.biUnion (hitSupp s)).image (Sum.inl : OrdV s → PilotCoord s)).card ≤
        (A.biUnion (retNbrs s)).card + (W.biUnion (hitSupp s)).card :=
      Finset.card_image_le.trans (Finset.card_union_le _ _)
    have h3 : ((Qk.image fun c => s.targetHead v c).image (Sum.inr : s.Head → PilotCoord s)).card ≤ Qk.card :=
      Finset.card_image_le.trans Finset.card_image_le
    have h4 := hbi_ret A hA
    have h5 := hbi_hit W hW
    have hq15 : s.q ≤ s.q ^ 5 := by simpa using pow_le_pow_right₀ (show 1 ≤ s.q by have := s.hq_lo; omega) (show 1 ≤ 5 by omega)
    have hq45 : s.q ^ 4 ≤ s.q ^ 5 := pow_le_pow_right₀ (show 1 ≤ s.q by have := s.hq_lo; omega) (show 4 ≤ 5 by omega)
    exact (h1.trans (Nat.add_le_add (h2.trans (Nat.add_le_add h4 h5)) (h3.trans hQk))).trans (by linarith)
  · -- E8
    dsimp only [step1Supp]
    let A := Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u
    let W := Finset.univ.filter fun w : Fin s.N => ∃ u ∈ A, s.targetHead u c = .inl w
    have hA : A.card ≤ s.q := (card_Ho_neighbors_le s v).trans (by have := s.hq_lo; omega)
    have hW : W.card ≤ s.q := by
      have hinj : W.card ≤ A.card := by
        refine Finset.card_le_card_of_injOn
          (fun w => if h : ∃ u ∈ A, s.targetHead u c = .inl w then Classical.choose h else v) ?_ ?_
        · intro w hw
          have hex : ∃ u ∈ A, s.targetHead u c = .inl w := (Finset.mem_filter.1 hw).2
          simp only [Finset.mem_coe, dite_eq_left hex]; exact (Classical.choose_spec hex).1
        · intro w₁ hw₁ w₂ hw₂ hEq
          have hex₁ : ∃ u ∈ A, s.targetHead u c = .inl w₁ := (Finset.mem_filter.1 hw₁).2
          have hex₂ : ∃ u ∈ A, s.targetHead u c = .inl w₂ := (Finset.mem_filter.1 hw₂).2
          simp only [dite_eq_left hex₁, dite_eq_left hex₂] at hEq
          have ht₁ := (Classical.choose_spec hex₁).2
          have ht₂ := (Classical.choose_spec hex₂).2
          rw [hEq] at ht₁
          exact Sum.inl.inj (ht₁.symm.trans ht₂)
      exact hinj.trans hA
    have h1 := Finset.card_union_le
      ((A.biUnion (retNbrs s) ∪ W.biUnion (hitSupp s)).image (Sum.inl : OrdV s → PilotCoord s))
      ((A.image fun u => s.targetHead u c).image (Sum.inr : s.Head → PilotCoord s))
    have h2 : ((A.biUnion (retNbrs s) ∪ W.biUnion (hitSupp s)).image (Sum.inl : OrdV s → PilotCoord s)).card ≤
        (A.biUnion (retNbrs s)).card + (W.biUnion (hitSupp s)).card :=
      Finset.card_image_le.trans (Finset.card_union_le _ _)
    have h3 : ((A.image fun u => s.targetHead u c).image (Sum.inr : s.Head → PilotCoord s)).card ≤ A.card :=
      Finset.card_image_le.trans Finset.card_image_le
    have h4 := hbi_ret A hA
    have h5 := hbi_hit W hW
    have hq15 : s.q ≤ s.q ^ 5 := by simpa using pow_le_pow_right₀ (show 1 ≤ s.q by have := s.hq_lo; omega) (show 1 ≤ 5 by omega)
    have hq45 : s.q ^ 4 ≤ s.q ^ 5 := pow_le_pow_right₀ (show 1 ≤ s.q by have := s.hq_lo; omega) (show 4 ≤ 5 by omega)
    exact (h1.trans (Nat.add_le_add (h2.trans (Nat.add_le_add h4 h5)) (h3.trans hA))).trans (by linarith)

/-- Coordinate incidence bound: every coordinate `coord : PilotCoord s` lies in at most
`(25 * p.B + 40) * q^7` Step-1 bad-event supports. -/
lemma card_step1_incident_le (coord : PilotCoord s) :
    (Finset.univ.filter fun idx : Step1BadIdx s => coord ∈ step1Supp s idx).card ≤
      (25 * p.B + 40) * s.q ^ 7 := by
  classical
  have hq1 : 1 ≤ s.q := by have := s.hq_lo; omega
  have hdq : s.d ≤ s.q := by have := s.hq_lo; omega
  have hnq : p.mainN s.q ≤ s.q := mainN_le_q p s.q
  have hq_pow : ∀ k : ℕ, k ≤ 7 → s.q ^ k ≤ s.q ^ 7 := fun k hk => pow_le_pow_right₀ hq1 hk
  have hq17 : s.q ≤ s.q ^ 7 := by simpa using hq_pow 1 (by omega)
  have hq27 := hq_pow 2 (by omega)
  have hq37 := hq_pow 3 (by omega)
  have hq47 := hq_pow 4 (by omega)
  have hq57 := hq_pow 5 (by omega)
  have hhead_adj : ∀ (u : OrdV s) (c : Fin (p.mainN s.q)) (w : Fin s.N),
      s.targetHead u c = .inl w → s.G.Adj u.1 w := by
    intro u c w ht
    have hr : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c) = some w := by
      unfold SiteSetup.targetHead at ht
      cases hrh : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c) with
      | none => simp [hrh] at ht
      | some w' => simp [hrh] at ht; exact congrArg some ht
    exact ((realHead_eq_some_iff s).1 hr).1
  -- Split `Step1BadIdx` into its 13 components using `card_filter_sum`.
  simp only [card_filter_sum]
  cases coord with
  | inr h₀ =>
    -- Branches 1..11 only contain `.inl` coordinates, so their filters are empty!
    have hzero : ∀ (A : Finset (OrdV s)), Sum.inr h₀ ∉ A.image Sum.inl := by
      intro A hmem; rcases Finset.mem_image.1 hmem with ⟨_, _, hEq⟩; exact absurd hEq (by simp)
    have hr1 : (Finset.univ.filter fun ik : Fin s.numBlocks × Fin p.B =>
        Sum.inr h₀ ∈ step1Supp s (.inl (.inl ik))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro ik _; exact hzero _
    have hr2 : (Finset.univ.filter fun ic : Fin s.numBlocks × Fin (p.mainN s.q) =>
        Sum.inr h₀ ∈ step1Supp s (.inl (.inr (.inl ic)))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro ic _; exact hzero _
    have hr3 : (Finset.univ.filter fun ic : Fin s.numBlocks × Fin (p.mainN s.q) =>
        Sum.inr h₀ ∈ step1Supp s (.inl (.inr (.inr (.inl ic))))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro ic _; exact hzero _
    have hr4 : (Finset.univ.filter fun i : Fin s.numBlocks =>
        Sum.inr h₀ ∈ step1Supp s (.inl (.inr (.inr (.inr (.inl i)))))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; exact hzero _
    have hr5 : (Finset.univ.filter fun i : Fin s.numBlocks =>
        Sum.inr h₀ ∈ step1Supp s (.inl (.inr (.inr (.inr (.inr i)))))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; exact hzero _
    have he1 : (Finset.univ.filter fun vk : OrdV s × Fin p.B =>
        Sum.inr h₀ ∈ step1Supp s (.inr (.inl vk))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro vk _; exact hzero _
    have he2 : (Finset.univ.filter fun v : OrdV s =>
        Sum.inr h₀ ∈ step1Supp s (.inr (.inr (.inl v)))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro v _; exact hzero _
    have he3 : (Finset.univ.filter fun wk : Fin s.N × Fin p.B =>
        Sum.inr h₀ ∈ step1Supp s (.inr (.inr (.inr (.inl wk))))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro wk _; exact hzero _
    have he4 : (Finset.univ.filter fun x : s.Site =>
        Sum.inr h₀ ∈ step1Supp s (.inr (.inr (.inr (.inr (.inl x)))))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro x _; exact hzero _
    have he5 : (Finset.univ.filter fun w : Fin s.N =>
        Sum.inr h₀ ∈ step1Supp s (.inr (.inr (.inr (.inr (.inr (.inl w))))))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro w _; exact hzero _
    have he6 : (Finset.univ.filter fun i : Fin s.numBlocks =>
        Sum.inr h₀ ∈ step1Supp s (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; exact hzero _
    -- Branch 12 (E7): `≤ p.B * q`.
    have he7 : (Finset.univ.filter fun vk : OrdV s × Fin p.B =>
        Sum.inr h₀ ∈ step1Supp s (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl vk))))))))).card ≤ p.B * s.q := by
      have hsub : (Finset.univ.filter fun vk : OrdV s × Fin p.B =>
          Sum.inr h₀ ∈ step1Supp s (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl vk))))))))) ⊆
          Finset.univ.filter fun vk : OrdV s × Fin p.B => ∃ c : Fin (p.mainN s.q), s.targetHead vk.1 c = h₀ := by
        intro vk hvk
        have hmem := (Finset.mem_filter.1 hvk).2
        simp only [step1Supp, Finset.mem_union, Finset.mem_image] at hmem
        rcases hmem with ⟨_, _, hEq⟩ | ⟨h', ⟨c, _, rfl⟩, hEq⟩
        · exact absurd hEq (by simp)
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ vk, c, Sum.inr.inj hEq⟩
      have hcard_v : (Finset.univ.filter fun v : OrdV s => ∃ c : Fin (p.mainN s.q), s.targetHead v c = h₀).card ≤ s.q := by
        cases h₀ with
        | inl w => exact (card_sendersOf_le s w).trans hdq
        | inr vc =>
          have hsub1 : (Finset.univ.filter fun v : OrdV s => ∃ c : Fin (p.mainN s.q), s.targetHead v c = .inr vc) ⊆ {vc.1} := by
            intro v hv
            rcases (Finset.mem_filter.1 hv).2 with ⟨c, hc⟩
            unfold SiteSetup.targetHead at hc
            cases hrh : s.realHead v.1 (Fin.castLE (Nat.sub_le s.q _) c) with
            | some w => simp [hrh] at hc
            | none => simp [hrh] at hc; exact Finset.mem_singleton.2 (Prod.mk.inj hc).1
          exact (Finset.card_le_card hsub1).trans (by simp; omega)
      calc
        _ ≤ (Finset.univ.filter fun vk : OrdV s × Fin p.B =>
              ∃ c : Fin (p.mainN s.q), s.targetHead vk.1 c = h₀).card := Finset.card_le_card hsub
        _ = (Finset.univ.filter fun v : OrdV s => ∃ c : Fin (p.mainN s.q), s.targetHead v c = h₀).card * p.B := by
          rw [card_filter_prod_fst (P := fun v : OrdV s => ∃ c : Fin (p.mainN s.q), s.targetHead v c = h₀), Fintype.card_fin]
        _ ≤ s.q * p.B := Nat.mul_le_mul_right p.B hcard_v
        _ = p.B * s.q := mul_comm _ _
    -- Branch 13 (E8): `≤ q^3`.
    have he8 : (Finset.univ.filter fun vc : OrdV s × Fin (p.mainN s.q) =>
        Sum.inr h₀ ∈ step1Supp s (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr vc))))))))).card ≤ s.q ^ 3 := by
      have hsub : (Finset.univ.filter fun vc : OrdV s × Fin (p.mainN s.q) =>
          Sum.inr h₀ ∈ step1Supp s (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr vc))))))))) ⊆
          Finset.univ.filter fun vc : OrdV s × Fin (p.mainN s.q) =>
            ∃ u : OrdV s, s.Ho.Adj vc.1 u ∧ ∃ c' : Fin (p.mainN s.q), s.targetHead u c' = h₀ := by
        intro vc hvc
        have hmem := (Finset.mem_filter.1 hvc).2
        simp only [step1Supp, Finset.mem_union, Finset.mem_image] at hmem
        rcases hmem with ⟨_, _, hEq⟩ | ⟨h', ⟨u, hu, rfl⟩, hEq⟩
        · exact absurd hEq (by simp)
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ vc, u, (Finset.mem_filter.1 hu).2, vc.2, Sum.inr.inj hEq⟩
      let U0 : Finset (OrdV s) := Finset.univ.filter fun u : OrdV s => ∃ c' : Fin (p.mainN s.q), s.targetHead u c' = h₀
      have hU0 : U0.card ≤ s.q := by
        cases h₀ with
        | inl w => exact (card_sendersOf_le s w).trans hdq
        | inr uc =>
          have hsub1 : U0 ⊆ {uc.1} := by
            intro u hu
            rcases (Finset.mem_filter.1 hu).2 with ⟨c', hc'⟩
            unfold SiteSetup.targetHead at hc'
            cases hrh : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c') with
            | some w => simp [hrh] at hc'
            | none => simp [hrh] at hc'; exact Finset.mem_singleton.2 (Prod.mk.inj hc').1
          exact (Finset.card_le_card hsub1).trans (by simp; omega)
      have hV0 : (Finset.univ.filter fun v : OrdV s => ∃ u ∈ U0, s.Ho.Adj v u).card ≤ s.q ^ 2 := by
        have hsubv : (Finset.univ.filter fun v : OrdV s => ∃ u ∈ U0, s.Ho.Adj v u) ⊆
            U0.biUnion fun u => Finset.univ.filter fun v : OrdV s => s.Ho.Adj u v := by
          intro v hv
          rcases (Finset.mem_filter.1 hv).2 with ⟨u, hu, hadj⟩
          exact Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨Finset.mem_univ v, hadj.symm⟩⟩
        calc
          _ ≤ ∑ u ∈ U0, (Finset.univ.filter fun v : OrdV s => s.Ho.Adj u v).card :=
            (Finset.card_le_card hsubv).trans Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ U0, s.q := Finset.sum_le_sum fun u _ => (card_Ho_neighbors_le s u).trans hdq
          _ = U0.card * s.q := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ s.q * s.q := Nat.mul_le_mul_right s.q hU0
          _ = s.q ^ 2 := by ring
      calc
        _ ≤ (Finset.univ.filter fun vc : OrdV s × Fin (p.mainN s.q) =>
              ∃ u ∈ U0, s.Ho.Adj vc.1 u).card := by
          refine Finset.card_le_card (hsub.trans fun vc hvc => ?_)
          rcases (Finset.mem_filter.1 hvc).2 with ⟨u, hadj, c', hc'⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ vc, u, Finset.mem_filter.2 ⟨Finset.mem_univ u, c', hc'⟩, hadj⟩
        _ = (Finset.univ.filter fun v : OrdV s => ∃ u ∈ U0, s.Ho.Adj v u).card * p.mainN s.q := by
          rw [card_filter_prod_fst (P := fun v : OrdV s => ∃ u ∈ U0, s.Ho.Adj v u), Fintype.card_fin]
        _ ≤ s.q ^ 2 * s.q := Nat.mul_le_mul hV0 hnq
        _ = s.q ^ 3 := by ring
    rw [card_filter_sum] at he4
    have hBp : p.B * s.q ≤ p.B * s.q ^ 7 := Nat.mul_le_mul_left p.B hq17
    linarith [show (25 * p.B + 40) * s.q ^ 7 = 25 * p.B * s.q ^ 7 + 40 * s.q ^ 7 by ring]
  | inl u₀ =>
    -- Shared helper bounds for ordinary coordinate `u₀`.
    have hBpos : (Finset.univ.filter fun i : Fin s.numBlocks => 0 < s.blockWeight i (.inl u₀)).card ≤ s.q :=
      (card_blocks_pos_blockWeight_le s u₀).trans hdq
    have hBadj : (Finset.univ.filter fun i : Fin s.numBlocks => ∃ w ∈ s.blockVerts i, s.G.Adj u₀.1 w).card ≤ s.q :=
      (card_blocks_adj_ord_le s u₀).trans hdq
    have hRet : (retNbrs s u₀).card ≤ 5 * s.q ^ 3 := card_retNbrs_le s u₀
    have hHoRet : (Finset.univ.filter fun v : OrdV s =>
        u₀ ∈ (Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u).biUnion (retNbrs s)).card ≤ 5 * s.q ^ 4 := by
      have hsub : (Finset.univ.filter fun v : OrdV s =>
          u₀ ∈ (Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u).biUnion (retNbrs s)) ⊆
          (retNbrs s u₀).biUnion fun u => Finset.univ.filter fun v : OrdV s => s.Ho.Adj u v := by
        intro v hv
        rcases Finset.mem_biUnion.1 (Finset.mem_filter.1 hv).2 with ⟨u, hu, hu₀⟩
        exact Finset.mem_biUnion.2 ⟨u, (mem_retNbrs_symm s).1 hu₀,
          Finset.mem_filter.2 ⟨Finset.mem_univ v, (Finset.mem_filter.1 hu).2.symm⟩⟩
      calc
        _ ≤ ∑ u ∈ retNbrs s u₀, (Finset.univ.filter fun v : OrdV s => s.Ho.Adj u v).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ retNbrs s u₀, s.q := Finset.sum_le_sum fun u _ => (card_Ho_neighbors_le s u).trans hdq
        _ = (retNbrs s u₀).card * s.q := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (5 * s.q ^ 3) * s.q := Nat.mul_le_mul_right s.q hRet
        _ = 5 * s.q ^ 4 := by ring
    have hHitW : (Finset.univ.filter fun w : Fin s.N => u₀ ∈ hitSupp s w).card ≤ 5 * s.q ^ 4 := by
      have hsub : (Finset.univ.filter fun w : Fin s.N => u₀ ∈ hitSupp s w) ⊆
          (retNbrs s u₀).biUnion fun u => Finset.univ.filter fun w : Fin s.N => s.G.Adj u.1 w := by
        intro w hw
        rcases Finset.mem_biUnion.1 (Finset.mem_filter.1 hw).2 with ⟨u, hu, hu₀⟩
        rcases (Finset.mem_filter.1 hu).2 with ⟨c, hc⟩
        exact Finset.mem_biUnion.2 ⟨u, (mem_retNbrs_symm s).1 hu₀,
          Finset.mem_filter.2 ⟨Finset.mem_univ w, hhead_adj u c w hc⟩⟩
      calc
        _ ≤ ∑ u ∈ retNbrs s u₀, (Finset.univ.filter fun w : Fin s.N => s.G.Adj u.1 w).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ retNbrs s u₀, s.q := Finset.sum_le_sum fun u _ => (le_of_eq (card_G_neighbors_eq s u.1)).trans hdq
        _ = (retNbrs s u₀).card * s.q := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (5 * s.q ^ 3) * s.q := Nat.mul_le_mul_right s.q hRet
        _ = 5 * s.q ^ 4 := by ring
    have hinl_mem : ∀ (A : Finset (OrdV s)),
        (Sum.inl u₀ : PilotCoord s) ∈ A.image (Sum.inl : OrdV s → PilotCoord s) ↔ u₀ ∈ A := by
      intro A; simp
    -- Raw-1..Raw-5
    have hr1 : (Finset.univ.filter fun ik : Fin s.numBlocks × Fin p.B =>
        Sum.inl u₀ ∈ step1Supp s (.inl (.inl ik))).card ≤ p.B * s.q := by
      simp only [step1Supp, hinl_mem, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [card_filter_prod_fst (P := fun i : Fin s.numBlocks => 0 < s.blockWeight i (.inl u₀)), Fintype.card_fin, mul_comm]
      exact Nat.mul_le_mul_left p.B hBpos
    have hr2 : (Finset.univ.filter fun ic : Fin s.numBlocks × Fin (p.mainN s.q) =>
        Sum.inl u₀ ∈ step1Supp s (.inl (.inr (.inl ic)))).card ≤ s.q ^ 2 := by
      simp only [step1Supp, hinl_mem, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [card_filter_prod_fst (P := fun i : Fin s.numBlocks => 0 < s.blockWeight i (.inl u₀)), Fintype.card_fin]
      exact (Nat.mul_le_mul hBpos hnq).trans (le_of_eq (by ring))
    have hr3 : (Finset.univ.filter fun ic : Fin s.numBlocks × Fin (p.mainN s.q) =>
        Sum.inl u₀ ∈ step1Supp s (.inl (.inr (.inr (.inl ic))))).card ≤ s.q ^ 2 := by
      simp only [step1Supp, hinl_mem, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [card_filter_prod_fst (P := fun i : Fin s.numBlocks => 0 < s.blockWeight i (.inl u₀)), Fintype.card_fin]
      exact (Nat.mul_le_mul hBpos hnq).trans (le_of_eq (by ring))
    have hr4 : (Finset.univ.filter fun i : Fin s.numBlocks =>
        Sum.inl u₀ ∈ step1Supp s (.inl (.inr (.inr (.inr (.inl i)))))).card ≤ s.q := by
      simp only [step1Supp, hinl_mem, Finset.mem_filter, Finset.mem_univ, true_and]; exact hBpos
    have hr5 : (Finset.univ.filter fun i : Fin s.numBlocks =>
        Sum.inl u₀ ∈ step1Supp s (.inl (.inr (.inr (.inr (.inr i)))))).card ≤ s.q := by
      simp only [step1Supp, hinl_mem, Finset.mem_filter, Finset.mem_univ, true_and]; exact hBadj
    -- E1..E6
    have he1 : (Finset.univ.filter fun vk : OrdV s × Fin p.B =>
        Sum.inl u₀ ∈ step1Supp s (.inr (.inl vk))).card ≤ 5 * p.B * s.q ^ 4 := by
      simp only [step1Supp, hinl_mem]
      rw [card_filter_prod_fst (P := fun v : OrdV s => u₀ ∈ (Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u).biUnion (retNbrs s)), Fintype.card_fin]
      have := Nat.mul_le_mul_right p.B hHoRet
      linarith [show 5 * s.q ^ 4 * p.B = 5 * p.B * s.q ^ 4 by ring]
    have he2 : (Finset.univ.filter fun v : OrdV s =>
        Sum.inl u₀ ∈ step1Supp s (.inr (.inr (.inl v)))).card ≤ 5 * s.q ^ 4 := by
      simp only [step1Supp, hinl_mem]; exact hHoRet
    have he3 : (Finset.univ.filter fun wk : Fin s.N × Fin p.B =>
        Sum.inl u₀ ∈ step1Supp s (.inr (.inr (.inr (.inl wk))))).card ≤ 5 * p.B * s.q ^ 4 := by
      have hsub : (Finset.univ.filter fun wk : Fin s.N × Fin p.B =>
          Sum.inl u₀ ∈ step1Supp s (.inr (.inr (.inr (.inl wk))))) ⊆
          Finset.univ.filter fun wk : Fin s.N × Fin p.B => ∃ u ∈ retNbrs s u₀, s.G.Adj u.1 wk.1 := by
        intro wk hwk
        have hmem := (hinl_mem _).1 (Finset.mem_filter.1 hwk).2
        rcases Finset.mem_biUnion.1 hmem with ⟨u, hu, hu₀⟩
        rcases (Finset.mem_filter.1 hu).2 with ⟨c, _, hc⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ wk, u, (mem_retNbrs_symm s).1 hu₀, hhead_adj u c wk.1 hc⟩
      have hw_cnt : (Finset.univ.filter fun w : Fin s.N => ∃ u ∈ retNbrs s u₀, s.G.Adj u.1 w).card ≤ 5 * s.q ^ 4 := by
        have hsw : (Finset.univ.filter fun w : Fin s.N => ∃ u ∈ retNbrs s u₀, s.G.Adj u.1 w) ⊆
            (retNbrs s u₀).biUnion fun u => Finset.univ.filter fun w : Fin s.N => s.G.Adj u.1 w := by
          intro w hw
          rcases (Finset.mem_filter.1 hw).2 with ⟨u, hu, hadj⟩
          exact Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨Finset.mem_univ w, hadj⟩⟩
        calc
          _ ≤ ∑ u ∈ retNbrs s u₀, (Finset.univ.filter fun w : Fin s.N => s.G.Adj u.1 w).card :=
            (Finset.card_le_card hsw).trans Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ retNbrs s u₀, s.q := Finset.sum_le_sum fun u _ => (le_of_eq (card_G_neighbors_eq s u.1)).trans hdq
          _ = (retNbrs s u₀).card * s.q := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (5 * s.q ^ 3) * s.q := Nat.mul_le_mul_right s.q hRet
          _ = 5 * s.q ^ 4 := by ring
      calc
        _ ≤ (Finset.univ.filter fun wk : Fin s.N × Fin p.B => ∃ u ∈ retNbrs s u₀, s.G.Adj u.1 wk.1).card :=
          Finset.card_le_card hsub
        _ = (Finset.univ.filter fun w : Fin s.N => ∃ u ∈ retNbrs s u₀, s.G.Adj u.1 w).card * p.B := by
          rw [card_filter_prod_fst (P := fun w : Fin s.N => ∃ u ∈ retNbrs s u₀, s.G.Adj u.1 w), Fintype.card_fin]
        _ ≤ (5 * s.q ^ 4) * p.B := Nat.mul_le_mul_right p.B hw_cnt
        _ = 5 * p.B * s.q ^ 4 := by ring
    have he4 : (Finset.univ.filter fun x : s.Site =>
        Sum.inl u₀ ∈ step1Supp s (.inr (.inr (.inr (.inr (.inl x)))))).card ≤ 5 * s.q ^ 4 := by
      have hsub : (Finset.univ.filter fun x : s.Site =>
          Sum.inl u₀ ∈ step1Supp s (.inr (.inr (.inr (.inr (.inl x)))))) ⊆
          (retNbrs s u₀).biUnion fun u => Finset.univ.filter fun x : s.Site => s.H.Adj (.inl u) x := by
        intro x hx
        have hmem := (hinl_mem _).1 (Finset.mem_filter.1 hx).2
        rcases Finset.mem_biUnion.1 hmem with ⟨u, hu, hu₀⟩
        exact Finset.mem_biUnion.2 ⟨u, (mem_retNbrs_symm s).1 hu₀,
          Finset.mem_filter.2 ⟨Finset.mem_univ x, (Finset.mem_filter.1 hu).2.symm⟩⟩
      calc
        _ ≤ ∑ u ∈ retNbrs s u₀, (Finset.univ.filter fun x : s.Site => s.H.Adj (.inl u) x).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ retNbrs s u₀, s.q := Finset.sum_le_sum fun u _ => (card_H_neighbors_of_ord_le s u).trans hdq
        _ = (retNbrs s u₀).card * s.q := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (5 * s.q ^ 3) * s.q := Nat.mul_le_mul_right s.q hRet
        _ = 5 * s.q ^ 4 := by ring
    have he5 : (Finset.univ.filter fun w : Fin s.N =>
        Sum.inl u₀ ∈ step1Supp s (.inr (.inr (.inr (.inr (.inr (.inl w))))))).card ≤ 5 * s.q ^ 4 := by
      have hsub : (Finset.univ.filter fun w : Fin s.N =>
          Sum.inl u₀ ∈ step1Supp s (.inr (.inr (.inr (.inr (.inr (.inl w))))))) ⊆
          (retNbrs s u₀).biUnion fun u => Finset.univ.filter fun w : Fin s.N => s.G.Adj u.1 w := by
        intro w hw
        have hmem := (hinl_mem _).1 (Finset.mem_filter.1 hw).2
        rcases Finset.mem_biUnion.1 hmem with ⟨u, hu, hu₀⟩
        rcases (Finset.mem_filter.1 hu).2 with ⟨c, _, hrh⟩
        exact Finset.mem_biUnion.2 ⟨u, (mem_retNbrs_symm s).1 hu₀,
          Finset.mem_filter.2 ⟨Finset.mem_univ w, ((realHead_eq_some_iff s).1 hrh).1⟩⟩
      calc
        _ ≤ ∑ u ∈ retNbrs s u₀, (Finset.univ.filter fun w : Fin s.N => s.G.Adj u.1 w).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ retNbrs s u₀, s.q := Finset.sum_le_sum fun u _ => (le_of_eq (card_G_neighbors_eq s u.1)).trans hdq
        _ = (retNbrs s u₀).card * s.q := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (5 * s.q ^ 3) * s.q := Nat.mul_le_mul_right s.q hRet
        _ = 5 * s.q ^ 4 := by ring
    have he6 : (Finset.univ.filter fun i : Fin s.numBlocks =>
        Sum.inl u₀ ∈ step1Supp s (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))).card ≤ 5 * s.q ^ 4 := by
      have hsub : (Finset.univ.filter fun i : Fin s.numBlocks =>
          Sum.inl u₀ ∈ step1Supp s (.inr (.inr (.inr (.inr (.inr (.inr (.inl i)))))))) ⊆
          (retNbrs s u₀).biUnion fun u => Finset.univ.filter fun i : Fin s.numBlocks => 0 < s.blockWeight i (.inl u) := by
        intro i hi
        have hmem := (hinl_mem _).1 (Finset.mem_filter.1 hi).2
        rcases Finset.mem_biUnion.1 hmem with ⟨u, hu, hu₀⟩
        exact Finset.mem_biUnion.2 ⟨u, (mem_retNbrs_symm s).1 hu₀,
          Finset.mem_filter.2 ⟨Finset.mem_univ i, (Finset.mem_filter.1 hu).2⟩⟩
      calc
        _ ≤ ∑ u ∈ retNbrs s u₀, (Finset.univ.filter fun i : Fin s.numBlocks => 0 < s.blockWeight i (.inl u)).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ retNbrs s u₀, s.q := Finset.sum_le_sum fun u _ => (card_blocks_pos_blockWeight_le s u).trans hdq
        _ = (retNbrs s u₀).card * s.q := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (5 * s.q ^ 3) * s.q := Nat.mul_le_mul_right s.q hRet
        _ = 5 * s.q ^ 4 := by ring
    -- Shared helper: vertices `v` with a hit-support real head `w` (`G.Adj v.1 w` and `u₀ ∈ hitSupp s w`).
    let Whit : Finset (Fin s.N) := Finset.univ.filter fun w : Fin s.N => u₀ ∈ hitSupp s w
    have hVhit : (Finset.univ.filter fun v : OrdV s => ∃ w ∈ Whit, s.G.Adj v.1 w).card ≤ 5 * s.q ^ 5 := by
      have hsub : (Finset.univ.filter fun v : OrdV s => ∃ w ∈ Whit, s.G.Adj v.1 w) ⊆
          Whit.biUnion fun w => Finset.univ.filter fun v : OrdV s => s.G.Adj v.1 w := by
        intro v hv
        rcases (Finset.mem_filter.1 hv).2 with ⟨w, hw, hadj⟩
        exact Finset.mem_biUnion.2 ⟨w, hw, Finset.mem_filter.2 ⟨Finset.mem_univ v, hadj⟩⟩
      calc
        _ ≤ ∑ w ∈ Whit, (Finset.univ.filter fun v : OrdV s => s.G.Adj v.1 w).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ Whit, s.q := Finset.sum_le_sum fun w _ => by
          have hinj : (Finset.univ.filter fun v : OrdV s => s.G.Adj v.1 w).card ≤
              (Finset.univ.filter fun x : Fin s.N => s.G.Adj w x).card :=
            Finset.card_le_card_of_injOn Subtype.val
              (fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ v.1, (Finset.mem_filter.1 hv).2.symm⟩)
              (fun _ _ _ _ h => Subtype.ext h)
          exact hinj.trans ((le_of_eq (card_G_neighbors_eq s w)).trans hdq)
        _ = Whit.card * s.q := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (5 * s.q ^ 4) * s.q := Nat.mul_le_mul_right s.q hHitW
        _ = 5 * s.q ^ 5 := by ring
    -- E7: `≤ 5 B q^4 + 5 B q^5`.
    have he7 : (Finset.univ.filter fun vk : OrdV s × Fin p.B =>
        Sum.inl u₀ ∈ step1Supp s (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl vk))))))))).card ≤
        5 * p.B * s.q ^ 4 + 5 * p.B * s.q ^ 5 := by
      let P1 : OrdV s → Prop := fun v =>
        u₀ ∈ (Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u).biUnion (retNbrs s)
      let P2 : OrdV s → Prop := fun v => ∃ w ∈ Whit, s.G.Adj v.1 w
      have hsub : (Finset.univ.filter fun vk : OrdV s × Fin p.B =>
          Sum.inl u₀ ∈ step1Supp s (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl vk))))))))) ⊆
          (Finset.univ.filter fun vk : OrdV s × Fin p.B => P1 vk.1) ∪
          (Finset.univ.filter fun vk : OrdV s × Fin p.B => P2 vk.1) := by
        intro vk hvk
        have hmem := (Finset.mem_filter.1 hvk).2
        simp only [step1Supp, Finset.mem_union, Finset.mem_image] at hmem
        rcases hmem with ⟨u', hu', hEq⟩ | ⟨_, _, hEq⟩
        · have huEq : u' = u₀ := Sum.inl.inj hEq
          subst huEq
          rcases hu' with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ vk, h1⟩)
          · rcases Finset.mem_biUnion.1 h2 with ⟨w, hw, hu₀w⟩
            rcases (Finset.mem_filter.1 hw).2 with ⟨c, _, hc⟩
            exact Finset.mem_union_right _ (Finset.mem_filter.2
              ⟨Finset.mem_univ vk, w, Finset.mem_filter.2 ⟨Finset.mem_univ w, hu₀w⟩, hhead_adj vk.1 c w hc⟩)
        · exact absurd hEq (by simp)
      have hc1 : (Finset.univ.filter fun vk : OrdV s × Fin p.B => P1 vk.1).card ≤ 5 * p.B * s.q ^ 4 := by
        rw [card_filter_prod_fst, Fintype.card_fin]
        have := Nat.mul_le_mul_right p.B hHoRet
        linarith [show 5 * s.q ^ 4 * p.B = 5 * p.B * s.q ^ 4 by ring]
      have hc2 : (Finset.univ.filter fun vk : OrdV s × Fin p.B => P2 vk.1).card ≤ 5 * p.B * s.q ^ 5 := by
        rw [card_filter_prod_fst, Fintype.card_fin]
        have := Nat.mul_le_mul_right p.B hVhit
        linarith [show 5 * s.q ^ 5 * p.B = 5 * p.B * s.q ^ 5 by ring]
      exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add hc1 hc2)
    -- E8: `≤ 5 q^5 + 5 q^7`.
    have he8 : (Finset.univ.filter fun vc : OrdV s × Fin (p.mainN s.q) =>
        Sum.inl u₀ ∈ step1Supp s (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr vc))))))))).card ≤
        5 * s.q ^ 5 + 5 * s.q ^ 7 := by
      let P1 : OrdV s → Prop := fun v =>
        u₀ ∈ (Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u).biUnion (retNbrs s)
      let Uhit : Finset (OrdV s) := Finset.univ.filter fun u : OrdV s => ∃ w ∈ Whit, s.G.Adj u.1 w
      let P2 : OrdV s → Prop := fun v => ∃ u ∈ Uhit, s.Ho.Adj v u
      have hsub : (Finset.univ.filter fun vc : OrdV s × Fin (p.mainN s.q) =>
          Sum.inl u₀ ∈ step1Supp s (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr vc))))))))) ⊆
          (Finset.univ.filter fun vc : OrdV s × Fin (p.mainN s.q) => P1 vc.1) ∪
          (Finset.univ.filter fun vc : OrdV s × Fin (p.mainN s.q) => P2 vc.1) := by
        intro vc hvc
        have hmem := (Finset.mem_filter.1 hvc).2
        simp only [step1Supp, Finset.mem_union, Finset.mem_image] at hmem
        rcases hmem with ⟨u', hu', hEq⟩ | ⟨_, _, hEq⟩
        · have huEq : u' = u₀ := Sum.inl.inj hEq
          subst huEq
          rcases hu' with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ vc, h1⟩)
          · rcases Finset.mem_biUnion.1 h2 with ⟨w, hw, hu₀w⟩
            rcases (Finset.mem_filter.1 hw).2 with ⟨u, huA, hc⟩
            exact Finset.mem_union_right _ (Finset.mem_filter.2
              ⟨Finset.mem_univ vc, u, Finset.mem_filter.2 ⟨Finset.mem_univ u, w,
                Finset.mem_filter.2 ⟨Finset.mem_univ w, hu₀w⟩, hhead_adj u vc.2 w hc⟩,
                (Finset.mem_filter.1 huA).2⟩)
        · exact absurd hEq (by simp)
      have hP2 : (Finset.univ.filter P2).card ≤ 5 * s.q ^ 6 := by
        have hsub2 : Finset.univ.filter P2 ⊆
            Uhit.biUnion fun u => Finset.univ.filter fun v : OrdV s => s.Ho.Adj u v := by
          intro v hv
          rcases (Finset.mem_filter.1 hv).2 with ⟨u, hu, hadj⟩
          exact Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨Finset.mem_univ v, hadj.symm⟩⟩
        calc
          (Finset.univ.filter P2).card ≤ ∑ u ∈ Uhit, (Finset.univ.filter fun v : OrdV s => s.Ho.Adj u v).card :=
            (Finset.card_le_card hsub2).trans Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ Uhit, s.q := Finset.sum_le_sum fun u _ => (card_Ho_neighbors_le s u).trans hdq
          _ = Uhit.card * s.q := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (5 * s.q ^ 5) * s.q := Nat.mul_le_mul_right s.q hVhit
          _ = 5 * s.q ^ 6 := by ring
      have hc1 : (Finset.univ.filter fun vc : OrdV s × Fin (p.mainN s.q) => P1 vc.1).card ≤ 5 * s.q ^ 5 := by
        rw [card_filter_prod_fst, Fintype.card_fin]
        exact (Nat.mul_le_mul hHoRet hnq).trans (le_of_eq (by ring))
      have hc2 : (Finset.univ.filter fun vc : OrdV s × Fin (p.mainN s.q) => P2 vc.1).card ≤ 5 * s.q ^ 7 := by
        rw [card_filter_prod_fst, Fintype.card_fin]
        exact (Nat.mul_le_mul hP2 hnq).trans (le_of_eq (by ring))
      exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add hc1 hc2)
    rw [card_filter_sum] at he4
    have hB1 : p.B * s.q ≤ p.B * s.q ^ 7 := Nat.mul_le_mul_left p.B hq17
    have hB4 : 5 * p.B * s.q ^ 4 ≤ 5 * p.B * s.q ^ 7 := Nat.mul_le_mul_left (5 * p.B) hq47
    have hB5 : 5 * p.B * s.q ^ 5 ≤ 5 * p.B * s.q ^ 7 := Nat.mul_le_mul_left (5 * p.B) hq57
    linarith [show (25 * p.B + 40) * s.q ^ 7 = 25 * p.B * s.q ^ 7 + 40 * s.q ^ 7 by ring]

/-- **Main Step-1 Existence Theorem**: For every `p : TCC4Params`, there exists `d₀(p)` such that
every `s : SiteSetup p` with `d₀ ≤ s.d` admits a deterministic `PilotStep1Result s`. -/
theorem exists_pilotStep1Result (p : TCC4Params) :
    ∃ d₀ : ℕ, 20 ≤ d₀ ∧ ∀ (s : SiteSetup p), d₀ ≤ s.d → Nonempty (PilotStep1Result s) := by
  classical
  obtain ⟨dr1, hdr1, hraw1⟩ := probOf_bad_pilot_bin_mass_le p
  obtain ⟨dr2, hdr2, hraw2⟩ := probOf_bad_small_pilot_light_tiny_le
  obtain ⟨dr3, hdr3, hraw3⟩ := probOf_bad_pilot_large_col_mass_le
  obtain ⟨dr4, hdr4, hraw4⟩ := probOf_bad_large_prod_le
  obtain ⟨dr5, hdr5, hraw5⟩ := probOf_bad_cut_traffic_le p
  obtain ⟨de1, hde1, hout1⟩ := probOf_bad_list_credit_le p
  obtain ⟨de2, hde2, hout2⟩ := probOf_bad_deg_credit_pre_le
  obtain ⟨de3, hde3, hout3⟩ := probOf_bad_aligned_head_pre_le
  obtain ⟨de4, hde4, hout4⟩ := probOf_bad_pilot_blank_deg_le
  obtain ⟨de5, hde5, hout5⟩ := probOf_bad_pilot_blank_res_head_le
  obtain ⟨de6, hde6, hout6⟩ := probOf_bad_pilot_blank_block_le
  obtain ⟨de7, hde7, hout7⟩ := probOf_bad_tails_W_pre_le
  obtain ⟨de8, hde8, hout8⟩ := probOf_bad_tails_U_pre_le
  let d_raw : ℕ := max dr1 (max dr2 (max dr3 (max dr4 dr5)))
  let d_out : ℕ := max de1 (max de2 (max de3 (max de4 (max de5 (max de6 (max de7 de8))))))
  let d_lll : ℕ := 1200 * p.B + 2000
  let d₀ : ℕ := max 50 (max d_raw (max d_out d_lll))
  refine ⟨d₀, le_trans (by omega : 20 ≤ 50) (le_max_left _ _), ?_⟩
  intro s hd
  have hd50 : 50 ≤ s.d := le_trans (le_max_left _ _) hd
  have hd20 : 20 ≤ s.d := le_trans (by omega : 20 ≤ 50) hd50
  have hd_raw : d_raw ≤ s.d := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hd)
  have hd_rest : max d_out d_lll ≤ s.d := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd)
  have hd_out : d_out ≤ s.d := le_trans (le_max_left _ _) hd_rest
  have hd_lll : d_lll ≤ s.d := le_trans (le_max_right _ _) hd_rest
  have hdr1' : dr1 ≤ s.d := le_trans (le_max_left _ _) hd_raw
  have hdr2' : dr2 ≤ s.d := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hd_raw)
  have hdr3' : dr3 ≤ s.d := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd_raw))
  have hdr4' : dr4 ≤ s.d := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd_raw)))
  have hdr5' : dr5 ≤ s.d := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd_raw)))
  have hde1' : de1 ≤ s.d := le_trans (le_max_left _ _) hd_out
  have hde2' : de2 ≤ s.d := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hd_out)
  have hde3' : de3 ≤ s.d := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd_out))
  have hde4' : de4 ≤ s.d := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd_out)))
  have hde5' : de5 ≤ s.d := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd_out))))
  have hde6' : de6 ≤ s.d := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd_out)))))
  have hde7' : de7 ≤ s.d := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd_out))))))
  have hde8' : de8 ≤ s.d := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hd_out))))))
  have hprob : ∀ idx : Step1BadIdx s, (pilotDist s hd20).probOf (step1BadEvent s idx) ≤ 1 / (s.q : ℝ) ^ 100 := by
    intro idx
    rcases idx with (⟨i, k⟩ | ⟨i, c⟩ | ⟨i, c⟩ | i | i) |
        (⟨v, k⟩ | v | ⟨w, k⟩ | x | w | i | ⟨v, k⟩ | ⟨v, c⟩)
    · exact (pilotDist_probOf_toOffer s hd20 _).trans_le (hraw1 s hdr1' hd20 i k)
    · dsimp only [step1BadEvent]
      split_ifs with hcut
      · exact (pilotDist_probOf_toOffer s hd20 _).trans_le (hraw2 s hdr2' hd20 i hcut c)
      · rw [FinDist.probOf_empty]; positivity
    · exact (pilotDist_probOf_toOffer s hd20 _).trans_le (hraw3 s hdr3' hd20 i c)
    · exact (pilotDist_probOf_toOffer s hd20 _).trans_le (hraw4 s hdr4' hd20 i)
    · exact (pilotDist_probOf_toOffer s hd20 _).trans_le (hraw5 s hdr5' hd20 i)
    · exact (pilotDist_probOf_toOffer s hd20 _).trans_le (hout1 s hde1' hd20 v k)
    · exact (pilotDist_probOf_toOffer s hd20 _).trans_le (hout2 s hde2' hd20 v)
    · exact (pilotDist_probOf_toOffer s hd20 _).trans_le (hout3 s hde3' hd20 w k)
    · exact (pilotDist_probOf_toOffer s hd20 _).trans_le (hout4 s hde4' hd20 x)
    · exact (pilotDist_probOf_toOffer s hd20 _).trans_le (hout5 s hde5' hd20 w)
    · exact (pilotDist_probOf_toOffer s hd20 _).trans_le (hout6 s hde6' hd20 i)
    · exact hout7 s hde7' hd20 v k
    · exact hout8 s hde8' hd20 v c
  let D_lll : ℕ := (11 * s.q ^ 5) * ((25 * p.B + 40) * s.q ^ 7)
  have hdeg : ∀ idx : Step1BadIdx s,
      (Finset.univ.filter fun j : Step1BadIdx s => j ≠ idx ∧ ¬ Disjoint (step1Supp s idx) (step1Supp s j)).card ≤ D_lll :=
    fun idx => card_overlapping_supp_le (step1Supp s) idx (card_step1Supp_le s idx)
      (fun k _ => card_step1_incident_le s k)
  have hlll : 4 * (1 / (s.q : ℝ) ^ 100) * ((D_lll : ℝ) + 1) ≤ 1 := by
    have hq_ge : 1200 * p.B + 2000 ≤ s.q := le_trans hd_lll (le_trans (Nat.le_succ _) s.hq_lo)
    have hq_pos_nat : 0 < s.q := Nat.lt_of_lt_of_le (by omega) s.hq_lo
    have hq_pos : (0 : ℝ) < (s.q : ℝ) := Nat.cast_pos.2 hq_pos_nat
    have hD_nat : 4 * (D_lll + 1) ≤ s.q ^ 100 := by
      have h1 : 4 * (D_lll + 1) = (1100 * p.B + 1760) * s.q ^ 12 + 4 := by dsimp [D_lll]; ring
      have h2 : (1100 * p.B + 1760) * s.q ^ 12 + 4 ≤ (1200 * p.B + 2000) * s.q ^ 12 := by
        have hq12 : 1 ≤ s.q ^ 12 := Nat.one_le_pow 12 s.q hq_pos_nat
        nlinarith
      have h3 : (1200 * p.B + 2000) * s.q ^ 12 ≤ s.q ^ 13 := by
        calc
          (1200 * p.B + 2000) * s.q ^ 12 ≤ s.q * s.q ^ 12 := Nat.mul_le_mul_right _ hq_ge
          _ = s.q ^ 13 := by ring
      have h4 : s.q ^ 13 ≤ s.q ^ 100 := Nat.pow_le_pow_right hq_pos_nat (by norm_num)
      exact h1.le.trans (h2.trans (h3.trans h4))
    have hD_r : 4 * ((D_lll : ℝ) + 1) ≤ (s.q : ℝ) ^ 100 := by exact_mod_cast hD_nat
    have hrew : 4 * (1 / (s.q : ℝ) ^ 100) * ((D_lll : ℝ) + 1) = (4 * ((D_lll : ℝ) + 1)) / (s.q : ℝ) ^ 100 := by ring
    rw [hrew, div_le_one (pow_pos hq_pos 100)]
    exact hD_r
  obtain ⟨_, z, hz⟩ := prodDist_symmetric_lll_four_add_one (pilotCoordDist s hd20)
    (step1BadEvent s) (step1Supp s) (step1BadEvent_dependsOn s hd20) hprob hdeg hlll
  -- Extract all 13 deterministic Step-1 guarantees from `∀ idx, z ∉ step1BadEvent s idx`.
  refine ⟨⟨z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro v k; exact not_lt.1 (hz (.inr (.inl (v, k))))
  · intro v
    have h := hz (.inr (.inr (.inl v)))
    simp only [step1BadEvent, Set.mem_ofPred_eq, not_lt] at h
    have hf : (Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ u ∈ VremSet s (toOffer s z)) =
        Finset.univ.filter fun u : OrdV s => s.Ho.Adj v u ∧ inVrem s (toOffer s z) u := by
      ext u; simp [VremSet]
    rwa [hf]
  · intro w k
    have h := hz (.inr (.inr (.inr (.inl (w, k)))))
    simp only [step1BadEvent, Set.mem_ofPred_eq, not_lt] at h
    have hf : (Finset.univ.filter fun u : OrdV s =>
          u ∈ VremSet s (toOffer s z) ∧ ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w) =
        Finset.univ.filter fun u : OrdV s =>
          inVrem s (toOffer s z) u ∧ ∃ c ∈ colorBin p s.q k, s.targetHead u c = .inl w := by
      ext u; simp [VremSet]
    rwa [hf]
  · intro i k
    have h := hz (.inl (.inl (i, k)))
    simp only [step1BadEvent, Set.mem_ofPred_eq, not_lt] at h
    have hsub : (Finset.univ.filter fun u : OrdV s =>
        ∃ c ∈ colorBin p s.q k, fPilot s (toOffer s z) u = some c) ⊆
        Finset.univ.filter fun u : OrdV s =>
          ∃ c ∈ colorBin p s.q k, rawOffer s (toOffer s z) u = some c := by
      intro u hu
      rcases (Finset.mem_filter.1 hu).2 with ⟨c, hc, hf⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ u, c, hc, fPilot_implies_rawOffer s hf⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => s.hweight_nonneg i (.inl u)).trans h
  · intro x; exact not_lt.1 (hz (.inr (.inr (.inr (.inr (.inl x))))))
  · intro w; exact not_lt.1 (hz (.inr (.inr (.inr (.inr (.inr (.inl w)))))))
  · intro i; exact not_lt.1 (hz (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))))
  · intro v k; exact not_lt.1 (hz (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (v, k))))))))))
  · intro v c; exact not_lt.1 (hz (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (v, c))))))))))
  · intro i hcut c
    have h := hz (.inl (.inr (.inl (i, c))))
    simp only [step1BadEvent, hcut, ↓reduceIte, Set.mem_ofPred_eq, not_lt] at h
    exact small_pilot_light_of_tiny s (toOffer s z) i hcut c h
  · intro i _ c
    have h := hz (.inl (.inr (.inr (.inl (i, c)))))
    simp only [step1BadEvent, Set.mem_ofPred_eq, not_lt] at h
    have hsub : (Finset.univ.filter fun u : OrdV s => fPilot s (toOffer s z) u = some c) ⊆
        Finset.univ.filter fun u : OrdV s => rawOffer s (toOffer s z) u = some c := by
      intro u hu
      exact Finset.mem_filter.2 ⟨Finset.mem_univ u, fPilot_implies_rawOffer s (Finset.mem_filter.1 hu).2⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => s.hweight_nonneg i (.inl u)).trans h
  · intro i _
    have h := hz (.inl (.inr (.inr (.inr (.inl i)))))
    simp only [step1BadEvent, Set.mem_ofPred_eq, not_lt] at h
    have hle : (∑ u : OrdV s, ∑ v ∈ Finset.univ.filter (fun v : OrdV s =>
          v ≠ u ∧ ∃ c, fPilot s (toOffer s z) u = some c ∧ fPilot s (toOffer s z) v = some c),
          s.blockWeight i (.inl u) * s.blockWeight i (.inl v)) ≤ rawLargeProd s i (toOffer s z) := by
      unfold rawLargeProd
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ =>
        mul_nonneg (s.hweight_nonneg i (.inl u)) (s.hweight_nonneg i (.inl v))
      intro v hv
      rcases (Finset.mem_filter.1 hv).2 with ⟨hne, c, h1, h2⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ v, hne, c,
        fPilot_implies_rawOffer s h1, fPilot_implies_rawOffer s h2⟩
    exact hle.trans h
  · intro i
    have h := hz (.inl (.inr (.inr (.inr (.inr i)))))
    simp only [step1BadEvent, Set.mem_ofPred_eq, not_lt] at h
    exact (pilot_cut_sends_le_rawCutSends s i (toOffer s z)).trans h

end Step1LLLConstruction

end TCC4.M2
