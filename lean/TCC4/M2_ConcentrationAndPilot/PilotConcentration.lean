module

public import TCC4.M2_ConcentrationAndPilot.EfronStein
public import TCC4.M2_ConcentrationAndPilot.ExpJointTail
public import TCC4.M2_ConcentrationAndPilot.PilotDecorrelation

@[expose] public section

/-!
# Step-1 Pilot Concentration & Raw-Offer Tail Bounds

Proves all individual bad-event probability bounds (`≤ 1 / q^100` for `d₀ ≤ s.d`) required for
the Step-1 Symmetric LLL on `PilotSpace s`:
1. Symmetric local neighborhood operators `escNbrs`, `blockNbrs`, `retNbrs`, `sendersOf`, `hitSupp`,
   with explicit polynomial cardinality bounds (`≤ 5 q^4`), and the symmetric influence graph
   `affectedSet s ω x` (`u ∈ affectedSet s ω x ↔ x ∈ affectedSet s ω u`) proving
   `pilot_unchanged_of_notMem_affected`.
2. Local raw-offer degree bounds (`D1 ≤ (log q)^2`, `D2 ≤ (log q)^2`, `D3 ≤ 10 (log q)^2`) via
   `chernoff_upper_rpow_le`, yielding the unified Master Step-1 Efron–Stein concentration theorem
   `pilot_local_lipschitz_tail` (`m = 10`, `p = 2048`).
3. Raw-offer tails (Chernoff, `exp_joint_prefix_tail`, `exp_joint_cut_traffic_mgf`, and
   Efron–Stein on raw collision pairs `Y_raw`):
   - `probOf_bad_pilot_bin_mass_le`
   - `probOf_bad_small_pilot_light_tiny_le`
   - `probOf_bad_pilot_large_col_mass_le`
   - `probOf_bad_large_prod_le`
   - `probOf_bad_cut_traffic_le` (via the cut-edge injection lemma `sum_card_block_sends_le`)
4. Concrete Efron–Stein tails for all 8 pilot-outcome tests (`E1`..`E8`):
   `hlist_credit`, pre-stage `hdeg_credit`, pre-stage `haligned_head`, `hpilot_blank_deg`,
   `hpilot_blank_res_head`, `hpilot_blank_block`, pre-cap `htails_W`, pre-stage `htails_U`.
-/

namespace TCC4.M2

open scoped BigOperators
open TCC4 TCC4.ProbTools

section LocalSupportsAndAffected

variable {p : TCC4Params} (s : SiteSetup p)

open Classical in
/-- Escape neighborhood of an ordinary vertex `u`: `u` itself, `H_o`-neighbors, and ordinary
vertices sharing a real head with `u`. Symmetric and of size `≤ 3 q^2`. -/
noncomputable def escNbrs (u : OrdV s) : Finset (OrdV s) :=
  Finset.univ.filter fun z : OrdV s =>
    z = u ∨ s.Ho.Adj u z ∨
    ∃ c₁ c₂ : Fin (p.mainN s.q), ∃ w : Fin s.N,
      s.targetHead u c₁ = .inl w ∧ s.targetHead z c₂ = .inl w

lemma mem_escNbrs_symm {u z : OrdV s} : z ∈ escNbrs s u ↔ u ∈ escNbrs s z := by
  classical
  simp only [escNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | hadj | ⟨c₁, c₂, w, h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hadj.symm)
    · exact Or.inr (Or.inr ⟨c₂, c₁, w, h2, h1⟩)
  · rintro (rfl | hadj | ⟨c₁, c₂, w, h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hadj.symm)
    · exact Or.inr (Or.inr ⟨c₂, c₁, w, h2, h1⟩)

lemma card_escNbrs_le (u : OrdV s) : (escNbrs s u).card ≤ 3 * s.q ^ 2 := by
  classical
  let S1 : Finset (OrdV s) := {u}
  let S2 : Finset (OrdV s) := Finset.univ.filter fun z : OrdV s => s.Ho.Adj u z
  let W_u : Finset (Fin s.N) := Finset.univ.filter fun w : Fin s.N => s.G.Adj u.1 w
  let S3 : Finset (OrdV s) := W_u.biUnion fun w =>
    Finset.univ.filter fun z : OrdV s => s.G.Adj z.1 w
  have hsub : escNbrs s u ⊆ S1 ∪ S2 ∪ S3 := by
    intro z hz
    rcases (Finset.mem_filter.1 hz).2 with rfl | hadj | ⟨c₁, c₂, w, h1, h2⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_univ z, hadj⟩))
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨w, ?_, ?_⟩)
      · have hr1 : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c₁) = some w := by
          unfold SiteSetup.targetHead at h1
          cases hrh : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c₁) with
          | none => simp [hrh] at h1
          | some w' => simp [hrh] at h1; exact congrArg some h1
        exact Finset.mem_filter.2 ⟨Finset.mem_univ w, ((realHead_eq_some_iff s).1 hr1).1⟩
      · have hr2 : s.realHead z.1 (Fin.castLE (Nat.sub_le s.q _) c₂) = some w := by
          unfold SiteSetup.targetHead at h2
          cases hrh : s.realHead z.1 (Fin.castLE (Nat.sub_le s.q _) c₂) with
          | none => simp [hrh] at h2
          | some w' => simp [hrh] at h2; exact congrArg some h2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ z, ((realHead_eq_some_iff s).1 hr2).1⟩
  have hS1 : S1.card = 1 := Finset.card_singleton u
  have hS2 : S2.card ≤ s.d := card_Ho_neighbors_le s u
  have hWu : W_u.card = s.d := card_G_neighbors_eq s u.1
  have hS3 : S3.card ≤ s.d * s.d := by
    calc
      S3.card ≤ ∑ w ∈ W_u, (Finset.univ.filter fun z : OrdV s => s.G.Adj z.1 w).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ W_u, s.d := by
        refine Finset.sum_le_sum fun w _ => ?_
        have hinj : (Finset.univ.filter fun z : OrdV s => s.G.Adj z.1 w).card ≤
            (Finset.univ.filter fun v : Fin s.N => s.G.Adj w v).card := by
          refine Finset.card_le_card_of_injOn Subtype.val
            (fun z hz => Finset.mem_filter.2 ⟨Finset.mem_univ z.1, (Finset.mem_filter.1 hz).2.symm⟩)
            (fun z₁ _ z₂ _ h => Subtype.ext h)
        exact hinj.trans (le_of_eq (card_G_neighbors_eq s w))
      _ = s.d * s.d := by rw [Finset.sum_const, hWu, smul_eq_mul]
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le S1 S2
  have hq : s.d + 1 ≤ s.q := s.hq_lo
  have hq1 : 1 ≤ s.q := by omega
  have hdd : s.d * s.d ≤ s.q ^ 2 := by nlinarith
  nlinarith

open Classical in
/-- Block-weight neighborhood of `u`: ordinary vertices sharing a positive-weight block with `u`.
Symmetric and of size `≤ 2 q^3`. -/
noncomputable def blockNbrs (u : OrdV s) : Finset (OrdV s) :=
  Finset.univ.filter fun z : OrdV s =>
    ∃ i : Fin s.numBlocks, 0 < s.blockWeight i (.inl u) ∧ 0 < s.blockWeight i (.inl z)

lemma mem_blockNbrs_symm {u z : OrdV s} : z ∈ blockNbrs s u ↔ u ∈ blockNbrs s z := by
  classical
  simp only [blockNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩, fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩⟩

lemma card_blockVerts_le_two_q (i : Fin s.numBlocks) : (s.blockVerts i).card ≤ 2 * s.q := by
  have hhi := s.hblock_card_hi i
  have hε := p.ε₀_le
  have ha : TCC4Params.a = (9 : ℝ) / 10 := rfl
  rw [ha] at hhi
  have hq0 : (0 : ℝ) ≤ (s.q : ℝ) := Nat.cast_nonneg _
  have hle : ((s.blockVerts i).card : ℝ) ≤ 2 * (s.q : ℝ) := by nlinarith
  exact_mod_cast hle

lemma card_ord_adj_block_le_two_q_sq (i : Fin s.numBlocks) :
    (Finset.univ.filter fun u : OrdV s => ∃ w ∈ s.blockVerts i, s.G.Adj u.1 w).card ≤ 2 * s.q ^ 2 := by
  classical
  have hsub : (Finset.univ.filter fun u : OrdV s => ∃ w ∈ s.blockVerts i, s.G.Adj u.1 w) ⊆
      (s.blockVerts i).biUnion fun w => Finset.univ.filter fun u : OrdV s => s.G.Adj u.1 w := by
    intro z hz
    rcases (Finset.mem_filter.1 hz).2 with ⟨w, hw, hadj⟩
    exact Finset.mem_biUnion.2 ⟨w, hw, Finset.mem_filter.2 ⟨Finset.mem_univ z, hadj⟩⟩
  have hle : (Finset.univ.filter fun u : OrdV s => ∃ w ∈ s.blockVerts i, s.G.Adj u.1 w).card ≤
      (s.blockVerts i).card * s.d := by
    calc
      _ ≤ ∑ w ∈ s.blockVerts i, (Finset.univ.filter fun u : OrdV s => s.G.Adj u.1 w).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ s.blockVerts i, s.d := by
        refine Finset.sum_le_sum fun w _ => ?_
        have hinj : (Finset.univ.filter fun u : OrdV s => s.G.Adj u.1 w).card ≤
            (Finset.univ.filter fun v : Fin s.N => s.G.Adj w v).card :=
          Finset.card_le_card_of_injOn Subtype.val
            (fun z hz => Finset.mem_filter.2 ⟨Finset.mem_univ z.1, (Finset.mem_filter.1 hz).2.symm⟩)
            (fun z₁ _ z₂ _ h => Subtype.ext h)
        exact hinj.trans (le_of_eq (card_G_neighbors_eq s w))
      _ = (s.blockVerts i).card * s.d := by rw [Finset.sum_const, smul_eq_mul]
  have hbc := card_blockVerts_le_two_q s i
  have hq := s.hq_lo
  nlinarith

lemma card_ord_pos_blockWeight_le_two_q_sq (i : Fin s.numBlocks) :
    (Finset.univ.filter fun z : OrdV s => 0 < s.blockWeight i (.inl z)).card ≤ 2 * s.q ^ 2 := by
  classical
  have hsub : (Finset.univ.filter fun z : OrdV s => 0 < s.blockWeight i (.inl z)) ⊆
      Finset.univ.filter fun u : OrdV s => ∃ w ∈ s.blockVerts i, s.G.Adj u.1 w := by
    intro z hz
    rcases s.hweight_support i (.inl z) (Finset.mem_filter.1 hz).2 with ⟨v, hv, w, hw, hadj⟩
    have hvz : v = z.1 := Finset.mem_singleton.1 hv
    exact Finset.mem_filter.2 ⟨Finset.mem_univ z, w, hw, hvz ▸ hadj⟩
  exact (Finset.card_le_card hsub).trans (card_ord_adj_block_le_two_q_sq s i)

lemma card_blockNbrs_le (u : OrdV s) : (blockNbrs s u).card ≤ 2 * s.q ^ 3 := by
  classical
  let Bu : Finset (Fin s.numBlocks) :=
    Finset.univ.filter fun i => 0 < s.blockWeight i (.inl u)
  let Vi : Fin s.numBlocks → Finset (OrdV s) := fun i =>
    Finset.univ.filter fun z : OrdV s => 0 < s.blockWeight i (.inl z)
  have hsub : blockNbrs s u ⊆ Bu.biUnion Vi := by
    intro z hz
    rcases (Finset.mem_filter.1 hz).2 with ⟨i, h1, h2⟩
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, h1⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ z, h2⟩⟩
  have hBu : Bu.card ≤ s.d := card_blocks_pos_blockWeight_le s u
  calc
    (blockNbrs s u).card ≤ ∑ i ∈ Bu, (Vi i).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Bu, 2 * s.q ^ 2 := Finset.sum_le_sum fun i _ => card_ord_pos_blockWeight_le_two_q_sq s i
    _ = Bu.card * (2 * s.q ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ s.d * (2 * s.q ^ 2) := Nat.mul_le_mul_right _ hBu
    _ ≤ s.q * (2 * s.q ^ 2) := Nat.mul_le_mul_right _ (by have := s.hq_lo; omega)
    _ = 2 * s.q ^ 3 := by ring

open Classical in
/-- Full retention neighborhood of `u`: `escNbrs s u ∪ blockNbrs s u`. Symmetric, size `≤ 5 q^3`. -/
noncomputable def retNbrs (u : OrdV s) : Finset (OrdV s) :=
  escNbrs s u ∪ blockNbrs s u

lemma mem_retNbrs_symm {u z : OrdV s} : z ∈ retNbrs s u ↔ u ∈ retNbrs s z := by
  classical
  simp only [retNbrs, Finset.mem_union, mem_escNbrs_symm, mem_blockNbrs_symm]

lemma self_mem_retNbrs (u : OrdV s) : u ∈ retNbrs s u := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ u, Or.inl rfl⟩)

lemma card_retNbrs_le (u : OrdV s) : (retNbrs s u).card ≤ 5 * s.q ^ 3 := by
  have h1 := Finset.card_union_le (escNbrs s u) (blockNbrs s u)
  have h2 := card_escNbrs_le s u
  have h3 := card_blockNbrs_le s u
  have hq1 : 1 ≤ s.q := by have := s.hq_lo; omega
  have hq23 : s.q ^ 2 ≤ s.q ^ 3 := by nlinarith
  unfold retNbrs
  nlinarith

lemma preRetains_eventDependsOn_escNbrs (u : OrdV s) (c : Fin (p.mainN s.q)) :
    EventDependsOn {ω : OfferSpace s | preRetains s u c ω} (escNbrs s u) := by
  classical
  intro ω₁ ω₂ hEq
  have hu : u ∈ escNbrs s u := Finset.mem_filter.2 ⟨Finset.mem_univ u, Or.inl rfl⟩
  simp only [Set.mem_ofPred_eq, preRetains, escapes, hEq u hu]
  refine and_congr_right fun _ => forall₂_congr fun z _ => forall₂_congr fun c' hc' => ?_
  have hz : z ∈ escNbrs s u := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ z, ?_⟩
    rcases (Finset.mem_filter.1 hc').2 with ⟨hadj, _⟩ | ⟨w, huw, hzw⟩
    · exact Or.inr (Or.inl hadj)
    · exact Or.inr (Or.inr ⟨c, c', w, huw, hzw⟩)
  simp [rawOffer, hEq z hz]

lemma inVrem_eventDependsOn_escNbrs (u : OrdV s) :
    EventDependsOn {ω : OfferSpace s | inVrem s ω u} (escNbrs s u) := by
  classical
  intro ω₁ ω₂ hEq
  simp only [Set.mem_ofPred_eq, inVrem]
  exact forall_congr' fun c => not_congr (preRetains_eventDependsOn_escNbrs s u c ω₁ ω₂ hEq)

lemma retains_eventDependsOn_retNbrs (hd : 20 ≤ s.d) (u : OrdV s) (c : Fin (p.mainN s.q)) :
    EventDependsOn {ω : OfferSpace s | retains s u c ω} (retNbrs s u) := by
  classical
  have hq3 : 3 ≤ s.q := by have := s.hq_lo; omega
  have htin : 0 < tinyThresh s := tinyThresh_pos s hq3
  intro ω₁ ω₂ hEq
  have hpre := preRetains_eventDependsOn_escNbrs s u c ω₁ ω₂
    (fun z hz => hEq z (Finset.mem_union_left _ hz))
  simp only [Set.mem_ofPred_eq, retains] at hpre ⊢
  refine and_congr hpre ?_
  refine forall₂_congr fun i _ => not_congr (and_congr_right fun hiu => ?_)
  have hfilt :
      (Finset.univ.filter fun v : OrdV s =>
        isNontinyLight s i v ∧ precedes s i v u ∧ rawOffer s ω₁ v = some c) =
      (Finset.univ.filter fun v : OrdV s =>
        isNontinyLight s i v ∧ precedes s i v u ∧ rawOffer s ω₂ v = some c) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun hiv => and_congr_right fun _ => ?_
    have hv : v ∈ retNbrs s u := Finset.mem_union_right _
      (Finset.mem_filter.2 ⟨Finset.mem_univ v, i, lt_of_lt_of_le htin hiu.1,
        lt_of_lt_of_le htin hiv.1⟩)
    simp [rawOffer, hEq v hv]
  rw [hfilt]

lemma fPilot_dependsOn_retNbrs (hd : 20 ≤ s.d) (u : OrdV s) {ω₁ ω₂ : OfferSpace s}
    (hEq : ∀ z ∈ retNbrs s u, ω₁ z = ω₂ z) :
    fPilot s ω₁ u = fPilot s ω₂ u := by
  classical
  cases h1 : fPilot s ω₁ u with
  | none =>
    cases h2 : fPilot s ω₂ u with
    | none => rfl
    | some c =>
      have hr2 := (fPilot_eq_some_iff s ω₂ u c).1 h2
      have hr1 := (retains_eventDependsOn_retNbrs s hd u c ω₁ ω₂ hEq).2 hr2
      have h1' := (fPilot_eq_some_iff s ω₁ u c).2 hr1
      rw [h1] at h1'; exact absurd h1' (by simp)
  | some c =>
    have hr1 := (fPilot_eq_some_iff s ω₁ u c).1 h1
    have hr2 := (retains_eventDependsOn_retNbrs s hd u c ω₁ ω₂ hEq).1 hr1
    exact ((fPilot_eq_some_iff s ω₂ u c).2 hr2).symm

open Classical in
/-- Ordinary vertices that can send to real head `w` on some main color. Size `≤ d ≤ q`. -/
noncomputable def sendersOf (w : Fin s.N) : Finset (OrdV s) :=
  Finset.univ.filter fun u : OrdV s => ∃ c : Fin (p.mainN s.q), s.targetHead u c = .inl w

lemma card_sendersOf_le (w : Fin s.N) : (sendersOf s w).card ≤ s.d := by
  classical
  have hinj : (sendersOf s w).card ≤ (Finset.univ.filter fun v : Fin s.N => s.G.Adj w v).card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun u hu => ?_) (fun u₁ _ u₂ _ h => Subtype.ext h)
    rcases (Finset.mem_filter.1 hu).2 with ⟨c, hc⟩
    have hr : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c) = some w := by
      unfold SiteSetup.targetHead at hc
      cases hrh : s.realHead u.1 (Fin.castLE (Nat.sub_le s.q _) c) with
      | none => simp [hrh] at hc
      | some w' => simp [hrh] at hc; exact congrArg some hc
    exact Finset.mem_filter.2 ⟨Finset.mem_univ u.1, ((realHead_eq_some_iff s).1 hr).1.symm⟩
  exact hinj.trans (le_of_eq (card_G_neighbors_eq s w))

open Classical in
/-- Ordinary-vertex support of `realHit s · w`: `(sendersOf s w).biUnion (retNbrs s)`. Size `≤ 5 q^4`. -/
noncomputable def hitSupp (w : Fin s.N) : Finset (OrdV s) :=
  (sendersOf s w).biUnion (retNbrs s)

lemma card_hitSupp_le (w : Fin s.N) : (hitSupp s w).card ≤ 5 * s.q ^ 4 := by
  calc
    (hitSupp s w).card ≤ ∑ u ∈ sendersOf s w, (retNbrs s u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ sendersOf s w, 5 * s.q ^ 3 := Finset.sum_le_sum fun u _ => card_retNbrs_le s u
    _ = (sendersOf s w).card * (5 * s.q ^ 3) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ s.d * (5 * s.q ^ 3) := Nat.mul_le_mul_right _ (card_sendersOf_le s w)
    _ ≤ s.q * (5 * s.q ^ 3) := Nat.mul_le_mul_right _ (by have := s.hq_lo; omega)
    _ = 5 * s.q ^ 4 := by ring

lemma realHit_eventDependsOn_hitSupp (hd : 20 ≤ s.d) (w : Fin s.N) :
    EventDependsOn {ω : OfferSpace s | realHit s ω w} (hitSupp s w) := by
  classical
  intro ω₁ ω₂ hEq
  simp only [Set.mem_ofPred_eq, realHit]
  refine exists_congr fun u => exists_congr fun c => ?_
  by_cases ht : s.targetHead u c = .inl w
  · have hu : u ∈ sendersOf s w := Finset.mem_filter.2 ⟨Finset.mem_univ u, c, ht⟩
    have hf : fPilot s ω₁ u = fPilot s ω₂ u := fPilot_dependsOn_retNbrs s hd u fun z hz =>
      hEq z (Finset.mem_biUnion.2 ⟨u, hu, hz⟩)
    simp [ht, hf]
  · simp [ht]

open Classical in
/-- Symmetric influence set `affectedSet s ω x`: ordinary vertices `u` whose pilot retention can
change when resetting `x` to `none` in `ω`. Satisfies `u ∈ affectedSet s ω x ↔ x ∈ affectedSet s ω u`. -/
noncomputable def affectedSet (ω : OfferSpace s) (x : OrdV s) : Finset (OrdV s) :=
  match rawOffer s ω x with
  | none => ∅
  | some c_x =>
    Finset.univ.filter fun u : OrdV s =>
      u = x ∨
      (s.Ho.Adj x u ∧ rawOffer s ω u = some c_x) ∨
      (∃ w : Fin s.N, s.targetHead x c_x = .inl w ∧
        ∃ c_u : Fin (p.mainN s.q), rawOffer s ω u = some c_u ∧ s.targetHead u c_u = .inl w) ∨
      (rawOffer s ω u = some c_x ∧
        ∃ i : Fin s.numBlocks, s.cutRatio i < TCC4Params.κ ∧
          isNontinyLight s i x ∧ isNontinyLight s i u)

lemma mem_affectedSet_symm (ω : OfferSpace s) (x u : OrdV s) :
    u ∈ affectedSet s ω x ↔ x ∈ affectedSet s ω u := by
  classical
  unfold affectedSet
  cases hx : rawOffer s ω x with
  | none =>
    simp only [Finset.notMem_empty, false_iff]
    cases hu : rawOffer s ω u with
    | none => simp
    | some c_u =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      refine ⟨fun h => by subst h; rw [hx] at hu; simp at hu,
        ⟨fun h => by rw [hx] at h; simp at h,
         fun ⟨_, _, c', hc', _⟩ => by rw [hx] at hc'; simp at hc',
         fun h => by rw [hx] at h; simp at h⟩⟩
  | some c_x =>
    cases hu : rawOffer s ω u with
    | none =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_or]
      refine ⟨fun h => by subst h; rw [hx] at hu; simp at hu,
        ⟨fun h => by rw [hu] at h; simp at h,
         fun ⟨_, _, c', hc', _⟩ => by rw [hu] at hc'; simp at hc',
         fun h => by rw [hu] at h; simp at h⟩⟩
    | some c_u =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx, hu, Option.some.injEq]
      constructor
      · rintro (rfl | ⟨hadj, rfl⟩ | ⟨w, hxw, c', rfl, huw⟩ | ⟨rfl, i, hcut, hix, hiu⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hadj.symm, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨w, huw, c_x, rfl, hxw⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, i, hcut, hiu, hix⟩))
      · rintro (rfl | ⟨hadj, rfl⟩ | ⟨w, huw, c', rfl, hxw⟩ | ⟨rfl, i, hcut, hiu, hix⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hadj.symm, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨w, hxw, c_u, rfl, huw⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, i, hcut, hix, hiu⟩))

/-- Core deterministic locality lemma: resetting `x` to `none` leaves every `u ∉ affectedSet s ω x`
completely unchanged in `preRetains`, `retains`, `fPilot`, and `inVrem`. -/
lemma pilot_unchanged_of_notMem_affected {ω : OfferSpace s} {x u : OrdV s}
    (hnot : u ∉ affectedSet s ω x) :
    (∀ c, preRetains s u c (Function.update ω x none) ↔ preRetains s u c ω) ∧
    (∀ c, retains s u c (Function.update ω x none) ↔ retains s u c ω) ∧
    (fPilot s (Function.update ω x none) u = fPilot s ω u) ∧
    (inVrem s (Function.update ω x none) u ↔ inVrem s ω u) := by
  classical
  cases hx : rawOffer s ω x with
  | none =>
    have hxnone : ω x = none := by
      cases hω : ω x with
      | none => rfl
      | some cb => simp [rawOffer, hω] at hx
    have hupd : Function.update ω x none = ω := by
      funext z
      by_cases hzx : z = x
      · subst z; simp [hxnone]
      · simp [hzx]
    rw [hupd]
    exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, rfl, Iff.rfl⟩
  | some c_x =>
    unfold affectedSet at hnot
    rw [hx] at hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hnot
    rcases hnot with ⟨hux, hho, hhead, hpref⟩
    have hupd_u : Function.update ω x none u = ω u := Function.update_of_ne hux none ω
    have hpre_iff : ∀ c, preRetains s u c (Function.update ω x none) ↔ preRetains s u c ω := by
      intro c
      unfold preRetains
      rw [hupd_u]
      refine and_congr_right fun hu_eq => ?_
      have hraw_u : rawOffer s ω u = some c := by simp [rawOffer, hu_eq]
      refine forall₂_congr fun z hzu => forall₂_congr fun c' hc' => ?_
      by_cases hzx : z = x
      · subst z
        have hnone_ne : rawOffer s (Function.update ω x none) x ≠ some c' := by
          simp [rawOffer]
        have horig_ne : rawOffer s ω x ≠ some c' := by
          rw [hx]
          intro hEq
          have hcc' : c_x = c' := Option.some.inj hEq
          subst c'
          rcases (Finset.mem_filter.1 hc').2 with ⟨hadj, rfl⟩ | ⟨w, huw, hxw⟩
          · exact hho ⟨hadj.symm, hraw_u⟩
          · exact hhead ⟨w, hxw, c, hraw_u, huw⟩
        simp [hnone_ne, horig_ne]
      · simp [rawOffer, Function.update_of_ne hzx]
    have hret_iff : ∀ c, retains s u c (Function.update ω x none) ↔ retains s u c ω := by
      intro c
      unfold retains
      rw [hpre_iff c]
      refine and_congr_right fun hpre => ?_
      have hraw_u : rawOffer s ω u = some c := by simp [rawOffer, hpre.1]
      unfold prefixOK prefixFailAt
      refine forall₂_congr fun i hcut => not_congr (and_congr_right fun hiu => ?_)
      have hfilt :
          (Finset.univ.filter fun v : OrdV s =>
            isNontinyLight s i v ∧ precedes s i v u ∧ rawOffer s (Function.update ω x none) v = some c) =
          (Finset.univ.filter fun v : OrdV s =>
            isNontinyLight s i v ∧ precedes s i v u ∧ rawOffer s ω v = some c) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun hiv => and_congr_right fun _ => ?_
        by_cases hvx : v = x
        · subst v
          have h1 : (rawOffer s (Function.update ω x none) x = some c) ↔ False := by simp [rawOffer]
          have h2 : (rawOffer s ω x = some c) ↔ False := by
            rw [hx, Option.some.injEq, iff_false]
            intro hEq
            subst c
            exact hpref ⟨hraw_u, i, hcut, hiv, hiu⟩
          rw [h1, h2]
        · simp [rawOffer, Function.update_of_ne hvx]
      rw [hfilt]
    have hf_eq : fPilot s (Function.update ω x none) u = fPilot s ω u := by
      cases h1 : fPilot s (Function.update ω x none) u with
      | none =>
        cases h2 : fPilot s ω u with
        | none => rfl
        | some c =>
          have hr1 := (hret_iff c).2 ((fPilot_eq_some_iff s ω u c).1 h2)
          have h1' := (fPilot_eq_some_iff s (Function.update ω x none) u c).2 hr1
          rw [h1] at h1'; exact absurd h1' (by simp)
      | some c =>
        have hr2 := (hret_iff c).1 ((fPilot_eq_some_iff s (Function.update ω x none) u c).1 h1)
        exact ((fPilot_eq_some_iff s ω u c).2 hr2).symm
    have hV_iff : inVrem s (Function.update ω x none) u ↔ inVrem s ω u := by
      unfold inVrem
      exact forall_congr' fun c => not_congr (hpre_iff c)
    exact ⟨hpre_iff, hret_iff, hf_eq, hV_iff⟩

/-- If `realHit s · w` changes when resetting `x` to `none`, then some `u ∈ affectedSet s ω x`
satisfies `∃ c_u, rawOffer s ω u = some c_u ∧ s.targetHead u c_u = .inl w`. -/
lemma exists_affected_raw_sender_of_realHit_change {ω : OfferSpace s} {x : OrdV s} {w : Fin s.N}
    (hne : realHit s (Function.update ω x none) w ≠ realHit s ω w) :
    ∃ u ∈ affectedSet s ω x, ∃ c_u : Fin (p.mainN s.q),
      rawOffer s ω u = some c_u ∧ s.targetHead u c_u = .inl w := by
  classical
  have h1 : (realHit s (Function.update ω x none) w ∧ ¬ realHit s ω w) ∨
      (realHit s ω w ∧ ¬ realHit s (Function.update ω x none) w) := by
    by_cases ha : realHit s (Function.update ω x none) w <;> by_cases hb : realHit s ω w
    · exact absurd (propext ⟨fun _ => hb, fun _ => ha⟩) hne
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩
    · exact absurd (propext ⟨fun h => absurd h ha, fun h => absurd h hb⟩) hne
  rcases h1 with ⟨⟨u, c_u, hf', htw⟩, hnot⟩ | ⟨⟨u, c_u, hf, htw⟩, hnot⟩
  · have hux : u ≠ x := by
      intro hEq; subst hEq
      have hr := (fPilot_eq_some_iff s (Function.update ω u none) u c_u).1 hf'
      have hnone := hr.1.1
      simp at hnone
    have haff : u ∈ affectedSet s ω x := by
      by_contra hna
      have heq := (pilot_unchanged_of_notMem_affected s hna).2.2.1
      rw [heq] at hf'
      exact hnot ⟨u, c_u, hf', htw⟩
    have hraw' := fPilot_implies_rawOffer s hf'
    have hraw : rawOffer s ω u = some c_u := by simpa [rawOffer, Function.update_of_ne hux] using hraw'
    exact ⟨u, haff, c_u, hraw, htw⟩
  · have haff : u ∈ affectedSet s ω x := by
      by_contra hna
      have heq := (pilot_unchanged_of_notMem_affected s hna).2.2.1
      exact hnot ⟨u, c_u, heq.trans hf, htw⟩
    exact ⟨u, haff, c_u, fPilot_implies_rawOffer s hf, htw⟩

end LocalSupportsAndAffected

section RawOfferDegreeAndEfronStein

variable {p : TCC4Params} (s : SiteSetup p)

open Classical in
/-- Raw-offer degree `D1`: number of `H_o`-neighbors of `x` making raw offer `c`. -/
noncomputable def rawDegHo (ω : OfferSpace s) (x : OrdV s) (c : Fin (p.mainN s.q)) : ℕ :=
  (Finset.univ.filter fun u : OrdV s => s.Ho.Adj x u ∧ rawOffer s ω u = some c).card

open Classical in
/-- Raw-offer degree `D2`: number of ordinary vertices sending a raw offer to real head `w`. -/
noncomputable def rawDegHead (ω : OfferSpace s) (w : Fin s.N) : ℕ :=
  (Finset.univ.filter fun u : OrdV s =>
    ∃ c : Fin (p.mainN s.q), rawOffer s ω u = some c ∧ s.targetHead u c = .inl w).card

open Classical in
/-- Raw-offer degree `D3`: number of nontiny light vertices in block `i` making raw offer `c`. -/
noncomputable def rawDegNontiny (ω : OfferSpace s) (i : Fin s.numBlocks) (c : Fin (p.mainN s.q)) : ℕ :=
  (Finset.univ.filter fun u : OrdV s => isNontinyLight s i u ∧ rawOffer s ω u = some c).card

/-- Helper: `MutuallyIndepVars` for single-coordinate indicators on `offerDist`. -/
lemma offerDist_mutuallyIndep_coords (hd : 20 ≤ s.d) (S : Finset (OrdV s))
    (f : OrdV s → Option (Fin (p.mainN s.q) × Bool) → ℝ) :
    MutuallyIndepVars (offerDist s hd) S (fun u ω => f u (ω u)) := by
  unfold offerDist
  exact MutuallyIndepVars.of_coords (vertexOfferDist s hd) S f

/-- Elementary helper: `1 ≤ Real.log q` whenever `3 ≤ q`. -/
lemma one_le_log_of_three_le {q : ℕ} (hq : 3 ≤ q) : 1 ≤ Real.log (q : ℝ) := by
  have h3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have he : Real.exp 1 ≤ (q : ℝ) := le_trans Real.exp_one_lt_d9.le (by linarith)
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (q : ℝ) := Real.log_le_log (Real.exp_pos 1) he

/-- Chernoff tail for `rawDegHo`: `Pr(rawDegHo x c ≥ (log q)^2) ≤ (1/2)^((log q)^2)` for `d ≥ 20`. -/
lemma probOf_rawDegHo_ge_le (hd : 20 ≤ s.d) (x : OrdV s) (c : Fin (p.mainN s.q)) :
    (offerDist s hd).probOf {ω | (Real.log (s.q : ℝ)) ^ 2 ≤ (rawDegHo s ω x c : ℝ)} ≤
      (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) := by
  classical
  have hq3 : 3 ≤ s.q := by have := s.hq_lo; omega
  have hlog1 : 1 ≤ Real.log (s.q : ℝ) := one_le_log_of_three_le hq3
  have hlog2_pos : 0 < (Real.log (s.q : ℝ)) ^ 2 := by positivity
  let S : Finset (OrdV s) := Finset.univ.filter fun u : OrdV s => s.Ho.Adj x u
  let X : OrdV s → OfferSpace s → ℝ := fun u ω => if rawOffer s ω u = some c then 1 else 0
  have hind : MutuallyIndepVars (offerDist s hd) S X :=
    offerDist_mutuallyIndep_coords s hd S (fun _ a => if Option.map Prod.fst a = some c then 1 else 0)
  have hsum_eq : ∀ ω, (rawDegHo s ω x c : ℝ) = ∑ u ∈ S, X u ω := by
    intro ω
    unfold rawDegHo
    have hfilt : (Finset.univ.filter fun u : OrdV s => s.Ho.Adj x u ∧ rawOffer s ω u = some c) =
        S.filter fun u => rawOffer s ω u = some c := by ext u; simp [S]
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ => by dsimp [X]; split_ifs <;> simp
  have hmean : ∑ u ∈ S, (offerDist s hd).expect (X u) ≤ 2 * TCC4Params.γ := by
    have hterm : ∀ u ∈ S, (offerDist s hd).expect (X u) = TCC4Params.γ / (p.mainN s.q : ℝ) := by
      intro u _
      have hfun : X u = FinDist.ind {ω | rawOffer s ω u = some c} := by
        funext ω; dsimp [X]; by_cases h : rawOffer s ω u = some c <;> simp [FinDist.ind, h]
      rw [hfun, FinDist.expect_ind, offerDist_probOf_rawOffer_eq s hd u c]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hS : (S.card : ℝ) ≤ (s.d : ℝ) := by exact_mod_cast card_Ho_neighbors_le s x
    have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) :=
      Nat.cast_pos.2 (mainN_pos_of_pos p (by have := s.hq_lo; omega))
    have hdn : (s.d : ℝ) / (p.mainN s.q : ℝ) ≤ 2 :=
      (d_div_mainN_le_Dstar p s.hq_lo).trans (Dstar_lt_two p).le
    calc
      (S.card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)) ≤
          (s.d : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)) :=
        mul_le_mul_of_nonneg_right hS (div_nonneg γ_pos.le hn_pos.le)
      _ = ((s.d : ℝ) / (p.mainN s.q : ℝ)) * TCC4Params.γ := by ring
      _ ≤ 2 * TCC4Params.γ := mul_le_mul_of_nonneg_right hdn γ_pos.le
  have hev : {ω | (Real.log (s.q : ℝ)) ^ 2 ≤ (rawDegHo s ω x c : ℝ)} =
      {ω | (Real.log (s.q : ℝ)) ^ 2 ≤ ∑ u ∈ S, X u ω} := by
    ext ω; simp [hsum_eq ω]
  rw [hev]
  have hch := chernoff_upper_rpow_le (offerDist s hd) S hind
    (fun u _ ω => by dsimp [X]; split_ifs <;> norm_num)
    (fun u _ ω => by dsimp [X]; split_ifs <;> norm_num)
    hmean (by have := γ_pos; positivity) hlog2_pos
  refine hch.trans (Real.rpow_le_rpow (by have := γ_pos; positivity) ?_ hlog2_pos.le)
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog2_ge1 : 1 ≤ (Real.log (s.q : ℝ)) ^ 2 := one_le_pow₀ hlog1
  rw [div_le_iff₀ hlog2_pos, γ_eq]
  nlinarith

/-- Chernoff tail for `rawDegHead`: `Pr(rawDegHead w ≥ (log q)^2) ≤ (1/2)^((log q)^2)`. -/
lemma probOf_rawDegHead_ge_le (hd : 20 ≤ s.d) (w : Fin s.N) :
    (offerDist s hd).probOf {ω | (Real.log (s.q : ℝ)) ^ 2 ≤ (rawDegHead s ω w : ℝ)} ≤
      (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) := by
  classical
  have hq3 : 3 ≤ s.q := by have := s.hq_lo; omega
  have hlog1 : 1 ≤ Real.log (s.q : ℝ) := one_le_log_of_three_le hq3
  have hlog2_pos : 0 < (Real.log (s.q : ℝ)) ^ 2 := by positivity
  let S := sendersOf s w
  let X : OrdV s → OfferSpace s → ℝ := fun u ω =>
    if ∃ c : Fin (p.mainN s.q), rawOffer s ω u = some c ∧ s.targetHead u c = .inl w then 1 else 0
  have hind : MutuallyIndepVars (offerDist s hd) S X :=
    offerDist_mutuallyIndep_coords s hd S (fun u a =>
      if ∃ c : Fin (p.mainN s.q), Option.map Prod.fst a = some c ∧ s.targetHead u c = .inl w then 1 else 0)
  have hsum_eq : ∀ ω, (rawDegHead s ω w : ℝ) = ∑ u ∈ S, X u ω := by
    intro ω
    unfold rawDegHead
    have hfilt : (Finset.univ.filter fun u : OrdV s =>
        ∃ c : Fin (p.mainN s.q), rawOffer s ω u = some c ∧ s.targetHead u c = .inl w) =
        S.filter fun u => ∃ c : Fin (p.mainN s.q), rawOffer s ω u = some c ∧ s.targetHead u c = .inl w := by
      ext u; simp only [S, sendersOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨c, h1, h2⟩ => ⟨⟨c, h2⟩, c, h1, h2⟩, fun ⟨_, h⟩ => h⟩
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ => by dsimp [X]; split_ifs <;> simp
  have hmean : ∑ u ∈ S, (offerDist s hd).expect (X u) ≤ 2 * TCC4Params.γ := by
    have hterm : ∀ u ∈ S, (offerDist s hd).expect (X u) ≤ TCC4Params.γ / (p.mainN s.q : ℝ) := by
      intro u hu
      rcases (Finset.mem_filter.1 hu).2 with ⟨c₀, hc₀⟩
      have hfun : X u = FinDist.ind {ω | rawOffer s ω u = some c₀} := by
        funext ω; dsimp [X]
        have hiff : (∃ c, rawOffer s ω u = some c ∧ s.targetHead u c = .inl w) ↔ rawOffer s ω u = some c₀ := by
          constructor
          · rintro ⟨c, hraw, ht⟩
            have hcEq : c = c₀ := targetHead_injective_color s u (ht.trans hc₀.symm)
            exact hcEq ▸ hraw
          · intro hraw; exact ⟨c₀, hraw, hc₀⟩
        simp only [FinDist.ind, Set.mem_ofPred_eq, hiff]
        by_cases h : rawOffer s ω u = some c₀ <;> simp only [h, ↓reduceIte]
      rw [hfun, FinDist.expect_ind, offerDist_probOf_rawOffer_eq s hd u c₀]
    have hS : (S.card : ℝ) ≤ (s.d : ℝ) := by exact_mod_cast card_sendersOf_le s w
    have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) :=
      Nat.cast_pos.2 (mainN_pos_of_pos p (by have := s.hq_lo; omega))
    have hdn : (s.d : ℝ) / (p.mainN s.q : ℝ) ≤ 2 :=
      (d_div_mainN_le_Dstar p s.hq_lo).trans (Dstar_lt_two p).le
    calc
      ∑ u ∈ S, (offerDist s hd).expect (X u) ≤ ∑ _u ∈ S, (TCC4Params.γ / (p.mainN s.q : ℝ)) :=
        Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (s.d : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)) :=
        mul_le_mul_of_nonneg_right hS (div_nonneg γ_pos.le hn_pos.le)
      _ = ((s.d : ℝ) / (p.mainN s.q : ℝ)) * TCC4Params.γ := by ring
      _ ≤ 2 * TCC4Params.γ := mul_le_mul_of_nonneg_right hdn γ_pos.le
  have hev : {ω | (Real.log (s.q : ℝ)) ^ 2 ≤ (rawDegHead s ω w : ℝ)} =
      {ω | (Real.log (s.q : ℝ)) ^ 2 ≤ ∑ u ∈ S, X u ω} := by
    ext ω; simp [hsum_eq ω]
  rw [hev]
  have hch := chernoff_upper_rpow_le (offerDist s hd) S hind
    (fun u _ ω => by dsimp [X]; split_ifs <;> norm_num)
    (fun u _ ω => by dsimp [X]; split_ifs <;> norm_num)
    hmean (by have := γ_pos; positivity) hlog2_pos
  refine hch.trans (Real.rpow_le_rpow (by have := γ_pos; positivity) ?_ hlog2_pos.le)
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog2_ge1 : 1 ≤ (Real.log (s.q : ℝ)) ^ 2 := one_le_pow₀ hlog1
  rw [div_le_iff₀ hlog2_pos, γ_eq]
  nlinarith

/-- Chernoff tail for `rawDegNontiny`:
`Pr(rawDegNontiny i c ≥ 10 * (log q)^2) ≤ (1/2)^((log q)^2)`. -/
lemma probOf_rawDegNontiny_ge_le (hd : 20 ≤ s.d) (i : Fin s.numBlocks) (c : Fin (p.mainN s.q)) :
    (offerDist s hd).probOf {ω | 10 * (Real.log (s.q : ℝ)) ^ 2 ≤ (rawDegNontiny s ω i c : ℝ)} ≤
      (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) := by
  classical
  have hq3 : 3 ≤ s.q := by have := s.hq_lo; omega
  have htin : 0 < tinyThresh s := tinyThresh_pos s hq3
  have hlog1 : 1 ≤ Real.log (s.q : ℝ) := one_le_log_of_three_le hq3
  have hlog2_pos : 0 < (Real.log (s.q : ℝ)) ^ 2 := by positivity
  let S : Finset (OrdV s) := Finset.univ.filter fun u : OrdV s => isNontinyLight s i u
  let X : OrdV s → OfferSpace s → ℝ := fun u ω => if rawOffer s ω u = some c then 1 else 0
  have hind : MutuallyIndepVars (offerDist s hd) S X :=
    offerDist_mutuallyIndep_coords s hd S (fun _ a => if Option.map Prod.fst a = some c then 1 else 0)
  have hsum_eq : ∀ ω, (rawDegNontiny s ω i c : ℝ) = ∑ u ∈ S, X u ω := by
    intro ω
    unfold rawDegNontiny
    have hfilt : (Finset.univ.filter fun u : OrdV s => isNontinyLight s i u ∧ rawOffer s ω u = some c) =
        S.filter fun u => rawOffer s ω u = some c := by ext u; simp [S]
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ => by dsimp [X]; split_ifs <;> simp
  have hS_card : (S.card : ℝ) ≤ (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 := by
    have hsub : S ⊆ Finset.univ.filter fun u : OrdV s => tinyThresh s ≤ s.blockWeight i (.inl u) :=
      fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ u, (Finset.mem_filter.1 hu).2.1⟩
    have h1 : (S.card : ℝ) ≤ s.cutRatio i * (s.q : ℝ) / tinyThresh s :=
      (by exact_mod_cast Finset.card_le_card hsub : (S.card : ℝ) ≤ _).trans
        (card_ord_weight_ge_le s i htin)
    have hinv : s.cutRatio i * (s.q : ℝ) / tinyThresh s =
        s.cutRatio i * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 := by unfold tinyThresh; rw [div_inv_eq_mul]
    rw [hinv] at h1
    have hcut1 : s.cutRatio i ≤ 1 := (s.hcut_le i).trans (K_lt_one p).le
    have h2 : s.cutRatio i * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 ≤
        1 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcut1 (Nat.cast_nonneg _)) (sq_nonneg _)
    linarith
  have hmean : ∑ u ∈ S, (offerDist s hd).expect (X u) ≤ 2 * TCC4Params.γ * (Real.log (s.q : ℝ)) ^ 2 := by
    have hterm : ∀ u ∈ S, (offerDist s hd).expect (X u) = TCC4Params.γ / (p.mainN s.q : ℝ) := by
      intro u _
      have hfun : X u = FinDist.ind {ω | rawOffer s ω u = some c} := by
        funext ω; dsimp [X]; by_cases h : rawOffer s ω u = some c <;> simp [FinDist.ind, h]
      rw [hfun, FinDist.expect_ind, offerDist_probOf_rawOffer_eq s hd u c]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hn_pos : (0 : ℝ) < (p.mainN s.q : ℝ) :=
      Nat.cast_pos.2 (mainN_pos_of_pos p (by have := s.hq_lo; omega))
    have hqn : (s.q : ℝ) / (p.mainN s.q : ℝ) ≤ 2 :=
      (q_div_mainN_le_Dstar p (by omega)).trans (Dstar_lt_two p).le
    calc
      (S.card : ℝ) * (TCC4Params.γ / (p.mainN s.q : ℝ)) ≤
          ((s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2) * (TCC4Params.γ / (p.mainN s.q : ℝ)) :=
        mul_le_mul_of_nonneg_right hS_card (div_nonneg γ_pos.le hn_pos.le)
      _ = ((s.q : ℝ) / (p.mainN s.q : ℝ)) * (TCC4Params.γ * (Real.log (s.q : ℝ)) ^ 2) := by ring
      _ ≤ 2 * (TCC4Params.γ * (Real.log (s.q : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right hqn (by have := γ_pos; positivity)
      _ = 2 * TCC4Params.γ * (Real.log (s.q : ℝ)) ^ 2 := by ring
  have hev : {ω | 10 * (Real.log (s.q : ℝ)) ^ 2 ≤ (rawDegNontiny s ω i c : ℝ)} =
      {ω | 10 * (Real.log (s.q : ℝ)) ^ 2 ≤ ∑ u ∈ S, X u ω} := by
    ext ω; simp [hsum_eq ω]
  rw [hev]
  have hch := chernoff_upper_rpow_le (offerDist s hd) S hind
    (fun u _ ω => by dsimp [X]; split_ifs <;> norm_num)
    (fun u _ ω => by dsimp [X]; split_ifs <;> norm_num)
    hmean (by have := γ_pos; positivity) (b := 10 * (Real.log (s.q : ℝ)) ^ 2) (by positivity)
  have hbase : Real.exp 1 * (2 * TCC4Params.γ * (Real.log (s.q : ℝ)) ^ 2) / (10 * (Real.log (s.q : ℝ)) ^ 2) ≤
      (1 / 2 : ℝ) := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [div_le_iff₀ (by positivity), γ_eq]
    nlinarith
  have h1 : (Real.exp 1 * (2 * TCC4Params.γ * (Real.log (s.q : ℝ)) ^ 2) /
        (10 * (Real.log (s.q : ℝ)) ^ 2)) ^ (10 * (Real.log (s.q : ℝ)) ^ 2) ≤
      (1 / 2 : ℝ) ^ (10 * (Real.log (s.q : ℝ)) ^ 2) :=
    Real.rpow_le_rpow (by have := γ_pos; positivity) hbase (by positivity)
  have h2 : (1 / 2 : ℝ) ^ (10 * (Real.log (s.q : ℝ)) ^ 2) ≤ (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
  exact hch.trans (h1.trans h2)

/-- Deterministic bound on `|affectedSet s ω x|` when `D1`, `D2`, `D3` are controlled at `x`. -/
lemma card_affectedSet_le_of_good (hd : 20 ≤ s.d) (ω : OfferSpace s) (x : OrdV s)
    (hD1 : ∀ c : Fin (p.mainN s.q), (rawDegHo s ω x c : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 2)
    (hD2 : ∀ w : Fin s.N, (∃ c : Fin (p.mainN s.q), s.targetHead x c = .inl w) →
      (rawDegHead s ω w : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 2)
    (hD3 : ∀ i : Fin s.numBlocks, tinyThresh s ≤ s.blockWeight i (.inl x) →
      ∀ c : Fin (p.mainN s.q), (rawDegNontiny s ω i c : ℝ) ≤ 10 * (Real.log (s.q : ℝ)) ^ 2) :
    ((affectedSet s ω x).card : ℝ) ≤ 13 * (Real.log (s.q : ℝ)) ^ 4 := by
  classical
  have hq3 : 3 ≤ s.q := by have := s.hq_lo; omega
  have htin : 0 < tinyThresh s := tinyThresh_pos s hq3
  have hlog1 : 1 ≤ Real.log (s.q : ℝ) := one_le_log_of_three_le hq3
  have hlog2_ge1 : 1 ≤ (Real.log (s.q : ℝ)) ^ 2 := one_le_pow₀ hlog1
  have hlog4_ge2 : (Real.log (s.q : ℝ)) ^ 2 ≤ (Real.log (s.q : ℝ)) ^ 4 := by
    have hnn : 0 ≤ (Real.log (s.q : ℝ)) ^ 2 := sq_nonneg _
    nlinarith
  unfold affectedSet
  cases hx : rawOffer s ω x with
  | none => simp; positivity
  | some c_x =>
    let S1 : Finset (OrdV s) := {x}
    let S2 : Finset (OrdV s) := Finset.univ.filter fun u : OrdV s => s.Ho.Adj x u ∧ rawOffer s ω u = some c_x
    let S3 : Finset (OrdV s) := Finset.univ.filter fun u : OrdV s =>
      ∃ w : Fin s.N, s.targetHead x c_x = .inl w ∧
        ∃ c_u : Fin (p.mainN s.q), rawOffer s ω u = some c_u ∧ s.targetHead u c_u = .inl w
    let Bx : Finset (Fin s.numBlocks) :=
      Finset.univ.filter fun i => tinyThresh s ≤ s.blockWeight i (.inl x)
    let S4 : Finset (OrdV s) := Bx.biUnion fun i =>
      Finset.univ.filter fun u : OrdV s => isNontinyLight s i u ∧ rawOffer s ω u = some c_x
    have hsub : (Finset.univ.filter fun u : OrdV s =>
        u = x ∨ (s.Ho.Adj x u ∧ rawOffer s ω u = some c_x) ∨
        (∃ w : Fin s.N, s.targetHead x c_x = .inl w ∧
          ∃ c_u : Fin (p.mainN s.q), rawOffer s ω u = some c_u ∧ s.targetHead u c_u = .inl w) ∨
        (rawOffer s ω u = some c_x ∧
          ∃ i : Fin s.numBlocks, s.cutRatio i < TCC4Params.κ ∧
            isNontinyLight s i x ∧ isNontinyLight s i u)) ⊆ S1 ∪ S2 ∪ S3 ∪ S4 := by
      intro u hu
      rcases (Finset.mem_filter.1 hu).2 with rfl | h2 | h3 | ⟨hraw, i, _, hix, hiu⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_singleton_self _)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_univ u, h2⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_univ u, h3⟩))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hix.1⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ u, hiu, hraw⟩⟩)
    have hS1 : (S1.card : ℝ) = 1 := by simp [S1]
    have hS2 : (S2.card : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 2 := hD1 c_x
    have hS3 : (S3.card : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 2 := by
      cases hth : s.targetHead x c_x with
      | inr uc =>
        have hemp : S3 = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          rintro u _ ⟨w, hEq, _⟩; rw [hth] at hEq; simp at hEq
        rw [hemp]; simp; positivity
      | inl w =>
        have hsub3 : S3 ⊆ Finset.univ.filter fun u : OrdV s =>
            ∃ c_u : Fin (p.mainN s.q), rawOffer s ω u = some c_u ∧ s.targetHead u c_u = .inl w := by
          intro u hu
          rcases (Finset.mem_filter.1 hu).2 with ⟨w', hw', c_u, hr, ht⟩
          have hwEq : w' = w := Sum.inl.inj (hw'.symm.trans hth)
          exact Finset.mem_filter.2 ⟨Finset.mem_univ u, c_u, hr, hwEq ▸ ht⟩
        have hle : (S3.card : ℝ) ≤ (rawDegHead s ω w : ℝ) := by exact_mod_cast Finset.card_le_card hsub3
        exact hle.trans (hD2 w ⟨c_x, hth⟩)
    have hS4 : (S4.card : ℝ) ≤ 10 * (Real.log (s.q : ℝ)) ^ 4 := by
      have hBx : (Bx.card : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 2 := by
        have h1 := card_blocks_weight_ge_le s x htin
        have hinv : 1 / tinyThresh s = (Real.log (s.q : ℝ)) ^ 2 := by unfold tinyThresh; rw [one_div, inv_inv]
        rwa [hinv] at h1
      have hle : (S4.card : ℝ) ≤ ∑ i ∈ Bx, (rawDegNontiny s ω i c_x : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      calc
        (S4.card : ℝ) ≤ ∑ i ∈ Bx, (rawDegNontiny s ω i c_x : ℝ) := hle
        _ ≤ ∑ _i ∈ Bx, 10 * (Real.log (s.q : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun i hi => hD3 i (Finset.mem_filter.1 hi).2 c_x
        _ = (Bx.card : ℝ) * (10 * (Real.log (s.q : ℝ)) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Real.log (s.q : ℝ)) ^ 2 * (10 * (Real.log (s.q : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hBx (by positivity)
        _ = 10 * (Real.log (s.q : ℝ)) ^ 4 := by ring
    have hcard_u : (S1 ∪ S2 ∪ S3 ∪ S4).card ≤ S1.card + S2.card + S3.card + S4.card := by
      have h1 := Finset.card_union_le (S1 ∪ S2 ∪ S3) S4
      have h2 := Finset.card_union_le (S1 ∪ S2) S3
      have h3 := Finset.card_union_le S1 S2
      omega
    have hcast : ((Finset.univ.filter fun u : OrdV s =>
        u = x ∨ (s.Ho.Adj x u ∧ rawOffer s ω u = some c_x) ∨
        (∃ w : Fin s.N, s.targetHead x c_x = .inl w ∧
          ∃ c_u : Fin (p.mainN s.q), rawOffer s ω u = some c_u ∧ s.targetHead u c_u = .inl w) ∨
        (rawOffer s ω u = some c_x ∧
          ∃ i : Fin s.numBlocks, s.cutRatio i < TCC4Params.κ ∧
            isNontinyLight s i x ∧ isNontinyLight s i u)).card : ℝ) ≤
        (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) + (S4.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans hcard_u
    linarith

/-- Helper: Markov + good-event truncation for a fixed Efron–Stein moment bound `hmom`. -/
lemma moment_tail_of_fixed_efron_stein
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} [∀ i, Fintype (α i)]
    (ν : ∀ i, FinDist (α i))
    (Y : (∀ i, α i) → ℝ) (Ydel : ι → (∀ i, α i) → ℝ)
    (E_good : Set (∀ i, α i))
    {Cp B_good B_all p_exc t : ℝ} (m : ℕ)
    (hCp_pos : 0 < Cp)
    (hmom : (prodDist ν).expect (fun ω => |Y ω - (prodDist ν).expect Y| ^ (2 ^ (m + 1))) ≤
      Cp * (prodDist ν).expect (fun ω => (∑ i : ι, (Y ω - Ydel i ω) ^ 2) ^ (2 ^ m)))
    (hBg : 0 ≤ B_good) (hBa : 0 ≤ B_all) (ht : 0 < t)
    (hV_good : ∀ ω ∈ E_good, ∑ i : ι, (Y ω - Ydel i ω) ^ 2 ≤ B_good)
    (hV_all : ∀ ω, ∑ i : ι, (Y ω - Ydel i ω) ^ 2 ≤ B_all)
    (hexc : (prodDist ν).probOf E_goodᶜ ≤ p_exc) :
    (prodDist ν).probOf {ω | t ≤ |Y ω - (prodDist ν).expect Y|} ≤
      Cp * (B_good ^ (2 ^ m) + p_exc * B_all ^ (2 ^ m)) / t ^ (2 ^ (m + 1)) := by
  let μ := prodDist ν
  let Z : (∀ i, α i) → ℝ := fun ω => Y ω - μ.expect Y
  let V : (∀ i, α i) → ℝ := fun ω => ∑ i : ι, (Y ω - Ydel i ω) ^ 2
  have hV_nn : ∀ ω, 0 ≤ V ω := fun ω => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hEV : μ.expect (fun ω => V ω ^ (2 ^ m)) ≤ B_good ^ (2 ^ m) + p_exc * B_all ^ (2 ^ m) := by
    have hpt : ∀ ω, V ω ^ (2 ^ m) ≤
        B_good ^ (2 ^ m) + FinDist.ind E_goodᶜ ω * B_all ^ (2 ^ m) := by
      intro ω
      by_cases hω : ω ∈ E_good
      · have hnot : ω ∉ E_goodᶜ := by simpa using hω
        rw [FinDist.ind_apply_notMem hnot, zero_mul, add_zero]
        exact pow_le_pow_left₀ (hV_nn ω) (hV_good ω hω) _
      · have hmem : ω ∈ E_goodᶜ := hω
        rw [FinDist.ind_apply_mem hmem, one_mul]
        have h1 : V ω ^ (2 ^ m) ≤ B_all ^ (2 ^ m) := pow_le_pow_left₀ (hV_nn ω) (hV_all ω) _
        have h2 : 0 ≤ B_good ^ (2 ^ m) := pow_nonneg hBg _
        linarith
    calc
      μ.expect (fun ω => V ω ^ (2 ^ m)) ≤
          μ.expect (fun ω => B_good ^ (2 ^ m) + FinDist.ind E_goodᶜ ω * B_all ^ (2 ^ m)) :=
        μ.expect_mono hpt
      _ = B_good ^ (2 ^ m) + μ.probOf E_goodᶜ * B_all ^ (2 ^ m) := by
        rw [μ.expect_add, μ.expect_const, μ.expect_mul_const, μ.expect_ind]
      _ ≤ B_good ^ (2 ^ m) + p_exc * B_all ^ (2 ^ m) := by
        gcongr
  have hmarkov := markov_pow_on_event_le μ (fun ω => |Z ω|) (fun ω => abs_nonneg _) Set.univ ht (2 ^ (m + 1))
  have hEq_set : Set.univ ∩ {ω | t ≤ |Z ω|} = {ω | t ≤ |Z ω|} := Set.univ_inter _
  rw [hEq_set] at hmarkov
  have hind_univ : (fun ω => |Z ω| ^ (2 ^ (m + 1)) * FinDist.ind Set.univ ω) =
      fun ω => |Z ω| ^ (2 ^ (m + 1)) := by
    ext ω; simp
  rw [hind_univ] at hmarkov
  have hpow_pos : 0 < t ^ (2 ^ (m + 1)) := pow_pos ht _
  calc
    μ.probOf {ω | t ≤ |Z ω|} ≤ μ.expect (fun ω => |Z ω| ^ (2 ^ (m + 1))) / t ^ (2 ^ (m + 1)) :=
      hmarkov
    _ ≤ (Cp * μ.expect (fun ω => V ω ^ (2 ^ m))) / t ^ (2 ^ (m + 1)) :=
      div_le_div_of_nonneg_right hmom hpow_pos.le
    _ ≤ (Cp * (B_good ^ (2 ^ m) + p_exc * B_all ^ (2 ^ m))) / t ^ (2 ^ (m + 1)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hEV hCp_pos.le) hpow_pos.le

/-- **Master Step-1 Efron–Stein Concentration Theorem (`m = 10`, `p = 2048`)**:
For any `c_t > 0` there is a threshold `d₀ : ℕ` (depending ONLY on `c_t`!) such that for EVERY
`s : SiteSetup p` with `d₀ ≤ s.d` and EVERY function `Y : PilotSpace s → ℝ` depending on
`U_ord ⊆ OrdV s` (`|U_ord| ≤ 10 q^5`) and `U_head ⊆ s.Head` (`|U_head| ≤ 2 q`) whose
coordinate-reset differences are controlled by `1` on `U_head` and `∑_{u ∈ affectedSet ω x} m ω u`
on `U_ord` (with `0 ≤ m ≤ 2`, `m = 0` outside `U_ord`, and `∑_{u ∈ U_ord} m ω u ≤ 4 q (log q)^2`
whenever `D2(w) ≤ (log q)^2` on `W_watch`, `|W_watch| ≤ 2 q`), we have
`Pr(|Y - E[Y]| ≥ t) ≤ 1 / q^100` for every `t ≥ c_t * q / log q`. -/
theorem pilot_local_lipschitz_tail {c_t : ℝ} (hc_t : 0 < c_t) :
    ∃ d₀ : ℕ, 20 ≤ d₀ ∧
      ∀ {p : TCC4Params} (s : SiteSetup p) (_ : d₀ ≤ s.d) (hd20 : 20 ≤ s.d)
        (Y : PilotSpace s → ℝ)
        (U_ord : Finset (OrdV s)) (U_head : Finset s.Head) (W_watch : Finset (Fin s.N))
        (m : OfferSpace s → OrdV s → ℝ) (t : ℝ),
        U_ord.card ≤ 10 * s.q ^ 5 →
        U_head.card ≤ 2 * s.q →
        W_watch.card ≤ 2 * s.q →
        ProbTools.DependsOn Y (U_ord.image Sum.inl ∪ U_head.image Sum.inr) →
        (∀ h ∈ U_head, ∀ z : PilotSpace s, |Y z - Y (Function.update z (.inr h) false)| ≤ 1) →
        (∀ x ∈ U_ord, ∀ z : PilotSpace s,
          |Y z - Y (Function.update z (.inl x) none)| ≤
            ∑ u ∈ affectedSet s (toOffer s z) x, m (toOffer s z) u) →
        (∀ ω u, 0 ≤ m ω u ∧ m ω u ≤ 2) →
        (∀ ω u, u ∉ U_ord → m ω u = 0) →
        (∀ ω, (∀ w ∈ W_watch, (rawDegHead s ω w : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 2) →
          ∑ u ∈ U_ord, m ω u ≤ 4 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2) →
        c_t * (s.q : ℝ) / Real.log (s.q : ℝ) ≤ t →
        (pilotDist s hd20).probOf
          {z | t ≤ |Y z - (pilotDist s hd20).expect Y|} ≤
          1 / (s.q : ℝ) ^ 100 := by
  classical
  -- Obtain the Efron–Stein constant `Cp` for `m_es = 10` (`2^10 = 1024`, `2^11 = 2048`).
  obtain ⟨Cp, hCp_pos, hCp⟩ := efron_stein_local_concentration 10
  -- Choose `d₀` so both the good-event term and exception-event term are `≤ (1/2) / q^100`.
  let K2000 : ℝ := (2000 : ℝ) ^ 1024
  let K5000 : ℝ := (5000 : ℝ) ^ 1024
  let Kct : ℝ := c_t ^ 2048
  let C1 : ℝ := 2 * Cp * K2000 / Kct
  let C2 : ℝ := 2 * Cp * 40 * K5000 / Kct
  have hKct_pos : 0 < Kct := by positivity
  have hC2_pos : 0 < C2 := by positivity
  obtain ⟨q₁, _, hq₁⟩ := exists_const_mul_log_pow_le_pow C1 12288
  obtain ⟨q₂, _, hq₂⟩ := exists_half_rpow_log_sq_beats_poly hC2_pos 15467
  refine ⟨max 20 (max q₁ q₂), le_max_left _ _, ?_⟩
  intro p s hd hd20 Y U_ord U_head W_watch m t hUord hUhead hWwatch hdep hghost hord hm_bnd hm_zero hm_good ht
  have hq_ge1 : q₁ ≤ s.q := by have := s.hq_lo; omega
  have hq_ge2 : q₂ ≤ s.q := by have := s.hq_lo; omega
  have hq3 : 3 ≤ s.q := by have := s.hq_lo; omega
  have hq_pos : (0 : ℝ) < (s.q : ℝ) := Nat.cast_pos.2 (by omega)
  have hlog_ge1 : 1 ≤ Real.log (s.q : ℝ) := one_le_log_of_three_le hq3
  have hlog_pos : 0 < Real.log (s.q : ℝ) := by linarith
  have hlog_le_q : Real.log (s.q : ℝ) ≤ (s.q : ℝ) := by
    have h := Real.add_one_le_exp (Real.log (s.q : ℝ))
    rw [Real.exp_log hq_pos] at h; linarith
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  -- Coordinate-deleted functions `Ydel`: reset `(.inl x)` to `none` and `(.inr h)` to `false` inside support, else keep `Y z`!
  let Ydel : PilotCoord s → PilotSpace s → ℝ := fun k z =>
    match k with
    | .inl x => if x ∈ U_ord then Y (Function.update z (.inl x) none) else Y z
    | .inr h => if h ∈ U_head then Y (Function.update z (.inr h) false) else Y z
  have hYdel_indep : ∀ k (z₁ z₂ : PilotSpace s), (∀ j, j ≠ k → z₁ j = z₂ j) → Ydel k z₁ = Ydel k z₂ := by
    intro k z₁ z₂ hEq
    cases k with
    | inl x =>
      dsimp only [Ydel]
      by_cases hx : x ∈ U_ord
      · simp only [hx, ↓reduceIte]
        have hu : Function.update z₁ (.inl x) none = Function.update z₂ (.inl x) none := by
          funext j
          by_cases hjk : j = .inl x
          · subst hjk; simp
          · simp [Function.update_of_ne hjk, hEq j hjk]
        rw [hu]
      · simp only [hx, ↓reduceIte]
        refine hdep z₁ z₂ fun j hj => ?_
        have hne : j ≠ .inl x := by
          intro hEq'; subst hEq'
          simp only [Finset.mem_union, Finset.mem_image, Sum.inl.injEq, reduceCtorEq,
            exists_eq_right] at hj
          rcases hj with hx' | ⟨_, _, hf⟩
          · exact hx hx'
          · exact hf
        exact hEq j hne
    | inr h =>
      dsimp only [Ydel]
      by_cases hh : h ∈ U_head
      · simp only [hh, ↓reduceIte]
        have hu : Function.update z₁ (.inr h) false = Function.update z₂ (.inr h) false := by
          funext j
          by_cases hjk : j = .inr h
          · subst hjk; simp
          · simp [Function.update_of_ne hjk, hEq j hjk]
        rw [hu]
      · simp only [hh, ↓reduceIte]
        refine hdep z₁ z₂ fun j hj => ?_
        have hne : j ≠ .inr h := by
          intro hEq'; subst hEq'
          simp only [Finset.mem_union, Finset.mem_image, Sum.inr.injEq, reduceCtorEq,
            exists_eq_right] at hj
          rcases hj with ⟨_, _, hf⟩ | hh'
          · exact hf
          · exact hh hh'
        exact hEq j hne
  -- Local good degree event `G` on `PilotSpace s`.
  let W_all : Finset (Fin s.N) := W_watch ∪ U_ord.biUnion fun x =>
    Finset.univ.filter fun w : Fin s.N => ∃ c : Fin (p.mainN s.q), s.targetHead x c = .inl w
  let B_all : Finset (Fin s.numBlocks) := U_ord.biUnion fun x =>
    Finset.univ.filter fun i => tinyThresh s ≤ s.blockWeight i (.inl x)
  let G : Set (PilotSpace s) :=
    {z | (∀ x ∈ U_ord, ∀ c : Fin (p.mainN s.q), (rawDegHo s (toOffer s z) x c : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 2) ∧
         (∀ w ∈ W_all, (rawDegHead s (toOffer s z) w : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 2) ∧
         (∀ i ∈ B_all, ∀ c : Fin (p.mainN s.q),
            (rawDegNontiny s (toOffer s z) i c : ℝ) ≤ 10 * (Real.log (s.q : ℝ)) ^ 2)}
  -- Bound `Pr(Gᶜ) ≤ 40 * q^7 * (1/2)^((log q)^2)`.
  have hGc : (pilotDist s hd20).probOf Gᶜ ≤ 40 * (s.q : ℝ) ^ 7 * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) := by
    let G_off : Set (OfferSpace s) :=
      {ω | (∀ x ∈ U_ord, ∀ c : Fin (p.mainN s.q), (rawDegHo s ω x c : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 2) ∧
           (∀ w ∈ W_all, (rawDegHead s ω w : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 2) ∧
           (∀ i ∈ B_all, ∀ c : Fin (p.mainN s.q),
              (rawDegNontiny s ω i c : ℝ) ≤ 10 * (Real.log (s.q : ℝ)) ^ 2)}
    have hGe : Gᶜ = {z | toOffer s z ∈ G_offᶜ} := rfl
    rw [hGe, pilotDist_probOf_toOffer s hd20 G_offᶜ]
    let E1 : Set (OfferSpace s) := ⋃ xc ∈ U_ord ×ˢ (Finset.univ : Finset (Fin (p.mainN s.q))),
      {ω | (Real.log (s.q : ℝ)) ^ 2 ≤ (rawDegHo s ω xc.1 xc.2 : ℝ)}
    let E2 : Set (OfferSpace s) := ⋃ w ∈ W_all,
      {ω | (Real.log (s.q : ℝ)) ^ 2 ≤ (rawDegHead s ω w : ℝ)}
    let E3 : Set (OfferSpace s) := ⋃ ic ∈ B_all ×ˢ (Finset.univ : Finset (Fin (p.mainN s.q))),
      {ω | 10 * (Real.log (s.q : ℝ)) ^ 2 ≤ (rawDegNontiny s ω ic.1 ic.2 : ℝ)}
    have hsub : G_offᶜ ⊆ E1 ∪ E2 ∪ E3 := by
      intro ω hnot
      change ¬ ((∀ x ∈ U_ord, ∀ c, _) ∧ (∀ w ∈ W_all, _) ∧ (∀ i ∈ B_all, ∀ c, _)) at hnot
      by_cases h1 : ∀ x ∈ U_ord, ∀ c, (rawDegHo s ω x c : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 2
      · by_cases h2 : ∀ w ∈ W_all, (rawDegHead s ω w : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 2
        · have h3 : ¬ ∀ i ∈ B_all, ∀ c, (rawDegNontiny s ω i c : ℝ) ≤ 10 * (Real.log (s.q : ℝ)) ^ 2 :=
            fun h3 => hnot ⟨h1, h2, h3⟩
          push Not at h3
          rcases h3 with ⟨i, hi, c, hgt⟩
          exact Or.inr (Set.mem_iUnion₂.2 ⟨(i, c), Finset.mem_product.2 ⟨hi, Finset.mem_univ c⟩, le_of_lt hgt⟩)
        · push Not at h2
          rcases h2 with ⟨w, hw, hgt⟩
          exact Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨w, hw, le_of_lt hgt⟩))
      · push Not at h1
        rcases h1 with ⟨x, hx, c, hgt⟩
        exact Or.inl (Or.inl (Set.mem_iUnion₂.2 ⟨(x, c), Finset.mem_product.2 ⟨hx, Finset.mem_univ c⟩, le_of_lt hgt⟩))
    have hp1 : (offerDist s hd20).probOf E1 ≤
        (U_ord.card : ℝ) * (p.mainN s.q : ℝ) * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) := by
      calc
        (offerDist s hd20).probOf E1 ≤
            ∑ xc ∈ U_ord ×ˢ (Finset.univ : Finset (Fin (p.mainN s.q))),
              (offerDist s hd20).probOf {ω | (Real.log (s.q : ℝ)) ^ 2 ≤ (rawDegHo s ω xc.1 xc.2 : ℝ)} :=
          (offerDist s hd20).probOf_biUnion_le _ _
        _ ≤ ∑ _xc ∈ U_ord ×ˢ (Finset.univ : Finset (Fin (p.mainN s.q))),
              (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun xc _ => probOf_rawDegHo_ge_le s hd20 xc.1 xc.2
        _ = (U_ord.card : ℝ) * (p.mainN s.q : ℝ) * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    have hp2 : (offerDist s hd20).probOf E2 ≤
        (W_all.card : ℝ) * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) := by
      calc
        (offerDist s hd20).probOf E2 ≤
            ∑ w ∈ W_all, (offerDist s hd20).probOf {ω | (Real.log (s.q : ℝ)) ^ 2 ≤ (rawDegHead s ω w : ℝ)} :=
          (offerDist s hd20).probOf_biUnion_le _ _
        _ ≤ ∑ _w ∈ W_all, (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun w _ => probOf_rawDegHead_ge_le s hd20 w
        _ = (W_all.card : ℝ) * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hp3 : (offerDist s hd20).probOf E3 ≤
        (B_all.card : ℝ) * (p.mainN s.q : ℝ) * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) := by
      calc
        (offerDist s hd20).probOf E3 ≤
            ∑ ic ∈ B_all ×ˢ (Finset.univ : Finset (Fin (p.mainN s.q))),
              (offerDist s hd20).probOf {ω | 10 * (Real.log (s.q : ℝ)) ^ 2 ≤ (rawDegNontiny s ω ic.1 ic.2 : ℝ)} :=
          (offerDist s hd20).probOf_biUnion_le _ _
        _ ≤ ∑ _ic ∈ B_all ×ˢ (Finset.univ : Finset (Fin (p.mainN s.q))),
              (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) :=
          Finset.sum_le_sum fun ic _ => probOf_rawDegNontiny_ge_le s hd20 ic.1 ic.2
        _ = (B_all.card : ℝ) * (p.mainN s.q : ℝ) * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    have hWall : W_all.card ≤ 2 * s.q + 10 * s.q ^ 6 := by
      have h1 := Finset.card_union_le W_watch (U_ord.biUnion fun x =>
        Finset.univ.filter fun w : Fin s.N => ∃ c : Fin (p.mainN s.q), s.targetHead x c = .inl w)
      have h2 : (U_ord.biUnion fun x =>
          Finset.univ.filter fun w : Fin s.N => ∃ c : Fin (p.mainN s.q), s.targetHead x c = .inl w).card ≤
          U_ord.card * s.q := by
        calc
          _ ≤ ∑ x ∈ U_ord, (Finset.univ.filter fun w : Fin s.N =>
                ∃ c : Fin (p.mainN s.q), s.targetHead x c = .inl w).card := Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ U_ord, s.q := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hsubw : (Finset.univ.filter fun w : Fin s.N =>
                ∃ c : Fin (p.mainN s.q), s.targetHead x c = .inl w) ⊆
                Finset.univ.filter fun w : Fin s.N => s.G.Adj x.1 w := by
              intro w hw
              rcases (Finset.mem_filter.1 hw).2 with ⟨c, hc⟩
              have hr : s.realHead x.1 (Fin.castLE (Nat.sub_le s.q _) c) = some w := by
                unfold SiteSetup.targetHead at hc
                cases hrh : s.realHead x.1 (Fin.castLE (Nat.sub_le s.q _) c) with
                | none => simp [hrh] at hc
                | some w' => simp [hrh] at hc; exact congrArg some hc
              exact Finset.mem_filter.2 ⟨Finset.mem_univ w, ((realHead_eq_some_iff s).1 hr).1⟩
            have hle := (Finset.card_le_card hsubw).trans (le_of_eq (card_G_neighbors_eq s x.1))
            have := s.hq_lo; omega
          _ = U_ord.card * s.q := by rw [Finset.sum_const, smul_eq_mul]
      have h3 : U_ord.card * s.q ≤ 10 * s.q ^ 6 := by
        have := Nat.mul_le_mul_right s.q hUord
        linarith [show 10 * s.q ^ 5 * s.q = 10 * s.q ^ 6 by ring]
      dsimp only [W_all]
      omega
    have hBall : B_all.card ≤ 10 * s.q ^ 6 := by
      have htin : 0 < tinyThresh s := tinyThresh_pos s hq3
      calc
        B_all.card ≤ ∑ x ∈ U_ord, (Finset.univ.filter fun i => tinyThresh s ≤ s.blockWeight i (.inl x)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ U_ord, s.q := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hsubb : (Finset.univ.filter fun i => tinyThresh s ≤ s.blockWeight i (.inl x)) ⊆
              Finset.univ.filter fun i => 0 < s.blockWeight i (.inl x) :=
            fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, lt_of_lt_of_le htin (Finset.mem_filter.1 hi).2⟩
          have hle := (Finset.card_le_card hsubb).trans (card_blocks_pos_blockWeight_le s x)
          have := s.hq_lo; omega
        _ = U_ord.card * s.q := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 10 * s.q ^ 5 * s.q := Nat.mul_le_mul_right s.q hUord
        _ = 10 * s.q ^ 6 := by ring
    have hn_le_q : (p.mainN s.q : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast mainN_le_q p s.q
    have hUord_r : (U_ord.card : ℝ) ≤ 10 * (s.q : ℝ) ^ 5 := by exact_mod_cast hUord
    have hWall_r : (W_all.card : ℝ) ≤ 2 * (s.q : ℝ) + 10 * (s.q : ℝ) ^ 6 := by exact_mod_cast hWall
    have hBall_r : (B_all.card : ℝ) ≤ 10 * (s.q : ℝ) ^ 6 := by exact_mod_cast hBall
    have hq_ge1_r : (1 : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast (by omega : 1 ≤ s.q)
    have hq17 : (s.q : ℝ) ≤ (s.q : ℝ) ^ 7 := by
      simpa using pow_le_pow_right₀ hq_ge1_r (by omega : 1 ≤ 7)
    have hq67 : (s.q : ℝ) ^ 6 ≤ (s.q : ℝ) ^ 7 := pow_le_pow_right₀ hq_ge1_r (by omega : 6 ≤ 7)
    have hcnt : (U_ord.card : ℝ) * (p.mainN s.q : ℝ) + (W_all.card : ℝ) +
        (B_all.card : ℝ) * (p.mainN s.q : ℝ) ≤ 40 * (s.q : ℝ) ^ 7 := by
      have ha : (U_ord.card : ℝ) * (p.mainN s.q : ℝ) ≤ 10 * (s.q : ℝ) ^ 6 := by
        calc
          _ ≤ (10 * (s.q : ℝ) ^ 5) * (s.q : ℝ) := mul_le_mul hUord_r hn_le_q (Nat.cast_nonneg _) (by positivity)
          _ = 10 * (s.q : ℝ) ^ 6 := by ring
      have hc : (B_all.card : ℝ) * (p.mainN s.q : ℝ) ≤ 10 * (s.q : ℝ) ^ 7 := by
        calc
          _ ≤ (10 * (s.q : ℝ) ^ 6) * (s.q : ℝ) := mul_le_mul hBall_r hn_le_q (Nat.cast_nonneg _) (by positivity)
          _ = 10 * (s.q : ℝ) ^ 7 := by ring
      linarith
    have hu1 := (offerDist s hd20).probOf_mono hsub
    have hu2 := (offerDist s hd20).probOf_union_le (E1 ∪ E2) E3
    have hu3 := (offerDist s hd20).probOf_union_le E1 E2
    have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcnt hpow_nn
    linarith
  -- Bound `V(z) = ∑ k : PilotCoord s, (Y z - Ydel k z)^2` deterministically and on `G`.
  have hV_split : ∀ z : PilotSpace s,
      (∑ k : PilotCoord s, (Y z - Ydel k z) ^ 2) ≤
        (U_head.card : ℝ) + ∑ x ∈ U_ord, (∑ u ∈ affectedSet s (toOffer s z) x, m (toOffer s z) u) ^ 2 := by
    intro z
    rw [Fintype.sum_sum_type]
    have hhead_le : (∑ h : s.Head, (Y z - Ydel (.inr h) z) ^ 2) ≤ (U_head.card : ℝ) := by
      calc
        ∑ h : s.Head, (Y z - Ydel (.inr h) z) ^ 2 ≤ ∑ h : s.Head, if h ∈ U_head then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun h _ => ?_
          dsimp only [Ydel]
          by_cases hh : h ∈ U_head
          · simp only [hh, ↓reduceIte]
            have h1 := hghost h hh z
            have hsq : (Y z - Y (Function.update z (.inr h) false)) ^ 2 =
                |Y z - Y (Function.update z (.inr h) false)| ^ 2 := (sq_abs _).symm
            rw [hsq]; nlinarith [abs_nonneg (Y z - Y (Function.update z (.inr h) false))]
          · simp [hh]
        _ = (U_head.card : ℝ) := by
          rw [← Finset.sum_filter]
          have hf : (Finset.univ.filter fun h : s.Head => h ∈ U_head) = U_head := by ext h; simp
          rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hord_le : (∑ x : OrdV s, (Y z - Ydel (.inl x) z) ^ 2) ≤
        ∑ x ∈ U_ord, (∑ u ∈ affectedSet s (toOffer s z) x, m (toOffer s z) u) ^ 2 := by
      have hterm : ∀ x : OrdV s, (Y z - Ydel (.inl x) z) ^ 2 ≤
          if x ∈ U_ord then (∑ u ∈ affectedSet s (toOffer s z) x, m (toOffer s z) u) ^ 2 else 0 := by
        intro x
        dsimp only [Ydel]
        by_cases hx : x ∈ U_ord
        · simp only [hx, ↓reduceIte]
          have h1 := hord x hx z
          have hsq : (Y z - Y (Function.update z (.inl x) none)) ^ 2 =
              |Y z - Y (Function.update z (.inl x) none)| ^ 2 := (sq_abs _).symm
          rw [hsq]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        · simp [hx]
      calc
        ∑ x : OrdV s, (Y z - Ydel (.inl x) z) ^ 2 ≤
            ∑ x : OrdV s, if x ∈ U_ord then
              (∑ u ∈ affectedSet s (toOffer s z) x, m (toOffer s z) u) ^ 2 else 0 :=
          Finset.sum_le_sum fun x _ => hterm x
        _ = ∑ x ∈ U_ord, (∑ u ∈ affectedSet s (toOffer s z) x, m (toOffer s z) u) ^ 2 := by
          rw [← Finset.sum_filter]
          have hf : (Finset.univ.filter fun x : OrdV s => x ∈ U_ord) = U_ord := by ext x; simp
          rw [hf]
    linarith
  -- Deterministic bound `V(z) ≤ 5000 * q^15` everywhere.
  have hV_all : ∀ z : PilotSpace s, ∑ k : PilotCoord s, (Y z - Ydel k z) ^ 2 ≤ 5000 * (s.q : ℝ) ^ 15 := by
    intro z
    refine (hV_split z).trans ?_
    have hterm : ∀ x ∈ U_ord,
        (∑ u ∈ affectedSet s (toOffer s z) x, m (toOffer s z) u) ^ 2 ≤ (2 * (U_ord.card : ℝ)) ^ 2 := by
      intro x _
      have hsum_le : ∑ u ∈ affectedSet s (toOffer s z) x, m (toOffer s z) u ≤ 2 * (U_ord.card : ℝ) := by
        calc
          ∑ u ∈ affectedSet s (toOffer s z) x, m (toOffer s z) u =
              ∑ u ∈ affectedSet s (toOffer s z) x ∩ U_ord, m (toOffer s z) u := by
            symm
            refine Finset.sum_subset Finset.inter_subset_left fun u hu hnot => ?_
            exact hm_zero _ u fun huU => hnot (Finset.mem_inter.2 ⟨hu, huU⟩)
          _ ≤ ∑ u ∈ U_ord, m (toOffer s z) u :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              fun u _ _ => (hm_bnd _ u).1
          _ ≤ ∑ _u ∈ U_ord, (2 : ℝ) := Finset.sum_le_sum fun u _ => (hm_bnd _ u).2
          _ = 2 * (U_ord.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun u _ => (hm_bnd _ u).1) hsum_le 2
    have hUord_r : (U_ord.card : ℝ) ≤ 10 * (s.q : ℝ) ^ 5 := by exact_mod_cast hUord
    have hUhead_r : (U_head.card : ℝ) ≤ 2 * (s.q : ℝ) := by exact_mod_cast hUhead
    have hq_ge1_r : (1 : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast (by omega : 1 ≤ s.q)
    have hq1_15 : (s.q : ℝ) ≤ (s.q : ℝ) ^ 15 := by
      simpa using pow_le_pow_right₀ hq_ge1_r (by omega : 1 ≤ 15)
    have hsum_le : (∑ x ∈ U_ord, (∑ u ∈ affectedSet s (toOffer s z) x, m (toOffer s z) u) ^ 2) ≤
        4000 * (s.q : ℝ) ^ 15 := by
      calc
        _ ≤ ∑ _x ∈ U_ord, (2 * (U_ord.card : ℝ)) ^ 2 := Finset.sum_le_sum hterm
        _ = 4 * (U_ord.card : ℝ) ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 4 * (10 * (s.q : ℝ) ^ 5) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hUord_r 3) (by norm_num)
        _ = 4000 * (s.q : ℝ) ^ 15 := by ring
    linarith
  -- Good-event bound `V(z) ≤ 2000 * q * (log q)^10` on `G`.
  have hV_good : ∀ z ∈ G, ∑ k : PilotCoord s, (Y z - Ydel k z) ^ 2 ≤
      2000 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 10 := by
    intro z hz
    rcases hz with ⟨hD1, hD2, hD3⟩
    set ω := toOffer s z
    have haff_le : ∀ x ∈ U_ord, ((affectedSet s ω x).card : ℝ) ≤ 13 * (Real.log (s.q : ℝ)) ^ 4 := by
      intro x hx
      refine card_affectedSet_le_of_good s hd20 ω x (hD1 x hx) ?_ ?_
      · intro w hw
        refine hD2 w (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨x, hx, Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩⟩))
      · intro i hi c
        refine hD3 i (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩) c
    -- Cauchy–Schwarz + symmetric double counting.
    have hcs : ∀ x ∈ U_ord,
        (∑ u ∈ affectedSet s ω x, m ω u) ^ 2 ≤
          (13 * (Real.log (s.q : ℝ)) ^ 4) * ∑ u ∈ affectedSet s ω x ∩ U_ord, (m ω u) ^ 2 := by
      intro x hx
      have hrestrict : ∑ u ∈ affectedSet s ω x, m ω u = ∑ u ∈ affectedSet s ω x ∩ U_ord, m ω u := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun u hu hnot => ?_
        exact hm_zero _ u fun huU => hnot (Finset.mem_inter.2 ⟨hu, huU⟩)
      rw [hrestrict]
      have hsq : (∑ u ∈ affectedSet s ω x ∩ U_ord, m ω u) ^ 2 ≤
          ((affectedSet s ω x ∩ U_ord).card : ℝ) *
            ∑ u ∈ affectedSet s ω x ∩ U_ord, (m ω u) ^ 2 := by
        let A := affectedSet s ω x ∩ U_ord
        have hnn : 0 ≤ ∑ u ∈ A, ∑ v ∈ A, (m ω u - m ω v) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : ∑ u ∈ A, ∑ v ∈ A, (m ω u - m ω v) ^ 2 =
            2 * ((A.card : ℝ) * ∑ u ∈ A, (m ω u) ^ 2 - (∑ u ∈ A, m ω u) ^ 2) := by
          have h1 : ∀ u ∈ A, ∑ v ∈ A, (m ω u - m ω v) ^ 2 =
              (A.card : ℝ) * (m ω u) ^ 2 - 2 * m ω u * (∑ v ∈ A, m ω v) + ∑ v ∈ A, (m ω v) ^ 2 := by
            intro u _
            have hsub : ∀ v ∈ A, (m ω u - m ω v) ^ 2 =
                (m ω u) ^ 2 - 2 * m ω u * m ω v + (m ω v) ^ 2 := fun v _ => by ring
            rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          have hmid : ∑ u ∈ A, 2 * m ω u * ∑ v ∈ A, m ω v = 2 * (∑ u ∈ A, m ω u) ^ 2 := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
          rw [hmid]; ring
        linarith
      have hcard : ((affectedSet s ω x ∩ U_ord).card : ℝ) ≤ 13 * (Real.log (s.q : ℝ)) ^ 4 :=
        (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left : _ ≤ ((affectedSet s ω x).card : ℝ)).trans
          (haff_le x hx)
      exact hsq.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hdouble :
        (∑ x ∈ U_ord, ∑ u ∈ affectedSet s ω x ∩ U_ord, (m ω u) ^ 2) ≤
          (13 * (Real.log (s.q : ℝ)) ^ 4) * ∑ u ∈ U_ord, (m ω u) ^ 2 := by
      have hswap : (∑ x ∈ U_ord, ∑ u ∈ affectedSet s ω x ∩ U_ord, (m ω u) ^ 2) =
          ∑ u ∈ U_ord, ((affectedSet s ω u ∩ U_ord).card : ℝ) * (m ω u) ^ 2 := by
        have hrew : ∀ x ∈ U_ord, (∑ u ∈ affectedSet s ω x ∩ U_ord, (m ω u) ^ 2) =
            ∑ u ∈ U_ord, if u ∈ affectedSet s ω x then (m ω u) ^ 2 else 0 := by
          intro x _
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext u; simp [and_comm]
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hsym : (∑ x ∈ U_ord, if u ∈ affectedSet s ω x then (m ω u) ^ 2 else 0) =
            ∑ x ∈ affectedSet s ω u ∩ U_ord, (m ω u) ^ 2 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext x
          simp only [Finset.mem_filter, Finset.mem_inter, mem_affectedSet_symm, and_comm]
        rw [hsym, Finset.sum_const, nsmul_eq_mul]
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      have hcard : ((affectedSet s ω u ∩ U_ord).card : ℝ) ≤ 13 * (Real.log (s.q : ℝ)) ^ 4 :=
        (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left : _ ≤ ((affectedSet s ω u).card : ℝ)).trans
          (haff_le u hu)
      exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    have hm_sq : ∑ u ∈ U_ord, (m ω u) ^ 2 ≤ 8 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 := by
      have hwatch : ∀ w ∈ W_watch, (rawDegHead s ω w : ℝ) ≤ (Real.log (s.q : ℝ)) ^ 2 :=
        fun w hw => hD2 w (Finset.mem_union_left _ hw)
      have hms := hm_good ω hwatch
      calc
        ∑ u ∈ U_ord, (m ω u) ^ 2 ≤ ∑ u ∈ U_ord, 2 * m ω u :=
          Finset.sum_le_sum fun u _ => by
            have := hm_bnd ω u; nlinarith
        _ = 2 * ∑ u ∈ U_ord, m ω u := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * (4 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2) := by linarith
        _ = 8 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2 := by ring
    have hUhead_r : (U_head.card : ℝ) ≤ 2 * (s.q : ℝ) := by exact_mod_cast hUhead
    have hlog10_ge1 : 1 ≤ (Real.log (s.q : ℝ)) ^ 10 := one_le_pow₀ hlog_ge1
    have hord_good :
        (∑ x ∈ U_ord, (∑ u ∈ affectedSet s ω x, m ω u) ^ 2) ≤
          1352 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 10 := by
      calc
        _ ≤ ∑ x ∈ U_ord, (13 * (Real.log (s.q : ℝ)) ^ 4) *
              ∑ u ∈ affectedSet s ω x ∩ U_ord, (m ω u) ^ 2 := Finset.sum_le_sum hcs
        _ = (13 * (Real.log (s.q : ℝ)) ^ 4) *
              ∑ x ∈ U_ord, ∑ u ∈ affectedSet s ω x ∩ U_ord, (m ω u) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (13 * (Real.log (s.q : ℝ)) ^ 4) *
              ((13 * (Real.log (s.q : ℝ)) ^ 4) * ∑ u ∈ U_ord, (m ω u) ^ 2) :=
          mul_le_mul_of_nonneg_left hdouble (by positivity)
        _ ≤ (13 * (Real.log (s.q : ℝ)) ^ 4) *
              ((13 * (Real.log (s.q : ℝ)) ^ 4) * (8 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_sq (by positivity)) (by positivity)
        _ = 1352 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 10 := by ring
    refine (hV_split z).trans ?_
    have h2q : 2 * (s.q : ℝ) ≤ 2 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 10 := by
      have := mul_le_mul_of_nonneg_left hlog10_ge1 (show 0 ≤ 2 * (s.q : ℝ) by positivity)
      linarith
    linarith
  -- Apply fixed-constant Efron–Stein + Markov at `m_es = 10` (`2^10 = 1024`, `2^11 = 2048`).
  have hmom := hCp (pilotCoordDist s hd20) Y Ydel hYdel_indep
  have htail := moment_tail_of_fixed_efron_stein (pilotCoordDist s hd20) Y Ydel G 10
    hCp_pos hmom (by positivity) (by positivity) ht_pos hV_good hV_all hGc
  have hpow10 : 2 ^ 10 = 1024 := by norm_num
  have hpow11 : 2 ^ (10 + 1) = 2048 := by norm_num
  rw [hpow10, hpow11] at htail
  have hct_pow : (c_t * (s.q : ℝ) / Real.log (s.q : ℝ)) ^ 2048 ≤ t ^ 2048 :=
    pow_le_pow_left₀ (by positivity) ht 2048
  have hct_pos : 0 < (c_t * (s.q : ℝ) / Real.log (s.q : ℝ)) ^ 2048 := by positivity
  have htail2 :
      (pilotDist s hd20).probOf {z | t ≤ |Y z - (pilotDist s hd20).expect Y|} ≤
        Cp * ((2000 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 10) ^ 1024 +
          40 * (s.q : ℝ) ^ 7 * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) *
            (5000 * (s.q : ℝ) ^ 15) ^ 1024) /
          (c_t * (s.q : ℝ) / Real.log (s.q : ℝ)) ^ 2048 := by
    refine htail.trans ?_
    exact div_le_div_of_nonneg_left (by positivity) hct_pos hct_pow
  -- Bound the good term by `(1/2) / q^100`.
  have hden_eq : (c_t * (s.q : ℝ) / Real.log (s.q : ℝ)) ^ 2048 =
      Kct * (s.q : ℝ) ^ 2048 / (Real.log (s.q : ℝ)) ^ 2048 := by
    rw [div_pow, mul_pow]
  have hterm1 :
      Cp * (2000 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 10) ^ 1024 /
        (c_t * (s.q : ℝ) / Real.log (s.q : ℝ)) ^ 2048 ≤ (1 / 2 : ℝ) / (s.q : ℝ) ^ 100 := by
    have hq_ge1_r : (1 : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast (by omega : 1 ≤ s.q)
    have hq_le_924 : (s.q : ℝ) ≤ (s.q : ℝ) ^ 924 := by
      simpa using pow_le_pow_right₀ hq_ge1_r (by omega : 1 ≤ 924)
    have h1 := (hq₁ s.q hq_ge1).trans hq_le_924
    have hnum_eq : (2000 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 10) ^ 1024 =
        K2000 * (s.q : ℝ) ^ 1024 * (Real.log (s.q : ℝ)) ^ 10240 := by
      rw [mul_pow, mul_pow, ← pow_mul]
    have hsimp :
        Cp * (2000 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 10) ^ 1024 /
          (c_t * (s.q : ℝ) / Real.log (s.q : ℝ)) ^ 2048 =
        (C1 * (Real.log (s.q : ℝ)) ^ 12288) / (2 * (s.q : ℝ) ^ 1024) := by
      rw [hnum_eq, hden_eq]
      dsimp only [C1]
      have hq2048 : (s.q : ℝ) ^ 2048 = (s.q : ℝ) ^ 1024 * (s.q : ℝ) ^ 1024 := by rw [← pow_add]
      have hl12288 : (Real.log (s.q : ℝ)) ^ 12288 =
          (Real.log (s.q : ℝ)) ^ 10240 * (Real.log (s.q : ℝ)) ^ 2048 := by rw [← pow_add]
      rw [hq2048, hl12288]
      have hq1024_ne : (s.q : ℝ) ^ 1024 ≠ 0 := pow_ne_zero _ hq_pos.ne'
      have hl2048_ne : (Real.log (s.q : ℝ)) ^ 2048 ≠ 0 := pow_ne_zero _ hlog_pos.ne'
      field_simp [hKct_pos.ne', hq1024_ne, hl2048_ne]
    rw [hsimp]
    have hdiv : (C1 * (Real.log (s.q : ℝ)) ^ 12288) / (2 * (s.q : ℝ) ^ 1024) ≤
        (s.q : ℝ) ^ 924 / (2 * (s.q : ℝ) ^ 1024) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    refine hdiv.trans (le_of_eq ?_)
    have hq1024 : (s.q : ℝ) ^ 1024 = (s.q : ℝ) ^ 924 * (s.q : ℝ) ^ 100 := by rw [← pow_add]
    rw [hq1024]
    have hq924_ne : (s.q : ℝ) ^ 924 ≠ 0 := pow_ne_zero _ hq_pos.ne'
    have hq100_ne : (s.q : ℝ) ^ 100 ≠ 0 := pow_ne_zero _ hq_pos.ne'
    field_simp [hq924_ne, hq100_ne]
  -- Bound the exception term by `(1/2) / q^100`.
  have hterm2 :
      Cp * (40 * (s.q : ℝ) ^ 7 * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) *
          (5000 * (s.q : ℝ) ^ 15) ^ 1024) /
        (c_t * (s.q : ℝ) / Real.log (s.q : ℝ)) ^ 2048 ≤ (1 / 2 : ℝ) / (s.q : ℝ) ^ 100 := by
    have h2 := hq₂ s.q hq_ge2
    have hlog_pow : (Real.log (s.q : ℝ)) ^ 2048 ≤ (s.q : ℝ) ^ 2048 :=
      pow_le_pow_left₀ hlog_pos.le hlog_le_q 2048
    have hnum_eq : (5000 * (s.q : ℝ) ^ 15) ^ 1024 = K5000 * (s.q : ℝ) ^ 15360 := by
      rw [mul_pow, ← pow_mul]
    have hsimp :
        Cp * (40 * (s.q : ℝ) ^ 7 * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) *
            (5000 * (s.q : ℝ) ^ 15) ^ 1024) /
          (c_t * (s.q : ℝ) / Real.log (s.q : ℝ)) ^ 2048 =
        (C2 * (s.q : ℝ) ^ 15467 * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2)) *
          ((Real.log (s.q : ℝ)) ^ 2048 / (s.q : ℝ) ^ 2048) * ((1 / 2 : ℝ) / (s.q : ℝ) ^ 100) := by
      rw [hnum_eq, hden_eq]
      dsimp only [C2]
      have hq15467 : (s.q : ℝ) ^ 15467 = (s.q : ℝ) ^ 7 * (s.q : ℝ) ^ 15360 * (s.q : ℝ) ^ 100 := by
        rw [← pow_add, ← pow_add]
      rw [hq15467]
      have hq2048_ne : (s.q : ℝ) ^ 2048 ≠ 0 := pow_ne_zero _ hq_pos.ne'
      have hq100_ne : (s.q : ℝ) ^ 100 ≠ 0 := pow_ne_zero _ hq_pos.ne'
      have hl2048_ne : (Real.log (s.q : ℝ)) ^ 2048 ≠ 0 := pow_ne_zero _ hlog_pos.ne'
      field_simp [hKct_pos.ne', hq2048_ne, hq100_ne, hl2048_ne]
    rw [hsimp]
    have hratio : (Real.log (s.q : ℝ)) ^ 2048 / (s.q : ℝ) ^ 2048 ≤ 1 :=
      (div_le_one (pow_pos hq_pos 2048)).2 hlog_pow
    have hprod : (C2 * (s.q : ℝ) ^ 15467 * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2)) *
        ((Real.log (s.q : ℝ)) ^ 2048 / (s.q : ℝ) ^ 2048) ≤ 1 := by
      calc
        _ ≤ 1 * 1 := mul_le_mul h2 hratio (by positivity) (by norm_num)
        _ = 1 := one_mul 1
    calc
      _ ≤ 1 * ((1 / 2 : ℝ) / (s.q : ℝ) ^ 100) :=
        mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = (1 / 2 : ℝ) / (s.q : ℝ) ^ 100 := one_mul _
  refine htail2.trans ?_
  have hsplit_div :
      Cp * ((2000 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 10) ^ 1024 +
          40 * (s.q : ℝ) ^ 7 * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) *
            (5000 * (s.q : ℝ) ^ 15) ^ 1024) /
        (c_t * (s.q : ℝ) / Real.log (s.q : ℝ)) ^ 2048 =
      Cp * (2000 * (s.q : ℝ) * (Real.log (s.q : ℝ)) ^ 10) ^ 1024 /
        (c_t * (s.q : ℝ) / Real.log (s.q : ℝ)) ^ 2048 +
      Cp * (40 * (s.q : ℝ) ^ 7 * (1 / 2 : ℝ) ^ ((Real.log (s.q : ℝ)) ^ 2) *
          (5000 * (s.q : ℝ) ^ 15) ^ 1024) /
        (c_t * (s.q : ℝ) / Real.log (s.q : ℝ)) ^ 2048 := by rw [mul_add, add_div]
  rw [hsplit_div]
  have hhalf : (1 / 2 : ℝ) / (s.q : ℝ) ^ 100 + (1 / 2 : ℝ) / (s.q : ℝ) ^ 100 = 1 / (s.q : ℝ) ^ 100 := by ring
  exact (add_le_add hterm1 hterm2).trans (le_of_eq hhalf)

end RawOfferDegreeAndEfronStein

end TCC4.M2
