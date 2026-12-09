module

public import TCC4.Contracts
public import TCC4.M1_VizingAndBlocks.ReedBlocks
public import TCC4.M1_VizingAndBlocks.ExteriorBalancing
public import TCC4.M1_VizingAndBlocks.BlockRows

@[expose] public section

/-!
# Site Graph, Heavy Cliques, and Dense Decomposition (Section 2 of TCC4)

Assembles `ReedBlocks`, `ExteriorBalancing`, and `BlockRows` into the site graph `H`,
block weights, heavy-clique degree bounds, early/ordinary degree bounds, and the
ordinary pilot list-gain dichotomy, exporting `SiteGraph.build_dense_decomposition`
(Part (3) of `TCC4.M1Stmt`).
-/

namespace TCC4.M1

open scoped BigOperators
open TCC4.SpecGate ReedBlocks BlockRows

namespace SiteGraph

private lemma card_filter_dec {α : Type*} [Fintype α] (P : α → Prop)
    (d₁ d₂ : DecidablePred P) :
    (@Finset.filter α P d₁ Finset.univ).card = (@Finset.filter α P d₂ Finset.univ).card := by
  congr 1; ext x; simp

private lemma degree_eq_card_filter {V : Type*} [Fintype V]
    (H : SimpleGraph V) (x : V) (inst : Fintype (H.neighborSet x))
    [DecidablePred (H.Adj x)] :
    @SimpleGraph.degree V H x inst = (Finset.univ.filter fun y : V => H.Adj x y).card := by
  unfold SimpleGraph.degree
  congr 1
  ext y
  simp [SimpleGraph.mem_neighborFinset]

/-- Heavy-clique degree bound for any site `x`:
the number of sites sharing a small-cut heavy block (`cutRatio i < κ`, `blockWeight i · > b`)
with `x` is at most `θ * (∑ i, blockWeight i x) * q`. -/
private lemma heavy_deg_bound {SiteT : Type*} [Fintype SiteT] [DecidableEq SiteT]
    {numBlocks q : ℕ} (hq_posR : (0 : ℝ) < (q : ℝ))
    (cutRatio : Fin numBlocks → ℝ)
    (blockWeight : Fin numBlocks → SiteT → ℝ)
    (hweight_nonneg : ∀ i x, 0 ≤ blockWeight i x)
    (hweight_sum_sites : ∀ i, ∑ x : SiteT, blockWeight i x ≤ cutRatio i * (q : ℝ))
    (x : SiteT)
    (dec : DecidablePred fun y : SiteT =>
      x ≠ y ∧ ∃ i : Fin numBlocks, cutRatio i < TCC4Params.κ ∧
        TCC4Params.b < blockWeight i x ∧ TCC4Params.b < blockWeight i y) :
    ((@Finset.filter SiteT (fun y : SiteT =>
      x ≠ y ∧ ∃ i : Fin numBlocks, cutRatio i < TCC4Params.κ ∧
        TCC4Params.b < blockWeight i x ∧ TCC4Params.b < blockWeight i y) dec Finset.univ).card : ℝ) ≤
      TCC4Params.θ * (∑ i : Fin numBlocks, blockWeight i x) * (q : ℝ) := by
  classical
  let IsHeavy : SiteT → Prop := fun y =>
    x ≠ y ∧ ∃ i : Fin numBlocks, cutRatio i < TCC4Params.κ ∧
      TCC4Params.b < blockWeight i x ∧ TCC4Params.b < blockWeight i y
  let heavyBlocks := Finset.univ.filter fun i : Fin numBlocks =>
    cutRatio i < TCC4Params.κ ∧ TCC4Params.b < blockWeight i x
  have hsub : (Finset.univ.filter IsHeavy) ⊆
      heavyBlocks.biUnion fun i => Finset.univ.filter fun y : SiteT => TCC4Params.b < blockWeight i y := by
    intro y hy
    obtain ⟨_, _, i, hcut, hbx, hby⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hcut, hbx⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ y, hby⟩⟩
  have hcard_le : ((Finset.univ.filter IsHeavy).card : ℝ) ≤
      ∑ i ∈ heavyBlocks, ((Finset.univ.filter fun y : SiteT => TCC4Params.b < blockWeight i y).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hper_block : ∀ i ∈ heavyBlocks,
      ((Finset.univ.filter fun y : SiteT => TCC4Params.b < blockWeight i y).card : ℝ) ≤
        TCC4Params.θ * blockWeight i x * (q : ℝ) := by
    intro i hi
    obtain ⟨_, hcut, hbx⟩ := Finset.mem_filter.1 hi
    let Hi := Finset.univ.filter fun y : SiteT => TCC4Params.b < blockWeight i y
    have hb_pos : (0 : ℝ) < TCC4Params.b := by unfold TCC4Params.b; norm_num
    have hκ_pos : (0 : ℝ) < TCC4Params.κ := by unfold TCC4Params.κ; positivity
    have hsum_Hi : TCC4Params.b * (Hi.card : ℝ) ≤ TCC4Params.κ * (q : ℝ) := by
      calc
        TCC4Params.b * (Hi.card : ℝ)
          = ∑ _y ∈ Hi, TCC4Params.b := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ y ∈ Hi, blockWeight i y := Finset.sum_le_sum fun y hy => le_of_lt (Finset.mem_filter.1 hy).2
        _ ≤ ∑ y : SiteT, blockWeight i y :=
            Finset.sum_le_univ_sum_of_nonneg fun y => hweight_nonneg i y
        _ ≤ cutRatio i * (q : ℝ) := hweight_sum_sites i
        _ ≤ TCC4Params.κ * (q : ℝ) := by nlinarith only [hcut, hq_posR]
    have hHi_le : (Hi.card : ℝ) ≤ TCC4Params.κ / TCC4Params.b * (q : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb_pos]
      nlinarith only [hsum_Hi]
    have hθ_eq : TCC4Params.θ = TCC4Params.κ / TCC4Params.b ^ 2 := rfl
    rw [hθ_eq]
    have h1 : TCC4Params.κ / TCC4Params.b * (q : ℝ) ≤
        TCC4Params.κ / TCC4Params.b ^ 2 * blockWeight i x * (q : ℝ) := by
      have hstep : TCC4Params.κ / TCC4Params.b ≤ TCC4Params.κ / TCC4Params.b ^ 2 * blockWeight i x := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hb_pos (sq_pos_of_pos hb_pos)]
        have hmul1 : TCC4Params.κ * TCC4Params.b < TCC4Params.κ * blockWeight i x :=
          mul_lt_mul_of_pos_left hbx hκ_pos
        have hmul2 := mul_lt_mul_of_pos_right hmul1 hb_pos
        linarith only [hmul2]
      exact mul_le_mul_of_nonneg_right hstep hq_posR.le
    linarith only [hHi_le, h1]
  calc
    ((Finset.univ.filter IsHeavy).card : ℝ)
      ≤ ∑ i ∈ heavyBlocks, ((Finset.univ.filter fun y : SiteT => TCC4Params.b < blockWeight i y).card : ℝ) := hcard_le
    _ ≤ ∑ i ∈ heavyBlocks, (TCC4Params.θ * blockWeight i x * (q : ℝ)) :=
        Finset.sum_le_sum hper_block
    _ ≤ ∑ i : Fin numBlocks, (TCC4Params.θ * blockWeight i x * (q : ℝ)) := by
        refine Finset.sum_le_univ_sum_of_nonneg fun i => ?_
        have hθ0 : (0 : ℝ) ≤ TCC4Params.θ := by rw [TCC4Params.θ_eq]; norm_num
        exact mul_nonneg (mul_nonneg hθ0 (hweight_nonneg i x)) hq_posR.le
    _ = TCC4Params.θ * (∑ i : Fin numBlocks, blockWeight i x) * (q : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_mul]

/-- Ordinary-site degree bound in `H`: every ordinary site `v ∈ S` has `deg_H(v) ≤ d`. -/
private lemma site_deg_ord {N d numBlocks numEarly : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin N, G.degree v = d)
    (S : Finset (Fin N))
    (lateVerts : Fin numBlocks → Finset (Fin N))
    (siteMem : ({v : Fin N // v ∈ S} ⊕ Fin numEarly) → Finset (Fin N))
    (H : SimpleGraph ({v : Fin N // v ∈ S} ⊕ Fin numEarly))
    (IsHeavyAdj : ({v : Fin N // v ∈ S} ⊕ Fin numEarly) →
      ({v : Fin N // v ∈ S} ⊕ Fin numEarly) → Prop)
    (hsiteMem_disj : Pairwise fun x y => Disjoint (siteMem x) (siteMem y))
    (hlate_disj_site : ∀ i x, Disjoint (lateVerts i) (siteMem x))
    (hH_ord_cases : ∀ (v : {v : Fin N // v ∈ S}) (y : {v : Fin N // v ∈ S} ⊕ Fin numEarly),
      H.Adj (.inl v) y → (∃ w ∈ siteMem y, G.Adj v.1 w) ∨ IsHeavyAdj (.inl v) y)
    (v : {v : Fin N // v ∈ S})
    (inst : Fintype (H.neighborSet (.inl v)))
    (hheavy_le : ∀ (dec : DecidablePred fun y => IsHeavyAdj (.inl v) y),
      ((@Finset.filter _ (fun y => IsHeavyAdj (.inl v) y) dec Finset.univ).card : ℝ) ≤
        TCC4Params.θ * (degIn G (Finset.univ.biUnion lateVerts) v.1 : ℝ)) :
    @SimpleGraph.degree _ H (.inl v) inst ≤ d := by
  classical
  let SiteT := {v : Fin N // v ∈ S} ⊕ Fin numEarly
  let Lall : Finset (Fin N) := Finset.univ.biUnion lateVerts
  rw [degree_eq_card_filter H (.inl v) inst]
  let realN := Finset.univ.filter fun y : SiteT => ∃ w ∈ siteMem y, G.Adj v.1 w
  let heavyN := Finset.univ.filter fun y : SiteT => IsHeavyAdj (.inl v) y
  have hsub : (Finset.univ.filter fun y : SiteT => H.Adj (.inl v) y) ⊆ realN ∪ heavyN := by
    intro y hy
    rcases hH_ord_cases v y (Finset.mem_filter.1 hy).2 with hreal | hhv
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ y, hreal⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ y, hhv⟩)
  have hreal_le : realN.card ≤ degOut G Lall v.1 := by
    unfold degOut
    refine Finset.card_le_card_of_injOn
      (fun y => if h : ∃ w ∈ siteMem y, G.Adj v.1 w then Classical.choose h else v.1) ?_ ?_
    · intro y hy
      have h : ∃ w ∈ siteMem y, G.Adj v.1 w := (Finset.mem_filter.1 hy).2
      simp only [h, dite_true]
      obtain ⟨hwM, hadj⟩ := Classical.choose_spec h
      have hwNotL : Classical.choose h ∉ Lall := by
        intro hwL
        rcases Finset.mem_biUnion.1 hwL with ⟨i, _, hwLi⟩
        exact Finset.disjoint_left.1 (hlate_disj_site i y) hwLi hwM
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hwNotL, hadj⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      have h1 : ∃ w ∈ siteMem y₁, G.Adj v.1 w := (Finset.mem_filter.1 hy₁).2
      have h2 : ∃ w ∈ siteMem y₂, G.Adj v.1 w := (Finset.mem_filter.1 hy₂).2
      simp only [h1, h2, dite_true] at heq
      by_contra hne
      exact Finset.disjoint_left.1 (hsiteMem_disj hne)
        (Classical.choose_spec h1).1 (heq ▸ (Classical.choose_spec h2).1)
  have hheavy_le' : (heavyN.card : ℝ) ≤ TCC4Params.θ * (degIn G Lall v.1 : ℝ) := hheavy_le _
  have hcard_R : ((Finset.univ.filter fun y : SiteT => H.Adj (.inl v) y).card : ℝ) ≤ (d : ℝ) := by
    have h1 : (Finset.univ.filter fun y : SiteT => H.Adj (.inl v) y).card ≤ realN.card + heavyN.card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h1R : ((Finset.univ.filter fun y : SiteT => H.Adj (.inl v) y).card : ℝ) ≤
        (realN.card : ℝ) + (heavyN.card : ℝ) := by exact_mod_cast h1
    have hrealR : (realN.card : ℝ) ≤ (degOut G Lall v.1 : ℝ) := by exact_mod_cast hreal_le
    have hsum_d := degIn_add_degOut G hreg Lall v.1
    have hsumR : (degIn G Lall v.1 : ℝ) + (degOut G Lall v.1 : ℝ) = (d : ℝ) := by exact_mod_cast hsum_d
    have hθ_le1 : TCC4Params.θ ≤ 1 := by rw [TCC4Params.θ_eq]; norm_num
    have hdL0 : (0 : ℝ) ≤ (degIn G Lall v.1 : ℝ) := Nat.cast_nonneg _
    nlinarith only [h1R, hrealR, hheavy_le', hsumR, hθ_le1, hdL0]
  exact_mod_cast hcard_R

/-- Early-site degree bound in `H`: every early site `e` has `deg_H(e) ≤ p.D_e * q`. -/
private lemma site_deg_early (p : TCC4Params) {N d numBlocks numEarly : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (S : Finset (Fin N))
    (blockVerts : Fin numBlocks → Finset (Fin N))
    (lateVerts : Fin numBlocks → Finset (Fin N))
    (hblocks_disj : Pairwise fun i j => Disjoint (blockVerts i) (blockVerts j))
    (hS_disj : ∀ i, Disjoint S (blockVerts i))
    (earlyBlock : Fin numEarly → Fin numBlocks)
    (earlyMembers : Fin numEarly → Finset (Fin N))
    (siteMem : ({v : Fin N // v ∈ S} ⊕ Fin numEarly) → Finset (Fin N))
    (hsiteMem_inl : ∀ v, siteMem (.inl v) = {v.1})
    (hsiteMem_inr : ∀ e, siteMem (.inr e) = earlyMembers e)
    (hearly_sub : ∀ e, earlyMembers e ⊆ blockVerts (earlyBlock e))
    (hearly_card_lo : ∀ e, 1 ≤ (earlyMembers e).card)
    (hearly_disj : Pairwise fun e₁ e₂ => Disjoint (earlyMembers e₁) (earlyMembers e₂))
    (hlate_def : ∀ i v, v ∈ lateVerts i ↔
      v ∈ blockVerts i ∧ ∀ e : Fin numEarly, earlyBlock e = i → v ∉ earlyMembers e)
    (hearly_members_le : ∀ i, (((blockVerts i \ lateVerts i).card : ℕ) : ℝ) ≤
      (51 : ℝ) / 1000 * p.ζ * ((d + 1 : ℕ) : ℝ))
    (H : SimpleGraph ({v : Fin N // v ∈ S} ⊕ Fin numEarly))
    (IsHeavyAdj : ({v : Fin N // v ∈ S} ⊕ Fin numEarly) →
      ({v : Fin N // v ∈ S} ⊕ Fin numEarly) → Prop)
    (hsiteMem_disj : Pairwise fun x y => Disjoint (siteMem x) (siteMem y))
    (hH_early_cases : ∀ (e : Fin numEarly) (y : {v : Fin N // v ∈ S} ⊕ Fin numEarly),
      H.Adj (.inr e) y →
        (∃ u ∈ earlyMembers e, ∃ w ∈ siteMem y, G.Adj u w) ∨
        (∃ e' : Fin numEarly, y = .inr e' ∧ earlyBlock e' = earlyBlock e) ∨
        IsHeavyAdj (.inr e) y)
    (e : Fin numEarly)
    (inst : Fintype (H.neighborSet (.inr e)))
    (hearly_sum_ext : (∑ u ∈ earlyMembers e, (degOut G (blockVerts (earlyBlock e)) u : ℝ)) ≤
      2 * p.t_e * ((d + 1 : ℕ) : ℝ))
    (hheavy_le : ∀ (dec : DecidablePred fun y => IsHeavyAdj (.inr e) y),
      ((@Finset.filter _ (fun y => IsHeavyAdj (.inr e) y) dec Finset.univ).card : ℝ) ≤
        TCC4Params.θ * ((d + 1 : ℕ) : ℝ)) :
    ((@SimpleGraph.degree _ H (.inr e) inst : ℕ) : ℝ) ≤
      p.D_e * ((d + 1 : ℕ) : ℝ) := by
  classical
  let q : ℕ := d + 1
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (Nat.succ_pos d)
  let SiteT := {v : Fin N // v ∈ S} ⊕ Fin numEarly
  obtain ⟨u₀, _⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hearly_card_lo e))
  rw [degree_eq_card_filter H (.inr e) inst]
  let j := earlyBlock e
  let realOut := Finset.univ.filter fun y : SiteT =>
    Disjoint (siteMem y) (blockVerts j) ∧ ∃ u ∈ earlyMembers e, ∃ w ∈ siteMem y, G.Adj u w
  let sameBlk := Finset.univ.filter fun y : SiteT => ∃ e' : Fin numEarly, y = .inr e' ∧ earlyBlock e' = j
  let heavyN := Finset.univ.filter fun y : SiteT => IsHeavyAdj (.inr e) y
  have hsub : (Finset.univ.filter fun y : SiteT => H.Adj (.inr e) y) ⊆ (realOut ∪ sameBlk) ∪ heavyN := by
    intro y hy
    rcases hH_early_cases e y (Finset.mem_filter.1 hy).2 with ⟨u, hu, w, hw, hadj⟩ | ⟨e', rfl, hb⟩ | hhv
    · cases y with
      | inl v =>
        have hdisj : Disjoint (siteMem (.inl v)) (blockVerts j) := by
          rw [hsiteMem_inl, Finset.disjoint_singleton_left]
          exact Finset.disjoint_left.1 (hS_disj j) v.2
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hdisj, u, hu, w, hw, hadj⟩))
      | inr e' =>
        by_cases hb' : earlyBlock e' = j
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, e', rfl, hb'⟩))
        · have hdisj : Disjoint (siteMem (.inr e')) (blockVerts j) := by
            rw [hsiteMem_inr]
            exact (hblocks_disj hb').mono_left (hearly_sub e')
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hdisj, u, hu, w, hw, hadj⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, e', rfl, hb⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hhv⟩)
  have hrealOut_le : (realOut.card : ℝ) ≤ 2 * p.t_e * (q : ℝ) := by
    let extPairs := (earlyMembers e).sigma fun u =>
      Finset.univ.filter fun w : Fin N => w ∉ blockVerts j ∧ G.Adj u w
    have hcard_le : realOut.card ≤ extPairs.card := by
      refine Finset.card_le_card_of_injOn
        (fun y => if h : ∃ u ∈ earlyMembers e, ∃ w ∈ siteMem y, G.Adj u w then
            ⟨Classical.choose h, Classical.choose (Classical.choose_spec h).2⟩
          else ⟨u₀, u₀⟩) ?_ ?_
      · intro y hy
        obtain ⟨_, hdisj, hex⟩ := Finset.mem_filter.1 hy
        simp only [hex, dite_true]
        have huE := (Classical.choose_spec hex).1
        obtain ⟨hwM, hadj⟩ := Classical.choose_spec (Classical.choose_spec hex).2
        have hwNot : Classical.choose (Classical.choose_spec hex).2 ∉ blockVerts j :=
          Finset.disjoint_left.1 hdisj hwM
        exact Finset.mem_sigma.2 ⟨huE, Finset.mem_filter.2 ⟨Finset.mem_univ _, hwNot, hadj⟩⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 := (Finset.mem_filter.1 hy₁).2.2
        have h2 := (Finset.mem_filter.1 hy₂).2.2
        simp only [h1, h2, dite_true, Sigma.mk.inj_iff, heq_eq_eq] at heq
        have hw1 := (Classical.choose_spec (Classical.choose_spec h1).2).1
        have hw2 := (Classical.choose_spec (Classical.choose_spec h2).2).1
        by_contra hne
        exact Finset.disjoint_left.1 (hsiteMem_disj hne) hw1 (heq.2 ▸ hw2)
    have hext_card : extPairs.card = ∑ u ∈ earlyMembers e, degOut G (blockVerts j) u :=
      Finset.card_sigma _ _
    have h1R : (realOut.card : ℝ) ≤ ∑ u ∈ earlyMembers e, (degOut G (blockVerts j) u : ℝ) := by
      exact_mod_cast (hext_card ▸ hcard_le)
    exact le_trans h1R hearly_sum_ext
  have hsameBlk_le : (sameBlk.card : ℝ) ≤ TCC4Params.ν * (q : ℝ) := by
    have hcard_le : sameBlk.card ≤ (blockVerts j \ lateVerts j).card := by
      refine Finset.card_le_card_of_injOn
        (fun y => match y with
          | .inr e' =>
              if h : (earlyMembers e').Nonempty then Classical.choose h else u₀
          | .inl _ => u₀) ?_ ?_
      · intro y hy
        rcases (Finset.mem_filter.1 hy).2 with ⟨e', rfl, hb'⟩
        have hne : (earlyMembers e').Nonempty :=
          Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hearly_card_lo e'))
        simp only [hne, dite_true]
        have hvE : Classical.choose hne ∈ earlyMembers e' := Classical.choose_spec hne
        have hvB : Classical.choose hne ∈ blockVerts j := hb' ▸ hearly_sub e' hvE
        have hvNotL : Classical.choose hne ∉ lateVerts j := fun hvL =>
          ((hlate_def j _).1 hvL).2 e' hb' hvE
        exact Finset.mem_sdiff.2 ⟨hvB, hvNotL⟩
      · intro y₁ hy₁ y₂ hy₂ heq
        rcases (Finset.mem_filter.1 hy₁).2 with ⟨e₁, rfl, _⟩
        rcases (Finset.mem_filter.1 hy₂).2 with ⟨e₂, rfl, _⟩
        have hne1 : (earlyMembers e₁).Nonempty :=
          Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hearly_card_lo e₁))
        have hne2 : (earlyMembers e₂).Nonempty :=
          Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hearly_card_lo e₂))
        simp only [hne1, hne2, dite_true] at heq
        by_contra hne
        have hne' : e₁ ≠ e₂ := fun h => hne (congrArg Sum.inr h)
        exact Finset.disjoint_left.1 (hearly_disj hne')
          (Classical.choose_spec hne1) (heq ▸ Classical.choose_spec hne2)
    have h1R : (sameBlk.card : ℝ) ≤ (((blockVerts j \ lateVerts j).card : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    have h2 := hearly_members_le j
    have hν : (51 : ℝ) / 1000 * p.ζ ≤ TCC4Params.ν := by
      unfold TCC4Params.ν; nlinarith only [p.hζ_le]
    nlinarith only [h1R, h2, hν, hq_posR]
  have hheavy_le' : (heavyN.card : ℝ) ≤ TCC4Params.θ * (q : ℝ) := hheavy_le _
  have htot : (Finset.univ.filter fun y : SiteT => H.Adj (.inr e) y).card ≤
      realOut.card + sameBlk.card + heavyN.card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (realOut ∪ sameBlk) heavyN
    have h3 := Finset.card_union_le realOut sameBlk
    omega
  have htotR : ((Finset.univ.filter fun y : SiteT => H.Adj (.inr e) y).card : ℝ) ≤
      (realOut.card : ℝ) + (sameBlk.card : ℝ) + (heavyN.card : ℝ) := by exact_mod_cast htot
  unfold TCC4Params.D_e
  linarith only [htotR, hrealOut_le, hsameBlk_le, hheavy_le']

/-- Unified ordinary pilot list-gain dichotomy on `H_o = H[S]`. -/
private lemma ordinary_pilot_gain (p : TCC4Params) {N d : ℕ}
    (hd_ge : 100000 ≤ d)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin N, G.degree v = d)
    (S : Finset (Fin N))
    (hS_sparse : ∀ v ∈ S, p.ε₀ * ((d.choose 2 : ℕ) : ℝ) ≤ (neighborhoodNonedgeCount G v : ℝ))
    (Ho : SimpleGraph {v : Fin N // v ∈ S})
    (IsHeavyOrd : {v : Fin N // v ∈ S} → {v : Fin N // v ∈ S} → Prop)
    (hHo_iff : ∀ u w : {v : Fin N // v ∈ S},
      Ho.Adj u w ↔ G.Adj u.1 w.1 ∨ IsHeavyOrd u w)
    (hHeavy_symm : ∀ u w, IsHeavyOrd u w → IsHeavyOrd w u)
    (hHo_heavy_le : ∀ (u : {v : Fin N // v ∈ S})
      (dec : DecidablePred fun w => IsHeavyOrd u w),
      ((@Finset.filter _ (fun w : {v : Fin N // v ∈ S} => IsHeavyOrd u w) dec Finset.univ).card : ℝ) ≤
        TCC4Params.θ * (degIn G (Finset.univ \ S) u.1 : ℝ))
    (v : {v : Fin N // v ∈ S})
    (instDeg : Fintype (Ho.neighborSet v))
    (decHo : DecidableRel Ho.Adj) :
    ((@SimpleGraph.degree _ Ho v instDeg : ℕ) : ℝ) ≤
      (1 - (199 : ℝ) / 1000 * p.ε₀) * (d : ℝ) ∨
    (298 : ℝ) / 1000 * p.ε₀ * ((p.mainN (d + 1) : ℝ) ^ 2) ≤
      (@neighborhoodNonedgeCount _ _ _ Ho decHo v : ℝ) ∨
    2 * p.σ ≤ TCC4Params.g * (1 - p.Dstar * (d : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
  classical
  let Dall : Finset (Fin N) := Finset.univ \ S
  let dD := degIn G Dall v.1
  have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
  have hε_pos : 0 < p.ε₀ := p.ε₀_pos
  have hθ_eq : TCC4Params.θ = (1 : ℝ) / 400000 := TCC4Params.θ_eq
  by_cases hdD_big : (20 : ℝ) / 100 * p.ε₀ * (d : ℝ) ≤ (dD : ℝ)
  · left
    rw [degree_eq_card_filter Ho v instDeg]
    let realHo := Finset.univ.filter fun w : {x : Fin N // x ∈ S} => G.Adj v.1 w.1
    let heavyHo := Finset.univ.filter fun w : {x : Fin N // x ∈ S} => IsHeavyOrd v w
    have hsub : (Finset.univ.filter fun w : {x : Fin N // x ∈ S} => Ho.Adj v w) ⊆ realHo ∪ heavyHo := by
      intro w hw
      rcases (hHo_iff v w).1 (Finset.mem_filter.1 hw).2 with hreal | hhv
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ w, hreal⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ w, hhv⟩)
    have hrealHo_le : realHo.card ≤ degOut G Dall v.1 := by
      unfold degOut
      refine Finset.card_le_card_of_injOn (fun w : {x : Fin N // x ∈ S} => w.1) ?_ ?_
      · intro w hw
        have hwNotD : w.1 ∉ Dall := fun hD => (Finset.mem_sdiff.1 hD).2 w.2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ w.1, hwNotD, (Finset.mem_filter.1 hw).2⟩
      · intro w₁ _ w₂ _ h; exact Subtype.ext h
    have hcard_le : (Finset.univ.filter fun w : {x : Fin N // x ∈ S} => Ho.Adj v w).card ≤
        degOut G Dall v.1 + heavyHo.card :=
      le_trans (le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _))
        (Nat.add_le_add_right hrealHo_le _)
    have hcardR : ((Finset.univ.filter fun w : {x : Fin N // x ∈ S} => Ho.Adj v w).card : ℝ) ≤
        (degOut G Dall v.1 : ℝ) + (heavyHo.card : ℝ) := by exact_mod_cast hcard_le
    have hsum := degIn_add_degOut G hreg Dall v.1
    have hsumR : (dD : ℝ) + (degOut G Dall v.1 : ℝ) = (d : ℝ) := by exact_mod_cast hsum
    have hhv : (heavyHo.card : ℝ) ≤ TCC4Params.θ * (dD : ℝ) := hHo_heavy_le v _
    rw [hθ_eq] at hhv
    linarith only [hcardR, hsumR, hhv, hdD_big]
  · right; left
    have hdD_lt : (dD : ℝ) < (20 : ℝ) / 100 * p.ε₀ * (d : ℝ) := lt_of_not_ge hdD_big
    let MG_set : Finset (Sym2 (Fin N)) :=
      Finset.univ.filter fun e : Sym2 (Fin N) => ¬ e.IsDiag ∧ e ∉ G.edgeSet ∧ ∀ u ∈ e, G.Adj v.1 u
    have hMG_card : neighborhoodNonedgeCount G v.1 = MG_set.card := by
      unfold neighborhoodNonedgeCount
      exact congrArg Finset.card (by ext e; simp [MG_set])
    let Mo_set : Finset (Sym2 {x : Fin N // x ∈ S}) :=
      Finset.univ.filter fun e => ¬ e.IsDiag ∧ e ∉ Ho.edgeSet ∧ ∀ u ∈ e, Ho.Adj v u
    have hMo_card : @neighborhoodNonedgeCount _ _ _ Ho decHo v = Mo_set.card := by
      unfold neighborhoodNonedgeCount
      exact congrArg Finset.card (by ext e; simp [Mo_set])
    let MG_touchD := MG_set.filter fun e => ∃ u ∈ e, u ∈ Dall
    let MG_inS := MG_set.filter fun e => ∀ u ∈ e, u ∈ S
    let MG_heavy := MG_inS.filter fun e =>
      ∃ u ∈ e, ∃ w ∈ e, u ≠ w ∧ ∃ hu : u ∈ S, ∃ hw : w ∈ S, IsHeavyOrd ⟨u, hu⟩ ⟨w, hw⟩
    let MG_good := MG_inS.filter fun e =>
      ¬ ∃ u ∈ e, ∃ w ∈ e, u ≠ w ∧ ∃ hu : u ∈ S, ∃ hw : w ∈ S, IsHeavyOrd ⟨u, hu⟩ ⟨w, hw⟩
    have hMG_cover : MG_set.card ≤ MG_touchD.card + MG_heavy.card + MG_good.card := by
      have hsub : MG_set ⊆ MG_touchD ∪ (MG_heavy ∪ MG_good) := by
        intro e he
        by_cases hD : ∃ u ∈ e, u ∈ Dall
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨he, hD⟩)
        · have hS : ∀ u ∈ e, u ∈ S := by
            intro u hu
            by_contra hnotS
            exact hD ⟨u, hu, Finset.mem_sdiff.2 ⟨Finset.mem_univ u, hnotS⟩⟩
          have heS : e ∈ MG_inS := Finset.mem_filter.2 ⟨he, hS⟩
          by_cases hh : ∃ u ∈ e, ∃ w ∈ e, u ≠ w ∧ ∃ hu : u ∈ S, ∃ hw : w ∈ S,
              IsHeavyOrd ⟨u, hu⟩ ⟨w, hw⟩
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨heS, hh⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨heS, hh⟩))
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le MG_touchD (MG_heavy ∪ MG_good)
      have h3 := Finset.card_union_le MG_heavy MG_good
      omega
    have htouchD_le : MG_touchD.card ≤ dD * d := by
      let P := (Dall.filter (G.Adj v.1)) ×ˢ (G.neighborFinset v.1)
      have hP_card : P.card = dD * d := by
        rw [Finset.card_product, G.card_neighborFinset_eq_degree, hreg v.1]; rfl
      rw [← hP_card]
      have hsurj : MG_touchD ⊆ P.image (fun pair => s(pair.1, pair.2)) := by
        intro e he
        obtain ⟨heMG, u, hu_e, huD⟩ := Finset.mem_filter.1 he
        obtain ⟨_, _, _, hall⟩ := Finset.mem_filter.1 heMG
        induction e using Sym2.ind with
        | _ a b =>
          have hu_or : u = a ∨ u = b := by simpa [Sym2.mem_iff] using hu_e
          rcases hu_or with rfl | rfl
          · exact Finset.mem_image.2 ⟨(u, b), Finset.mem_product.2
              ⟨Finset.mem_filter.2 ⟨huD, hall u (Sym2.mem_mk_left u b)⟩,
               (G.mem_neighborFinset v.1 b).2 (hall b (Sym2.mem_mk_right u b))⟩, rfl⟩
          · exact Finset.mem_image.2 ⟨(u, a), Finset.mem_product.2
              ⟨Finset.mem_filter.2 ⟨huD, hall u (Sym2.mem_mk_right a u)⟩,
               (G.mem_neighborFinset v.1 a).2 (hall a (Sym2.mem_mk_left a u))⟩, Sym2.eq_swap⟩
      exact le_trans (Finset.card_le_card hsurj) Finset.card_image_le
    have hgood_le : MG_good.card ≤ Mo_set.card := by
      let mkSub : Fin N → {x : Fin N // x ∈ S} := fun u =>
        if h : u ∈ S then ⟨u, h⟩ else v
      refine Finset.card_le_card_of_injOn (fun e => Sym2.map mkSub e) ?_ ?_
      · intro e he
        obtain ⟨heS, hnotHeavy⟩ := Finset.mem_filter.1 he
        obtain ⟨heMG, hallS⟩ := Finset.mem_filter.1 heS
        obtain ⟨_, hnd, hneG, hallN⟩ := Finset.mem_filter.1 heMG
        induction e using Sym2.ind with
        | _ a b =>
          have haS : a ∈ S := hallS a (Sym2.mem_mk_left a b)
          have hbS : b ∈ S := hallS b (Sym2.mem_mk_right a b)
          have hab_ne : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
          have hma : mkSub a = ⟨a, haS⟩ := by simp [mkSub, haS]
          have hmb : mkSub b = ⟨b, hbS⟩ := by simp [mkSub, hbS]
          change s(mkSub a, mkSub b) ∈ Mo_set
          rw [hma, hmb]
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · rw [Sym2.mk_isDiag_iff]; intro h; exact hab_ne (congrArg Subtype.val h)
          · intro hHo
            rcases (hHo_iff ⟨a, haS⟩ ⟨b, hbS⟩).1 (Ho.mem_edgeSet.1 hHo) with hG | hhv
            · exact hneG (G.mem_edgeSet.2 hG)
            · exact hnotHeavy ⟨a, Sym2.mem_mk_left a b, b, Sym2.mem_mk_right a b,
                hab_ne, haS, hbS, hhv⟩
          · intro x hx
            have hxor : x = ⟨a, haS⟩ ∨ x = ⟨b, hbS⟩ := by simpa [Sym2.mem_iff] using hx
            rcases hxor with rfl | rfl
            · exact (hHo_iff v ⟨a, haS⟩).2 (Or.inl (hallN a (Sym2.mem_mk_left a b)))
            · exact (hHo_iff v ⟨b, hbS⟩).2 (Or.inl (hallN b (Sym2.mem_mk_right a b)))
      · intro e₁ he₁ e₂ he₂ heq
        dsimp only at heq
        have hallS1 := (Finset.mem_filter.1 (Finset.mem_filter.1 he₁).1).2
        have hallS2 := (Finset.mem_filter.1 (Finset.mem_filter.1 he₂).1).2
        have hback : ∀ e, (∀ u ∈ e, u ∈ S) → Sym2.map Subtype.val (Sym2.map mkSub e) = e := by
          intro e hall
          induction e using Sym2.ind with
          | _ a b =>
            have ha := hall a (Sym2.mem_mk_left a b)
            have hb := hall b (Sym2.mem_mk_right a b)
            change s((mkSub a).1, (mkSub b).1) = s(a, b)
            simp [mkSub, ha, hb]
        rw [← hback e₁ hallS1, ← hback e₂ hallS2, heq]
    have hheavy_le : 2 * (MG_heavy.card : ℝ) ≤
        TCC4Params.θ * ((d : ℝ) * (dD : ℝ) + 2 * (neighborhoodNonedgeCount G v.1 : ℝ)) := by
      let NS : Finset {x : Fin N // x ∈ S} := Finset.univ.filter fun u => G.Adj v.1 u.1
      let HP := NS.sigma fun u => Finset.univ.filter fun w : {x : Fin N // x ∈ S} => IsHeavyOrd u w
      have hHP_card : HP.card = ∑ u ∈ NS, (Finset.univ.filter fun w : {x : Fin N // x ∈ S} => IsHeavyOrd u w).card :=
        Finset.card_sigma _ _
      have h2_le_HP : 2 * MG_heavy.card ≤ HP.card := by
        have hfiber : ∀ e ∈ MG_heavy, 2 ≤ (HP.filter fun pair => s(pair.1.1, pair.2.1) = e).card := by
          intro e he
          obtain ⟨heS, u, hu_e, w, hw_e, huw_ne, huS, hwS, hhv⟩ := Finset.mem_filter.1 he
          obtain ⟨heMG, _⟩ := Finset.mem_filter.1 heS
          obtain ⟨_, _, _, hallN⟩ := Finset.mem_filter.1 heMG
          have he_eq : e = s(u, w) := by
            induction e using Sym2.ind with
            | _ a b =>
              have h1 : u = a ∨ u = b := by simpa [Sym2.mem_iff] using hu_e
              have h2 : w = a ∨ w = b := by simpa [Sym2.mem_iff] using hw_e
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
              · exact absurd rfl huw_ne
              · rfl
              · exact Sym2.eq_swap
              · exact absurd rfl huw_ne
          let u' : {x : Fin N // x ∈ S} := ⟨u, huS⟩
          let w' : {x : Fin N // x ∈ S} := ⟨w, hwS⟩
          have hp1 : ⟨u', w'⟩ ∈ HP.filter (fun pair => s(pair.1.1, pair.2.1) = e) :=
            Finset.mem_filter.2 ⟨Finset.mem_sigma.2
              ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hallN u hu_e⟩,
               Finset.mem_filter.2 ⟨Finset.mem_univ _, hhv⟩⟩, he_eq.symm⟩
          have hp2 : ⟨w', u'⟩ ∈ HP.filter (fun pair => s(pair.1.1, pair.2.1) = e) :=
            Finset.mem_filter.2 ⟨Finset.mem_sigma.2
              ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hallN w hw_e⟩,
               Finset.mem_filter.2 ⟨Finset.mem_univ _, hHeavy_symm u' w' hhv⟩⟩,
              Sym2.eq_swap.trans he_eq.symm⟩
          have hne_p : (⟨u', w'⟩ : Σ _ : {x : Fin N // x ∈ S}, {x : Fin N // x ∈ S}) ≠ ⟨w', u'⟩ := by
            intro h; exact huw_ne (congrArg Subtype.val (Sigma.mk.inj h).1)
          have hpair_sub : ({⟨u', w'⟩, ⟨w', u'⟩} : Finset _) ⊆ HP.filter fun pair => s(pair.1.1, pair.2.1) = e := by
            intro pair hp
            rcases Finset.mem_insert.1 hp with rfl | h2
            · exact hp1
            · rw [Finset.mem_singleton.1 h2]; exact hp2
          exact le_trans (by rw [Finset.card_pair hne_p]) (Finset.card_le_card hpair_sub)
        calc
          2 * MG_heavy.card = ∑ _e ∈ MG_heavy, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ e ∈ MG_heavy, (HP.filter fun pair => s(pair.1.1, pair.2.1) = e).card := Finset.sum_le_sum hfiber
          _ = (MG_heavy.biUnion fun e => HP.filter fun pair => s(pair.1.1, pair.2.1) = e).card := by
              symm
              refine Finset.card_biUnion fun e₁ _ e₂ _ hne => ?_
              change Disjoint _ _
              rw [Finset.disjoint_left]; intro pair h1 h2
              exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
          _ ≤ HP.card := Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ => Finset.filter_subset _ _)
      let Xv := insert v.1 (G.neighborFinset v.1)
      have hdegD_u : ∀ u ∈ NS, degIn G Dall u.1 ≤ dD + degOut G Xv u.1 := by
        intro u _
        unfold degIn degOut dD
        have hsub : Dall.filter (G.Adj u.1) ⊆ Dall.filter (G.Adj v.1) ∪
            Finset.univ.filter (fun w => w ∉ Xv ∧ G.Adj u.1 w) := by
          intro w hw
          obtain ⟨hwD, hadj⟩ := Finset.mem_filter.1 hw
          by_cases hwN : G.Adj v.1 w
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hwD, hwN⟩)
          · have hw_ne_v : w ≠ v.1 := fun h => (Finset.mem_sdiff.1 (h ▸ hwD)).2 v.2
            have hwNotXv : w ∉ Xv := by
              simp only [Xv, Finset.mem_insert, G.mem_neighborFinset, not_or]
              exact ⟨hw_ne_v, hwN⟩
            exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ w, hwNotXv, hadj⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hNS_card : NS.card ≤ d := by
        have h1 : NS.card ≤ (G.neighborFinset v.1).card :=
          Finset.card_le_card_of_injOn (fun u : {x : Fin N // x ∈ S} => u.1)
            (fun u hu => (G.mem_neighborFinset _ _).2 (Finset.mem_filter.1 hu).2)
            (fun _ _ _ _ h => Subtype.ext h)
        rwa [G.card_neighborFinset_eq_degree, hreg v.1] at h1
      have hsum_degD : ∑ u ∈ NS, degIn G Dall u.1 ≤ d * dD + 2 * neighborhoodNonedgeCount G v.1 := by
        have h1 : ∑ u ∈ NS, degIn G Dall u.1 ≤ ∑ u ∈ NS, (dD + degOut G Xv u.1) :=
          Finset.sum_le_sum hdegD_u
        have h2 : ∑ u ∈ NS, degOut G Xv u.1 ≤ cutCount G Xv := by
          rw [cutCount_eq_sum_degOut G Xv]
          calc
            ∑ u ∈ NS, degOut G Xv u.1
              = ∑ w ∈ NS.image Subtype.val, degOut G Xv w := by
                  symm; exact Finset.sum_image fun _ _ _ _ h => Subtype.ext h
            _ ≤ ∑ w ∈ Xv, degOut G Xv w := by
                  refine Finset.sum_le_sum_of_subset fun w hw => ?_
                  rcases Finset.mem_image.1 hw with ⟨u, hu, rfl⟩
                  exact Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).2 (Finset.mem_filter.1 hu).2)
        rw [cutCount_closedNbhd G hreg v.1] at h2
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
        have h3 : NS.card * dD ≤ d * dD := Nat.mul_le_mul_right dD hNS_card
        omega
      calc
        2 * (MG_heavy.card : ℝ)
          ≤ (HP.card : ℝ) := by exact_mod_cast h2_le_HP
        _ = ∑ u ∈ NS, ((Finset.univ.filter fun w : {x : Fin N // x ∈ S} => IsHeavyOrd u w).card : ℝ) := by
            exact_mod_cast hHP_card
        _ ≤ ∑ u ∈ NS, (TCC4Params.θ * (degIn G Dall u.1 : ℝ)) :=
            Finset.sum_le_sum fun u _ => hHo_heavy_le u _
        _ = TCC4Params.θ * (∑ u ∈ NS, (degIn G Dall u.1 : ℝ)) := by rw [Finset.mul_sum]
        _ ≤ TCC4Params.θ * ((d : ℝ) * (dD : ℝ) + 2 * (neighborhoodNonedgeCount G v.1 : ℝ)) := by
            have hsumR : (∑ u ∈ NS, (degIn G Dall u.1 : ℝ)) ≤
                (d : ℝ) * (dD : ℝ) + 2 * (neighborhoodNonedgeCount G v.1 : ℝ) := by exact_mod_cast hsum_degD
            have hθ0 : (0 : ℝ) ≤ TCC4Params.θ := by rw [hθ_eq]; norm_num
            exact mul_le_mul_of_nonneg_left hsumR hθ0
    have hsp := hS_sparse v.1 v.2
    have hchoose : ((d.choose 2 : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have h2 : 2 ∣ d * (d - 1) := Nat.even_mul_pred_self d |>.two_dvd
      rw [Nat.cast_div h2 (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d)]
      simp
    have hMG_lo : p.ε₀ * (d : ℝ) * ((d : ℝ) - 1) / 2 ≤ (neighborhoodNonedgeCount G v.1 : ℝ) := by
      rw [hchoose] at hsp; linarith only [hsp]
    have hMo_lo : (1 - TCC4Params.θ) * (neighborhoodNonedgeCount G v.1 : ℝ) -
        (1 + TCC4Params.θ / 2) * ((dD : ℝ) * (d : ℝ)) ≤ (Mo_set.card : ℝ) := by
      have hc1 : (neighborhoodNonedgeCount G v.1 : ℝ) ≤
          (MG_touchD.card : ℝ) + (MG_heavy.card : ℝ) + (Mo_set.card : ℝ) := by
        rw [hMG_card]
        exact_mod_cast (le_trans hMG_cover (Nat.add_le_add_left hgood_le _))
      have hcA : (MG_touchD.card : ℝ) ≤ (dD : ℝ) * (d : ℝ) := by exact_mod_cast htouchD_le
      linarith only [hc1, hcA, hheavy_le]
    rw [hMo_card]
    have hmainN_le : (p.mainN (d + 1) : ℝ) ≤ (d : ℝ) + 1 := by
      have h1 : p.mainN (d + 1) ≤ d + 1 := Nat.sub_le (d + 1) (p.rq (d + 1))
      exact_mod_cast h1
    have hmainN_sq : (p.mainN (d + 1) : ℝ) ^ 2 ≤ ((d : ℝ) + 1) ^ 2 := by
      have h0 : (0 : ℝ) ≤ (p.mainN (d + 1) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hmainN_le, h0]
    have hd_ge_R : (100000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge
    have hsq_ratio : ((d : ℝ) + 1) ^ 2 ≤ (10001 : ℝ) / 10000 * ((d : ℝ) ^ 2) := by
      nlinarith only [hd_ge_R]
    have hsub1 : (9999 : ℝ) / 10000 * ((d : ℝ) ^ 2) ≤ (d : ℝ) * ((d : ℝ) - 1) := by
      nlinarith only [hd_ge_R]
    have hMG_d2 : (9999 : ℝ) / 20000 * (p.ε₀ * ((d : ℝ) ^ 2)) ≤ (neighborhoodNonedgeCount G v.1 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsub1 hε_pos.le
      linarith only [hMG_lo, hmul]
    have hdDd : (dD : ℝ) * (d : ℝ) ≤ (20 : ℝ) / 100 * (p.ε₀ * ((d : ℝ) ^ 2)) := by
      have hmul := mul_le_mul_of_nonneg_right hdD_lt.le hd_posR.le
      linarith only [hmul]
    have hmain_d2 : (298 : ℝ) / 1000 * p.ε₀ * ((p.mainN (d + 1) : ℝ) ^ 2) ≤
        (298 : ℝ) / 1000 * ((10001 : ℝ) / 10000) * (p.ε₀ * ((d : ℝ) ^ 2)) := by
      have h1 : (p.mainN (d + 1) : ℝ) ^ 2 ≤ (10001 : ℝ) / 10000 * ((d : ℝ) ^ 2) :=
        le_trans hmainN_sq hsq_ratio
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (298 : ℝ) / 1000 * p.ε₀)
      linarith only [hmul]
    have hεd2_nonneg : (0 : ℝ) ≤ p.ε₀ * ((d : ℝ) ^ 2) := by positivity
    rw [hθ_eq] at hMo_lo
    linarith only [hMo_lo, hMG_d2, hdDd, hmain_d2, hεd2_nonneg]

/-- **Main Dense Decomposition Theorem (Part (3) of `TCC4.M1Stmt`)**:
Given a `d`-regular graph `G` (`d ≥ d₀`) with a proper `(d + 1)`-edge coloring `φ`
(Class 1 if `isClass1`), constructs `DenseDecomposition p d G isClass1`. -/
theorem build_dense_decomposition (p : TCC4Params) :
    ∃ d₀ : ℕ, ∀ (N d : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
        (φ : G.edgeSet → Fin (d + 1)) (isClass1 : Prop),
      d₀ ≤ d →
      (∀ v : Fin N, G.degree v = d) →
      IsProperEdgeColoring G (d + 1) φ →
      (isClass1 → ∀ e : G.edgeSet, (φ e).1 < d) →
      Nonempty (DenseDecomposition p d G isClass1) := by
  let d₀ : ℕ := max 100000 (Nat.ceil ((100000 : ℝ) / p.ε₀))
  refine ⟨d₀, fun N d G _ φ isClass1 hd_big hreg hφ hC1 => ?_⟩
  classical
  let q : ℕ := d + 1
  have hd_ge : 100000 ≤ d := le_trans (le_max_left _ _) hd_big
  have hd_pos : 0 < d := by omega
  have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd_pos
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (Nat.succ_pos d)
  have hε_pos : 0 < p.ε₀ := p.ε₀_pos
  have hε_le : p.ε₀ ≤ (1 : ℝ) / (10 : ℝ) ^ 10 := p.ε₀_le
  -- 1. Reed dense-neighborhood decomposition
  obtain ⟨rb⟩ := build_reed_blocks p hd_pos G hreg
  let numBlocks := rb.numBlocks
  let blockVerts := rb.blockVerts
  let S := rb.S
  -- 2. Balanced exterior edge coloring
  obtain ⟨φ_ext, hφ_ext, hφ_ext_dom, hφ_ext_C1, hbal⟩ :=
    exists_balanced_exterior_coloring hd_pos G blockVerts rb.hblocks_disj isClass1 φ hφ hC1
  -- 3. Complement-matching rows for each block
  let rows : ∀ i : Fin numBlocks, BlockRowsData p d G (blockVerts i) := fun i =>
    Classical.choice (build_block_rows p hd_big G hreg (blockVerts i)
      (rb.hblock_card_hi i) (rb.hblock_min_deg i) (rb.hcut_le i))
  -- 4. Flatten early rows into `Fin numEarly`
  let allEarly : Finset (Σ _i : Fin numBlocks, Finset (Fin N)) :=
    Finset.univ.sigma fun i => (rows i).earlyRows
  let numEarly := allEarly.card
  let eE : Fin numEarly ≃ {x // x ∈ allEarly} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe allEarly)).symm
  let earlyBlock : Fin numEarly → Fin numBlocks := fun e => (eE e).1.1
  let earlyMembers : Fin numEarly → Finset (Fin N) := fun e => (eE e).1.2
  have hearly_mem_rows : ∀ e : Fin numEarly, earlyMembers e ∈ (rows (earlyBlock e)).earlyRows := by
    intro e
    exact (Finset.mem_sigma.1 (eE e).2).2
  have hearly_sub : ∀ e, earlyMembers e ⊆ blockVerts (earlyBlock e) := fun e =>
    (rows (earlyBlock e)).hrow_sub _ (hearly_mem_rows e)
  have hearly_card_lo : ∀ e, 1 ≤ (earlyMembers e).card := fun e =>
    (rows (earlyBlock e)).hrow_card_lo _ (hearly_mem_rows e)
  have hearly_card_hi : ∀ e, (earlyMembers e).card ≤ 2 := fun e =>
    (rows (earlyBlock e)).hrow_card_hi _ (hearly_mem_rows e)
  have hearly_disj : Pairwise fun e₁ e₂ => Disjoint (earlyMembers e₁) (earlyMembers e₂) := by
    intro e₁ e₂ hne
    by_cases hblk : earlyBlock e₁ = earlyBlock e₂
    · have hne_mem : earlyMembers e₁ ≠ earlyMembers e₂ := by
        intro heq
        apply hne
        apply eE.injective
        apply Subtype.ext
        exact Sigma.ext hblk (heq_of_eq heq)
      have h1 := hearly_mem_rows e₁
      have h2 := hearly_mem_rows e₂
      rw [← hblk] at h2
      exact (rows (earlyBlock e₁)).hrow_disj h1 h2 hne_mem
    · exact (rb.hblocks_disj hblk).mono (hearly_sub e₁) (hearly_sub e₂)
  have hearly_indep : ∀ e, ∀ u ∈ earlyMembers e, ∀ v ∈ earlyMembers e, ¬ G.Adj u v := fun e =>
    (rows (earlyBlock e)).hrow_indep _ (hearly_mem_rows e)
  let SiteT := {v : Fin N // v ∈ S} ⊕ Fin numEarly
  let siteMem : SiteT → Finset (Fin N)
    | .inl v => {v.1}
    | .inr e => earlyMembers e
  have hsiteMem_disj : Pairwise fun x y : SiteT => Disjoint (siteMem x) (siteMem y) := by
    intro x y hne
    cases x with
    | inl v₁ =>
      cases y with
      | inl v₂ =>
        have hne' : v₁.1 ≠ v₂.1 := fun h => hne (congrArg Sum.inl (Subtype.ext h))
        exact Finset.disjoint_singleton.2 hne'
      | inr e₂ =>
        rw [Finset.disjoint_singleton_left]
        intro hmem
        exact Finset.disjoint_left.1 (rb.hS_disj (earlyBlock e₂)) v₁.2 (hearly_sub e₂ hmem)
    | inr e₁ =>
      cases y with
      | inl v₂ =>
        rw [Finset.disjoint_singleton_right]
        intro hmem
        exact Finset.disjoint_left.1 (rb.hS_disj (earlyBlock e₁)) v₂.2 (hearly_sub e₁ hmem)
      | inr e₂ =>
        exact hearly_disj (fun h => hne (congrArg Sum.inr h))
  let lateVerts : Fin numBlocks → Finset (Fin N) := fun i => (rows i).lateVerts
  let numEmptyRows : Fin numBlocks → ℕ := fun i => (rows i).numEmpty
  have hlate_sub_block : ∀ i, lateVerts i ⊆ blockVerts i := fun i v hv =>
    ((rows i).hlate_def v).1 hv |>.1
  have hlate_disj_early : ∀ i (e : Fin numEarly), Disjoint (lateVerts i) (earlyMembers e) := by
    intro i e
    by_cases hbi : earlyBlock e = i
    · rw [Finset.disjoint_left]
      intro v hvL hvE
      have hmem : earlyMembers e ∈ (rows i).earlyRows := hbi ▸ hearly_mem_rows e
      exact ((rows i).hlate_def v).1 hvL |>.2 (earlyMembers e) hmem hvE
    · exact (rb.hblocks_disj (Ne.symm hbi)).mono (hlate_sub_block i) (hearly_sub e)
  have hlate_disj_site : ∀ i (x : SiteT), Disjoint (lateVerts i) (siteMem x) := by
    intro i x
    cases x with
    | inl v =>
      rw [Finset.disjoint_singleton_right]
      intro hvL
      exact Finset.disjoint_left.1 (rb.hS_disj i) v.2 (hlate_sub_block i hvL)
    | inr e => exact hlate_disj_early i e
  have hlate_def : ∀ i v, v ∈ lateVerts i ↔
      v ∈ blockVerts i ∧ ∀ e : Fin numEarly, earlyBlock e = i → v ∉ earlyMembers e := by
    intro i v
    rw [(rows i).hlate_def v]
    refine and_congr_right fun _ => ⟨fun hall e hbe => hall _ (hbe ▸ hearly_mem_rows e), ?_⟩
    intro hall R hR
    let e : Fin numEarly := eE.symm ⟨⟨i, R⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ i, hR⟩⟩
    have hbe : earlyBlock e = i := by simp [earlyBlock, e]
    have hme : earlyMembers e = R := by simp [earlyMembers, e]
    rw [← hme]
    exact hall e hbe
  have hearly_block_card : ∀ i : Fin numBlocks,
      (Finset.univ.filter fun e : Fin numEarly => earlyBlock e = i).card = (rows i).earlyRows.card := by
    intro i
    refine Finset.card_bij (fun e _ => earlyMembers e) ?_ ?_ ?_
    · intro e he
      have hbi : earlyBlock e = i := (Finset.mem_filter.1 he).2
      exact hbi ▸ hearly_mem_rows e
    · intro e₁ he₁ e₂ he₂ heq
      have h1 : earlyBlock e₁ = i := (Finset.mem_filter.1 he₁).2
      have h2 : earlyBlock e₂ = i := (Finset.mem_filter.1 he₂).2
      apply eE.injective
      apply Subtype.ext
      exact Sigma.ext (h1.trans h2.symm) (heq_of_eq heq)
    · intro R hR
      let e : Fin numEarly := eE.symm ⟨⟨i, R⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ i, hR⟩⟩
      refine ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [earlyBlock, e]⟩, by simp [earlyMembers, e]⟩
  -- 5. Cut ratios and block weights
  let cutRatio : Fin numBlocks → ℝ := fun i => (cutCount G (blockVerts i) : ℝ) / ((q : ℝ) ^ 2)
  have hcut_nonneg : ∀ i, 0 ≤ cutRatio i := fun i => by dsimp [cutRatio]; positivity
  have hcut_le : ∀ i, cutRatio i ≤ p.K := fun i => by
    dsimp [cutRatio]
    rw [div_le_iff₀ (sq_pos_of_pos hq_posR)]
    exact rb.hcut_le i
  have hcut_edges : ∀ i,
      ((G.edgeFinset.filter fun e =>
        (∃ u ∈ e, u ∈ blockVerts i) ∧ (∃ v ∈ e, v ∉ blockVerts i)).card : ℝ) ≤
        cutRatio i * ((q : ℝ) ^ 2) := by
    intro i
    have hq2 : (q : ℝ) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hq_posR)
    have heq : ((G.edgeFinset.filter fun e =>
        (∃ u ∈ e, u ∈ blockVerts i) ∧ (∃ v ∈ e, v ∉ blockVerts i)).card : ℝ) =
        (cutCount G (blockVerts i) : ℝ) := by
      unfold cutCount; congr 1
    rw [heq]
    dsimp [cutRatio]
    rw [div_mul_cancel₀ _ hq2]
  let blockWeight : Fin numBlocks → SiteT → ℝ := fun i x =>
    match x with
    | .inr e =>
        if earlyBlock e = i then 0
        else (((lateVerts i).filter fun w => ∃ u ∈ earlyMembers e, G.Adj u w).card : ℝ) / (q : ℝ)
    | .inl v =>
        (((lateVerts i).filter fun w => G.Adj v.1 w).card : ℝ) / (q : ℝ)
  have hweight_nonneg : ∀ i x, 0 ≤ blockWeight i x := by
    intro i x
    cases x with
    | inl v => dsimp [blockWeight]; positivity
    | inr e => dsimp [blockWeight]; split_ifs <;> positivity
  have hweight_zero_own : ∀ i (e : Fin numEarly), earlyBlock e = i → blockWeight i (.inr e) = 0 := by
    intro i e h; simp [blockWeight, h]
  have hweight_exact : ∀ i (x : SiteT),
      (∀ e : Fin numEarly, x = .inr e → earlyBlock e ≠ i) →
      blockWeight i x =
        (((lateVerts i).filter fun w => ∃ u ∈ siteMem x, G.Adj u w).card : ℝ) / (q : ℝ) := by
    intro i x hnot
    cases x with
    | inl v =>
      dsimp [blockWeight, siteMem]
      congr 3; ext w; simp
    | inr e =>
      have hne := hnot e rfl
      simp [blockWeight, siteMem, hne]
  have hweight_support : ∀ i x, 0 < blockWeight i x →
      ∃ u ∈ (match x with | .inl v => ({v.1} : Finset (Fin N)) | .inr e => earlyMembers e),
        ∃ w ∈ blockVerts i, G.Adj u w := by
    intro i x hpos
    cases x with
    | inl v =>
      dsimp [blockWeight] at hpos
      have hc : 0 < ((lateVerts i).filter fun w => G.Adj v.1 w).card := by
        have h1 : (0 : ℝ) < (((lateVerts i).filter fun w => G.Adj v.1 w).card : ℝ) :=
          (div_pos_iff_of_pos_right hq_posR).1 hpos
        exact_mod_cast h1
      obtain ⟨w, hw⟩ := Finset.card_pos.1 hc
      obtain ⟨hwL, hadj⟩ := Finset.mem_filter.1 hw
      exact ⟨v.1, Finset.mem_singleton_self v.1, w, hlate_sub_block i hwL, hadj⟩
    | inr e =>
      dsimp [blockWeight] at hpos
      by_cases hbi : earlyBlock e = i
      · simp [hbi] at hpos
      · simp only [hbi, ite_false] at hpos
        have hc : 0 < ((lateVerts i).filter fun w => ∃ u ∈ earlyMembers e, G.Adj u w).card := by
          have h1 : (0 : ℝ) < (((lateVerts i).filter fun w => ∃ u ∈ earlyMembers e, G.Adj u w).card : ℝ) :=
            (div_pos_iff_of_pos_right hq_posR).1 hpos
          exact_mod_cast h1
        obtain ⟨w, hw⟩ := Finset.card_pos.1 hc
        obtain ⟨hwL, u, huE, hadj⟩ := Finset.mem_filter.1 hw
        exact ⟨u, huE, w, hlate_sub_block i hwL, hadj⟩
  have hblock_ext_deg : ∀ j, ∀ u ∈ blockVerts j, (degOut G (blockVerts j) u : ℝ) ≤ p.t_e * (d : ℝ) := by
    intro j u hu
    have h1 := rb.hblock_min_deg j u hu
    have hsum := degIn_add_degOut G hreg (blockVerts j) u
    have hsumR : (degIn G (blockVerts j) u : ℝ) + (degOut G (blockVerts j) u : ℝ) = (d : ℝ) := by
      exact_mod_cast hsum
    unfold TCC4Params.t_e TCC4Params.t
    linarith only [h1, hsumR]
  have ht_e_pos : 0 < p.t_e := by
    unfold TCC4Params.t_e; rw [TCC4Params.t_eq]; linarith only [p.c₀_pos]
  have ht_e_le : p.t_e ≤ (11 : ℝ) / 100 := by
    unfold TCC4Params.t_e TCC4Params.c₀
    rw [TCC4Params.t_eq]
    norm_num at hε_le ⊢
    nlinarith only [hε_pos, hε_le]
  have hearly_sum_ext : ∀ e : Fin numEarly,
      (∑ u ∈ earlyMembers e, (degOut G (blockVerts (earlyBlock e)) u : ℝ)) ≤ 2 * p.t_e * (q : ℝ) := by
    intro e
    calc
      ∑ u ∈ earlyMembers e, (degOut G (blockVerts (earlyBlock e)) u : ℝ)
        ≤ ∑ _u ∈ earlyMembers e, p.t_e * (d : ℝ) :=
            Finset.sum_le_sum fun u hu => hblock_ext_deg (earlyBlock e) u (hearly_sub e hu)
      _ = ((earlyMembers e).card : ℝ) * (p.t_e * (d : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (p.t_e * (q : ℝ)) := by
            have hc : ((earlyMembers e).card : ℝ) ≤ 2 := by exact_mod_cast hearly_card_hi e
            have hdq : (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_succ d
            have h1 : p.t_e * (d : ℝ) ≤ p.t_e * (q : ℝ) := mul_le_mul_of_nonneg_left hdq ht_e_pos.le
            have h2 : (0 : ℝ) ≤ p.t_e * (q : ℝ) := by positivity
            have hc0 : (0 : ℝ) ≤ ((earlyMembers e).card : ℝ) := Nat.cast_nonneg _
            nlinarith only [hc, hc0, h1, h2]
      _ = 2 * p.t_e * (q : ℝ) := by ring
  have hweight_le_U : ∀ i x, blockWeight i x ≤ p.Ustar := by
    intro i x
    cases x with
    | inl v =>
      dsimp [blockWeight]
      rw [div_le_iff₀ hq_posR]
      have hmono : ((lateVerts i).filter fun w => G.Adj v.1 w).card ≤ degIn G (blockVerts i) v.1 :=
        Finset.card_le_card fun w hw =>
          Finset.mem_filter.2 ⟨hlate_sub_block i (Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2⟩
      have h1 : (((lateVerts i).filter fun w => G.Adj v.1 w).card : ℝ) ≤ (degIn G (blockVerts i) v.1 : ℝ) := by
        exact_mod_cast hmono
      have h2 := rb.hord_block_deg i v.1 v.2
      have hU : TCC4Params.a + p.ε₀ / TCC4Params.a ≤ p.Ustar := le_max_left _ _
      have hmul := mul_le_mul_of_nonneg_right hU hq_posR.le
      linarith only [h1, h2, hmul]
    | inr e =>
      dsimp [blockWeight]
      by_cases hbi : earlyBlock e = i
      · simp only [hbi, ite_true]
        exact le_trans (by norm_num [TCC4Params.a]; positivity : (0 : ℝ) ≤ TCC4Params.a + p.ε₀ / TCC4Params.a)
          (le_max_left _ _)
      · simp only [hbi, ite_false]
        rw [div_le_iff₀ hq_posR]
        have hcard_le : ((lateVerts i).filter fun w => ∃ u ∈ earlyMembers e, G.Adj u w).card ≤
            ∑ u ∈ earlyMembers e, degOut G (blockVerts (earlyBlock e)) u := by
          have hsub : ((lateVerts i).filter fun w => ∃ u ∈ earlyMembers e, G.Adj u w) ⊆
              (earlyMembers e).biUnion fun u =>
                Finset.univ.filter fun w => w ∉ blockVerts (earlyBlock e) ∧ G.Adj u w := by
            intro w hw
            obtain ⟨hwL, u, huE, hadj⟩ := Finset.mem_filter.1 hw
            have hwNot : w ∉ blockVerts (earlyBlock e) :=
              Finset.disjoint_left.1 (rb.hblocks_disj (Ne.symm hbi)) (hlate_sub_block i hwL)
            exact Finset.mem_biUnion.2 ⟨u, huE, Finset.mem_filter.2 ⟨Finset.mem_univ w, hwNot, hadj⟩⟩
          exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
        have h1 : (((lateVerts i).filter fun w => ∃ u ∈ earlyMembers e, G.Adj u w).card : ℝ) ≤
            ∑ u ∈ earlyMembers e, (degOut G (blockVerts (earlyBlock e)) u : ℝ) := by exact_mod_cast hcard_le
        have h2 := hearly_sum_ext e
        have hU : 2 * p.t_e ≤ p.Ustar := le_max_right _ _
        have hmul := mul_le_mul_of_nonneg_right hU hq_posR.le
        linarith only [h1, h2, hmul]
  let Lall : Finset (Fin N) := Finset.univ.biUnion lateVerts
  have hlate_pw_disj : Pairwise fun i j : Fin numBlocks => Disjoint (lateVerts i) (lateVerts j) :=
    fun _ _ hne => (rb.hblocks_disj hne).mono (hlate_sub_block _) (hlate_sub_block _)
  have hord_weight_sum_eq : ∀ v : {x : Fin N // x ∈ S},
      (∑ i : Fin numBlocks, blockWeight i (.inl v)) * (q : ℝ) = (degIn G Lall v.1 : ℝ) := by
    intro v
    dsimp [blockWeight]
    rw [Finset.sum_mul]
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_posR
    have h1 : (∑ i : Fin numBlocks, (((lateVerts i).filter fun w => G.Adj v.1 w).card : ℝ) / (q : ℝ) * (q : ℝ)) =
        (∑ i : Fin numBlocks, (((lateVerts i).filter fun w => G.Adj v.1 w).card : ℝ)) :=
      Finset.sum_congr rfl fun i _ => div_mul_cancel₀ _ hq_ne
    rw [h1]
    have hnat : (∑ i : Fin numBlocks, ((lateVerts i).filter fun w => G.Adj v.1 w).card) =
        degIn G Lall v.1 := by
      unfold degIn
      rw [← Finset.card_biUnion]
      · congr 1
        ext w
        simp only [Lall, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        exact ⟨fun ⟨i, hwL, hadj⟩ => ⟨⟨i, hwL⟩, hadj⟩, fun ⟨⟨i, hwL⟩, hadj⟩ => ⟨i, hwL, hadj⟩⟩
      · intro i _ j _ hne
        change Disjoint _ _
        exact (hlate_pw_disj hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    exact_mod_cast hnat
  have hweight_sum_blocks : ∀ x : SiteT, ∑ i : Fin numBlocks, blockWeight i x ≤ 1 := by
    intro x
    cases x with
    | inl v =>
      rw [← mul_le_mul_iff_left₀ hq_posR, one_mul, hord_weight_sum_eq v]
      have hle : degIn G Lall v.1 ≤ d := by
        unfold degIn
        calc
          (Lall.filter (G.Adj v.1)).card ≤ (G.neighborFinset v.1).card :=
            Finset.card_le_card fun w hw => (G.mem_neighborFinset _ _).2 (Finset.mem_filter.1 hw).2
          _ = d := by rw [G.card_neighborFinset_eq_degree, hreg v.1]
      exact_mod_cast (show degIn G Lall v.1 ≤ q by omega)
    | inr e =>
      rw [← mul_le_mul_iff_left₀ hq_posR, one_mul, Finset.sum_mul]
      have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_posR
      have hterm : ∑ i : Fin numBlocks, blockWeight i (.inr e) * (q : ℝ) ≤
          ∑ u ∈ earlyMembers e, (degOut G (blockVerts (earlyBlock e)) u : ℝ) := by
        have hnat : ∑ i : Fin numBlocks,
            (if earlyBlock e = i then 0 else ((lateVerts i).filter fun w => ∃ u ∈ earlyMembers e, G.Adj u w).card) ≤
            ∑ u ∈ earlyMembers e, degOut G (blockVerts (earlyBlock e)) u := by
          let U := Finset.univ.biUnion fun i : Fin numBlocks =>
            if earlyBlock e = i then ∅ else (lateVerts i).filter fun w => ∃ u ∈ earlyMembers e, G.Adj u w
          have hU_card : U.card = ∑ i : Fin numBlocks,
              (if earlyBlock e = i then 0 else ((lateVerts i).filter fun w => ∃ u ∈ earlyMembers e, G.Adj u w).card) := by
            rw [Finset.card_biUnion]
            · refine Finset.sum_congr rfl fun i _ => ?_
              split_ifs <;> simp
            · intro i _ j _ hne
              change Disjoint _ _
              dsimp only
              split_ifs
              · exact Finset.disjoint_empty_left _
              · exact Finset.disjoint_empty_left _
              · exact Finset.disjoint_empty_right _
              · exact (hlate_pw_disj hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
          rw [← hU_card]
          have hsub : U ⊆ (earlyMembers e).biUnion fun u =>
              Finset.univ.filter fun w => w ∉ blockVerts (earlyBlock e) ∧ G.Adj u w := by
            intro w hw
            rcases Finset.mem_biUnion.1 hw with ⟨i, _, hwi⟩
            by_cases hbi : earlyBlock e = i
            · simp [hbi] at hwi
            · simp only [hbi, ite_false] at hwi
              obtain ⟨hwL, u, huE, hadj⟩ := Finset.mem_filter.1 hwi
              have hwNot : w ∉ blockVerts (earlyBlock e) :=
                Finset.disjoint_left.1 (rb.hblocks_disj (Ne.symm hbi)) (hlate_sub_block i hwL)
              exact Finset.mem_biUnion.2 ⟨u, huE, Finset.mem_filter.2 ⟨Finset.mem_univ w, hwNot, hadj⟩⟩
          exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
        have hnatR : (∑ i : Fin numBlocks,
            ((if earlyBlock e = i then 0 else ((lateVerts i).filter fun w => ∃ u ∈ earlyMembers e, G.Adj u w).card : ℕ) : ℝ)) ≤
            ∑ u ∈ earlyMembers e, (degOut G (blockVerts (earlyBlock e)) u : ℝ) := by exact_mod_cast hnat
        have hEq : (∑ i : Fin numBlocks, blockWeight i (.inr e) * (q : ℝ)) =
            ∑ i : Fin numBlocks,
              ((if earlyBlock e = i then 0 else ((lateVerts i).filter fun w => ∃ u ∈ earlyMembers e, G.Adj u w).card : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [blockWeight]
          by_cases hbi : earlyBlock e = i
          · simp [hbi]
          · simp [hbi, div_mul_cancel₀ _ hq_ne]
        rw [hEq]; exact hnatR
      have h2 := hearly_sum_ext e
      nlinarith only [hterm, h2, ht_e_le, hq_posR]
  have hweight_sum_sites : ∀ i : Fin numBlocks, ∑ x : SiteT, blockWeight i x ≤ cutRatio i * (q : ℝ) := by
    intro i
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_posR
    rw [← mul_le_mul_iff_left₀ hq_posR, Finset.sum_mul]
    have hR : cutRatio i * (q : ℝ) * (q : ℝ) = (cutCount G (blockVerts i) : ℝ) := by
      dsimp [cutRatio]; field_simp
    rw [hR]
    have hterm_le : ∀ x : SiteT,
        blockWeight i x * (q : ℝ) ≤
          if Disjoint (siteMem x) (blockVerts i) then
            ∑ u ∈ siteMem x, (degIn G (blockVerts i) u : ℝ)
          else 0 := by
      intro x
      cases x with
      | inl v =>
        have hdisj : Disjoint (siteMem (.inl v)) (blockVerts i) := by
          dsimp [siteMem]; rw [Finset.disjoint_singleton_left]
          exact Finset.disjoint_left.1 (rb.hS_disj i) v.2
        simp only [hdisj, ite_true, siteMem, Finset.sum_singleton, blockWeight,
          div_mul_cancel₀ _ hq_ne]
        exact_mod_cast (Finset.card_le_card fun w hw =>
          Finset.mem_filter.2 ⟨hlate_sub_block i (Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2⟩ :
          ((lateVerts i).filter fun w => G.Adj v.1 w).card ≤ degIn G (blockVerts i) v.1)
      | inr e =>
        by_cases hbi : earlyBlock e = i
        · dsimp [blockWeight]; simp only [hbi, ite_true, zero_mul]
          split_ifs <;> positivity
        · have hdisj : Disjoint (siteMem (.inr e)) (blockVerts i) :=
            (rb.hblocks_disj hbi).mono_left (hearly_sub e)
          simp only [hdisj, ite_true, blockWeight, hbi, ite_false, div_mul_cancel₀ _ hq_ne, siteMem]
          have hsub : ((lateVerts i).filter fun w => ∃ u ∈ earlyMembers e, G.Adj u w) ⊆
              (earlyMembers e).biUnion fun u => (blockVerts i).filter (G.Adj u) := by
            intro w hw
            obtain ⟨hwL, u, huE, hadj⟩ := Finset.mem_filter.1 hw
            exact Finset.mem_biUnion.2 ⟨u, huE, Finset.mem_filter.2 ⟨hlate_sub_block i hwL, hadj⟩⟩
          exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hsum1 : ∑ x : SiteT, blockWeight i x * (q : ℝ) ≤
        ∑ x ∈ Finset.univ.filter (fun x : SiteT => Disjoint (siteMem x) (blockVerts i)),
          ∑ u ∈ siteMem x, (degIn G (blockVerts i) u : ℝ) := by
      calc
        ∑ x : SiteT, blockWeight i x * (q : ℝ)
          ≤ ∑ x : SiteT, (if Disjoint (siteMem x) (blockVerts i) then
              ∑ u ∈ siteMem x, (degIn G (blockVerts i) u : ℝ) else 0) :=
              Finset.sum_le_sum fun x _ => hterm_le x
        _ = _ := by rw [Finset.sum_filter]
    have hsum2 : (∑ x ∈ Finset.univ.filter (fun x : SiteT => Disjoint (siteMem x) (blockVerts i)),
        ∑ u ∈ siteMem x, degIn G (blockVerts i) u) ≤ cutCount G (blockVerts i) := by
      let outSites := Finset.univ.filter fun x : SiteT => Disjoint (siteMem x) (blockVerts i)
      rw [← Finset.sum_biUnion (fun x₁ _ x₂ _ hne => hsiteMem_disj hne)]
      have hsub : outSites.biUnion siteMem ⊆ Finset.univ \ blockVerts i := by
        intro u hu
        rcases Finset.mem_biUnion.1 hu with ⟨x, hx, hux⟩
        have hdisj := (Finset.mem_filter.1 hx).2
        exact Finset.mem_sdiff.2 ⟨Finset.mem_univ u, Finset.disjoint_left.1 hdisj hux⟩
      calc
        ∑ u ∈ outSites.biUnion siteMem, degIn G (blockVerts i) u
          ≤ ∑ u ∈ Finset.univ \ blockVerts i, degIn G (blockVerts i) u :=
              Finset.sum_le_sum_of_subset hsub
        _ = ∑ v ∈ blockVerts i, degIn G (Finset.univ \ blockVerts i) v := sum_degIn_comm G _ _
        _ = ∑ v ∈ blockVerts i, degOut G (blockVerts i) v := by
              refine Finset.sum_congr rfl fun v _ => ?_
              unfold degIn degOut; congr 1; ext u; simp
        _ = cutCount G (blockVerts i) := (cutCount_eq_sum_degOut G (blockVerts i)).symm
    have hsum2R : (∑ x ∈ Finset.univ.filter (fun x : SiteT => Disjoint (siteMem x) (blockVerts i)),
        ∑ u ∈ siteMem x, (degIn G (blockVerts i) u : ℝ)) ≤ (cutCount G (blockVerts i) : ℝ) := by
      exact_mod_cast hsum2
    linarith only [hsum1, hsum2R]
  have hearly_ext_inc : ∀ e : Fin numEarly,
      ((Finset.univ.filter fun c : Fin q =>
        ∃ u ∈ earlyMembers e, ∃ w : Fin N, ∃ hadj : G.Adj u w,
          φ_ext ⟨s(u, w), G.mem_edgeSet.2 hadj⟩ = some c).card : ℝ) ≤
        2 * p.t_e * (q : ℝ) := by
    intro e
    obtain ⟨u₀, _⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one (hearly_card_lo e))
    let cols := Finset.univ.filter fun c : Fin q =>
      ∃ u ∈ earlyMembers e, ∃ w : Fin N, ∃ hadj : G.Adj u w,
        φ_ext ⟨s(u, w), G.mem_edgeSet.2 hadj⟩ = some c
    let extPairs := (earlyMembers e).sigma fun u =>
      Finset.univ.filter fun w : Fin N => w ∉ blockVerts (earlyBlock e) ∧ G.Adj u w
    have hcols_le : cols.card ≤ extPairs.card := by
      refine Finset.card_le_card_of_injOn
        (fun c =>
          if h : ∃ u ∈ earlyMembers e, ∃ w : Fin N, ∃ hadj : G.Adj u w,
              φ_ext ⟨s(u, w), G.mem_edgeSet.2 hadj⟩ = some c then
            ⟨Classical.choose h, Classical.choose (Classical.choose_spec h).2⟩
          else ⟨u₀, u₀⟩) ?_ ?_
      · intro c hc
        have h : ∃ u ∈ earlyMembers e, ∃ w : Fin N, ∃ hadj : G.Adj u w,
            φ_ext ⟨s(u, w), G.mem_edgeSet.2 hadj⟩ = some c := (Finset.mem_filter.1 hc).2
        simp only [h, dite_true]
        set u := Classical.choose h
        have huE : u ∈ earlyMembers e := (Classical.choose_spec h).1
        set w := Classical.choose (Classical.choose_spec h).2
        obtain ⟨hadj, hcol⟩ := Classical.choose_spec (Classical.choose_spec h).2
        have hwNot : w ∉ blockVerts (earlyBlock e) := by
          intro hwB
          have hnone : (φ_ext ⟨s(u, w), G.mem_edgeSet.2 hadj⟩).isNone :=
            (hφ_ext_dom _).2 ⟨earlyBlock e, fun z hz => by
              rcases (by simpa [Sym2.mem_iff] using hz : z = u ∨ z = w) with rfl | rfl
              · exact hearly_sub e huE
              · exact hwB⟩
          rw [hcol] at hnone; simp at hnone
        exact Finset.mem_sigma.2 ⟨huE, Finset.mem_filter.2 ⟨Finset.mem_univ w, hwNot, hadj⟩⟩
      · intro c₁ hc₁ c₂ hc₂ heq
        have h1 : ∃ u ∈ earlyMembers e, ∃ w : Fin N, ∃ hadj : G.Adj u w,
            φ_ext ⟨s(u, w), G.mem_edgeSet.2 hadj⟩ = some c₁ := (Finset.mem_filter.1 hc₁).2
        have h2 : ∃ u ∈ earlyMembers e, ∃ w : Fin N, ∃ hadj : G.Adj u w,
            φ_ext ⟨s(u, w), G.mem_edgeSet.2 hadj⟩ = some c₂ := (Finset.mem_filter.1 hc₂).2
        simp only [h1, h2, dite_true, Sigma.mk.inj_iff, heq_eq_eq] at heq
        obtain ⟨huEq, hwEq⟩ := heq
        obtain ⟨hadj1, hcol1⟩ := Classical.choose_spec (Classical.choose_spec h1).2
        obtain ⟨hadj2, hcol2⟩ := Classical.choose_spec (Classical.choose_spec h2).2
        have hedge : (⟨s(Classical.choose h1, Classical.choose (Classical.choose_spec h1).2),
            G.mem_edgeSet.2 hadj1⟩ : G.edgeSet) =
            ⟨s(Classical.choose h2, Classical.choose (Classical.choose_spec h2).2),
              G.mem_edgeSet.2 hadj2⟩ := by
          apply Subtype.ext
          exact congrArg₂ (fun a b => s(a, b)) huEq hwEq
        rw [hedge, hcol2] at hcol1
        exact Option.some.inj hcol1.symm
    have hext_card : extPairs.card = ∑ u ∈ earlyMembers e, degOut G (blockVerts (earlyBlock e)) u :=
      Finset.card_sigma _ _
    have hcols_R : (cols.card : ℝ) ≤ ∑ u ∈ earlyMembers e, (degOut G (blockVerts (earlyBlock e)) u : ℝ) := by
      exact_mod_cast (hext_card ▸ hcols_le)
    exact le_trans hcols_R (hearly_sum_ext e)
  -- 6. Site graph `H` (real edges + same-block early cliques + small-cut heavy cliques)
  let IsHeavyAdj : SiteT → SiteT → Prop := fun x y =>
    x ≠ y ∧ ∃ i : Fin numBlocks, cutRatio i < TCC4Params.κ ∧
      TCC4Params.b < blockWeight i x ∧ TCC4Params.b < blockWeight i y
  let H : SimpleGraph SiteT :=
    { Adj := fun x y =>
        x ≠ y ∧ (
          (∃ u ∈ siteMem x, ∃ w ∈ siteMem y, G.Adj u w) ∨
          (∃ e₁ e₂ : Fin numEarly, x = .inr e₁ ∧ y = .inr e₂ ∧ earlyBlock e₁ = earlyBlock e₂) ∨
          (∃ i : Fin numBlocks, cutRatio i < TCC4Params.κ ∧
            TCC4Params.b < blockWeight i x ∧ TCC4Params.b < blockWeight i y))
      symm := ⟨fun x y ⟨hne, hor⟩ => ⟨hne.symm, by
        rcases hor with ⟨u, hu, w, hw, hadj⟩ | ⟨e₁, e₂, rfl, rfl, hb⟩ | ⟨i, hcut, hx, hy⟩
        · exact Or.inl ⟨w, hw, u, hu, hadj.symm⟩
        · exact Or.inr (Or.inl ⟨e₂, e₁, rfl, rfl, hb.symm⟩)
        · exact Or.inr (Or.inr ⟨i, hcut, hy, hx⟩)⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  -- 7. Ordinary degree bound, early degree bound, and ordinary pilot gain via extracted helpers
  have hH_deg_ord : ∀ (v : {x : Fin N // x ∈ S}) (inst : Fintype (H.neighborSet (.inl v))),
      @SimpleGraph.degree _ H (.inl v) inst ≤ d := by
    intro v inst
    refine site_deg_ord G hreg S lateVerts siteMem H IsHeavyAdj hsiteMem_disj hlate_disj_site
      (fun u y hadj => by
        rcases hadj.2 with ⟨z, hz, w, hw, hzw⟩ | ⟨_, _, hEq, _, _⟩ | hhv
        · rw [Finset.mem_singleton.1 hz] at hzw; exact Or.inl ⟨w, hw, hzw⟩
        · cases hEq
        · exact Or.inr ⟨hadj.1, hhv⟩) v inst (fun dec => ?_)
    have h1 := heavy_deg_bound hq_posR cutRatio blockWeight hweight_nonneg hweight_sum_sites (.inl v) dec
    have h2 := hord_weight_sum_eq v
    have hmul : TCC4Params.θ * (∑ i : Fin numBlocks, blockWeight i (.inl v)) * (q : ℝ) =
        TCC4Params.θ * ((∑ i : Fin numBlocks, blockWeight i (.inl v)) * (q : ℝ)) := by ring
    rw [hmul, h2] at h1
    exact h1
  have hH_deg_early : ∀ (e : Fin numEarly) (inst : Fintype (H.neighborSet (.inr e))),
      ((@SimpleGraph.degree _ H (.inr e) inst : ℕ) : ℝ) ≤ p.D_e * (q : ℝ) := by
    intro e inst
    refine site_deg_early p G S blockVerts lateVerts rb.hblocks_disj rb.hS_disj earlyBlock earlyMembers
      siteMem (fun _ => rfl) (fun _ => rfl)
      hearly_sub hearly_card_lo hearly_disj hlate_def (fun i => (rows i).hearly_members_le)
      H IsHeavyAdj hsiteMem_disj
      (fun e' y hadj => by
        rcases hadj.2 with hreal | ⟨e₁, e₂, hEq1, hEq2, hb⟩ | hhv
        · exact Or.inl hreal
        · have he1 : e₁ = e' := Sum.inr.inj hEq1.symm
          exact Or.inr (Or.inl ⟨e₂, hEq2, he1 ▸ hb.symm⟩)
        · exact Or.inr (Or.inr ⟨hadj.1, hhv⟩)) e inst (hearly_sum_ext e) (fun dec => ?_)
    have h1 := heavy_deg_bound hq_posR cutRatio blockWeight hweight_nonneg hweight_sum_sites (.inr e) dec
    have h2 := hweight_sum_blocks (.inr e)
    have hθ0 : (0 : ℝ) ≤ TCC4Params.θ := by rw [TCC4Params.θ_eq]; norm_num
    have hmul := mul_le_mul_of_nonneg_left h2 hθ0
    have hbd : TCC4Params.θ * (∑ i : Fin numBlocks, blockWeight i (.inr e)) * (q : ℝ) ≤
        TCC4Params.θ * (q : ℝ) := by nlinarith only [hmul, hq_posR]
    exact le_trans h1 hbd
  have hLall_sub_Dall : Lall ⊆ Finset.univ \ S := by
    intro w hw
    rcases Finset.mem_biUnion.1 hw with ⟨i, _, hwL⟩
    exact Finset.mem_sdiff.2 ⟨Finset.mem_univ w,
      fun hwS => Finset.disjoint_left.1 (rb.hS_disj i) hwS (hlate_sub_block i hwL)⟩
  have hpilot_gain : ∀ (v : {x : Fin N // x ∈ S})
      (instDeg : Fintype ((H.comap Sum.inl).neighborSet v))
      (decHo : DecidableRel (H.comap Sum.inl).Adj),
      let Ho : SimpleGraph {x : Fin N // x ∈ S} := H.comap Sum.inl
      ((@SimpleGraph.degree _ Ho v instDeg : ℕ) : ℝ) ≤
        (1 - (199 : ℝ) / 1000 * p.ε₀) * (d : ℝ) ∨
      (298 : ℝ) / 1000 * p.ε₀ * ((p.mainN q : ℝ) ^ 2) ≤
        (@neighborhoodNonedgeCount _ _ _ Ho decHo v : ℝ) ∨
      2 * p.σ ≤ TCC4Params.g * (1 - p.Dstar * (d : ℝ) / (q : ℝ)) := by
    intro v instDeg decHo
    refine ordinary_pilot_gain p hd_ge G hreg S rb.hS_sparse (H.comap Sum.inl)
      (fun u w => IsHeavyAdj (.inl u) (.inl w))
      (fun u w => by
        constructor
        · intro hadj
          rcases hadj.2 with ⟨a, ha, b, hb, hab⟩ | ⟨_, _, hEq, _, _⟩ | hhv
          · rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb] at hab; exact Or.inl hab
          · cases hEq
          · exact Or.inr ⟨hadj.1, hhv⟩
        · rintro (hadj | hhv)
          · refine ⟨fun h => G.loopless.irrefl u.1 (by
              have heq := congrArg Subtype.val (Sum.inl.inj h)
              exact heq ▸ hadj),
              Or.inl ⟨u.1, Finset.mem_singleton_self _, w.1, Finset.mem_singleton_self _, hadj⟩⟩
          · exact ⟨hhv.1, Or.inr (Or.inr hhv.2)⟩)
      (fun _ _ ⟨hne, i, hcut, hx, hy⟩ => ⟨hne.symm, i, hcut, hy, hx⟩)
      (fun u dec => by
        have hinj : (Finset.univ.filter fun w : {x : Fin N // x ∈ S} => IsHeavyAdj (.inl u) (.inl w)).card ≤
            (Finset.univ.filter fun y : SiteT => IsHeavyAdj (.inl u) y).card :=
          Finset.card_le_card_of_injOn (fun w => (.inl w : SiteT))
            (fun w hw => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2⟩)
            (fun _ _ _ _ h => Sum.inl.inj h)
        have h1R : ((@Finset.filter _ (fun w : {x : Fin N // x ∈ S} => IsHeavyAdj (.inl u) (.inl w))
            dec Finset.univ).card : ℝ) ≤
            ((Finset.univ.filter fun y : SiteT => IsHeavyAdj (.inl u) y).card : ℝ) := by
          rw [card_filter_dec _ dec _]
          exact_mod_cast hinj
        have h2 : ((Finset.univ.filter fun y : SiteT => IsHeavyAdj (.inl u) y).card : ℝ) ≤
            TCC4Params.θ * (∑ i : Fin numBlocks, blockWeight i (.inl u)) * (q : ℝ) :=
          heavy_deg_bound hq_posR cutRatio blockWeight hweight_nonneg hweight_sum_sites
            (.inl u) _
        have h3 := hord_weight_sum_eq u
        have h4 : degIn G Lall u.1 ≤ degIn G (Finset.univ \ S) u.1 :=
          Finset.card_le_card fun w hw =>
            Finset.mem_filter.2 ⟨hLall_sub_Dall (Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2⟩
        have h4R : (degIn G Lall u.1 : ℝ) ≤ (degIn G (Finset.univ \ S) u.1 : ℝ) := by exact_mod_cast h4
        have hmul : TCC4Params.θ * (∑ i : Fin numBlocks, blockWeight i (.inl u)) * (q : ℝ) =
            TCC4Params.θ * ((∑ i : Fin numBlocks, blockWeight i (.inl u)) * (q : ℝ)) := by ring
        rw [hmul, h3] at h2
        have hθ0 : (0 : ℝ) ≤ TCC4Params.θ := by rw [TCC4Params.θ_eq]; norm_num
        have hstep := mul_le_mul_of_nonneg_left h4R hθ0
        exact le_trans h1R (le_trans h2 hstep)) v instDeg decHo
  -- 8. Assemble `SiteSetup p` and `DenseDecomposition p d G isClass1`
  let setup : SiteSetup p :=
    { N := N
      d := d
      q := q
      G := G
      decG := inferInstance
      hd_pos := hd_pos
      hq_lo := le_rfl
      hq_hi := by omega
      hreg := fun v => by convert hreg v
      φ_ext := φ_ext
      hφ_ext := hφ_ext
      S := S
      numBlocks := numBlocks
      blockVerts := blockVerts
      hblocks_disj := rb.hblocks_disj
      hS_disj := rb.hS_disj
      hcover := rb.hcover
      hφ_ext_dom := hφ_ext_dom
      numEarly := numEarly
      earlyBlock := earlyBlock
      earlyMembers := earlyMembers
      hearly_sub := hearly_sub
      hearly_card_lo := hearly_card_lo
      hearly_card_hi := hearly_card_hi
      hearly_disj := hearly_disj
      hearly_indep := hearly_indep
      H := H
      decH := inferInstance
      hH_real := fun x y hne h => ⟨hne, Or.inl (by
        rcases h with ⟨u, hu, w, hw, hadj⟩
        refine ⟨u, ?_, w, ?_, hadj⟩
        · cases x <;> exact hu
        · cases y <;> exact hw)⟩
      hH_early_clique := fun e₁ e₂ hne hb =>
        ⟨fun h => hne (Sum.inr.inj h), Or.inr (Or.inl ⟨e₁, e₂, rfl, rfl, hb⟩)⟩
      hH_deg_ord := fun v => hH_deg_ord v _
      hH_deg_early := fun e => hH_deg_early e _
      hearly_ext_inc := hearly_ext_inc
      hpilot_gain := fun v => hpilot_gain v _ _
      cutRatio := cutRatio
      hcut_nonneg := hcut_nonneg
      hcut_le := hcut_le
      hcut_edges := hcut_edges
      blockWeight := blockWeight
      hweight_nonneg := hweight_nonneg
      hweight_le_U := hweight_le_U
      hweight_sum_blocks := hweight_sum_blocks
      hweight_sum_sites := hweight_sum_sites
      hweight_zero_own := hweight_zero_own
      hweight_support := hweight_support
      hheavy_clique := fun i hcut x y hne hbx hby => ⟨hne, Or.inr (Or.inr ⟨i, hcut, hbx, hby⟩)⟩
      hblock_card_hi := rb.hblock_card_hi }
  refine ⟨{
    setup := setup
    hN := rfl
    hd := rfl
    hq := rfl
    hG := HEq.rfl
    hClass1 := hφ_ext_C1
    numEmptyRows := numEmptyRows
    hempty_ge := fun i => by
      have h1 := (rows i).hempty_ge
      have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_posR
      have hEq : cutRatio i * (q : ℝ) = (cutCount G (blockVerts i) : ℝ) / (q : ℝ) := by
        dsimp [cutRatio]; field_simp
      change cutRatio i * (q : ℝ) ≤ (numEmptyRows i : ℝ)
      rw [hEq]
      exact h1
    lateVerts := lateVerts
    hlate_def := hlate_def
    hrow_count := fun i => by
      change (Finset.univ.filter fun e : Fin numEarly => earlyBlock e = i).card +
        (lateVerts i).card + numEmptyRows i = q
      rw [hearly_block_card i]
      exact (rows i).hrow_count
    hweight_exact := fun i x hnot => by
      have h1 := hweight_exact i x hnot
      have hmem : setup.siteMembers x = siteMem x := by
        cases x <;> rfl
      change blockWeight i x =
        (((lateVerts i).filter fun w => ∃ u ∈ setup.siteMembers x, G.Adj u w).card : ℝ) / (q : ℝ)
      rw [hmem]
      exact h1
    hblock_card_lo := rb.hblock_card_lo
    hblock_min_deg := rb.hblock_min_deg
    hearly_members_le := fun i => (rows i).hearly_members_le
    hlate_ext_deg := fun i v hv => (rows i).hlate_ext_deg v hv
    hinterblock_le := rb.hinterblock_le
    hbal_color_cut := fun i c => by
      have hb := hbal i c
      have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_posR
      have hEq : cutRatio i * ((q : ℝ) ^ 2) =
          ((G.edgeFinset.filter fun e =>
            (∃ u ∈ e, u ∈ blockVerts i) ∧ (∃ v ∈ e, v ∉ blockVerts i)).card : ℝ) := by
        dsimp [cutRatio]
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hq_ne)]
        unfold cutCount; congr 1
      change ((G.edgeFinset.filter fun e =>
          (∃ u ∈ e, u ∈ blockVerts i) ∧
          (∃ v ∈ e, v ∉ blockVerts i) ∧
          ∃ h : e ∈ G.edgeSet, φ_ext ⟨e, h⟩ = some c).card : ℝ) ≤
        cutRatio i * ((q : ℝ) ^ 2) / (d : ℝ) + 2
      rw [hEq]
      exact hb }⟩

end SiteGraph

end TCC4.M1
