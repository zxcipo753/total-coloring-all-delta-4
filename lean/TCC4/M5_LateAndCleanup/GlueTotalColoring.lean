module

public import TCC4.M5_LateAndCleanup.ConflictCleanup
public import TCC4.M5_LateAndCleanup.LateBoards
public import TCC4.M5_LateAndCleanup.ParityTrimming

@[expose] public section

/-!
# End-to-End Dense-Block Glue (`m5_part2`)

Combines:
1. `exists_late_vertex_coloring` (Permutation LLL on late-row boards),
2. `conflict_cleanup_strong` (pseudoforest cleanup on the exterior subgraph `G_ext`),
3. `weak_vertex_peeling` (weak-vertex Hall peeling inside each dense block),
4. `parity_trimming` (`p`-batch parity trimming on each block core),
5. Global total coloring assembly from core prescribed edge colorings,
to prove Part (2) of `TCC4.M5Stmt`.
-/

namespace TCC4.M5

open scoped BigOperators
open TCC4.SpecGate

/-- Transport `HasTotalColoring` across `N₁ = N₂`, `K₁ = K₂`, and `HEq G₁ G₂`. -/
lemma hasTotalColoring_of_heq {N₁ N₂ K₁ K₂ : ℕ}
    {G₁ : SimpleGraph (Fin N₁)} {G₂ : SimpleGraph (Fin N₂)}
    (hN : N₁ = N₂) (hK : K₁ = K₂) (hG : HEq G₁ G₂)
    (h : HasTotalColoring G₁ K₁) : HasTotalColoring G₂ K₂ := by
  subst hN; subst hK; cases eq_of_heq hG; exact h

/-- Exterior subgraph of `s.G`: edges on which `s.φ_ext` is defined. -/
def extSubgraph {p : TCC4Params} (s : SiteSetup p) : SimpleGraph (Fin s.N) where
  Adj u v := ∃ h : s.G.Adj u v, (s.φ_ext ⟨s(u, v), s.G.mem_edgeSet.2 h⟩).isSome
  symm := ⟨by
    rintro u v ⟨h, hs⟩
    refine ⟨h.symm, ?_⟩
    have heq : (⟨s(v, u), s.G.mem_edgeSet.2 h.symm⟩ : s.G.edgeSet) =
        ⟨s(u, v), s.G.mem_edgeSet.2 h⟩ := Subtype.ext Sym2.eq_swap
    rw [heq]; exact hs⟩
  loopless := ⟨fun u ⟨h, _⟩ => s.G.loopless.irrefl u h⟩

lemma extSubgraph_edge_mem_G {p : TCC4Params} (s : SiteSetup p)
    {e : Sym2 (Fin s.N)} (he : e ∈ (extSubgraph s).edgeSet) :
    e ∈ s.G.edgeSet ∧ (s.φ_ext ⟨e, by
      induction e using Sym2.ind with
      | _ u v => exact s.G.mem_edgeSet.2 ((extSubgraph s).mem_edgeSet.1 he).1⟩).isSome := by
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨hadj, hsome⟩ := (extSubgraph s).mem_edgeSet.1 he
    exact ⟨s.G.mem_edgeSet.2 hadj, hsome⟩

/-- Total exterior seed edge coloring on `extSubgraph s`. -/
def extEdgeColor {p : TCC4Params} (s : SiteSetup p)
    (e : (extSubgraph s).edgeSet) : Fin s.q :=
  (s.φ_ext ⟨e.1, (extSubgraph_edge_mem_G s e.2).1⟩).get (extSubgraph_edge_mem_G s e.2).2

lemma extEdgeColor_some {p : TCC4Params} (s : SiteSetup p)
    (e : (extSubgraph s).edgeSet) :
    s.φ_ext ⟨e.1, (extSubgraph_edge_mem_G s e.2).1⟩ = some (extEdgeColor s e) := by
  unfold extEdgeColor
  exact (Option.some_get (extSubgraph_edge_mem_G s e.2).2).symm

lemma extSubgraph_adj_iff_out {p : TCC4Params} (s : SiteSetup p)
    (i : Fin s.numBlocks) {v u : Fin s.N} (hv : v ∈ s.blockVerts i) :
    (extSubgraph s).Adj v u ↔ u ∉ s.blockVerts i ∧ s.G.Adj v u := by
  constructor
  · rintro ⟨hadj, hsome⟩
    refine ⟨fun hu => ?_, hadj⟩
    have hnone : (s.φ_ext ⟨s(v, u), s.G.mem_edgeSet.2 hadj⟩).isNone := by
      rw [s.hφ_ext_dom]
      refine ⟨i, fun z hz => ?_⟩
      rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    rw [Option.isNone_iff_eq_none] at hnone
    rw [hnone] at hsome
    simp at hsome
  · rintro ⟨hu, hadj⟩
    refine ⟨hadj, ?_⟩
    rw [Option.isSome_iff_ne_none]
    intro hnone
    have hnone' : (s.φ_ext ⟨s(v, u), s.G.mem_edgeSet.2 hadj⟩).isNone :=
      Option.isNone_iff_eq_none.2 hnone
    rw [s.hφ_ext_dom] at hnone'
    rcases hnone' with ⟨j, hj⟩
    have hvj : v ∈ s.blockVerts j := hj v (Sym2.mem_mk_left v u)
    have huj : u ∈ s.blockVerts j := hj u (Sym2.mem_mk_right v u)
    have hij : i = j := by
      by_contra hne
      exact Finset.disjoint_left.1 (s.hblocks_disj hne) hv hvj
    subst hij
    exact hu huj

open Classical in
/-- Step 1: Exterior conflict cleanup and prelist bounds (`L₀`) for every dense block. -/
lemma exterior_cleanup_and_prelists
    {p : TCC4Params} {N d : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {isClass1 : Prop}
    (decomp : DenseDecomposition p d G isClass1)
    (col : SiteColoringOutput decomp.setup)
    (isC1Bool : Bool)
    (hisC1 : isC1Bool = true ↔ isClass1)
    (hd_large : Nat.ceil (1000 / p.ε₀) ≤ decomp.setup.d) :
    let s := decomp.setup
    let Q₀ : ℕ := if isC1Bool then s.q + 2 else s.q + 3
    let p_spare : ℕ := if isC1Bool then 2 else 3
    ∃ (fv : Fin s.N → Fin Q₀) (fe_ext : (extSubgraph s).edgeSet → Fin Q₀),
      IsProperVertexColoring s.G Q₀ fv ∧
      IsTotalColoring (extSubgraph s) Q₀ fv fe_ext ∧
      let L₀ : Fin s.N → Finset (Fin Q₀) := fun v =>
        Finset.univ.filter fun c : Fin Q₀ =>
          c ≠ fv v ∧ ∀ (u : Fin s.N) (h : (extSubgraph s).Adj v u),
            fe_ext ⟨s(v, u), (extSubgraph s).mem_edgeSet.2 h⟩ ≠ c
      (∀ (i : Fin s.numBlocks) (v : Fin s.N), v ∈ s.blockVerts i →
        (L₀ v).card = ((s.blockVerts i).filter fun u => s.G.Adj v u).card + p_spare) ∧
      (∀ (i : Fin s.numBlocks) (c : Fin Q₀),
        (((s.blockVerts i).filter fun v => c ∉ L₀ v).card : ℝ) ≤ 2 * p.ζ * (s.d : ℝ)) := by
  dsimp only
  let s := decomp.setup
  let Q₀ : ℕ := if isC1Bool then s.q + 2 else s.q + 3
  let p_spare : ℕ := if isC1Bool then 2 else 3
  have hq_eq : s.q = s.d + 1 := by rw [decomp.hq, decomp.hd]
  have hQ₀_eq : Q₀ = s.d + p_spare + 1 := by cases isC1Bool <;> simp [Q₀, p_spare, hq_eq]
  have hqQ₀ : s.q ≤ Q₀ := by cases isC1Bool <;> simp [Q₀]
  have hd_ge_real : (1000 : ℝ) / p.ε₀ ≤ (s.d : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hd_large)
  have hd_ge_1000 : 1000 ≤ s.d := by
    have hεle := p.ε₀_le
    have hpos := p.ε₀_pos
    have h1 : (1000 : ℝ) ≤ 1000 / p.ε₀ := by
      rw [le_div_iff₀ hpos]; norm_num at hεle ⊢; nlinarith
    exact_mod_cast le_trans h1 hd_ge_real
  have hq_pos : 0 < s.q := by omega
  have hd_real_pos : (0 : ℝ) < (s.d : ℝ) := Nat.cast_pos.2 (by omega)
  have hq_real_pos : (0 : ℝ) < (s.q : ℝ) := Nat.cast_pos.2 hq_pos
  -- Step 1a: Obtain full vertex coloring `f_all` via late-row Permutation LLL.
  obtain ⟨f_all, hf_ord, hf_early, hf_proper, hlate_no_send, hblock_col_le2⟩ :=
    exists_late_vertex_coloring decomp col hd_large
  -- Step 1b: Verify hypotheses of `conflict_cleanup_strong` on `extSubgraph s`.
  have hφ_ext_proper : IsProperEdgeColoring (extSubgraph s) s.q (extEdgeColor s) := by
    intro e₁ e₂ hne ⟨w, hw1, hw2⟩ heq
    have h1 := extEdgeColor_some s e₁
    have h2 := extEdgeColor_some s e₂
    rw [heq] at h1
    have hne' : (⟨e₁.1, (extSubgraph_edge_mem_G s e₁.2).1⟩ : s.G.edgeSet) ≠
        ⟨e₂.1, (extSubgraph_edge_mem_G s e₂.2).1⟩ := fun h =>
      hne (Subtype.ext (congrArg (Subtype.val : s.G.edgeSet → Sym2 (Fin s.N)) h))
    exact s.hφ_ext _ _ hne' ⟨w, hw1, hw2⟩ _ h1 h2
  have hf_proper_ext : IsProperVertexColoring (extSubgraph s) s.q f_all :=
    fun u v h => hf_proper u v h.1
  have hsend_site : ∀ (u w : Fin s.N) (hadj : s.G.Adj u w),
      s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some (f_all u) →
      ∃ x : s.Site, u ∈ s.siteMembers x ∧ f_all u = col.f_site x := by
    intro u w hadj hphi
    rcases s.hcover u with huS | ⟨i, hui⟩
    · exact ⟨.inl ⟨u, huS⟩, Finset.mem_singleton_self _, hf_ord ⟨u, huS⟩⟩
    · by_cases hE : ∃ e : Fin s.numEarly, u ∈ s.earlyMembers e
      · rcases hE with ⟨e, he⟩
        exact ⟨.inr e, he, hf_early e u he⟩
      · exfalso
        have huL : u ∈ decomp.lateVerts i :=
          (decomp.hlate_def i u).2 ⟨hui, fun e _ hm => hE ⟨e, hm⟩⟩
        exact hlate_no_send i u huL w hadj hphi
  have hload_ext : ∀ w : Fin s.N, incomingLoad (extSubgraph s) (extEdgeColor s) f_all w ≤ 2 := by
    intro w
    have hle : incomingLoad (extSubgraph s) (extEdgeColor s) f_all w ≤ s.siteRealLoad col.f_site w := by
      unfold incomingLoad SiteSetup.siteRealLoad
      have hpick : ∀ u : Fin s.N,
          (∃ hadj : (extSubgraph s).Adj u w,
            f_all u = extEdgeColor s ⟨s(u, w), (extSubgraph s).mem_edgeSet.2 hadj⟩) →
          ∃ x : s.Site, u ∈ s.siteMembers x ∧ f_all u = col.f_site x := by
        rintro u ⟨hadj, hcol⟩
        have hsome := extEdgeColor_some s ⟨s(u, w), (extSubgraph s).mem_edgeSet.2 hadj⟩
        rw [← hcol] at hsome
        exact hsend_site u w hadj.1 hsome
      by_cases hA : (Finset.univ.filter fun u : Fin s.N =>
          ∃ hadj : (extSubgraph s).Adj u w,
            f_all u = extEdgeColor s ⟨s(u, w), (extSubgraph s).mem_edgeSet.2 hadj⟩).Nonempty
      · rcases hA with ⟨u0, hu0⟩
        have x0 : s.Site := Classical.choose (hpick u0 (Finset.mem_filter.1 hu0).2)
        let toSite : Fin s.N → s.Site := fun u =>
          if h : ∃ hadj : (extSubgraph s).Adj u w,
              f_all u = extEdgeColor s ⟨s(u, w), (extSubgraph s).mem_edgeSet.2 hadj⟩
          then Classical.choose (hpick u h)
          else x0
        refine Finset.card_le_card_of_injOn toSite ?_ ?_
        · intro u hu
          rw [Finset.mem_coe] at hu
          have hcond := (Finset.mem_filter.1 hu).2
          dsimp only [toSite]; simp only [hcond, ↓reduceDIte]
          obtain ⟨hmem, hfeq⟩ := Classical.choose_spec (hpick u hcond)
          rcases hcond with ⟨hadj, hcol⟩
          have hsome := extEdgeColor_some s ⟨s(u, w), (extSubgraph s).mem_edgeSet.2 hadj⟩
          rw [← hcol, hfeq] at hsome
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, u, hmem, hadj.1, hsome⟩)
        · intro u₁ h1 u₂ h2 heq
          rw [Finset.mem_coe] at h1 h2
          have hc1 := (Finset.mem_filter.1 h1).2
          have hc2 := (Finset.mem_filter.1 h2).2
          dsimp only [toSite] at heq; simp only [hc1, hc2, ↓reduceDIte] at heq
          obtain ⟨_, hfeq1⟩ := Classical.choose_spec (hpick u₁ hc1)
          obtain ⟨_, hfeq2⟩ := Classical.choose_spec (hpick u₂ hc2)
          rcases hc1 with ⟨hadj1, hcol1⟩
          rcases hc2 with ⟨hadj2, hcol2⟩
          have hs1 := extEdgeColor_some s ⟨s(u₁, w), (extSubgraph s).mem_edgeSet.2 hadj1⟩
          have hs2 := extEdgeColor_some s ⟨s(u₂, w), (extSubgraph s).mem_edgeSet.2 hadj2⟩
          rw [← hcol1, hfeq1, heq] at hs1
          rw [← hcol2, hfeq2] at hs2
          by_contra hne
          have hedge_ne : (⟨s(u₁, w), s.G.mem_edgeSet.2 hadj1.1⟩ : s.G.edgeSet) ≠
              ⟨s(u₂, w), s.G.mem_edgeSet.2 hadj2.1⟩ := by
            intro h
            have hsym : s(u₁, w) = s(u₂, w) := congrArg (Subtype.val : s.G.edgeSet → Sym2 (Fin s.N)) h
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨hu12, _⟩ | ⟨hu1w, _⟩
            · exact hne hu12
            · exact s.G.loopless.irrefl w (hu1w ▸ hadj1.1)
          exact s.hφ_ext _ _ hedge_ne ⟨w, Sym2.mem_mk_right u₁ w, Sym2.mem_mk_right u₂ w⟩ _ hs1 hs2
      · rw [Finset.not_nonempty_iff_eq_empty] at hA
        have hA' : (Finset.univ.filter fun u : Fin s.N =>
            ∃ hadj : (extSubgraph s).Adj u w,
              f_all u = extEdgeColor s ⟨s(u, w), (extSubgraph s).mem_edgeSet.2 hadj⟩).card = 0 := by
          rw [hA, Finset.card_empty]
        rw [hA']
        exact Nat.zero_le _
    exact le_trans hle (col.hload w)
  have hC1_ext : isC1Bool = true → 0 < s.q ∧ ∀ e : (extSubgraph s).edgeSet, (extEdgeColor s e).1 < s.q - 1 := by
    intro htrue
    refine ⟨hq_pos, fun e => ?_⟩
    have hlt := decomp.hClass1 (hisC1.1 htrue) ⟨e.1, (extSubgraph_edge_mem_G s e.2).1⟩
      (extEdgeColor s e) (extEdgeColor_some s e)
    have : s.q - 1 = d := by rw [decomp.hq]; omega
    omega
  -- Step 1c: Run conflict pseudoforest cleanup on `extSubgraph s`.
  obtain ⟨fe_ext, htot_ext, hkeep_ext, hconf_ge, _, _⟩ :=
    conflict_cleanup_strong s.N s.q (extSubgraph s) (extEdgeColor s) f_all isC1Bool
      hφ_ext_proper hf_proper_ext hload_ext hC1_ext
  let fv : Fin s.N → Fin Q₀ := fun v => Fin.castLE hqQ₀ (f_all v)
  have hfv_proper : IsProperVertexColoring s.G Q₀ fv := by
    intro u v hadj heq
    exact hf_proper u v hadj (Fin.castLE_injective hqQ₀ heq)
  let L₀ : Fin s.N → Finset (Fin Q₀) := fun v =>
    Finset.univ.filter fun c : Fin Q₀ =>
      c ≠ fv v ∧ ∀ (u : Fin s.N) (h : (extSubgraph s).Adj v u),
        fe_ext ⟨s(v, u), (extSubgraph s).mem_edgeSet.2 h⟩ ≠ c
  refine ⟨fv, fe_ext, hfv_proper, htot_ext, ?_, ?_⟩
  · -- Prelist cardinality: `(L₀ v).card = d_B(v) + p_spare`.
    intro i v hvB
    let extNbrs := (extSubgraph s).neighborFinset v
    let edgeCol : Fin s.N → Fin Q₀ := fun u =>
      if h : (extSubgraph s).Adj v u then fe_ext ⟨s(v, u), (extSubgraph s).mem_edgeSet.2 h⟩ else fv v
    let Forb := insert (fv v) (extNbrs.image edgeCol)
    have hL₀_eq : L₀ v = Finset.univ \ Forb := by
      ext c
      simp only [L₀, Forb, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
      constructor
      · rintro ⟨hcv, hall⟩
        refine ⟨hcv, fun u hu => ?_⟩
        have hadj : (extSubgraph s).Adj v u := (SimpleGraph.mem_neighborFinset _ _ _).1 hu
        dsimp only [edgeCol]; simp only [hadj, ↓reduceDIte]
        exact hall u hadj
      · rintro ⟨hcv, hall⟩
        refine ⟨hcv, fun u hadj => ?_⟩
        have h1 := hall u ((SimpleGraph.mem_neighborFinset _ _ _).2 hadj)
        dsimp only [edgeCol] at h1; simp only [hadj, ↓reduceDIte] at h1
        exact h1
    have hfv_not_in : fv v ∉ extNbrs.image edgeCol := by
      intro hmem
      rcases Finset.mem_image.1 hmem with ⟨u, hu, heq⟩
      have hadj : (extSubgraph s).Adj v u := (SimpleGraph.mem_neighborFinset _ _ _).1 hu
      dsimp only [edgeCol] at heq; simp only [hadj, ↓reduceDIte] at heq
      exact htot_ext.2.2 v ⟨s(v, u), (extSubgraph s).mem_edgeSet.2 hadj⟩ (Sym2.mem_mk_left v u) heq.symm
    have hedgeCol_inj : Set.InjOn edgeCol (extNbrs : Set (Fin s.N)) := by
      intro u₁ h1 u₂ h2 heq
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at h1 h2
      dsimp only [edgeCol] at heq; simp only [h1, h2, ↓reduceDIte] at heq
      by_contra hne
      have hedge_ne : (⟨s(v, u₁), (extSubgraph s).mem_edgeSet.2 h1⟩ : (extSubgraph s).edgeSet) ≠
          ⟨s(v, u₂), (extSubgraph s).mem_edgeSet.2 h2⟩ := by
        intro h
        have hsym := congrArg Subtype.val h
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, hu12⟩ | ⟨hvu2, _⟩
        · exact hne hu12
        · exact (extSubgraph s).loopless.irrefl v (hvu2 ▸ h2)
      exact htot_ext.2.1 _ _ hedge_ne ⟨v, Sym2.mem_mk_left v u₁, Sym2.mem_mk_left v u₂⟩ heq
    have hForb_card : Forb.card = 1 + extNbrs.card := by
      dsimp only [Forb]
      rw [Finset.card_insert_of_notMem hfv_not_in, Finset.card_image_of_injOn hedgeCol_inj]
      omega
    have hdeg_split : ((s.blockVerts i).filter fun u => s.G.Adj v u).card + extNbrs.card = s.d := by
      have hpart := Finset.card_filter_add_card_filter_not (s := s.G.neighborFinset v)
        (p := fun u => u ∈ s.blockVerts i)
      have h1 : (s.G.neighborFinset v).filter (fun u => u ∈ s.blockVerts i) =
          (s.blockVerts i).filter (fun u => s.G.Adj v u) := by
        ext u; simp [SimpleGraph.mem_neighborFinset, and_comm]
      have h2 : (s.G.neighborFinset v).filter (fun u => u ∉ s.blockVerts i) = extNbrs := by
        ext u
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, extNbrs, extSubgraph_adj_iff_out s i hvB]
        exact and_comm
      rw [h1, h2, s.G.card_neighborFinset_eq_degree] at hpart
      rw [hpart]
      exact (degree_subsingleton_eq s.G v _ (by classical infer_instance)).trans (s.hreg v)
    change (L₀ v).card = ((s.blockVerts i).filter fun u => s.G.Adj v u).card + p_spare
    rw [hL₀_eq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hForb_card]
    omega
  · -- Column omission bound: `|{v ∈ B_i : c ∉ L₀ v}| ≤ 2 * ζ * d`.
    intro i c
    let VertOmit := (s.blockVerts i).filter fun v => fv v = c
    let ExtOmit := (s.blockVerts i).filter fun v =>
      ∃ (u : Fin s.N) (h : (extSubgraph s).Adj v u),
        fe_ext ⟨s(v, u), (extSubgraph s).mem_edgeSet.2 h⟩ = c
    have hsub_union : ((s.blockVerts i).filter fun v => c ∉ L₀ v) ⊆ VertOmit ∪ ExtOmit := by
      intro v hv
      simp only [Finset.mem_filter, L₀, Finset.mem_univ, true_and, not_and, not_forall,
        Classical.not_not] at hv
      simp only [Finset.mem_union, VertOmit, ExtOmit, Finset.mem_filter]
      by_cases hfv_eq : fv v = c
      · exact Or.inl ⟨hv.1, hfv_eq⟩
      · exact Or.inr ⟨hv.1, hv.2 (Ne.symm hfv_eq)⟩
    have hcard_le_sum : ((s.blockVerts i).filter fun v => c ∉ L₀ v).card ≤ VertOmit.card + ExtOmit.card :=
      le_trans (Finset.card_le_card hsub_union) (Finset.card_union_le _ _)
    have hVertOmit_le2 : VertOmit.card ≤ 2 := by
      by_cases hcq : c.1 < s.q
      · have hEq : VertOmit = (s.blockVerts i).filter fun v => f_all v = ⟨c.1, hcq⟩ := by
          ext v; simp [VertOmit, fv, Fin.ext_iff]
        rw [hEq]; exact hblock_col_le2 i ⟨c.1, hcq⟩
      · have hemp : VertOmit = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro v _ hEq
          have h1 : (f_all v).1 = c.1 := congrArg Fin.val hEq
          exact hcq (h1 ▸ (f_all v).2)
        rw [hemp, Finset.card_empty]; omega
    -- Useful numeric inequalities for both old-color and cleanup-color cases.
    have hK_le : p.K ≤ (50001 : ℝ) / 10000 * p.ε₀ := by
      have hk := p.K_le_of_ζ; have hε : p.ε₀ = p.ζ ^ 2 / 100 := rfl; linarith
    have hq_le_d : (s.q : ℝ) ≤ (1001 : ℝ) / 1000 * (s.d : ℝ) := by
      rw [hq_eq, Nat.cast_add, Nat.cast_one]
      have hd1000 : (1000 : ℝ) ≤ (s.d : ℝ) := by exact_mod_cast hd_ge_1000
      linarith
    have hεd_ge : (1000 : ℝ) ≤ p.ε₀ * (s.d : ℝ) := by
      rwa [div_le_iff₀ p.ε₀_pos, mul_comm] at hd_ge_real
    have hε_le_ζ : p.ε₀ ≤ p.ζ / 10000 := by
      have hζle := p.hζ_le; have hζpos := p.hζ_pos
      have hε : p.ε₀ = p.ζ ^ 2 / 100 := rfl
      norm_num at hζle ⊢; nlinarith
    let cutThresh : ℕ := if isC1Bool then s.q - 1 else s.q
    by_cases hc_old : c.1 < cutThresh
    · -- Old color: every incident exterior edge of color `c` is an un-recolored `φ_ext`-edge.
      have hcq : c.1 < s.q := by cases isC1Bool <;> simp [cutThresh] at hc_old <;> omega
      let cOld : Fin s.q := ⟨c.1, hcq⟩
      have hpick : ∀ v : Fin s.N, v ∈ ExtOmit →
          ∃ u : Fin s.N, ∃ h : (extSubgraph s).Adj v u,
            fe_ext ⟨s(v, u), (extSubgraph s).mem_edgeSet.2 h⟩ = c :=
        fun v hv => (Finset.mem_filter.1 hv).2
      let mapE : Fin s.N → Sym2 (Fin s.N) := fun v =>
        if h : v ∈ ExtOmit then s(v, Classical.choose (hpick v h)) else s(v, v)
      have hExt_le : ExtOmit.card ≤
          (s.G.edgeFinset.filter fun e =>
            (∃ u ∈ e, u ∈ s.blockVerts i) ∧
            (∃ w ∈ e, w ∉ s.blockVerts i) ∧
            ∃ h : e ∈ s.G.edgeSet, s.φ_ext ⟨e, h⟩ = some cOld).card := by
        refine Finset.card_le_card_of_injOn mapE ?_ ?_
        · intro v hv
          rw [Finset.mem_coe] at hv
          dsimp only [mapE]; simp only [hv, ↓reduceDIte]
          set u := Classical.choose (hpick v hv)
          obtain ⟨hadj, hfe⟩ := Classical.choose_spec (hpick v hv)
          have hvB : v ∈ s.blockVerts i := (Finset.mem_filter.1 hv).1
          have huNotB : u ∉ s.blockVerts i := ((extSubgraph_adj_iff_out s i hvB).1 hadj).1
          let eExt : (extSubgraph s).edgeSet := ⟨s(v, u), (extSubgraph s).mem_edgeSet.2 hadj⟩
          have hno_conf : ∀ w ∈ (eExt : Sym2 (Fin s.N)),
              fv w ≠ Fin.castLE hqQ₀ (extEdgeColor s eExt) := by
            intro w hw hconf
            have hge := hconf_ge eExt ⟨w, hw, hconf⟩
            have hge' : cutThresh ≤ (fe_ext eExt).1 := by
              cases isC1Bool <;> simp [cutThresh] at hge ⊢ <;> exact hge
            rw [hfe] at hge'
            omega
          have hkept := hkeep_ext eExt hno_conf
          rw [hfe] at hkept
          have hcol_eq : extEdgeColor s eExt = cOld := Fin.ext (congrArg Fin.val hkept).symm
          have hsome := extEdgeColor_some s eExt
          rw [hcol_eq] at hsome
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 (s.G.mem_edgeSet.2 hadj.1),
            ⟨v, Sym2.mem_mk_left v u, hvB⟩, ⟨u, Sym2.mem_mk_right v u, huNotB⟩,
            s.G.mem_edgeSet.2 hadj.1, hsome⟩)
        · intro v₁ h1 v₂ h2 heq
          rw [Finset.mem_coe] at h1 h2
          dsimp only [mapE] at heq; simp only [h1, h2, ↓reduceDIte] at heq
          set u₂ := Classical.choose (hpick v₂ h2)
          obtain ⟨hadj2, _⟩ := Classical.choose_spec (hpick v₂ h2)
          have hv1B : v₁ ∈ s.blockVerts i := (Finset.mem_filter.1 h1).1
          have hv2B : v₂ ∈ s.blockVerts i := (Finset.mem_filter.1 h2).1
          have hu2NotB : u₂ ∉ s.blockVerts i := ((extSubgraph_adj_iff_out s i hv2B).1 hadj2).1
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hv12, _⟩ | ⟨hv1u2, _⟩
          · exact hv12
          · exact absurd (hv1u2 ▸ hv1B) hu2NotB
      have hExt_r : (ExtOmit.card : ℝ) ≤ s.cutRatio i * ((s.q : ℝ) ^ 2) / (s.d : ℝ) + 2 :=
        le_trans (by exact_mod_cast hExt_le) (decomp.hbal_color_cut i cOld)
      have hcut_term : s.cutRatio i * ((s.q : ℝ) ^ 2) / (s.d : ℝ) ≤
          p.K * (((1001 : ℝ) / 1000) ^ 2) * (s.d : ℝ) := by
        have hq2 : (s.q : ℝ) ^ 2 ≤ ((1001 : ℝ) / 1000 * (s.d : ℝ)) ^ 2 := by
          nlinarith [hq_le_d, hq_real_pos]
        have h1 : s.cutRatio i * ((s.q : ℝ) ^ 2) ≤ p.K * (((1001 : ℝ) / 1000 * (s.d : ℝ)) ^ 2) :=
          le_trans (mul_le_mul_of_nonneg_right (s.hcut_le i) (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hq2 p.K_pos.le)
        rw [div_le_iff₀ hd_real_pos]
        linarith [show p.K * (((1001 : ℝ) / 1000 * (s.d : ℝ)) ^ 2) =
            p.K * ((1001 : ℝ) / 1000) ^ 2 * (s.d : ℝ) * (s.d : ℝ) by ring]
      have htot_r : (((s.blockVerts i).filter fun v => c ∉ L₀ v).card : ℝ) ≤
          (VertOmit.card : ℝ) + (ExtOmit.card : ℝ) := by exact_mod_cast hcard_le_sum
      have hV_r : (VertOmit.card : ℝ) ≤ 2 := by exact_mod_cast hVertOmit_le2
      have h4_le : (4 : ℝ) ≤ p.ζ * (s.d : ℝ) := by nlinarith [hεd_ge, hε_le_ζ, hd_real_pos]
      have hK_term : p.K * ((1001 : ℝ) / 1000) ^ 2 * (s.d : ℝ) ≤ p.ζ * (s.d : ℝ) := by
        have hKζ : p.K * ((1001 : ℝ) / 1000) ^ 2 ≤ p.ζ := by
          norm_num at hK_le hε_le_ζ ⊢; nlinarith [p.ε₀_pos, p.hζ_pos]
        exact mul_le_mul_of_nonneg_right hKζ hd_real_pos.le
      linarith
    · -- Cleanup color: every incident exterior edge of color `c` must be a conflict edge!
      have hc_ge : cutThresh ≤ c.1 := le_of_not_gt hc_old
      let OutVerts := s.blockVerts i \ decomp.lateVerts i
      let IncVerts := (s.blockVerts i).filter fun v =>
        ∃ x : s.Site, ∃ u ∈ s.siteMembers x, u ∉ s.blockVerts i ∧
          ∃ hadj : s.G.Adj u v, s.φ_ext ⟨s(u, v), s.G.mem_edgeSet.2 hadj⟩ = some (col.f_site x)
      have hExt_sub : ExtOmit ⊆ OutVerts ∪ IncVerts := by
        intro v hv
        obtain ⟨hvB, u, hadj, hfe⟩ := Finset.mem_filter.1 hv
        let eExt : (extSubgraph s).edgeSet := ⟨s(v, u), (extSubgraph s).mem_edgeSet.2 hadj⟩
        have hconf : ∃ w ∈ (eExt : Sym2 (Fin s.N)), fv w = Fin.castLE hqQ₀ (extEdgeColor s eExt) := by
          by_contra hnone
          push Not at hnone
          have hkept := hkeep_ext eExt hnone
          rw [hfe] at hkept
          have hval : c.1 = (extEdgeColor s eExt).1 := congrArg Fin.val hkept
          cases hC1 : isC1Bool
          · simp [cutThresh, hC1] at hc_ge
            have hlt := (extEdgeColor s eExt).2
            omega
          · simp [cutThresh, hC1] at hc_ge
            have hlt := (hC1_ext hC1).2 eExt
            omega
        rcases hconf with ⟨w, hw, hfw⟩
        have hf_eq : f_all w = extEdgeColor s eExt := Fin.castLE_injective hqQ₀ hfw
        rw [Sym2.mem_iff] at hw
        rcases hw with hw | hw
        · -- Outgoing send from `v`: `v` cannot be late.
          rw [hw] at hf_eq
          refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hvB, fun hvL => ?_⟩)
          have hsome := extEdgeColor_some s eExt
          rw [← hf_eq] at hsome
          exact hlate_no_send i v hvL u hadj.1 hsome
        · -- Incoming send from `u` to `v`.
          rw [hw] at hf_eq
          have huNotB : u ∉ s.blockVerts i := ((extSubgraph_adj_iff_out s i hvB).1 hadj).1
          have hsome : s.φ_ext ⟨s(u, v), s.G.mem_edgeSet.2 hadj.1.symm⟩ = some (f_all u) := by
            have h1 := extEdgeColor_some s eExt
            rw [← hf_eq] at h1
            have hsw : (⟨s(u, v), s.G.mem_edgeSet.2 hadj.1.symm⟩ : s.G.edgeSet) =
                ⟨s(v, u), s.G.mem_edgeSet.2 hadj.1⟩ := Subtype.ext Sym2.eq_swap
            rw [hsw]; exact h1
          obtain ⟨x, hux, hfx⟩ := hsend_site u v hadj.1.symm hsome
          rw [hfx] at hsome
          exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hvB, x, u, hux, huNotB, hadj.1.symm, hsome⟩)
      have hInc_le : IncVerts.card ≤ s.blockIncomingSends col.f_site i := by
        unfold SiteSetup.blockIncomingSends
        calc
          IncVerts.card = ∑ _v ∈ IncVerts, 1 := by simp
          _ ≤ ∑ v ∈ IncVerts, (Finset.univ.filter fun x : s.Site =>
                ∃ u ∈ s.siteMembers x, u ∉ s.blockVerts i ∧
                  ∃ hadj : s.G.Adj u v, s.φ_ext ⟨s(u, v), s.G.mem_edgeSet.2 hadj⟩ = some (col.f_site x)).card := by
                apply Finset.sum_le_sum
                intro v hv
                obtain ⟨_, x, hrest⟩ := Finset.mem_filter.1 hv
                exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hrest⟩⟩
          _ ≤ ∑ w ∈ s.blockVerts i, (Finset.univ.filter fun x : s.Site =>
                ∃ u ∈ s.siteMembers x, u ∉ s.blockVerts i ∧
                  ∃ hadj : s.G.Adj u w, s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some (col.f_site x)).card :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hExt_le_sum : ExtOmit.card ≤ OutVerts.card + IncVerts.card :=
        le_trans (Finset.card_le_card hExt_sub) (Finset.card_union_le _ _)
      have htot_r : (((s.blockVerts i).filter fun v => c ∉ L₀ v).card : ℝ) ≤
          (VertOmit.card : ℝ) + (OutVerts.card : ℝ) + (IncVerts.card : ℝ) := by
        have hnat : ((s.blockVerts i).filter fun v => c ∉ L₀ v).card ≤
            VertOmit.card + OutVerts.card + IncVerts.card := by omega
        exact_mod_cast hnat
      have hV_r : (VertOmit.card : ℝ) ≤ 2 := by exact_mod_cast hVertOmit_le2
      have hOut_r : (OutVerts.card : ℝ) ≤ (51 : ℝ) / 1000 * p.ζ * (s.q : ℝ) :=
        decomp.hearly_members_le i
      have hInc_r : (IncVerts.card : ℝ) ≤ (2 * p.K + p.ζ) * (s.q : ℝ) :=
        le_trans (by exact_mod_cast hInc_le) (col.hincoming_sends i)
      have h2_le : (2 : ℝ) ≤ (1 : ℝ) / 10 * p.ζ * (s.d : ℝ) := by
        nlinarith [hεd_ge, hε_le_ζ, hd_real_pos]
      have hcoef : (2 * p.K + (1051 : ℝ) / 1000 * p.ζ) ≤ (11 : ℝ) / 10 * p.ζ := by
        norm_num at hK_le hε_le_ζ ⊢; nlinarith [p.ε₀_pos, p.hζ_pos]
      have hprod : (2 * p.K + (1051 : ℝ) / 1000 * p.ζ) * (s.q : ℝ) ≤
          (11 : ℝ) / 10 * p.ζ * ((1001 : ℝ) / 1000 * (s.d : ℝ)) :=
        le_trans (mul_le_mul_of_nonneg_right hcoef hq_real_pos.le)
          (mul_le_mul_of_nonneg_left hq_le_d (mul_nonneg (by norm_num) p.hζ_pos.le))
      nlinarith [htot_r, hV_r, hOut_r, hInc_r, h2_le, hprod, p.hζ_pos, hd_real_pos]

/-- Packaged per-block peeling + core parity-trimming data. -/
structure BlockCorePackage {p : TCC4Params} (s : SiteSetup p) (η_p : ℝ) (Q₀ : ℕ)
    (L₀ : Fin s.N → Finset (Fin Q₀)) (i : Fin s.numBlocks) where
  W : Finset (Fin s.N)
  hW_sub : W ⊆ s.blockVerts i
  φ_peel : {e : Sym2 (Fin s.N) // isPeeledEdgeOn s.G (s.blockVerts i) W e} → Fin Q₀
  hpeel_proper : ∀ e₁ e₂ : {e : Sym2 (Fin s.N) // isPeeledEdgeOn s.G (s.blockVerts i) W e},
    e₁ ≠ e₂ → (∃ w : Fin s.N, w ∈ (e₁ : Sym2 (Fin s.N)) ∧ w ∈ (e₂ : Sym2 (Fin s.N))) →
    φ_peel e₁ ≠ φ_peel e₂
  hpeel_mem : ∀ e : {e : Sym2 (Fin s.N) // isPeeledEdgeOn s.G (s.blockVerts i) W e},
    ∀ x ∈ (e : Sym2 (Fin s.N)), φ_peel e ∈ L₀ x
  core : OrdinaryPaletteInstance η_p
  hcore_Q₀ : core.Q₀ = Q₀
  hcore_m_pos : 0 < core.m
  eCore : Fin core.m ≃ {v : Fin s.N // v ∈ s.blockVerts i \ W}
  hC_adj : ∀ a b : Fin core.m, core.C.Adj a b ↔ s.G.Adj (eCore a).1 (eCore b).1
  hP_sub_L₀ : ∀ (a : Fin core.m) (c : Fin core.Q₀), c ∈ core.P a → Fin.cast hcore_Q₀ c ∈ L₀ (eCore a).1
  hP_disj_peel : ∀ (a : Fin core.m) (e : {e : Sym2 (Fin s.N) // isPeeledEdgeOn s.G (s.blockVerts i) W e}),
    (eCore a).1 ∈ (e : Sym2 (Fin s.N)) →
    ∀ c : Fin core.Q₀, c ∈ core.P a → φ_peel e ≠ Fin.cast hcore_Q₀ c

open Classical in
/-- Step 2: Build `BlockCorePackage` for a single dense block `i` via `weak_vertex_peeling`
and `parity_trimming`. -/
lemma build_block_core
    {p : TCC4Params} {N d Q₀ p_spare m₀ : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {isClass1 : Prop} {η_p : ℝ}
    (decomp : DenseDecomposition p d G isClass1)
    (L₀ : Fin decomp.setup.N → Finset (Fin Q₀))
    (hp_lo : 2 ≤ p_spare)
    (hp_hi : p_spare ≤ 3)
    (hQ₀ : Q₀ = decomp.setup.d + p_spare + 1)
    (hηp : p.ζ ≤ η_p / 100)
    (hd_large : max (2 * m₀ + 100) (Nat.ceil (1000 / p.ε₀)) ≤ decomp.setup.d)
    (i : Fin decomp.setup.numBlocks)
    (hL₀_card : ∀ v ∈ decomp.setup.blockVerts i,
      (L₀ v).card = ((decomp.setup.blockVerts i).filter fun u => decomp.setup.G.Adj v u).card + p_spare)
    (hL₀_col : ∀ c : Fin Q₀,
      (((decomp.setup.blockVerts i).filter fun v => c ∉ L₀ v).card : ℝ) ≤ 2 * p.ζ * (decomp.setup.d : ℝ)) :
    ∃ pkg : BlockCorePackage decomp.setup η_p Q₀ L₀ i, m₀ ≤ pkg.core.m := by
  let s := decomp.setup
  have hq_eq : s.q = s.d + 1 := by rw [decomp.hq, decomp.hd]
  have hd_ceil : Nat.ceil (1000 / p.ε₀) ≤ s.d := le_trans (le_max_right _ _) hd_large
  have hd_m0 : 2 * m₀ + 100 ≤ s.d := le_trans (le_max_left _ _) hd_large
  have hB_lo : ((s.d + 1 : ℕ) : ℝ) - p.c₀ * (s.d : ℝ) ≤ ((s.blockVerts i).card : ℝ) := by
    have h := decomp.hblock_card_lo i; rw [hq_eq] at h; exact h
  have hB_hi : ((s.blockVerts i).card : ℝ) ≤ (1 + p.ε₀ / TCC4Params.a) * ((s.d + 1 : ℕ) : ℝ) := by
    have h := s.hblock_card_hi i; rw [hq_eq] at h; exact h
  have hB_cut :
      ((s.G.edgeFinset.filter fun e => (∃ u ∈ e, u ∈ s.blockVerts i) ∧ (∃ v ∈ e, v ∉ s.blockVerts i)).card : ℝ) ≤
      p.K * (((s.d + 1 : ℕ) : ℝ) ^ 2) := by
    have h1 := le_trans (s.hcut_edges i) (mul_le_mul_of_nonneg_right (s.hcut_le i) (sq_nonneg _))
    rw [hq_eq] at h1; exact h1
  obtain ⟨φ_peel, hpeel_proper, hpeel_mem, hm_lo, hm_hi, _hδ, hL_card, hrow_omit, hcol_omit, hwalks⟩ :=
    weak_vertex_peeling s.G p (s.blockVerts i) L₀ hp_lo hQ₀ s.hreg hd_ceil
      hB_lo hB_hi (decomp.hblock_min_deg i) hB_cut hL₀_card hL₀_col
  let W := (s.blockVerts i).filter fun v =>
    (((s.blockVerts i).filter fun u => s.G.Adj v u).card : ℝ) < (1 - p.ζ) * (s.d : ℝ)
  let C_verts := s.blockVerts i \ W
  let L_core : Fin s.N → Finset (Fin Q₀) := fun v =>
    L₀ v \ (Finset.univ.filter fun c : Fin Q₀ =>
      ∃ e : {e : Sym2 (Fin s.N) // isPeeledEdgeOn s.G (s.blockVerts i) W e},
        v ∈ (e : Sym2 (Fin s.N)) ∧ φ_peel e = c)
  let m := C_verts.card
  let eCore : Fin m ≃ {v : Fin s.N // v ∈ C_verts} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe C_verts)).symm
  let C_fin : SimpleGraph (Fin m) :=
    { Adj := fun a b => s.G.Adj (eCore a).1 (eCore b).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => s.G.loopless.irrefl _ h⟩ }
  let L_fin : Fin m → Finset (Fin Q₀) := fun a => L_core (eCore a).1
  have hdeg_C : ∀ a : Fin m,
      @SimpleGraph.degree _ C_fin a (by classical infer_instance) =
        (C_verts.filter fun u => s.G.Adj (eCore a).1 u).card := by
    intro a
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun b _ => (eCore b).1) ?_ ?_ ?_
    · intro b hb
      rw [SimpleGraph.mem_neighborFinset] at hb
      exact Finset.mem_filter.2 ⟨(eCore b).2, hb⟩
    · intro b₁ _ b₂ _ heq
      exact eCore.injective (Subtype.ext heq)
    · intro u hu
      obtain ⟨huC, hadj⟩ := Finset.mem_filter.1 hu
      refine ⟨eCore.symm ⟨u, huC⟩, ?_, by simp⟩
      rw [SimpleGraph.mem_neighborFinset]
      change s.G.Adj (eCore a).1 (eCore (eCore.symm ⟨u, huC⟩)).1
      simpa using hadj
  have hL_fin_card : ∀ a : Fin m,
      (L_fin a).card = @SimpleGraph.degree _ C_fin a (by classical infer_instance) + p_spare := by
    intro a; rw [hdeg_C a]; exact hL_card (eCore a).1 (eCore a).2
  have hrow_fin : ∀ a : Fin m, ((Q₀ - (L_fin a).card : ℕ) : ℝ) ≤ 4 * p.ζ * (m : ℝ) :=
    fun a => hrow_omit (eCore a).1 (eCore a).2
  have hcol_fin : ∀ c : Fin Q₀,
      ((Finset.univ.filter fun a : Fin m => c ∉ L_fin a).card : ℝ) ≤ 4 * p.ζ * (m : ℝ) := by
    intro c
    have hcard_eq : (Finset.univ.filter fun a : Fin m => c ∉ L_fin a).card =
        (C_verts.filter fun v => c ∉ L_core v).card := by
      refine Finset.card_bij (fun a _ => (eCore a).1) ?_ ?_ ?_
      · intro a ha; exact Finset.mem_filter.2 ⟨(eCore a).2, (Finset.mem_filter.1 ha).2⟩
      · intro a₁ _ a₂ _ heq; exact eCore.injective (Subtype.ext heq)
      · intro v hv
        obtain ⟨hvC, hnot⟩ := Finset.mem_filter.1 hv
        refine ⟨eCore.symm ⟨v, hvC⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        change c ∉ L_core (eCore (eCore.symm ⟨v, hvC⟩)).1
        simpa using hnot
    rw [hcard_eq]; exact hcol_omit c
  obtain ⟨P, hP_sub, hP_deg, hP_row, hP_even, hP_col⟩ :=
    parity_trimming C_fin p η_p L_fin hp_lo hp_hi hQ₀ hηp hd_ceil hm_lo hm_hi
      hL_fin_card hrow_fin hcol_fin
  have hwalks_fin : ∀ u v : Fin m,
      (1 : ℝ) / 5 * ((m : ℝ) ^ 2) ≤
        (((Finset.univ.filter fun xy : Fin m × Fin m =>
            C_fin.Adj u xy.1 ∧ C_fin.Adj xy.1 xy.2 ∧ C_fin.Adj xy.2 v).card : ℕ) : ℝ) := by
    intro u v
    have hcard_eq :
        (Finset.univ.filter fun xy : Fin m × Fin m =>
          C_fin.Adj u xy.1 ∧ C_fin.Adj xy.1 xy.2 ∧ C_fin.Adj xy.2 v).card =
        ((C_verts ×ˢ C_verts).filter fun xy =>
          s.G.Adj (eCore u).1 xy.1 ∧ s.G.Adj xy.1 xy.2 ∧ s.G.Adj xy.2 (eCore v).1).card := by
      refine Finset.card_bij (fun xy _ => ((eCore xy.1).1, (eCore xy.2).1)) ?_ ?_ ?_
      · intro xy hxy
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨(eCore xy.1).2, (eCore xy.2).2⟩,
          (Finset.mem_filter.1 hxy).2⟩
      · intro xy₁ _ xy₂ _ heq
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact Prod.ext (eCore.injective (Subtype.ext h1)) (eCore.injective (Subtype.ext h2))
      · intro ab hab
        obtain ⟨hprod, hadj⟩ := Finset.mem_filter.1 hab
        obtain ⟨haC, hbC⟩ := Finset.mem_product.1 hprod
        refine ⟨(eCore.symm ⟨ab.1, haC⟩, eCore.symm ⟨ab.2, hbC⟩),
          Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        change s.G.Adj (eCore u).1 (eCore (eCore.symm ⟨ab.1, haC⟩)).1 ∧
          s.G.Adj (eCore (eCore.symm ⟨ab.1, haC⟩)).1 (eCore (eCore.symm ⟨ab.2, hbC⟩)).1 ∧
          s.G.Adj (eCore (eCore.symm ⟨ab.2, hbC⟩)).1 (eCore v).1
        simpa using hadj
    rw [hcard_eq]; exact hwalks (eCore u).1 (eCore u).2 (eCore v).1 (eCore v).2
  have hm_ge_m0 : m₀ ≤ m := by
    have h1 : (2 * m₀ + 100 : ℝ) ≤ (s.d : ℝ) := by exact_mod_cast hd_m0
    have h2 : (m₀ : ℝ) ≤ (m : ℝ) := by linarith [hm_lo, h1]
    exact_mod_cast h2
  have hm_pos : 0 < m := by
    have h1 : (100 : ℝ) ≤ (s.d : ℝ) := by exact_mod_cast (show 100 ≤ s.d by omega)
    have h2 : (0 : ℝ) < (m : ℝ) := by linarith [hm_lo, h1]
    exact Nat.cast_pos.1 h2
  have hQ₀_pos : 0 < Q₀ := by omega
  let inst : OrdinaryPaletteInstance η_p :=
    { m := m
      Q₀ := Q₀
      C := C_fin
      decC := inferInstance
      hQ₀_pos := hQ₀_pos
      P := P
      hwalks := hwalks_fin
      hdeg := hP_deg
      hrow_omit := hP_row
      heven_supp := hP_even
      hcol_omit := hP_col }
  refine ⟨{
    W := W
    hW_sub := Finset.filter_subset _ _
    φ_peel := φ_peel
    hpeel_proper := hpeel_proper
    hpeel_mem := hpeel_mem
    core := inst
    hcore_Q₀ := rfl
    hcore_m_pos := hm_pos
    eCore := eCore
    hC_adj := fun _ _ => Iff.rfl
    hP_sub_L₀ := fun a c hc => (Finset.mem_sdiff.1 (hP_sub a hc)).1
    hP_disj_peel := fun a e ha c hc heq => by
      have hnot := (Finset.mem_sdiff.1 (hP_sub a hc)).2
      exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, e, ha, heq⟩)
  }, hm_ge_m0⟩

open Classical in
/-- Step 3: Assemble a global `Q₀`-total coloring of `s.G` from `fv`, `fe_ext`,
per-block `BlockCorePackage`s, and prescribed core edge colorings. -/
lemma assemble_global_total_coloring
    {p : TCC4Params} {Q₀ : ℕ} {η_p : ℝ}
    (s : SiteSetup p)
    (fv : Fin s.N → Fin Q₀)
    (fe_ext : (extSubgraph s).edgeSet → Fin Q₀)
    (hfv_proper : IsProperVertexColoring s.G Q₀ fv)
    (htot_ext : IsTotalColoring (extSubgraph s) Q₀ fv fe_ext)
    (L₀ : Fin s.N → Finset (Fin Q₀))
    (hL₀_def : ∀ v c, c ∈ L₀ v ↔
      c ≠ fv v ∧ ∀ (u : Fin s.N) (h : (extSubgraph s).Adj v u),
        fe_ext ⟨s(v, u), (extSubgraph s).mem_edgeSet.2 h⟩ ≠ c)
    (pkg : ∀ i : Fin s.numBlocks, BlockCorePackage s η_p Q₀ L₀ i)
    (hcores : ∀ i : Fin s.numBlocks, (pkg i).core.HasPrescribedEdgeColoring) :
    HasTotalColoring s.G Q₀ := by
  -- Extract prescribed core edge coloring for every block `i`.
  let φ_core (i : Fin s.numBlocks) : (pkg i).core.C.edgeSet → Fin (pkg i).core.Q₀ :=
    Classical.choose (hcores i)
  have hφ_core_proper : ∀ i, IsProperEdgeColoring (pkg i).core.C (pkg i).core.Q₀ (φ_core i) :=
    fun i => (Classical.choose_spec (hcores i)).1
  have hφ_core_pal : ∀ i (a : Fin (pkg i).core.m) (c : Fin (pkg i).core.Q₀),
      c ∈ (pkg i).core.P a ↔ ∃ b : Fin (pkg i).core.m, ∃ h : (pkg i).core.C.Adj a b,
        φ_core i ⟨s(a, b), (pkg i).core.C.mem_edgeSet.2 h⟩ = c :=
    fun i => (Classical.choose_spec (hcores i)).2
  -- Vertex-to-core-index helper `toCoreIdx i`.
  let toCoreIdx (i : Fin s.numBlocks) (x : Fin s.N) : Fin (pkg i).core.m :=
    if hx : x ∈ s.blockVerts i \ (pkg i).W then (pkg i).eCore.symm ⟨x, hx⟩
    else ⟨0, (pkg i).hcore_m_pos⟩
  have htoCore_spec : ∀ (i : Fin s.numBlocks) (x : Fin s.N) (hx : x ∈ s.blockVerts i \ (pkg i).W),
      ((pkg i).eCore (toCoreIdx i x)).1 = x := by
    intro i x hx
    dsimp only [toCoreIdx]; simp only [hx, ↓reduceDIte]
    simp
  have hcore_edge_mem : ∀ (i : Fin s.numBlocks) (e : s.G.edgeSet),
      (∀ x ∈ (e : Sym2 (Fin s.N)), x ∈ s.blockVerts i \ (pkg i).W) →
      Sym2.map (toCoreIdx i) e.1 ∈ (pkg i).core.C.edgeSet := by
    intro i ⟨e, he⟩ hC
    induction e using Sym2.ind with
    | _ u v =>
      rw [Sym2.map_mk, SimpleGraph.mem_edgeSet, (pkg i).hC_adj]
      have hu : u ∈ s.blockVerts i \ (pkg i).W := hC u (Sym2.mem_mk_left u v)
      have hv : v ∈ s.blockVerts i \ (pkg i).W := hC v (Sym2.mem_mk_right u v)
      rw [htoCore_spec i u hu, htoCore_spec i v hv]
      exact s.G.mem_edgeSet.1 he
  -- Classify every edge of `s.G` into exterior / peeled(i) / core(i).
  have hedge_cover : ∀ e : s.G.edgeSet,
      (e.1 ∈ (extSubgraph s).edgeSet) ∨
      (∃ i : Fin s.numBlocks, isPeeledEdgeOn s.G (s.blockVerts i) (pkg i).W e.1) ∨
      (∃ i : Fin s.numBlocks, ∀ x ∈ (e : Sym2 (Fin s.N)), x ∈ s.blockVerts i \ (pkg i).W) := by
    intro ⟨e, he⟩
    by_cases hsome : (s.φ_ext ⟨e, he⟩).isSome
    · left
      induction e using Sym2.ind with
      | _ u v => exact (extSubgraph s).mem_edgeSet.2 ⟨s.G.mem_edgeSet.1 he, hsome⟩
    · have hnone : (s.φ_ext ⟨e, he⟩).isNone := by
        cases h : s.φ_ext ⟨e, he⟩ <;> simp [h] at hsome ⊢
      rw [s.hφ_ext_dom] at hnone
      rcases hnone with ⟨i, hi⟩
      by_cases hW : ∃ x ∈ e, x ∈ (pkg i).W
      · exact Or.inr (Or.inl ⟨i, he, hi, hW⟩)
      · push Not at hW
        exact Or.inr (Or.inr ⟨i, fun x hx => Finset.mem_sdiff.2 ⟨hi x hx, hW x hx⟩⟩)
  -- Mutual exclusivity helpers.
  have hblock_unique : ∀ (i j : Fin s.numBlocks) (x : Fin s.N),
      x ∈ s.blockVerts i → x ∈ s.blockVerts j → i = j := by
    intro i j x hi hj
    by_contra hne
    exact Finset.disjoint_left.1 (s.hblocks_disj hne) hi hj
  have hnot_ext_of_block : ∀ (i : Fin s.numBlocks) (e : s.G.edgeSet),
      (∀ x ∈ (e : Sym2 (Fin s.N)), x ∈ s.blockVerts i) → e.1 ∉ (extSubgraph s).edgeSet := by
    intro i ⟨e, he⟩ hi hext
    have hsome := (extSubgraph_edge_mem_G s hext).2
    have hnone : (s.φ_ext ⟨e, he⟩).isNone := (s.hφ_ext_dom ⟨e, he⟩).2 ⟨i, hi⟩
    rw [Option.isNone_iff_eq_none] at hnone
    rw [hnone] at hsome; simp at hsome
  -- Define global edge coloring `fe`.
  let fe : s.G.edgeSet → Fin Q₀ := fun e =>
    if hExt : e.1 ∈ (extSubgraph s).edgeSet then
      fe_ext ⟨e.1, hExt⟩
    else if hPeel : ∃ i : Fin s.numBlocks, isPeeledEdgeOn s.G (s.blockVerts i) (pkg i).W e.1 then
      let i := Classical.choose hPeel
      (pkg i).φ_peel ⟨e.1, Classical.choose_spec hPeel⟩
    else if hCore : ∃ i : Fin s.numBlocks, ∀ x ∈ (e : Sym2 (Fin s.N)), x ∈ s.blockVerts i \ (pkg i).W then
      let i := Classical.choose hCore
      Fin.cast (pkg i).hcore_Q₀ (φ_core i ⟨Sym2.map (toCoreIdx i) e.1,
        hcore_edge_mem i e (Classical.choose_spec hCore)⟩)
    else
      fv (e.1.out.1)
  have hfe_ext_eq : ∀ (e : s.G.edgeSet) (hExt : e.1 ∈ (extSubgraph s).edgeSet),
      fe e = fe_ext ⟨e.1, hExt⟩ := by
    intro e hExt; dsimp only [fe]; simp only [hExt, ↓reduceDIte]
  have hfe_peel_eq : ∀ (e : s.G.edgeSet) (i : Fin s.numBlocks)
      (hP : isPeeledEdgeOn s.G (s.blockVerts i) (pkg i).W e.1),
      fe e = (pkg i).φ_peel ⟨e.1, hP⟩ := by
    intro e i hP
    have hnotExt : e.1 ∉ (extSubgraph s).edgeSet := hnot_ext_of_block i e hP.2.1
    have hEx : ∃ j : Fin s.numBlocks, isPeeledEdgeOn s.G (s.blockVerts j) (pkg j).W e.1 := ⟨i, hP⟩
    dsimp only [fe]; simp only [hnotExt, hEx, ↓reduceDIte]
    have hj_eq : Classical.choose hEx = i := by
      rcases hP.2.2 with ⟨x, hx, _⟩
      exact hblock_unique _ i x ((Classical.choose_spec hEx).2.1 x hx) (hP.2.1 x hx)
    have haux : ∀ (j : Fin s.numBlocks) (hPj : isPeeledEdgeOn s.G (s.blockVerts j) (pkg j).W e.1),
        i = j → (pkg j).φ_peel ⟨e.1, hPj⟩ = (pkg i).φ_peel ⟨e.1, hP⟩ := by
      rintro j hPj rfl; rfl
    exact haux (Classical.choose hEx) (Classical.choose_spec hEx) hj_eq.symm
  have hfe_core_eq : ∀ (e : s.G.edgeSet) (i : Fin s.numBlocks)
      (hC : ∀ x ∈ (e : Sym2 (Fin s.N)), x ∈ s.blockVerts i \ (pkg i).W),
      fe e = Fin.cast (pkg i).hcore_Q₀ (φ_core i ⟨Sym2.map (toCoreIdx i) e.1, hcore_edge_mem i e hC⟩) := by
    intro e i hC
    have hB : ∀ x ∈ (e : Sym2 (Fin s.N)), x ∈ s.blockVerts i :=
      fun x hx => (Finset.mem_sdiff.1 (hC x hx)).1
    have hnotExt : e.1 ∉ (extSubgraph s).edgeSet := hnot_ext_of_block i e hB
    have hnotPeel : ¬ ∃ j : Fin s.numBlocks, isPeeledEdgeOn s.G (s.blockVerts j) (pkg j).W e.1 := by
      rintro ⟨j, hPj⟩
      rcases hPj.2.2 with ⟨x, hx, hxW⟩
      have hji : j = i := hblock_unique j i x (hPj.2.1 x hx) (hB x hx)
      subst hji
      exact (Finset.mem_sdiff.1 (hC x hx)).2 hxW
    have hEx : ∃ j : Fin s.numBlocks, ∀ x ∈ (e : Sym2 (Fin s.N)), x ∈ s.blockVerts j \ (pkg j).W := ⟨i, hC⟩
    dsimp only [fe]; simp only [hnotExt, hnotPeel, hEx, ↓reduceDIte]
    have hj_eq : Classical.choose hEx = i := by
      rcases e with ⟨e', he'⟩
      induction e' using Sym2.ind with
      | _ u v =>
        exact hblock_unique _ i u
          (Finset.mem_sdiff.1 (Classical.choose_spec hEx u (Sym2.mem_mk_left u v))).1
          (hB u (Sym2.mem_mk_left u v))
    have haux : ∀ (j : Fin s.numBlocks)
        (hCj : ∀ x ∈ (e : Sym2 (Fin s.N)), x ∈ s.blockVerts j \ (pkg j).W),
        i = j →
        Fin.cast (pkg j).hcore_Q₀ (φ_core j ⟨Sym2.map (toCoreIdx j) e.1, hcore_edge_mem j e hCj⟩) =
        Fin.cast (pkg i).hcore_Q₀ (φ_core i ⟨Sym2.map (toCoreIdx i) e.1, hcore_edge_mem i e hC⟩) := by
      rintro j hCj rfl; rfl
    exact haux (Classical.choose hEx) (Classical.choose_spec hEx) hj_eq.symm
  -- Core edge color belongs to `P (toCoreIdx i w)` (hence to `L₀ w`).
  have hcore_in_P : ∀ (e : s.G.edgeSet) (i : Fin s.numBlocks)
      (hC : ∀ x ∈ (e : Sym2 (Fin s.N)), x ∈ s.blockVerts i \ (pkg i).W)
      (w : Fin s.N) (hw : w ∈ (e : Sym2 (Fin s.N))),
      φ_core i ⟨Sym2.map (toCoreIdx i) e.1, hcore_edge_mem i e hC⟩ ∈ (pkg i).core.P (toCoreIdx i w) := by
    rintro ⟨e, he⟩ i hC w hw
    induction e using Sym2.ind with
    | _ u v =>
      rw [Sym2.mem_iff] at hw
      rw [hφ_core_pal i]
      have hadjC : (pkg i).core.C.Adj (toCoreIdx i u) (toCoreIdx i v) := by
        rw [(pkg i).hC_adj,
          htoCore_spec i u (hC u (Sym2.mem_mk_left u v)),
          htoCore_spec i v (hC v (Sym2.mem_mk_right u v))]
        exact s.G.mem_edgeSet.1 he
      rcases hw with hw | hw
      · rw [hw]; exact ⟨toCoreIdx i v, hadjC, rfl⟩
      · rw [hw]; refine ⟨toCoreIdx i u, hadjC.symm, ?_⟩
        congr 1; apply Subtype.ext
        exact Sym2.eq_swap.trans (Sym2.map_mk (toCoreIdx i) u v).symm
  have hcore_in_L₀ : ∀ (e : s.G.edgeSet) (i : Fin s.numBlocks)
      (hC : ∀ x ∈ (e : Sym2 (Fin s.N)), x ∈ s.blockVerts i \ (pkg i).W)
      (w : Fin s.N) (hw : w ∈ (e : Sym2 (Fin s.N))),
      fe e ∈ L₀ w := by
    intro e i hC w hw
    rw [hfe_core_eq e i hC]
    have h1 := (pkg i).hP_sub_L₀ (toCoreIdx i w) _ (hcore_in_P e i hC w hw)
    rwa [htoCore_spec i w (hC w hw)] at h1
  have hpeel_in_L₀ : ∀ (e : s.G.edgeSet) (i : Fin s.numBlocks)
      (hP : isPeeledEdgeOn s.G (s.blockVerts i) (pkg i).W e.1)
      (w : Fin s.N) (hw : w ∈ (e : Sym2 (Fin s.N))),
      fe e ∈ L₀ w := by
    intro e i hP w hw
    rw [hfe_peel_eq e i hP]
    exact (pkg i).hpeel_mem ⟨e.1, hP⟩ w hw
  have hext_ne_of_L₀ : ∀ (e : s.G.edgeSet) (hExt : e.1 ∈ (extSubgraph s).edgeSet)
      (w : Fin s.N) (hw : w ∈ (e : Sym2 (Fin s.N))) (c : Fin Q₀),
      c ∈ L₀ w → fe e ≠ c := by
    rintro ⟨e, he⟩ hExt w hw c hc
    rw [hfe_ext_eq ⟨e, he⟩ hExt]
    induction e using Sym2.ind with
    | _ u v =>
      rw [Sym2.mem_iff] at hw
      dsimp only at hExt ⊢
      have hadj : (extSubgraph s).Adj u v := (extSubgraph s).mem_edgeSet.1 hExt
      rcases hw with hw | hw
      · rw [hw] at hc
        exact ((hL₀_def u c).1 hc).2 v hadj
      · rw [hw] at hc
        have hsw : (⟨s(u, v), hExt⟩ : (extSubgraph s).edgeSet) =
            ⟨s(v, u), (extSubgraph s).mem_edgeSet.2 hadj.symm⟩ := Subtype.ext Sym2.eq_swap
        rw [hsw]
        exact ((hL₀_def v c).1 hc).2 u hadj.symm
  -- Verify `IsTotalColoring s.G Q₀ fv fe`.
  refine ⟨fv, fe, hfv_proper, ?_, ?_⟩
  · -- Proper edge coloring on all of `s.G`.
    intro e₁ e₂ hne ⟨w, hw1, hw2⟩
    rcases hedge_cover e₁ with hE1 | ⟨i₁, hP1⟩ | ⟨i₁, hC1⟩ <;>
    rcases hedge_cover e₂ with hE2 | ⟨i₂, hP2⟩ | ⟨i₂, hC2⟩
    · rw [hfe_ext_eq e₁ hE1, hfe_ext_eq e₂ hE2]
      exact htot_ext.2.1 ⟨e₁.1, hE1⟩ ⟨e₂.1, hE2⟩
        (fun h => hne (Subtype.ext (congrArg (Subtype.val : (extSubgraph s).edgeSet → Sym2 (Fin s.N)) h)))
        ⟨w, hw1, hw2⟩
    · exact hext_ne_of_L₀ e₁ hE1 w hw1 _ (hpeel_in_L₀ e₂ i₂ hP2 w hw2)
    · exact hext_ne_of_L₀ e₁ hE1 w hw1 _ (hcore_in_L₀ e₂ i₂ hC2 w hw2)
    · exact (hext_ne_of_L₀ e₂ hE2 w hw2 _ (hpeel_in_L₀ e₁ i₁ hP1 w hw1)).symm
    · have hij : i₁ = i₂ := hblock_unique i₁ i₂ w (hP1.2.1 w hw1) (hP2.2.1 w hw2)
      subst hij
      rw [hfe_peel_eq e₁ i₁ hP1, hfe_peel_eq e₂ i₁ hP2]
      exact (pkg i₁).hpeel_proper ⟨e₁.1, hP1⟩ ⟨e₂.1, hP2⟩
        (fun h => hne (Subtype.ext (congrArg
          (Subtype.val : {e : Sym2 (Fin s.N) // isPeeledEdgeOn s.G (s.blockVerts i₁) (pkg i₁).W e} → Sym2 (Fin s.N)) h)))
        ⟨w, hw1, hw2⟩
    · have hij : i₁ = i₂ := hblock_unique i₁ i₂ w (hP1.2.1 w hw1) (Finset.mem_sdiff.1 (hC2 w hw2)).1
      subst hij
      rw [hfe_peel_eq e₁ i₁ hP1, hfe_core_eq e₂ i₁ hC2]
      have hw1' : ((pkg i₁).eCore (toCoreIdx i₁ w)).1 ∈ (⟨e₁.1, hP1⟩ : {e // isPeeledEdgeOn _ _ _ e}).1 := by
        rw [htoCore_spec i₁ w (hC2 w hw2)]; exact hw1
      exact (pkg i₁).hP_disj_peel (toCoreIdx i₁ w) ⟨e₁.1, hP1⟩ hw1' _ (hcore_in_P e₂ i₁ hC2 w hw2)
    · exact (hext_ne_of_L₀ e₂ hE2 w hw2 _ (hcore_in_L₀ e₁ i₁ hC1 w hw1)).symm
    · have hij : i₁ = i₂ := hblock_unique i₁ i₂ w (Finset.mem_sdiff.1 (hC1 w hw1)).1 (hP2.2.1 w hw2)
      subst hij
      rw [hfe_core_eq e₁ i₁ hC1, hfe_peel_eq e₂ i₁ hP2]
      have hw2' : ((pkg i₁).eCore (toCoreIdx i₁ w)).1 ∈ (⟨e₂.1, hP2⟩ : {e // isPeeledEdgeOn _ _ _ e}).1 := by
        rw [htoCore_spec i₁ w (hC1 w hw1)]; exact hw2
      exact ((pkg i₁).hP_disj_peel (toCoreIdx i₁ w) ⟨e₂.1, hP2⟩ hw2' _ (hcore_in_P e₁ i₁ hC1 w hw1)).symm
    · have hij : i₁ = i₂ := hblock_unique i₁ i₂ w
        (Finset.mem_sdiff.1 (hC1 w hw1)).1 (Finset.mem_sdiff.1 (hC2 w hw2)).1
      subst hij
      rw [hfe_core_eq e₁ i₁ hC1, hfe_core_eq e₂ i₁ hC2]
      intro hcast
      have hval := Fin.cast_injective (pkg i₁).hcore_Q₀ hcast
      have hne_c : (⟨Sym2.map (toCoreIdx i₁) e₁.1, hcore_edge_mem i₁ e₁ hC1⟩ : (pkg i₁).core.C.edgeSet) ≠
          ⟨Sym2.map (toCoreIdx i₁) e₂.1, hcore_edge_mem i₁ e₂ hC2⟩ := by
        intro heq_c
        have hmap : Sym2.map (toCoreIdx i₁) e₁.1 = Sym2.map (toCoreIdx i₁) e₂.1 :=
          congrArg (Subtype.val : (pkg i₁).core.C.edgeSet → Sym2 (Fin (pkg i₁).core.m)) heq_c
        have he12 : e₁.1 = e₂.1 := by
          rcases e₁ with ⟨s1, hs1⟩; rcases e₂ with ⟨s2, hs2⟩
          induction s1 using Sym2.ind with
          | _ u₁ v₁ =>
            induction s2 using Sym2.ind with
            | _ u₂ v₂ =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
              rw [Sym2.eq_iff]
              have hu1 := htoCore_spec i₁ u₁ (hC1 u₁ (Sym2.mem_mk_left u₁ v₁))
              have hv1 := htoCore_spec i₁ v₁ (hC1 v₁ (Sym2.mem_mk_right u₁ v₁))
              have hu2 := htoCore_spec i₁ u₂ (hC2 u₂ (Sym2.mem_mk_left u₂ v₂))
              have hv2 := htoCore_spec i₁ v₂ (hC2 v₂ (Sym2.mem_mk_right u₂ v₂))
              rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; exact ⟨by rw [← hu1, h1, hu2], by rw [← hv1, h2, hv2]⟩
              · right; exact ⟨by rw [← hu1, h1, hv2], by rw [← hv1, h2, hu2]⟩
        exact hne (Subtype.ext he12)
      exact hφ_core_proper i₁ _ _ hne_c
        ⟨toCoreIdx i₁ w, Sym2.mem_map.2 ⟨w, hw1, rfl⟩,
          Sym2.mem_map.2 ⟨w, hw2, rfl⟩⟩ hval
  · -- Vertex–edge incidence on all of `s.G`.
    intro w e hw
    rcases hedge_cover e with hExt | ⟨i, hP⟩ | ⟨i, hC⟩
    · rw [hfe_ext_eq e hExt]
      exact htot_ext.2.2 w ⟨e.1, hExt⟩ hw
    · exact ((hL₀_def w (fe e)).1 (hpeel_in_L₀ e i hP w hw)).1.symm
    · exact ((hL₀_def w (fe e)).1 (hcore_in_L₀ e i hC w hw)).1.symm

open Classical in
/-- **Part (2) of `TCC4.M5Stmt`**: Late-row permutations + exterior cleanup + weak peeling +
`p`-batch parity trimming reducing Theorem 1 to core `OrdinaryPaletteInstance η_p`s. -/
theorem m5_part2 :
    ∀ (p : TCC4Params) (η_p : ℝ) (m₀ : ℕ),
      0 < η_p → p.ζ ≤ η_p / 100 →
      ∃ d₀ : ℕ,
        ∀ {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
          (isClass1 : Prop) [Decidable isClass1]
          (decomp : DenseDecomposition p d G isClass1),
        SiteColoringOutput decomp.setup →
        d₀ ≤ d →
        ∃ cores : Fin decomp.setup.numBlocks → OrdinaryPaletteInstance η_p,
          (∀ i, m₀ ≤ (cores i).m) ∧
          ((∀ i, (cores i).HasPrescribedEdgeColoring) →
            HasTotalColoring G (if isClass1 then d + 3 else d + 4)) := by
  intro p η_p m₀ _hηp_pos hζ_le
  refine ⟨max (2 * m₀ + 100) (Nat.ceil (1000 / p.ε₀)), ?_⟩
  intro N d G _ isClass1 _ decomp col hd₀
  let s := decomp.setup
  let isC1Bool : Bool := decide isClass1
  have hisC1 : isC1Bool = true ↔ isClass1 := decide_eq_true_iff
  have hd_setup : max (2 * m₀ + 100) (Nat.ceil (1000 / p.ε₀)) ≤ s.d := by
    rw [decomp.hd]; exact hd₀
  have hd_ceil : Nat.ceil (1000 / p.ε₀) ≤ s.d := le_trans (le_max_right _ _) hd_setup
  let Q₀ : ℕ := if isC1Bool then s.q + 2 else s.q + 3
  let p_spare : ℕ := if isC1Bool then 2 else 3
  have hq_eq : s.q = s.d + 1 := by rw [decomp.hq, decomp.hd]
  have hQ₀_eq : Q₀ = s.d + p_spare + 1 := by
    dsimp only [Q₀, p_spare]; cases isC1Bool <;> simp [hq_eq]
  have hp_lo : 2 ≤ p_spare := by dsimp only [p_spare]; cases isC1Bool <;> simp
  have hp_hi : p_spare ≤ 3 := by dsimp only [p_spare]; cases isC1Bool <;> simp
  obtain ⟨fv, fe_ext, hfv_proper, htot_ext, hL₀_card, hL₀_col⟩ :=
    exterior_cleanup_and_prelists decomp col isC1Bool hisC1 hd_ceil
  let L₀ : Fin s.N → Finset (Fin Q₀) := fun v =>
    Finset.univ.filter fun c : Fin Q₀ =>
      c ≠ fv v ∧ ∀ (u : Fin s.N) (h : (extSubgraph s).Adj v u),
        fe_ext ⟨s(v, u), (extSubgraph s).mem_edgeSet.2 h⟩ ≠ c
  have hbuild : ∀ i : Fin s.numBlocks,
      ∃ pkg : BlockCorePackage s η_p Q₀ L₀ i, m₀ ≤ pkg.core.m := fun i =>
    build_block_core decomp L₀ hp_lo hp_hi hQ₀_eq hζ_le hd_setup i (hL₀_card i) (hL₀_col i)
  let pkg : ∀ i : Fin s.numBlocks, BlockCorePackage s η_p Q₀ L₀ i :=
    fun i => Classical.choose (hbuild i)
  refine ⟨fun i => (pkg i).core, fun i => Classical.choose_spec (hbuild i), fun hcores => ?_⟩
  have htot_s : HasTotalColoring s.G Q₀ :=
    assemble_global_total_coloring s fv fe_ext hfv_proper htot_ext L₀
      (fun v c => by simp only [L₀, Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl) pkg hcores
  have hK_eq : Q₀ = (if isClass1 then d + 3 else d + 4) := by
    by_cases hc : isClass1
    · have hb : isC1Bool = true := hisC1.2 hc
      simp only [Q₀, hb, ↓reduceIte, hc]
      change decomp.setup.q + 2 = d + 3
      rw [decomp.hq]
    · have hb : isC1Bool = false := Bool.eq_false_iff.2 (fun h => hc (hisC1.1 h))
      simp only [Q₀, hb, Bool.false_eq_true, ↓reduceIte, hc]
      change decomp.setup.q + 3 = d + 4
      rw [decomp.hq]
  exact hasTotalColoring_of_heq decomp.hN hK_eq decomp.hG htot_s

end TCC4.M5
