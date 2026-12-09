module

public import TCC4.M5_LateAndCleanup.PermutationLLL

@[expose] public section

/-!
# Concrete Late-Row Square Boards for Dense Blocks

Instantiates `square_board_lll` on the surviving late-row square boards of a
`DenseDecomposition` + `SiteColoringOutput` to produce a full proper vertex coloring
`f_all : Fin s.N → Fin s.q` of `s.G` agreeing with `col.f_site` on all ordinary vertices
and early members, with zero outgoing exterior sends from late vertices and at most `2`
vertices per color in each dense block.
-/

namespace TCC4.M5

open scoped BigOperators
open TCC4.SpecGate

open Classical in
/-- Helper: assemble full vertex coloring `f_all` from a valid board permutation tuple `π`. -/
lemma late_board_assemble
    {p : TCC4Params} {N d : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {isClass1 : Prop}
    (decomp : DenseDecomposition p d G isClass1)
    (col : SiteColoringOutput decomp.setup)
    (hq_pos : 0 < decomp.setup.q)
    (q_b : Fin decomp.setup.numBlocks → ℕ)
    (colOf : ∀ i : Fin decomp.setup.numBlocks, Fin (q_b i) ↪ Fin decomp.setup.q)
    (rowVert : ∀ i : Fin decomp.setup.numBlocks, Fin (q_b i) → Option (Fin decomp.setup.N))
    (hcolOf_not_early : ∀ i cIdx (e : Fin decomp.setup.numEarly),
      decomp.setup.earlyBlock e = i → colOf i cIdx ≠ col.f_site (.inr e))
    (hrowVert_mem : ∀ i r v, rowVert i r = some v → v ∈ decomp.lateVerts i)
    (hrowVert_inj : ∀ i r₁ r₂ v, rowVert i r₁ = some v → rowVert i r₂ = some v → r₁ = r₂)
    (hlate_row : ∀ (i : Fin decomp.setup.numBlocks) (v : Fin decomp.setup.N),
      v ∈ decomp.lateVerts i → ∃ r : Fin (q_b i), rowVert i r = some v)
    (π : PermSpace q_b)
    (hπ_site : ∀ i r v, rowVert i r = some v → ∀ (x : decomp.setup.Site),
      col.f_site x = colOf i (π i r) → ∀ u ∈ decomp.setup.siteMembers x, ¬ decomp.setup.G.Adj u v)
    (hπ_seed : ∀ i r v, rowVert i r = some v → ∀ u (hadj : decomp.setup.G.Adj v u),
      decomp.setup.φ_ext ⟨s(v, u), decomp.setup.G.mem_edgeSet.2 hadj⟩ ≠ some (colOf i (π i r)))
    (hπ_inter : ∀ i₁ r₁ i₂ r₂ v₁ v₂, i₁ ≠ i₂ →
      rowVert i₁ r₁ = some v₁ → rowVert i₂ r₂ = some v₂ → decomp.setup.G.Adj v₁ v₂ →
      colOf i₁ (π i₁ r₁) ≠ colOf i₂ (π i₂ r₂)) :
    let s := decomp.setup
    ∃ f_all : Fin s.N → Fin s.q,
      (∀ v : {x : Fin s.N // x ∈ s.S}, f_all v.1 = col.f_site (.inl v)) ∧
      (∀ (e : Fin s.numEarly) (u : Fin s.N), u ∈ s.earlyMembers e → f_all u = col.f_site (.inr e)) ∧
      IsProperVertexColoring s.G s.q f_all ∧
      (∀ (i : Fin s.numBlocks) (v : Fin s.N), v ∈ decomp.lateVerts i →
        ∀ (u : Fin s.N) (hadj : s.G.Adj v u),
          s.φ_ext ⟨s(v, u), s.G.mem_edgeSet.2 hadj⟩ ≠ some (f_all v)) ∧
      (∀ (i : Fin s.numBlocks) (c : Fin s.q),
        ((s.blockVerts i).filter fun v => f_all v = c).card ≤ 2) := by
  dsimp only
  let s := decomp.setup
  have hsite_disj_late : ∀ (x : s.Site) (j : Fin s.numBlocks) (u : Fin s.N),
      u ∈ s.siteMembers x → u ∉ decomp.lateVerts j := by
    intro x j u hu hlate
    cases x with
    | inl v =>
      simp only [SiteSetup.siteMembers, Finset.mem_singleton] at hu
      subst hu
      exact Finset.disjoint_left.1 (s.hS_disj j) v.2 ((decomp.hlate_def j v.1).1 hlate).1
    | inr e =>
      have hmemB : u ∈ s.blockVerts (s.earlyBlock e) := s.hearly_sub e hu
      have hmemJ : u ∈ s.blockVerts j := ((decomp.hlate_def j u).1 hlate).1
      have hbj : s.earlyBlock e = j := by
        by_contra hne
        exact Finset.disjoint_left.1 (s.hblocks_disj hne) hmemB hmemJ
      exact ((decomp.hlate_def j u).1 hlate).2 e hbj hu
  let f_all : Fin s.N → Fin s.q := fun v =>
    if hS : v ∈ s.S then
      col.f_site (.inl ⟨v, hS⟩)
    else if hE : ∃ e : Fin s.numEarly, v ∈ s.earlyMembers e then
      col.f_site (.inr (Classical.choose hE))
    else if hL : ∃ i : Fin s.numBlocks, v ∈ decomp.lateVerts i then
      let i := Classical.choose hL
      let r := Classical.choose (hlate_row i v (Classical.choose_spec hL))
      colOf i (π i r)
    else
      ⟨0, hq_pos⟩
  have hf_ord : ∀ v : {x : Fin s.N // x ∈ s.S}, f_all v.1 = col.f_site (.inl v) := by
    intro v; dsimp only [f_all]; simp only [v.2, ↓reduceDIte]; rfl
  have hf_early : ∀ (e : Fin s.numEarly) (u : Fin s.N), u ∈ s.earlyMembers e →
      f_all u = col.f_site (.inr e) := by
    intro e u hu
    have huS : u ∉ s.S := fun hS =>
      Finset.disjoint_left.1 (s.hS_disj (s.earlyBlock e)) hS (s.hearly_sub e hu)
    have hE : ∃ e' : Fin s.numEarly, u ∈ s.earlyMembers e' := ⟨e, hu⟩
    dsimp only [f_all]
    simp only [huS, hE, ↓reduceDIte]
    congr 2
    by_contra hne
    exact Finset.disjoint_left.1 (s.hearly_disj hne) (Classical.choose_spec hE) hu
  have hf_late : ∀ (i : Fin s.numBlocks) (v : Fin s.N) (r : Fin (q_b i)),
      rowVert i r = some v → f_all v = colOf i (π i r) := by
    intro i v r hrv
    have hvL : v ∈ decomp.lateVerts i := hrowVert_mem i r v hrv
    have hvS : v ∉ s.S := fun hS =>
      Finset.disjoint_left.1 (s.hS_disj i) hS ((decomp.hlate_def i v).1 hvL).1
    have hvE : ¬ ∃ e : Fin s.numEarly, v ∈ s.earlyMembers e := by
      rintro ⟨e, he⟩; exact hsite_disj_late (.inr e) i v he hvL
    have hL : ∃ j : Fin s.numBlocks, v ∈ decomp.lateVerts j := ⟨i, hvL⟩
    dsimp only [f_all]
    simp only [hvS, hvE, hL, ↓reduceDIte]
    have hi_eq : Classical.choose hL = i := by
      by_contra hne
      exact Finset.disjoint_left.1 (s.hblocks_disj hne)
        ((decomp.hlate_def _ v).1 (Classical.choose_spec hL)).1 ((decomp.hlate_def i v).1 hvL).1
    have haux : ∀ (j : Fin s.numBlocks) (hj : v ∈ decomp.lateVerts j), i = j →
        colOf j (π j (Classical.choose (hlate_row j v hj))) = colOf i (π i r) := by
      rintro j hj rfl
      congr 2
      exact hrowVert_inj i _ r v (Classical.choose_spec (hlate_row i v hj)) hrv
    exact haux (Classical.choose hL) (Classical.choose_spec hL) hi_eq.symm
  have htrich : ∀ v : Fin s.N,
      (v ∈ s.S) ∨ (∃ e : Fin s.numEarly, v ∈ s.earlyMembers e) ∨ (∃ i : Fin s.numBlocks, v ∈ decomp.lateVerts i) := by
    intro v
    rcases s.hcover v with hS | ⟨i, hi⟩
    · exact Or.inl hS
    · by_cases hE : ∃ e : Fin s.numEarly, v ∈ s.earlyMembers e
      · exact Or.inr (Or.inl hE)
      · exact Or.inr (Or.inr ⟨i, (decomp.hlate_def i v).2 ⟨hi, fun e _ hmem => hE ⟨e, hmem⟩⟩⟩)
  have hf_site_mem : ∀ (x : s.Site) (u : Fin s.N), u ∈ s.siteMembers x → f_all u = col.f_site x := by
    intro x u hu
    cases x with
    | inl v => simp only [SiteSetup.siteMembers, Finset.mem_singleton] at hu; subst hu; exact hf_ord v
    | inr e => exact hf_early e u hu
  have hf_proper : IsProperVertexColoring s.G s.q f_all := by
    intro u w hadj
    have hsite_vs_site : ∀ (x y : s.Site), u ∈ s.siteMembers x → w ∈ s.siteMembers y → f_all u ≠ f_all w := by
      intro x y hx hy
      rw [hf_site_mem x u hx, hf_site_mem y w hy]
      have hne : x ≠ y := by
        intro hxy; subst hxy
        cases x with
        | inl v =>
          simp only [SiteSetup.siteMembers, Finset.mem_singleton] at hx hy
          subst hx; subst hy; exact s.G.loopless.irrefl v.1 hadj
        | inr e => exact s.hearly_indep e u hx w hy hadj
      refine col.hproper x y (s.hH_real x y hne ⟨u, ?_, w, ?_, hadj⟩)
      · cases x <;> exact hx
      · cases y <;> exact hy
    have hsite_vs_late : ∀ (x : s.Site) (i : Fin s.numBlocks) (a b : Fin s.N),
        s.G.Adj a b → a ∈ s.siteMembers x → b ∈ decomp.lateVerts i → f_all a ≠ f_all b := by
      intro x i a b hab hax hbL heq
      obtain ⟨r, hrv⟩ := hlate_row i b hbL
      rw [hf_site_mem x a hax, hf_late i b r hrv] at heq
      exact hπ_site i r b hrv x heq a hax hab
    rcases htrich u with huS | ⟨eu, heu⟩ | ⟨iu, hiu⟩ <;>
    rcases htrich w with hwS | ⟨ew, hew⟩ | ⟨iw, hiw⟩
    · exact hsite_vs_site (.inl ⟨u, huS⟩) (.inl ⟨w, hwS⟩) (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
    · exact hsite_vs_site (.inl ⟨u, huS⟩) (.inr ew) (Finset.mem_singleton_self _) hew
    · exact hsite_vs_late (.inl ⟨u, huS⟩) iw u w hadj (Finset.mem_singleton_self _) hiw
    · exact hsite_vs_site (.inr eu) (.inl ⟨w, hwS⟩) heu (Finset.mem_singleton_self _)
    · exact hsite_vs_site (.inr eu) (.inr ew) heu hew
    · exact hsite_vs_late (.inr eu) iw u w hadj heu hiw
    · exact (hsite_vs_late (.inl ⟨w, hwS⟩) iu w u hadj.symm (Finset.mem_singleton_self _) hiu).symm
    · exact (hsite_vs_late (.inr ew) iu w u hadj.symm hew hiu).symm
    · obtain ⟨ru, hru⟩ := hlate_row iu u hiu
      obtain ⟨rw_, hrw⟩ := hlate_row iw w hiw
      rw [hf_late iu u ru hru, hf_late iw w rw_ hrw]
      by_cases hij : iu = iw
      · subst hij
        intro heq
        have hreq : ru = rw_ := (π iu).injective ((colOf iu).injective heq)
        rw [hreq, hrw] at hru
        have huw : u = w := (Option.some.inj hru).symm
        subst u
        exact s.G.loopless.irrefl w hadj
      · exact hπ_inter iu ru iw rw_ u w hij hru hrw hadj
  have hlate_no_send : ∀ (i : Fin s.numBlocks) (v : Fin s.N), v ∈ decomp.lateVerts i →
      ∀ (u : Fin s.N) (hadj : s.G.Adj v u),
        s.φ_ext ⟨s(v, u), s.G.mem_edgeSet.2 hadj⟩ ≠ some (f_all v) := by
    intro i v hv u hadj hphi
    obtain ⟨r, hrv⟩ := hlate_row i v hv
    rw [hf_late i v r hrv] at hphi
    exact hπ_seed i r v hrv u hadj hphi
  have hblock_col_le2 : ∀ (i : Fin s.numBlocks) (c : Fin s.q),
      ((s.blockVerts i).filter fun v => f_all v = c).card ≤ 2 := by
    intro i c
    by_cases hcE : ∃ e : Fin s.numEarly, s.earlyBlock e = i ∧ col.f_site (.inr e) = c
    · rcases hcE with ⟨e, hbi, hec⟩
      have hsub : ((s.blockVerts i).filter fun v => f_all v = c) ⊆ s.earlyMembers e := by
        intro v hv
        simp only [Finset.mem_filter] at hv
        by_cases hvL : v ∈ decomp.lateVerts i
        · exfalso
          obtain ⟨r, hrv⟩ := hlate_row i v hvL
          rw [hf_late i v r hrv] at hv
          exact hcolOf_not_early i (π i r) e hbi (hv.2.trans hec.symm)
        · have hnotall : ¬ ∀ e' : Fin s.numEarly, s.earlyBlock e' = i → v ∉ s.earlyMembers e' :=
            fun hall => hvL ((decomp.hlate_def i v).2 ⟨hv.1, hall⟩)
          push Not at hnotall
          rcases hnotall with ⟨e', hbe', hvmem'⟩
          have hf' := hf_early e' v hvmem'
          rw [hv.2] at hf'
          have heq_e : e' = e := by
            by_contra hne
            exact col.hproper (.inr e') (.inr e)
              (s.hH_early_clique e' e hne (hbe'.trans hbi.symm)) (hf'.symm.trans hec.symm)
          exact heq_e ▸ hvmem'
      exact le_trans (Finset.card_le_card hsub) (s.hearly_card_hi e)
    · have hcard_le1 : ((s.blockVerts i).filter fun v => f_all v = c).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro v₁ hv₁ v₂ hv₂
        simp only [Finset.mem_filter] at hv₁ hv₂
        have hv1L : v₁ ∈ decomp.lateVerts i := by
          refine (decomp.hlate_def i v₁).2 ⟨hv₁.1, fun e hbe hmem => ?_⟩
          have hf1 := hf_early e v₁ hmem
          rw [hv₁.2] at hf1
          exact hcE ⟨e, hbe, hf1.symm⟩
        have hv2L : v₂ ∈ decomp.lateVerts i := by
          refine (decomp.hlate_def i v₂).2 ⟨hv₂.1, fun e hbe hmem => ?_⟩
          have hf2 := hf_early e v₂ hmem
          rw [hv₂.2] at hf2
          exact hcE ⟨e, hbe, hf2.symm⟩
        obtain ⟨r₁, hr₁⟩ := hlate_row i v₁ hv1L
        obtain ⟨r₂, hr₂⟩ := hlate_row i v₂ hv2L
        rw [hf_late i v₁ r₁ hr₁] at hv₁
        rw [hf_late i v₂ r₂ hr₂] at hv₂
        have hreq : r₁ = r₂ := (π i).injective ((colOf i).injective (hv₁.2.trans hv₂.2.symm))
        rw [hreq, hr₂] at hr₁
        exact (Option.some.inj hr₁).symm
      omega
  exact ⟨f_all, hf_ord, hf_early, hf_proper, hlate_no_send, hblock_col_le2⟩

open Classical in
/-- Helper: total forbidden cell count per late-row board is `≤ 2 * (7 * ε₀) * q²`. -/
lemma late_board_sum_fRow
    {p : TCC4Params} {N d : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {isClass1 : Prop}
    (decomp : DenseDecomposition p d G isClass1)
    (col : SiteColoringOutput decomp.setup)
    (q_b : Fin decomp.setup.numBlocks → ℕ)
    (colOf : ∀ i : Fin decomp.setup.numBlocks, Fin (q_b i) ↪ Fin decomp.setup.q)
    (rowVert : ∀ i : Fin decomp.setup.numBlocks, Fin (q_b i) → Option (Fin decomp.setup.N))
    (v₀ : Fin decomp.setup.numBlocks → Fin decomp.setup.N)
    (hK_le : p.K ≤ (50001 : ℝ) / 10000 * p.ε₀)
    (hrowVert_mem : ∀ i r v, rowVert i r = some v → v ∈ decomp.lateVerts i)
    (hrowVert_inj : ∀ i r₁ r₂ v, rowVert i r₁ = some v → rowVert i r₂ = some v → r₁ = r₂)
    (hsite_members_disj : ∀ (x₁ x₂ : decomp.setup.Site), x₁ ≠ x₂ →
      Disjoint (decomp.setup.siteMembers x₁) (decomp.setup.siteMembers x₂))
    (hcolOf_site_out : ∀ i cIdx (x : decomp.setup.Site),
      col.f_site x = colOf i cIdx → ∀ u ∈ decomp.setup.siteMembers x, u ∉ decomp.setup.blockVerts i)
    (i : Fin decomp.setup.numBlocks) :
    ∑ r : Fin (q_b i),
      ((Finset.univ.filter fun cIdx : Fin (q_b i) =>
        match rowVert i r with
        | none => False
        | some v =>
          (∃ x : decomp.setup.Site, col.f_site x = colOf i cIdx ∧
            ∃ u ∈ decomp.setup.siteMembers x, decomp.setup.G.Adj u v) ∨
          (∃ u : Fin decomp.setup.N, ∃ hadj : decomp.setup.G.Adj v u,
            decomp.setup.φ_ext ⟨s(v, u), decomp.setup.G.mem_edgeSet.2 hadj⟩ = some (colOf i cIdx))).card : ℝ) ≤
      2 * (7 * p.ε₀) * ((decomp.setup.q : ℝ) ^ 2) := by
  let s := decomp.setup
  let isSiteExcl (v : Fin s.N) (c : Fin s.q) : Prop :=
    ∃ x : s.Site, col.f_site x = c ∧ ∃ u ∈ s.siteMembers x, s.G.Adj u v
  let isSeedExcl (v : Fin s.N) (c : Fin s.q) : Prop :=
    ∃ u : Fin s.N, ∃ hadj : s.G.Adj v u, s.φ_ext ⟨s(v, u), s.G.mem_edgeSet.2 hadj⟩ = some c
  let isForb (r : Fin (q_b i)) (cIdx : Fin (q_b i)) : Prop :=
    match rowVert i r with
    | none => False
    | some v => isSiteExcl v (colOf i cIdx) ∨ isSeedExcl v (colOf i cIdx)
  set cutEdges := s.G.edgeFinset.filter fun e =>
    (∃ u ∈ e, u ∈ s.blockVerts i) ∧ (∃ v ∈ e, v ∉ s.blockVerts i)
  let siteCells := Finset.univ.filter fun rc : Fin (q_b i) × Fin (q_b i) =>
    match rowVert i rc.1 with | none => False | some v => isSiteExcl v (colOf i rc.2)
  let seedCells := Finset.univ.filter fun rc : Fin (q_b i) × Fin (q_b i) =>
    match rowVert i rc.1 with | none => False | some v => isSeedExcl v (colOf i rc.2)
  have hsum_le_cells :
      ∑ r : Fin (q_b i), (Finset.univ.filter fun cIdx : Fin (q_b i) => isForb r cIdx).card ≤
      siteCells.card + seedCells.card := by
    have htot :
        ∑ r : Fin (q_b i), (Finset.univ.filter fun cIdx : Fin (q_b i) => isForb r cIdx).card =
        (Finset.univ.filter fun rc : Fin (q_b i) × Fin (q_b i) => isForb rc.1 rc.2).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.card_filter]
    rw [htot]
    calc
      _ ≤ (siteCells ∪ seedCells).card := Finset.card_le_card fun rc h => by
        rcases rc with ⟨r, cIdx⟩
        have hf : isForb r cIdx := (Finset.mem_filter.1 h).2
        dsimp only [isForb] at hf
        simp only [Finset.mem_union, siteCells, seedCells, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hrv : rowVert i r <;> rw [hrv] at hf <;> simp [hf]
      _ ≤ siteCells.card + seedCells.card := Finset.card_union_le _ _
  have hsite_le_cut : siteCells.card ≤ cutEdges.card := by
    have hpick : ∀ rc : Fin (q_b i) × Fin (q_b i), rc ∈ siteCells →
        ∃ v u : Fin s.N, rowVert i rc.1 = some v ∧ ∃ x : s.Site,
          col.f_site x = colOf i rc.2 ∧ u ∈ s.siteMembers x ∧ s.G.Adj u v := by
      intro ⟨r, cIdx⟩ hrc
      have hs := (Finset.mem_filter.1 hrc).2
      cases hrv : rowVert i r with
      | none => rw [hrv] at hs; exact False.elim hs
      | some v =>
        rw [hrv] at hs
        rcases hs with ⟨x, hxc, u, hu, hadj⟩
        exact ⟨v, u, rfl, x, hxc, hu, hadj⟩
    let mapE : Fin (q_b i) × Fin (q_b i) → Sym2 (Fin s.N) := fun rc =>
      if h : rc ∈ siteCells then
        let v := Classical.choose (hpick rc h)
        let u := Classical.choose (Classical.choose_spec (hpick rc h))
        s(v, u)
      else s(v₀ i, v₀ i)
    refine Finset.card_le_card_of_injOn mapE ?_ ?_
    · intro rc hrc
      rw [Finset.mem_coe] at hrc
      dsimp only [mapE]
      simp only [hrc, ↓reduceDIte]
      set v := Classical.choose (hpick rc hrc)
      set u := Classical.choose (Classical.choose_spec (hpick rc hrc))
      obtain ⟨hrv, x, hxc, hu, hadj⟩ := Classical.choose_spec (Classical.choose_spec (hpick rc hrc))
      have hvB := ((decomp.hlate_def i v).1 (hrowVert_mem i rc.1 v hrv)).1
      have huNotB := hcolOf_site_out i rc.2 x hxc u hu
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 (s.G.mem_edgeSet.2 hadj.symm),
        ⟨v, Sym2.mem_mk_left v u, hvB⟩, ⟨u, Sym2.mem_mk_right v u, huNotB⟩⟩)
    · intro rc₁ h1 rc₂ h2 heq
      rw [Finset.mem_coe] at h1 h2
      dsimp only [mapE] at heq
      simp only [h1, h2, ↓reduceDIte] at heq
      set v₁ := Classical.choose (hpick rc₁ h1)
      set u₁ := Classical.choose (Classical.choose_spec (hpick rc₁ h1))
      obtain ⟨hrv1, x₁, hx1c, hu1, _⟩ := Classical.choose_spec (Classical.choose_spec (hpick rc₁ h1))
      set v₂ := Classical.choose (hpick rc₂ h2)
      set u₂ := Classical.choose (Classical.choose_spec (hpick rc₂ h2))
      obtain ⟨hrv2, x₂, hx2c, hu2, _⟩ := Classical.choose_spec (Classical.choose_spec (hpick rc₂ h2))
      have hv1B := ((decomp.hlate_def i v₁).1 (hrowVert_mem i rc₁.1 v₁ hrv1)).1
      have hu2NotB := hcolOf_site_out i rc₂.2 x₂ hx2c u₂ hu2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hv12, hu12⟩ | ⟨hv1u2, _⟩
      · have hr12 : rc₁.1 = rc₂.1 := hrowVert_inj i rc₁.1 rc₂.1 v₂ (hrv1.trans (congrArg some hv12)) hrv2
        have hx12 : x₁ = x₂ := by
          by_contra hne
          have hu1' : u₂ ∈ s.siteMembers x₁ := by rwa [← hu12]
          exact Finset.disjoint_left.1 (hsite_members_disj x₁ x₂ hne) hu1' hu2
        subst hx12
        exact Prod.ext hr12 ((colOf i).injective (hx1c.symm.trans hx2c))
      · exact absurd (by rwa [← hv1u2]) hu2NotB
  have hseed_le_cut : seedCells.card ≤ cutEdges.card := by
    have hpick : ∀ rc : Fin (q_b i) × Fin (q_b i), rc ∈ seedCells →
        ∃ v u : Fin s.N, rowVert i rc.1 = some v ∧ ∃ hadj : s.G.Adj v u,
          s.φ_ext ⟨s(v, u), s.G.mem_edgeSet.2 hadj⟩ = some (colOf i rc.2) := by
      intro ⟨r, cIdx⟩ hrc
      have hs := (Finset.mem_filter.1 hrc).2
      cases hrv : rowVert i r with
      | none => rw [hrv] at hs; exact False.elim hs
      | some v =>
        rw [hrv] at hs
        rcases hs with ⟨u, hadj, hphi⟩
        exact ⟨v, u, rfl, hadj, hphi⟩
    let mapE : Fin (q_b i) × Fin (q_b i) → Sym2 (Fin s.N) := fun rc =>
      if h : rc ∈ seedCells then
        let v := Classical.choose (hpick rc h)
        let u := Classical.choose (Classical.choose_spec (hpick rc h))
        s(v, u)
      else s(v₀ i, v₀ i)
    refine Finset.card_le_card_of_injOn mapE ?_ ?_
    · intro rc hrc
      rw [Finset.mem_coe] at hrc
      dsimp only [mapE]
      simp only [hrc, ↓reduceDIte]
      set v := Classical.choose (hpick rc hrc)
      set u := Classical.choose (Classical.choose_spec (hpick rc hrc))
      obtain ⟨hrv, hadj, hphi⟩ := Classical.choose_spec (Classical.choose_spec (hpick rc hrc))
      have hvB := ((decomp.hlate_def i v).1 (hrowVert_mem i rc.1 v hrv)).1
      have huNotB : u ∉ s.blockVerts i := by
        intro hub
        have hnone : (s.φ_ext ⟨s(v, u), s.G.mem_edgeSet.2 hadj⟩).isNone := by
          rw [s.hφ_ext_dom]
          refine ⟨i, fun z hz => ?_⟩
          rw [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl <;> assumption
        rw [hphi] at hnone; simp at hnone
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 (s.G.mem_edgeSet.2 hadj),
        ⟨v, Sym2.mem_mk_left v u, hvB⟩, ⟨u, Sym2.mem_mk_right v u, huNotB⟩⟩)
    · intro rc₁ h1 rc₂ h2 heq
      rw [Finset.mem_coe] at h1 h2
      dsimp only [mapE] at heq
      simp only [h1, h2, ↓reduceDIte] at heq
      set v₁ := Classical.choose (hpick rc₁ h1)
      set u₁ := Classical.choose (Classical.choose_spec (hpick rc₁ h1))
      obtain ⟨hrv1, hadj1, hphi1⟩ := Classical.choose_spec (Classical.choose_spec (hpick rc₁ h1))
      set v₂ := Classical.choose (hpick rc₂ h2)
      set u₂ := Classical.choose (Classical.choose_spec (hpick rc₂ h2))
      obtain ⟨hrv2, hadj2, hphi2⟩ := Classical.choose_spec (Classical.choose_spec (hpick rc₂ h2))
      have hv1B := ((decomp.hlate_def i v₁).1 (hrowVert_mem i rc₁.1 v₁ hrv1)).1
      have hu2NotB : u₂ ∉ s.blockVerts i := by
        intro hub
        have hnone : (s.φ_ext ⟨s(v₂, u₂), s.G.mem_edgeSet.2 hadj2⟩).isNone := by
          rw [s.hφ_ext_dom]
          refine ⟨i, fun z hz => ?_⟩
          rw [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact ((decomp.hlate_def i v₂).1 (hrowVert_mem i rc₂.1 v₂ hrv2)).1
          · exact hub
        rw [hphi2] at hnone; simp at hnone
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hv12, hu12⟩ | ⟨hv1u2, _⟩
      · have hr12 : rc₁.1 = rc₂.1 := hrowVert_inj i rc₁.1 rc₂.1 v₂ (hrv1.trans (congrArg some hv12)) hrv2
        have he_sub : (⟨s(v₁, u₁), s.G.mem_edgeSet.2 hadj1⟩ : s.G.edgeSet) =
            ⟨s(v₂, u₂), s.G.mem_edgeSet.2 hadj2⟩ :=
          Subtype.ext (congrArg₂ (fun a b => s(a, b)) hv12 hu12)
        rw [he_sub] at hphi1
        exact Prod.ext hr12 ((colOf i).injective (Option.some.inj (hphi1.symm.trans hphi2)))
      · exact absurd (by rwa [← hv1u2]) hu2NotB
  have hcut_le : (cutEdges.card : ℝ) ≤ p.K * ((s.q : ℝ) ^ 2) :=
    le_trans (s.hcut_edges i) (mul_le_mul_of_nonneg_right (s.hcut_le i) (sq_nonneg _))
  have htot_r :
      ∑ r : Fin (q_b i), ((Finset.univ.filter fun cIdx : Fin (q_b i) => isForb r cIdx).card : ℝ) ≤
      2 * (cutEdges.card : ℝ) := by
    have hnat : ∑ r : Fin (q_b i), (Finset.univ.filter fun cIdx : Fin (q_b i) => isForb r cIdx).card ≤
        2 * cutEdges.card := by omega
    exact_mod_cast hnat
  nlinarith [htot_r, hcut_le, hK_le, p.ε₀_pos, sq_nonneg (s.q : ℝ)]

open Classical in
/-- **Late-Row Coloring Theorem**: Given a `DenseDecomposition` and `SiteColoringOutput`
with `⌈1000 / ε₀⌉ ≤ d`, the Permutation LLL extends `col.f_site` to a full proper vertex
coloring `f_all : Fin s.N → Fin s.q` of `s.G` with zero outgoing exterior sends from all
late vertices and at most `2` vertices per color in each dense block. -/
theorem exists_late_vertex_coloring
    {p : TCC4Params} {N d : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    {isClass1 : Prop}
    (decomp : DenseDecomposition p d G isClass1)
    (col : SiteColoringOutput decomp.setup)
    (hd_large : Nat.ceil (1000 / p.ε₀) ≤ decomp.setup.d) :
    let s := decomp.setup
    ∃ f_all : Fin s.N → Fin s.q,
      (∀ v : {x : Fin s.N // x ∈ s.S}, f_all v.1 = col.f_site (.inl v)) ∧
      (∀ (e : Fin s.numEarly) (u : Fin s.N), u ∈ s.earlyMembers e → f_all u = col.f_site (.inr e)) ∧
      IsProperVertexColoring s.G s.q f_all ∧
      (∀ (i : Fin s.numBlocks) (v : Fin s.N), v ∈ decomp.lateVerts i →
        ∀ (u : Fin s.N) (hadj : s.G.Adj v u),
          s.φ_ext ⟨s(v, u), s.G.mem_edgeSet.2 hadj⟩ ≠ some (f_all v)) ∧
      (∀ (i : Fin s.numBlocks) (c : Fin s.q),
        ((s.blockVerts i).filter fun v => f_all v = c).card ≤ 2) := by
  dsimp only
  let s := decomp.setup
  have hq_eq : s.q = s.d + 1 := by rw [decomp.hq, decomp.hd]
  have hd_ge_real : (1000 : ℝ) / p.ε₀ ≤ (s.d : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hd_large)
  have hd_ge_1000 : 1000 ≤ s.d := by
    have hεle := p.ε₀_le
    have h1 : (1000 : ℝ) ≤ (s.d : ℝ) := by
      have hpos := p.ε₀_pos
      have : (1000 : ℝ) ≤ 1000 / p.ε₀ := by
        rw [le_div_iff₀ hpos]
        norm_num at hεle ⊢
        nlinarith
      linarith
    exact_mod_cast h1
  have hq_pos : 0 < s.q := by omega
  have hq_real_pos : (0 : ℝ) < (s.q : ℝ) := Nat.cast_pos.2 hq_pos
  have hd_real_pos : (0 : ℝ) < (s.d : ℝ) := Nat.cast_pos.2 (by omega)
  have hK_le : p.K ≤ (50001 : ℝ) / 10000 * p.ε₀ := by
    have hk := p.K_le_of_ζ
    have hε : p.ε₀ = p.ζ ^ 2 / 100 := rfl
    linarith
  have hc0_le : p.c₀ ≤ (1 : ℝ) / (10 : ℝ) ^ 9 := by
    unfold TCC4Params.c₀
    rw [TCC4Params.t_eq]
    have hεpos := p.ε₀_pos
    have hεle := p.ε₀_le
    have hε2 : p.ε₀ ^ 2 ≤ ((1 : ℝ) / (10 : ℝ) ^ 10) ^ 2 := by nlinarith
    norm_num at hεle hε2 ⊢
    nlinarith
  -- Every dense block is nonempty (gives a default vertex `v₀ i : Fin s.N` without needing `0 < s.N`).
  have hblock_ne : ∀ i : Fin s.numBlocks, (s.blockVerts i).Nonempty := by
    intro i
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hlo := decomp.hblock_card_lo i
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hlo
    have hd1000 : (1000 : ℝ) ≤ (s.d : ℝ) := by exact_mod_cast hd_ge_1000
    rw [hq_eq, Nat.cast_add, Nat.cast_one] at hlo
    nlinarith [hc0_le]
  let v₀ (i : Fin s.numBlocks) : Fin s.N := (hblock_ne i).choose
  -- Step 1: Per-block early colors, bad colors, surviving colors, and surviving rows.
  let earlySet (i : Fin s.numBlocks) : Finset (Fin s.numEarly) :=
    Finset.univ.filter fun e => s.earlyBlock e = i
  let earlyColors (i : Fin s.numBlocks) : Finset (Fin s.q) :=
    (earlySet i).image fun e => col.f_site (.inr e)
  have hearlyColors_card : ∀ i, (earlyColors i).card = (earlySet i).card := by
    intro i
    apply Finset.card_image_of_injOn
    intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_coe] at he₁ he₂
    by_contra hne
    have hb1 : s.earlyBlock e₁ = i := (Finset.mem_filter.1 he₁).2
    have hb2 : s.earlyBlock e₂ = i := (Finset.mem_filter.1 he₂).2
    exact col.hproper (.inr e₁) (.inr e₂) (s.hH_early_clique e₁ e₂ hne (hb1.trans hb2.symm)) heq
  let badColors (i : Fin s.numBlocks) : Finset (Fin s.q) :=
    Finset.univ.filter fun c : Fin s.q =>
      TCC4Params.F < ∑ x ∈ Finset.univ.filter (fun x : s.Site => col.f_site x = c), s.blockWeight i x
  have hbad_le_empty : ∀ i, (badColors i).card ≤ decomp.numEmptyRows i := by
    intro i
    have h1 : ((badColors i).card : ℝ) ≤ s.cutRatio i * (s.q : ℝ) := by
      have hb := col.hbad_cols i
      unfold SiteSetup.badColumnCount at hb
      convert hb
    exact_mod_cast le_trans h1 (decomp.hempty_ge i)
  let remColors (i : Fin s.numBlocks) : Finset (Fin s.q) :=
    Finset.univ \ (earlyColors i ∪ badColors i)
  let q_b : Fin s.numBlocks → ℕ := fun i => (remColors i).card
  have hearlySet_le_mem : ∀ i, (earlySet i).card ≤ (s.blockVerts i \ decomp.lateVerts i).card := by
    intro i
    have hpick : ∀ e : Fin s.numEarly, ∃ u : Fin s.N, u ∈ s.earlyMembers e := fun e =>
      Finset.card_pos.1 (lt_of_lt_of_le zero_lt_one (s.hearly_card_lo e))
    refine Finset.card_le_card_of_injOn (fun e => Classical.choose (hpick e)) ?_ ?_
    · intro e he
      rw [Finset.mem_coe] at he
      have hb : s.earlyBlock e = i := (Finset.mem_filter.1 he).2
      have hmem : Classical.choose (hpick e) ∈ s.earlyMembers e := Classical.choose_spec (hpick e)
      refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hb ▸ s.hearly_sub e hmem, ?_⟩)
      intro hlate
      exact (decomp.hlate_def i _).1 hlate |>.2 e hb hmem
    · intro e₁ _ e₂ _ heq
      dsimp only at heq
      by_contra hne
      have h1 := Classical.choose_spec (hpick e₁)
      have h2 := Classical.choose_spec (hpick e₂)
      rw [heq] at h1
      exact Finset.disjoint_left.1 (s.hearly_disj hne) h1 h2
  have hqb_ge : ∀ i, (s.q : ℝ) / ((1001 : ℝ) / 1000) ≤ (q_b i : ℝ) := by
    intro i
    have hcard_union : (earlyColors i ∪ badColors i).card ≤ (earlyColors i).card + (badColors i).card :=
      Finset.card_union_le _ _
    have hrem : q_b i = s.q - (earlyColors i ∪ badColors i).card := by
      dsimp only [q_b, remColors]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hearly_r : ((earlyColors i).card : ℝ) ≤ (51 : ℝ) / 1000 * p.ζ * (s.q : ℝ) := by
      rw [hearlyColors_card i]
      have h1 : ((earlySet i).card : ℝ) ≤ ((s.blockVerts i \ decomp.lateVerts i).card : ℝ) := by
        exact_mod_cast hearlySet_le_mem i
      exact le_trans h1 (decomp.hearly_members_le i)
    have hbad_r : ((badColors i).card : ℝ) ≤ p.K * (s.q : ℝ) := by
      have h1 : ((badColors i).card : ℝ) ≤ s.cutRatio i * (s.q : ℝ) := by
        have hb := col.hbad_cols i
        unfold SiteSetup.badColumnCount at hb
        convert hb
      exact le_trans h1 (mul_le_mul_of_nonneg_right (s.hcut_le i) hq_real_pos.le)
    have hunion_r : ((earlyColors i ∪ badColors i).card : ℝ) ≤
        ((51 : ℝ) / 1000 * p.ζ + p.K) * (s.q : ℝ) := by
      have h1 : ((earlyColors i ∪ badColors i).card : ℝ) ≤
          ((earlyColors i).card : ℝ) + ((badColors i).card : ℝ) := by exact_mod_cast hcard_union
      linarith
    have hsub_r : (s.q : ℝ) - ((earlyColors i ∪ badColors i).card : ℝ) ≤ (q_b i : ℝ) := by
      rw [hrem]
      have hcard_le : (earlyColors i ∪ badColors i).card ≤ s.q := by
        calc _ ≤ (Finset.univ : Finset (Fin s.q)).card := Finset.card_le_card (Finset.subset_univ _)
             _ = s.q := by simp
      rw [Nat.cast_sub hcard_le]
    have hcoef : (51 : ℝ) / 1000 * p.ζ + p.K ≤ (1 : ℝ) / 10000 := by
      have hζle := p.hζ_le
      have hεle := p.ε₀_le
      norm_num at hζle hεle hK_le ⊢
      linarith
    have hinv : (1 : ℝ) / ((1001 : ℝ) / 1000) ≤ 1 - ((51 : ℝ) / 1000 * p.ζ + p.K) := by
      norm_num at hcoef ⊢
      linarith
    calc
      (s.q : ℝ) / ((1001 : ℝ) / 1000) = (1 / ((1001 : ℝ) / 1000)) * (s.q : ℝ) := by ring
      _ ≤ (1 - ((51 : ℝ) / 1000 * p.ζ + p.K)) * (s.q : ℝ) :=
          mul_le_mul_of_nonneg_right hinv hq_real_pos.le
      _ ≤ (s.q : ℝ) - ((earlyColors i ∪ badColors i).card : ℝ) := by linarith
      _ ≤ (q_b i : ℝ) := hsub_r
  have hlate_le_qb : ∀ i, (decomp.lateVerts i).card ≤ q_b i := by
    intro i
    have hrow := decomp.hrow_count i
    have hcard_union : (earlyColors i ∪ badColors i).card ≤ (earlyColors i).card + (badColors i).card :=
      Finset.card_union_le _ _
    have hrem : q_b i = s.q - (earlyColors i ∪ badColors i).card := by
      dsimp only [q_b, remColors]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have h1 := hearlyColors_card i
    have h2 := hbad_le_empty i
    change (earlySet i).card + (decomp.lateVerts i).card + decomp.numEmptyRows i = s.q at hrow
    omega
  -- Enumerate surviving colors and late vertices.
  let colEquiv (i : Fin s.numBlocks) : Fin (q_b i) ≃ {c : Fin s.q // c ∈ remColors i} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (remColors i))).symm
  let colOf (i : Fin s.numBlocks) : Fin (q_b i) ↪ Fin s.q :=
    ⟨fun cIdx => (colEquiv i cIdx).1, fun _ _ h => (colEquiv i).injective (Subtype.ext h)⟩
  let lateEquiv (i : Fin s.numBlocks) :
      Fin (decomp.lateVerts i).card ≃ {v : Fin s.N // v ∈ decomp.lateVerts i} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (decomp.lateVerts i))).symm
  let rowVert (i : Fin s.numBlocks) (r : Fin (q_b i)) : Option (Fin s.N) :=
    if h : r.1 < (decomp.lateVerts i).card then some (lateEquiv i ⟨r.1, h⟩).1 else none
  have hrowVert_mem : ∀ i r v, rowVert i r = some v → v ∈ decomp.lateVerts i := by
    intro i r v hv
    dsimp only [rowVert] at hv
    split_ifs at hv with hlt
    cases Option.some.inj hv
    exact (lateEquiv i ⟨r.1, hlt⟩).2
  have hrowVert_inj : ∀ i r₁ r₂ v, rowVert i r₁ = some v → rowVert i r₂ = some v → r₁ = r₂ := by
    intro i r₁ r₂ v h1 h2
    dsimp only [rowVert] at h1 h2
    split_ifs at h1 with hlt1
    split_ifs at h2 with hlt2
    have hv : lateEquiv i ⟨r₁.1, hlt1⟩ = lateEquiv i ⟨r₂.1, hlt2⟩ :=
      Subtype.ext (Option.some.inj h1 |>.trans (Option.some.inj h2).symm)
    have h12 : (⟨r₁.1, hlt1⟩ : Fin (decomp.lateVerts i).card) = ⟨r₂.1, hlt2⟩ :=
      (lateEquiv i).injective hv
    exact Fin.ext (congrArg (Fin.val : Fin (decomp.lateVerts i).card → ℕ) h12)
  -- Disjointness helpers for sites vs late vertices.
  have hsite_disj_late : ∀ (x : s.Site) (j : Fin s.numBlocks) (u : Fin s.N),
      u ∈ s.siteMembers x → u ∉ decomp.lateVerts j := by
    intro x j u hu hlate
    cases x with
    | inl v =>
      simp only [SiteSetup.siteMembers, Finset.mem_singleton] at hu
      subst hu
      exact Finset.disjoint_left.1 (s.hS_disj j) v.2 ((decomp.hlate_def j v.1).1 hlate).1
    | inr e =>
      have hmemB : u ∈ s.blockVerts (s.earlyBlock e) := s.hearly_sub e hu
      have hmemJ : u ∈ s.blockVerts j := ((decomp.hlate_def j u).1 hlate).1
      have hbj : s.earlyBlock e = j := by
        by_contra hne
        exact Finset.disjoint_left.1 (s.hblocks_disj hne) hmemB hmemJ
      exact ((decomp.hlate_def j u).1 hlate).2 e hbj hu
  have hsite_members_disj : ∀ (x₁ x₂ : s.Site), x₁ ≠ x₂ →
      Disjoint (s.siteMembers x₁) (s.siteMembers x₂) := by
    intro x₁ x₂ hne
    cases x₁ with
    | inl v₁ =>
      cases x₂ with
      | inl v₂ =>
        simp only [SiteSetup.siteMembers, Finset.disjoint_singleton]
        intro h; exact hne (congrArg Sum.inl (Subtype.ext h))
      | inr e₂ =>
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [SiteSetup.siteMembers, Finset.mem_singleton] at hu1
        subst hu1
        exact Finset.disjoint_left.1 (s.hS_disj (s.earlyBlock e₂)) v₁.2 (s.hearly_sub e₂ hu2)
    | inr e₁ =>
      cases x₂ with
      | inl v₂ =>
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        simp only [SiteSetup.siteMembers, Finset.mem_singleton] at hu2
        subst hu2
        exact Finset.disjoint_left.1 (s.hS_disj (s.earlyBlock e₁)) v₂.2 (s.hearly_sub e₁ hu1)
      | inr e₂ => exact s.hearly_disj (fun h => hne (congrArg Sum.inr h))
  have hrem_not_own : ∀ (i : Fin s.numBlocks) (c : Fin s.q), c ∈ remColors i →
      ∀ (e : Fin s.numEarly), col.f_site (.inr e) = c → s.earlyBlock e ≠ i := by
    intro i c hc e hec hbi
    exact (Finset.mem_sdiff.1 hc).2 (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, hbi⟩, hec⟩))
  have hrem_site_out : ∀ (i : Fin s.numBlocks) (c : Fin s.q), c ∈ remColors i →
      ∀ (x : s.Site), col.f_site x = c → ∀ u ∈ s.siteMembers x, u ∉ s.blockVerts i := by
    intro i c hc x hxc u hu hub
    cases x with
    | inl v =>
      simp only [SiteSetup.siteMembers, Finset.mem_singleton] at hu
      subst hu
      exact Finset.disjoint_left.1 (s.hS_disj i) v.2 hub
    | inr e =>
      exact Finset.disjoint_left.1 (s.hblocks_disj (hrem_not_own i c hc e hxc)) (s.hearly_sub e hu) hub
  -- Forbidden cells and interblock late adjacency.
  let isSiteExcl (v : Fin s.N) (c : Fin s.q) : Prop :=
    ∃ x : s.Site, col.f_site x = c ∧ ∃ u ∈ s.siteMembers x, s.G.Adj u v
  let isSeedExcl (v : Fin s.N) (c : Fin s.q) : Prop :=
    ∃ u : Fin s.N, ∃ hadj : s.G.Adj v u, s.φ_ext ⟨s(v, u), s.G.mem_edgeSet.2 hadj⟩ = some c
  let isForb (i : Fin s.numBlocks) (r : Fin (q_b i)) (cIdx : Fin (q_b i)) : Prop :=
    match rowVert i r with
    | none => False
    | some v => isSiteExcl v (colOf i cIdx) ∨ isSeedExcl v (colOf i cIdx)
  let isInter (i₁ : Fin s.numBlocks) (r₁ : Fin (q_b i₁))
      (i₂ : Fin s.numBlocks) (r₂ : Fin (q_b i₂)) : Prop :=
    i₁ ≠ i₂ ∧
    match rowVert i₁ r₁, rowVert i₂ r₂ with
    | some v₁, some v₂ => s.G.Adj v₁ v₂
    | _, _ => False
  have hinter_ne : ∀ i₁ r₁ i₂ r₂, isInter i₁ r₁ i₂ r₂ → i₁ ≠ i₂ := fun _ _ _ _ h => h.1
  have hinter_symm : ∀ i₁ r₁ i₂ r₂, isInter i₁ r₁ i₂ r₂ → isInter i₂ r₂ i₁ r₁ := by
    intro i₁ r₁ i₂ r₂ ⟨hne, hadj⟩
    refine ⟨hne.symm, ?_⟩
    cases h1 : rowVert i₁ r₁ <;> cases h2 : rowVert i₂ r₂ <;> simp [h1, h2] at hadj ⊢
    exact hadj.symm
  -- Step 2: Verify the 5 board bounds (`eq:board`).
  -- (B1) `eRow i r ≤ ζ * q`.
  have heRow_le : ∀ i r,
      ((Finset.univ.filter fun jr : (j : Fin s.numBlocks) × Fin (q_b j) => isInter i r jr.1 jr.2).card : ℝ) ≤
        p.ζ * (s.q : ℝ) := by
    intro i r
    rcases Option.eq_none_or_eq_some (rowVert i r) with hv | ⟨v, hv⟩
    · have hz : (Finset.univ.filter fun jr : (j : Fin s.numBlocks) × Fin (q_b j) => isInter i r jr.1 jr.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro jr _; simp [isInter, hv]
      rw [hz, Finset.card_empty, Nat.cast_zero]; exact mul_nonneg p.hζ_pos.le hq_real_pos.le
    · have hvL : v ∈ decomp.lateVerts i := hrowVert_mem i r v hv
      have hpick : ∀ jr : (j : Fin s.numBlocks) × Fin (q_b j),
          isInter i r jr.1 jr.2 → ∃ u, rowVert jr.1 jr.2 = some u ∧ u ∈ decomp.lateVerts jr.1 ∧ s.G.Adj v u := by
        intro ⟨j, r'⟩ h
        dsimp only [isInter] at h
        rw [hv] at h
        cases hu : rowVert j r' with
        | none => rw [hu] at h; exact False.elim h.2
        | some u => rw [hu] at h; exact ⟨u, rfl, hrowVert_mem j r' u hu, h.2⟩
      let mapU : ((j : Fin s.numBlocks) × Fin (q_b j)) → Fin s.N := fun jr =>
        if h : isInter i r jr.1 jr.2 then Classical.choose (hpick jr h) else v
      have hcard_le :
          (Finset.univ.filter fun jr : (j : Fin s.numBlocks) × Fin (q_b j) => isInter i r jr.1 jr.2).card ≤
          (Finset.univ.filter fun u : Fin s.N => u ∉ s.blockVerts i ∧ s.G.Adj v u).card := by
        refine Finset.card_le_card_of_injOn mapU ?_ ?_
        · intro ⟨j, r'⟩ hjr
          rw [Finset.mem_coe] at hjr
          have hI : isInter i r j r' := (Finset.mem_filter.1 hjr).2
          dsimp only [mapU]
          simp only [hI, ↓reduceDIte]
          obtain ⟨_, huL, hadj⟩ := Classical.choose_spec (hpick ⟨j, r'⟩ hI)
          have huB := ((decomp.hlate_def j _).1 huL).1
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
            fun hui => Finset.disjoint_left.1 (s.hblocks_disj hI.1) hui huB, hadj⟩)
        · intro ⟨j₁, r₁⟩ h1 ⟨j₂, r₂⟩ h2 heq
          rw [Finset.mem_coe] at h1 h2
          have hI1 : isInter i r j₁ r₁ := (Finset.mem_filter.1 h1).2
          have hI2 : isInter i r j₂ r₂ := (Finset.mem_filter.1 h2).2
          dsimp only [mapU] at heq
          simp only [hI1, hI2, ↓reduceDIte] at heq
          obtain ⟨hrow1, huL1, _⟩ := Classical.choose_spec (hpick ⟨j₁, r₁⟩ hI1)
          obtain ⟨hrow2, huL2, _⟩ := Classical.choose_spec (hpick ⟨j₂, r₂⟩ hI2)
          have hjeq : j₁ = j₂ := by
            by_contra hne
            have hB1 := ((decomp.hlate_def j₁ _).1 huL1).1
            have hB2 := ((decomp.hlate_def j₂ _).1 huL2).1
            rw [heq] at hB1
            exact Finset.disjoint_left.1 (s.hblocks_disj hne) hB1 hB2
          subst hjeq
          have hreq : r₁ = r₂ := hrowVert_inj j₁ r₁ r₂ _ hrow1 (heq ▸ hrow2)
          subst hreq; rfl
      exact le_trans (by exact_mod_cast hcard_le) (decomp.hlate_ext_deg i v hvL)
  -- (B2) `fRow i r + eRow i r ≤ 2 * ζ * q`.
  have hfRow_add_eRow_le : ∀ i r,
      ((Finset.univ.filter fun cIdx : Fin (q_b i) => isForb i r cIdx).card : ℝ) +
      ((Finset.univ.filter fun jr : (j : Fin s.numBlocks) × Fin (q_b j) => isInter i r jr.1 jr.2).card : ℝ) ≤
        2 * p.ζ * (s.q : ℝ) := by
    intro i r
    rcases Option.eq_none_or_eq_some (rowVert i r) with hv | ⟨v, hv⟩
    · have hz1 : (Finset.univ.filter fun cIdx : Fin (q_b i) => isForb i r cIdx) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro cIdx _; simp [isForb, hv]
      have hz2 : (Finset.univ.filter fun jr : (j : Fin s.numBlocks) × Fin (q_b j) => isInter i r jr.1 jr.2) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro jr _; simp [isInter, hv]
      rw [hz1, hz2]; simp; exact mul_nonneg (mul_nonneg (by norm_num) p.hζ_pos.le) hq_real_pos.le
    · have hvL : v ∈ decomp.lateVerts i := hrowVert_mem i r v hv
      set extN := Finset.univ.filter fun u : Fin s.N => u ∉ s.blockVerts i ∧ s.G.Adj v u
      let siteCols := Finset.univ.filter fun cIdx : Fin (q_b i) => isSiteExcl v (colOf i cIdx)
      let seedCols := Finset.univ.filter fun cIdx : Fin (q_b i) => isSeedExcl v (colOf i cIdx)
      have hf_le : (Finset.univ.filter fun cIdx : Fin (q_b i) => isForb i r cIdx).card ≤
          siteCols.card + seedCols.card := by
        calc
          _ ≤ (siteCols ∪ seedCols).card := Finset.card_le_card fun cIdx hc => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, isForb, hv] at hc
            simp only [Finset.mem_union, siteCols, seedCols, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hc
          _ ≤ siteCols.card + seedCols.card := Finset.card_union_le _ _
      have hsite_card : siteCols.card ≤ (extN.filter fun u => ∃ x : s.Site, u ∈ s.siteMembers x).card := by
        have hpick : ∀ cIdx : Fin (q_b i), isSiteExcl v (colOf i cIdx) →
            ∃ u : Fin s.N, ∃ x : s.Site, col.f_site x = colOf i cIdx ∧ u ∈ s.siteMembers x ∧ s.G.Adj u v := by
          intro cIdx ⟨x, hxc, u, hu, hadj⟩; exact ⟨u, x, hxc, hu, hadj⟩
        let mapU : Fin (q_b i) → Fin s.N := fun cIdx =>
          if h : isSiteExcl v (colOf i cIdx) then Classical.choose (hpick cIdx h) else v
        refine Finset.card_le_card_of_injOn mapU ?_ ?_
        · intro cIdx hc
          rw [Finset.mem_coe] at hc
          have hS : isSiteExcl v (colOf i cIdx) := (Finset.mem_filter.1 hc).2
          dsimp only [mapU]
          simp only [hS, ↓reduceDIte]
          obtain ⟨x, hxc, hu, hadj⟩ := Classical.choose_spec (hpick cIdx hS)
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
            hrem_site_out i _ (colEquiv i cIdx).2 x hxc _ hu, hadj.symm⟩, x, hu⟩)
        · intro c₁ h1 c₂ h2 heq
          rw [Finset.mem_coe] at h1 h2
          have hS1 : isSiteExcl v (colOf i c₁) := (Finset.mem_filter.1 h1).2
          have hS2 : isSiteExcl v (colOf i c₂) := (Finset.mem_filter.1 h2).2
          dsimp only [mapU] at heq
          simp only [hS1, hS2, ↓reduceDIte] at heq
          obtain ⟨x₁, hx1c, hu1, _⟩ := Classical.choose_spec (hpick c₁ hS1)
          obtain ⟨x₂, hx2c, hu2, _⟩ := Classical.choose_spec (hpick c₂ hS2)
          rw [heq] at hu1
          have hx_eq : x₁ = x₂ := by
            by_contra hne
            exact Finset.disjoint_left.1 (hsite_members_disj x₁ x₂ hne) hu1 hu2
          subst hx_eq
          exact (colOf i).injective (hx1c.symm.trans hx2c)
      have he_card :
          (Finset.univ.filter fun jr : (j : Fin s.numBlocks) × Fin (q_b j) => isInter i r jr.1 jr.2).card ≤
          (extN.filter fun u => ¬ ∃ x : s.Site, u ∈ s.siteMembers x).card := by
        have hpick : ∀ jr : (j : Fin s.numBlocks) × Fin (q_b j),
            isInter i r jr.1 jr.2 → ∃ u, rowVert jr.1 jr.2 = some u ∧ u ∈ decomp.lateVerts jr.1 ∧ s.G.Adj v u := by
          intro ⟨j, r'⟩ h
          dsimp only [isInter] at h; rw [hv] at h
          cases hu : rowVert j r' with
          | none => rw [hu] at h; exact False.elim h.2
          | some u => rw [hu] at h; exact ⟨u, rfl, hrowVert_mem j r' u hu, h.2⟩
        let mapU : ((j : Fin s.numBlocks) × Fin (q_b j)) → Fin s.N := fun jr =>
          if h : isInter i r jr.1 jr.2 then Classical.choose (hpick jr h) else v
        refine Finset.card_le_card_of_injOn mapU ?_ ?_
        · intro ⟨j, r'⟩ hjr
          rw [Finset.mem_coe] at hjr
          have hI : isInter i r j r' := (Finset.mem_filter.1 hjr).2
          dsimp only [mapU]
          simp only [hI, ↓reduceDIte]
          obtain ⟨_, huL, hadj⟩ := Classical.choose_spec (hpick ⟨j, r'⟩ hI)
          have huB := ((decomp.hlate_def j _).1 huL).1
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
            fun hui => Finset.disjoint_left.1 (s.hblocks_disj hI.1) hui huB, hadj⟩,
            fun ⟨x, hx⟩ => hsite_disj_late x j _ hx huL⟩)
        · intro ⟨j₁, r₁⟩ h1 ⟨j₂, r₂⟩ h2 heq
          rw [Finset.mem_coe] at h1 h2
          have hI1 : isInter i r j₁ r₁ := (Finset.mem_filter.1 h1).2
          have hI2 : isInter i r j₂ r₂ := (Finset.mem_filter.1 h2).2
          dsimp only [mapU] at heq
          simp only [hI1, hI2, ↓reduceDIte] at heq
          obtain ⟨hrow1, huL1, _⟩ := Classical.choose_spec (hpick ⟨j₁, r₁⟩ hI1)
          obtain ⟨hrow2, huL2, _⟩ := Classical.choose_spec (hpick ⟨j₂, r₂⟩ hI2)
          have hjeq : j₁ = j₂ := by
            by_contra hne
            have hB1 := ((decomp.hlate_def j₁ _).1 huL1).1
            have hB2 := ((decomp.hlate_def j₂ _).1 huL2).1
            rw [heq] at hB1
            exact Finset.disjoint_left.1 (s.hblocks_disj hne) hB1 hB2
          subst hjeq
          have hreq : r₁ = r₂ := hrowVert_inj j₁ r₁ r₂ _ hrow1 (heq ▸ hrow2)
          subst hreq; rfl
      have hsite_add_e :
          siteCols.card + (Finset.univ.filter fun jr : (j : Fin s.numBlocks) × Fin (q_b j) => isInter i r jr.1 jr.2).card ≤
          extN.card := by
        have hpart := Finset.card_filter_add_card_filter_not (s := extN)
          (p := fun u => ∃ x : s.Site, u ∈ s.siteMembers x)
        omega
      have hseed_card : seedCols.card ≤ extN.card := by
        let mapU : Fin (q_b i) → Fin s.N := fun cIdx =>
          if h : isSeedExcl v (colOf i cIdx) then Classical.choose h else v
        refine Finset.card_le_card_of_injOn mapU ?_ ?_
        · intro cIdx hc
          rw [Finset.mem_coe] at hc
          have hS : isSeedExcl v (colOf i cIdx) := (Finset.mem_filter.1 hc).2
          dsimp only [mapU]
          simp only [hS, ↓reduceDIte]
          obtain ⟨hadj, hphi⟩ := Classical.choose_spec hS
          refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hub => ?_, hadj⟩)
          have hnone : (s.φ_ext ⟨s(v, Classical.choose hS), s.G.mem_edgeSet.2 hadj⟩).isNone := by
            rw [s.hφ_ext_dom]
            refine ⟨i, fun z hz => ?_⟩
            rw [Sym2.mem_iff] at hz
            rcases hz with hz | hz
            · rw [hz]; exact ((decomp.hlate_def i v).1 hvL).1
            · rw [hz]; exact hub
          rw [hphi] at hnone; simp at hnone
        · intro c₁ h1 c₂ h2 heq
          rw [Finset.mem_coe] at h1 h2
          have hS1 : isSeedExcl v (colOf i c₁) := (Finset.mem_filter.1 h1).2
          have hS2 : isSeedExcl v (colOf i c₂) := (Finset.mem_filter.1 h2).2
          dsimp only [mapU] at heq
          simp only [hS1, hS2, ↓reduceDIte] at heq
          obtain ⟨hadj1, hphi1⟩ := Classical.choose_spec hS1
          obtain ⟨hadj2, hphi2⟩ := Classical.choose_spec hS2
          have he_eq : (⟨s(v, Classical.choose hS1), s.G.mem_edgeSet.2 hadj1⟩ : s.G.edgeSet) =
              ⟨s(v, Classical.choose hS2), s.G.mem_edgeSet.2 hadj2⟩ := Subtype.ext (congrArg (s(v, ·)) heq)
          rw [he_eq] at hphi1
          exact (colOf i).injective (Option.some.inj (hphi1.symm.trans hphi2))
      have hsum_nat :
          (Finset.univ.filter fun cIdx : Fin (q_b i) => isForb i r cIdx).card +
          (Finset.univ.filter fun jr : (j : Fin s.numBlocks) × Fin (q_b j) => isInter i r jr.1 jr.2).card ≤
          2 * extN.card := by omega
      have hsum_r :
          ((Finset.univ.filter fun cIdx : Fin (q_b i) => isForb i r cIdx).card : ℝ) +
          ((Finset.univ.filter fun jr : (j : Fin s.numBlocks) × Fin (q_b j) => isInter i r jr.1 jr.2).card : ℝ) ≤
          2 * (extN.card : ℝ) := by exact_mod_cast hsum_nat
      linarith [decomp.hlate_ext_deg i v hvL]
  -- (B3) `fCol i cIdx ≤ 0.926 * q`.
  have hK_cut_le : ∀ i, s.cutRatio i * ((s.q : ℝ) ^ 2) / (s.d : ℝ) + 2 ≤ 7 * p.ε₀ * (s.q : ℝ) := by
    intro i
    have hci : s.cutRatio i ≤ p.K := s.hcut_le i
    have hq_div_d : (s.q : ℝ) / (s.d : ℝ) ≤ (1001 : ℝ) / 1000 := by
      rw [div_le_iff₀ hd_real_pos, hq_eq, Nat.cast_add, Nat.cast_one]
      have hd1000 : (1000 : ℝ) ≤ (s.d : ℝ) := by exact_mod_cast hd_ge_1000
      linarith
    have h2_le : (2 : ℝ) ≤ p.ε₀ * (s.q : ℝ) := by
      have h1 : (1000 : ℝ) ≤ p.ε₀ * (s.d : ℝ) := by
        rwa [div_le_iff₀ p.ε₀_pos, mul_comm] at hd_ge_real
      have hqd : (s.d : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast (show s.d ≤ s.q by omega)
      nlinarith [p.ε₀_pos]
    have hterm1 : s.cutRatio i * ((s.q : ℝ) ^ 2) / (s.d : ℝ) ≤ p.K * ((1001 : ℝ) / 1000) * (s.q : ℝ) := by
      have hrew : s.cutRatio i * ((s.q : ℝ) ^ 2) / (s.d : ℝ) =
          s.cutRatio i * ((s.q : ℝ) / (s.d : ℝ)) * (s.q : ℝ) := by ring
      rw [hrew]
      have hnn : 0 ≤ (s.q : ℝ) / (s.d : ℝ) := by positivity
      have h1 : s.cutRatio i * ((s.q : ℝ) / (s.d : ℝ)) ≤ p.K * ((1001 : ℝ) / 1000) :=
        le_trans (mul_le_mul_of_nonneg_right hci hnn) (mul_le_mul_of_nonneg_left hq_div_d p.K_pos.le)
      exact mul_le_mul_of_nonneg_right h1 hq_real_pos.le
    nlinarith [hterm1, h2_le, hK_le, hq_real_pos, p.ε₀_pos]
  have hfCol_le : ∀ i cIdx,
      ((Finset.univ.filter fun r : Fin (q_b i) => isForb i r cIdx).card : ℝ) ≤
        (926 : ℝ) / 1000 * (s.q : ℝ) := by
    intro i cIdx
    set c := colOf i cIdx
    have hc_rem : c ∈ remColors i := (colEquiv i cIdx).2
    let siteRows := Finset.univ.filter fun r : Fin (q_b i) =>
      match rowVert i r with | none => False | some v => isSiteExcl v c
    let seedRows := Finset.univ.filter fun r : Fin (q_b i) =>
      match rowVert i r with | none => False | some v => isSeedExcl v c
    have hf_le : (Finset.univ.filter fun r : Fin (q_b i) => isForb i r cIdx).card ≤
        siteRows.card + seedRows.card := by
      calc
        _ ≤ (siteRows ∪ seedRows).card := Finset.card_le_card fun r hr => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isForb] at hr
          simp only [Finset.mem_union, siteRows, seedRows, Finset.mem_filter, Finset.mem_univ, true_and]
          cases hrv : rowVert i r <;> simp [hrv] at hr ⊢
          exact hr
        _ ≤ siteRows.card + seedRows.card := Finset.card_union_le _ _
    have hsite_le_F : (siteRows.card : ℝ) ≤ TCC4Params.F * (s.q : ℝ) := by
      have hc_not_bad : c ∉ badColors i := fun hb =>
        (Finset.mem_sdiff.1 hc_rem).2 (Finset.mem_union_right _ hb)
      have hwt_le : ∑ x ∈ Finset.univ.filter (fun x : s.Site => col.f_site x = c), s.blockWeight i x ≤
          TCC4Params.F := by
        by_contra hgt
        exact hc_not_bad (Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_not_ge hgt⟩)
      have hcard_le_sum :
          siteRows.card ≤ ∑ x ∈ Finset.univ.filter (fun x : s.Site => col.f_site x = c),
            ((decomp.lateVerts i).filter fun w => ∃ u ∈ s.siteMembers x, s.G.Adj u w).card := by
        have hinj : siteRows.card ≤
            ((Finset.univ.filter fun x : s.Site => col.f_site x = c).biUnion fun x =>
              (decomp.lateVerts i).filter fun w => ∃ u ∈ s.siteMembers x, s.G.Adj u w).card := by
          let mapV : Fin (q_b i) → Fin s.N := fun r =>
            match rowVert i r with | none => v₀ i | some v => v
          refine Finset.card_le_card_of_injOn mapV ?_ ?_
          · intro r hr
            rw [Finset.mem_coe] at hr
            have hsr := (Finset.mem_filter.1 hr).2
            cases hrv : rowVert i r with
            | none => rw [hrv] at hsr; exact False.elim hsr
            | some v =>
              rw [hrv] at hsr
              rcases hsr with ⟨x, hxc, u, hu, hadj⟩
              dsimp only [mapV]; rw [hrv]
              refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxc⟩, ?_⟩)
              exact Finset.mem_filter.2 ⟨hrowVert_mem i r v hrv, u, hu, hadj⟩
          · intro r₁ h1 r₂ h2 heq
            rw [Finset.mem_coe] at h1 h2
            have hsr1 := (Finset.mem_filter.1 h1).2
            have hsr2 := (Finset.mem_filter.1 h2).2
            cases hrv1 : rowVert i r₁ with
            | none => rw [hrv1] at hsr1; exact False.elim hsr1
            | some v₁ =>
              cases hrv2 : rowVert i r₂ with
              | none => rw [hrv2] at hsr2; exact False.elim hsr2
              | some v₂ =>
                dsimp only [mapV] at heq; rw [hrv1, hrv2] at heq
                exact hrowVert_inj i r₁ r₂ v₂ (hrv1.trans (congrArg some heq)) hrv2
        exact le_trans hinj Finset.card_biUnion_le
      have hsum_eq :
          (∑ x ∈ Finset.univ.filter (fun x : s.Site => col.f_site x = c),
            (((decomp.lateVerts i).filter fun w => ∃ u ∈ s.siteMembers x, s.G.Adj u w).card : ℝ)) =
          (s.q : ℝ) * ∑ x ∈ Finset.univ.filter (fun x : s.Site => col.f_site x = c), s.blockWeight i x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x hx
        have hxc : col.f_site x = c := (Finset.mem_filter.1 hx).2
        have hnotown : ∀ e : Fin s.numEarly, x = .inr e → s.earlyBlock e ≠ i := by
          intro e hxe; subst hxe; exact hrem_not_own i c hc_rem e hxc
        rw [decomp.hweight_exact i x hnotown, mul_div_cancel₀ _ (ne_of_gt hq_real_pos)]
      have h1 : (siteRows.card : ℝ) ≤
          (s.q : ℝ) * ∑ x ∈ Finset.univ.filter (fun x : s.Site => col.f_site x = c), s.blockWeight i x := by
        rw [← hsum_eq]; exact_mod_cast hcard_le_sum
      nlinarith [h1, hwt_le, hq_real_pos]
    have hseed_le_K' : (seedRows.card : ℝ) ≤ 7 * p.ε₀ * (s.q : ℝ) := by
      have hpick : ∀ r : Fin (q_b i), r ∈ seedRows →
          ∃ v u : Fin s.N, rowVert i r = some v ∧ ∃ hadj : s.G.Adj v u,
            s.φ_ext ⟨s(v, u), s.G.mem_edgeSet.2 hadj⟩ = some c := by
        intro r hr
        have hsr := (Finset.mem_filter.1 hr).2
        cases hrv : rowVert i r with
        | none => rw [hrv] at hsr; exact False.elim hsr
        | some v =>
          rw [hrv] at hsr
          rcases hsr with ⟨u, hadj, hphi⟩
          exact ⟨v, u, rfl, hadj, hphi⟩
      let mapE : Fin (q_b i) → Sym2 (Fin s.N) := fun r =>
        if h : r ∈ seedRows then
          let v := Classical.choose (hpick r h)
          let u := Classical.choose (Classical.choose_spec (hpick r h))
          s(v, u)
        else s(v₀ i, v₀ i)
      have hcard_le : seedRows.card ≤
          (s.G.edgeFinset.filter fun e =>
            (∃ u ∈ e, u ∈ s.blockVerts i) ∧
            (∃ v ∈ e, v ∉ s.blockVerts i) ∧
            ∃ h : e ∈ s.G.edgeSet, s.φ_ext ⟨e, h⟩ = some c).card := by
        refine Finset.card_le_card_of_injOn mapE ?_ ?_
        · intro r hr
          rw [Finset.mem_coe] at hr
          dsimp only [mapE]
          simp only [hr, ↓reduceDIte]
          set v := Classical.choose (hpick r hr)
          set u := Classical.choose (Classical.choose_spec (hpick r hr))
          obtain ⟨hrv, hadj, hphi⟩ := Classical.choose_spec (Classical.choose_spec (hpick r hr))
          have hvB : v ∈ s.blockVerts i := ((decomp.hlate_def i v).1 (hrowVert_mem i r v hrv)).1
          have huB : u ∉ s.blockVerts i := by
            intro hub
            have hnone : (s.φ_ext ⟨s(v, u), s.G.mem_edgeSet.2 hadj⟩).isNone := by
              rw [s.hφ_ext_dom]
              refine ⟨i, fun z hz => ?_⟩
              rw [Sym2.mem_iff] at hz
              rcases hz with rfl | rfl <;> assumption
            rw [hphi] at hnone; simp at hnone
          exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 (s.G.mem_edgeSet.2 hadj),
            ⟨v, Sym2.mem_mk_left v u, hvB⟩, ⟨u, Sym2.mem_mk_right v u, huB⟩, s.G.mem_edgeSet.2 hadj, hphi⟩)
        · intro r₁ h1 r₂ h2 heq
          rw [Finset.mem_coe] at h1 h2
          dsimp only [mapE] at heq
          simp only [h1, h2, ↓reduceDIte] at heq
          set v₁ := Classical.choose (hpick r₁ h1)
          set u₁ := Classical.choose (Classical.choose_spec (hpick r₁ h1))
          obtain ⟨hrv1, _, _⟩ := Classical.choose_spec (Classical.choose_spec (hpick r₁ h1))
          set v₂ := Classical.choose (hpick r₂ h2)
          set u₂ := Classical.choose (Classical.choose_spec (hpick r₂ h2))
          obtain ⟨hrv2, hadj2, hphi2⟩ := Classical.choose_spec (Classical.choose_spec (hpick r₂ h2))
          have hv1B : v₁ ∈ s.blockVerts i := ((decomp.hlate_def i v₁).1 (hrowVert_mem i r₁ v₁ hrv1)).1
          have hu2B : u₂ ∉ s.blockVerts i := by
            intro hub
            have hnone : (s.φ_ext ⟨s(v₂, u₂), s.G.mem_edgeSet.2 hadj2⟩).isNone := by
              rw [s.hφ_ext_dom]
              refine ⟨i, fun z hz => ?_⟩
              rw [Sym2.mem_iff] at hz
              rcases hz with rfl | rfl
              · exact ((decomp.hlate_def i v₂).1 (hrowVert_mem i r₂ v₂ hrv2)).1
              · exact hub
            rw [hphi2] at hnone; simp at hnone
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hv12, _⟩ | ⟨hv1u2, _⟩
          · exact hrowVert_inj i r₁ r₂ v₂ (hrv1.trans (congrArg some hv12)) hrv2
          · exact absurd (by rwa [← hv1u2]) hu2B
      exact le_trans (by exact_mod_cast hcard_le) (le_trans (decomp.hbal_color_cut i c) (hK_cut_le i))
    have hf_r : ((Finset.univ.filter fun r : Fin (q_b i) => isForb i r cIdx).card : ℝ) ≤
        (siteRows.card : ℝ) + (seedRows.card : ℝ) := by exact_mod_cast hf_le
    have hεle := p.ε₀_le
    dsimp only [TCC4Params.F] at hsite_le_F
    norm_num at hεle ⊢
    nlinarith [hf_r, hsite_le_F, hseed_le_K', hq_real_pos]
  -- (B4) `∑_r eRow i r ≤ ε₀ * q²`.
  have hsum_eRow_le : ∀ i,
      ∑ r : Fin (q_b i),
        ((Finset.univ.filter fun jr : (j : Fin s.numBlocks) × Fin (q_b j) => isInter i r jr.1 jr.2).card : ℝ) ≤
        p.ε₀ * ((s.q : ℝ) ^ 2) := by
    intro i
    let pairs := Finset.univ.filter fun pr : Fin (q_b i) × ((j : Fin s.numBlocks) × Fin (q_b j)) =>
      isInter i pr.1 pr.2.1 pr.2.2
    have hcard_pairs : pairs.card =
        ∑ r : Fin (q_b i),
          (Finset.univ.filter fun jr : (j : Fin s.numBlocks) × Fin (q_b j) => isInter i r jr.1 jr.2).card := by
      dsimp only [pairs]
      rw [Finset.card_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.card_filter]
    have hpick : ∀ pr : Fin (q_b i) × ((j : Fin s.numBlocks) × Fin (q_b j)), pr ∈ pairs →
        ∃ v u : Fin s.N, rowVert i pr.1 = some v ∧ rowVert pr.2.1 pr.2.2 = some u ∧ s.G.Adj v u := by
      intro ⟨r, j, r'⟩ hpr
      have hI : isInter i r j r' := (Finset.mem_filter.1 hpr).2
      dsimp only [isInter] at hI
      cases hv : rowVert i r with
      | none => rw [hv] at hI; exact False.elim hI.2
      | some v =>
        cases hu : rowVert j r' with
        | none => rw [hv, hu] at hI; exact False.elim hI.2
        | some u => rw [hv, hu] at hI; exact ⟨v, u, rfl, rfl, hI.2⟩
    let mapE : Fin (q_b i) × ((j : Fin s.numBlocks) × Fin (q_b j)) → Sym2 (Fin s.N) := fun pr =>
      if h : pr ∈ pairs then
        let v := Classical.choose (hpick pr h)
        let u := Classical.choose (Classical.choose_spec (hpick pr h))
        s(v, u)
      else s(v₀ i, v₀ i)
    have hsum_nat : pairs.card ≤
        (s.G.edgeFinset.filter fun e =>
          (∃ u ∈ e, u ∈ s.blockVerts i) ∧ (∃ v ∈ e, v ∉ s.blockVerts i ∧ v ∉ s.S)).card := by
      refine Finset.card_le_card_of_injOn mapE ?_ ?_
      · intro pr hpr
        rw [Finset.mem_coe] at hpr
        dsimp only [mapE]
        simp only [hpr, ↓reduceDIte]
        set v := Classical.choose (hpick pr hpr)
        set u := Classical.choose (Classical.choose_spec (hpick pr hpr))
        obtain ⟨hrv, hru, hadj⟩ := Classical.choose_spec (Classical.choose_spec (hpick pr hpr))
        have hne_ij : i ≠ pr.2.1 := (Finset.mem_filter.1 hpr).2.1
        have hvB : v ∈ s.blockVerts i := ((decomp.hlate_def i v).1 (hrowVert_mem i pr.1 v hrv)).1
        have huB' : u ∈ s.blockVerts pr.2.1 :=
          ((decomp.hlate_def pr.2.1 u).1 (hrowVert_mem pr.2.1 pr.2.2 u hru)).1
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨SimpleGraph.mem_edgeFinset.2 (s.G.mem_edgeSet.2 hadj),
          ⟨v, Sym2.mem_mk_left v u, hvB⟩,
          ⟨u, Sym2.mem_mk_right v u,
            fun h => Finset.disjoint_left.1 (s.hblocks_disj hne_ij) h huB',
            fun h => Finset.disjoint_left.1 (s.hS_disj pr.2.1) h huB'⟩⟩)
      · intro pr₁ h1 pr₂ h2 heq
        rw [Finset.mem_coe] at h1 h2
        dsimp only [mapE] at heq
        simp only [h1, h2, ↓reduceDIte] at heq
        set v₁ := Classical.choose (hpick pr₁ h1)
        set u₁ := Classical.choose (Classical.choose_spec (hpick pr₁ h1))
        obtain ⟨hrv1, hru1, _⟩ := Classical.choose_spec (Classical.choose_spec (hpick pr₁ h1))
        set v₂ := Classical.choose (hpick pr₂ h2)
        set u₂ := Classical.choose (Classical.choose_spec (hpick pr₂ h2))
        obtain ⟨hrv2, hru2, _⟩ := Classical.choose_spec (Classical.choose_spec (hpick pr₂ h2))
        have hv1B : v₁ ∈ s.blockVerts i := ((decomp.hlate_def i v₁).1 (hrowVert_mem i pr₁.1 v₁ hrv1)).1
        have hu1B' : u₁ ∈ s.blockVerts pr₁.2.1 :=
          ((decomp.hlate_def pr₁.2.1 u₁).1 (hrowVert_mem pr₁.2.1 pr₁.2.2 u₁ hru1)).1
        have hu2B' : u₂ ∈ s.blockVerts pr₂.2.1 :=
          ((decomp.hlate_def pr₂.2.1 u₂).1 (hrowVert_mem pr₂.2.1 pr₂.2.2 u₂ hru2)).1
        have hu2NotB : u₂ ∉ s.blockVerts i :=
          fun h => Finset.disjoint_left.1 (s.hblocks_disj (Finset.mem_filter.1 h2).2.1) h hu2B'
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hv12, hu12⟩ | ⟨hv1u2, _⟩
        · have hr12 : pr₁.1 = pr₂.1 := hrowVert_inj i pr₁.1 pr₂.1 v₂ (hrv1.trans (congrArg some hv12)) hrv2
          have hj12 : pr₁.2.1 = pr₂.2.1 := by
            by_contra hne
            have hu1B'' : u₂ ∈ s.blockVerts pr₁.2.1 := by rwa [← hu12]
            exact Finset.disjoint_left.1 (s.hblocks_disj hne) hu1B'' hu2B'
          rcases pr₁ with ⟨r₁, j₁, r₁'⟩
          rcases pr₂ with ⟨r₂, j₂, r₂'⟩
          dsimp only at hr12 hj12
          subst hr12; subst hj12
          have hr'12 : r₁' = r₂' := hrowVert_inj j₁ r₁' r₂' u₂ (hru1.trans (congrArg some hu12)) hru2
          subst hr'12; rfl
        · exact absurd (by rwa [← hv1u2]) hu2NotB
    rw [hcard_pairs] at hsum_nat
    exact le_trans (by exact_mod_cast hsum_nat) (decomp.hinterblock_le i)
  -- (B5) `∑_r fRow i r ≤ 2 * (7 * ε₀) * q²`.
  have hsum_fRow_le : ∀ i,
      ∑ r : Fin (q_b i), ((Finset.univ.filter fun cIdx : Fin (q_b i) => isForb i r cIdx).card : ℝ) ≤
        2 * (7 * p.ε₀) * ((s.q : ℝ) ^ 2) := fun i => by
    convert late_board_sum_fRow decomp col q_b colOf rowVert v₀ hK_le hrowVert_mem hrowVert_inj
      hsite_members_disj (fun j cIdx x hxc u hu => hrem_site_out j _ (colEquiv j cIdx).2 x hxc u hu) i
    dsimp only [isForb, isSiteExcl, isSeedExcl]
    cases rowVert i _ <;> exact Iff.rfl
  -- Step 3: Call `square_board_lll` and assemble `f_all`.
  obtain ⟨π, hπ_forb, hπ_inter⟩ :=
    square_board_lll p hq_pos hqb_ge colOf isForb isInter hinter_ne hinter_symm
      (by intro i r; convert heRow_le i r)
      (by intro i r; convert hfRow_add_eRow_le i r)
      (by intro i cIdx; convert hfCol_le i cIdx)
      (by intro i; convert hsum_eRow_le i)
      (by intro i; convert hsum_fRow_le i)
  have hlate_row : ∀ (i : Fin s.numBlocks) (v : Fin s.N), v ∈ decomp.lateVerts i →
      ∃ r : Fin (q_b i), rowVert i r = some v := by
    intro i v hv
    let k := (lateEquiv i).symm ⟨v, hv⟩
    refine ⟨⟨k.1, lt_of_lt_of_le k.2 (hlate_le_qb i)⟩, ?_⟩
    dsimp only [rowVert]
    simp only [k.2, ↓reduceDIte]
    have hEq : (⟨k.1, k.2⟩ : Fin (decomp.lateVerts i).card) = k := rfl
    rw [hEq, Equiv.apply_symm_apply]
  exact late_board_assemble decomp col hq_pos q_b colOf rowVert
    (fun i cIdx e hbi heq => hrem_not_own i (colOf i cIdx) (colEquiv i cIdx).2 e heq.symm hbi)
    hrowVert_mem hrowVert_inj hlate_row π
    (fun i r v hrv x hxc u hu hadj =>
      hπ_forb i r (by dsimp only [isForb]; rw [hrv]; exact Or.inl ⟨x, hxc, u, hu, hadj⟩))
    (fun i r v hrv u hadj hphi =>
      hπ_forb i r (by dsimp only [isForb]; rw [hrv]; exact Or.inr ⟨u, hadj, hphi⟩))
    (fun i₁ r₁ i₂ r₂ v₁ v₂ hne hr₁ hr₂ hadj =>
      hπ_inter i₁ r₁ i₂ r₂ ⟨hne, by rw [hr₁, hr₂]; exact hadj⟩)

end TCC4.M5
