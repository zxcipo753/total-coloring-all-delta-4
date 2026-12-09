module

public import TCC4.Contracts
public import TCC4.M1_VizingAndBlocks.AlternatingPaths

@[expose] public section

/-!
# Vizing's Edge-Coloring Theorem (`χ'(G) ≤ Δ(G) + 1`)

Self-contained pure-kernel proof of Part (1) of `TCC4.M1Stmt`:
every finite simple graph on `Fin N` has a proper `(G.maxDegree + 1)`-edge coloring.

Uses Vizing fan shifting plus the alternating Kempe path engine from
`TCC4.M1_VizingAndBlocks.AlternatingPaths`.
-/

namespace TCC4.M1

open TCC4.SpecGate

/-- A proper partial edge coloring of `G` with palette `Fin Q`. -/
structure PartialEdgeColoring {N : ℕ} (G : SimpleGraph (Fin N)) (Q : ℕ) where
  color : G.edgeSet → Option (Fin Q)
  proper : ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
    (∃ w : Fin N, w ∈ (e₁ : Sym2 (Fin N)) ∧ w ∈ (e₂ : Sym2 (Fin N))) →
    ∀ c : Fin Q, color e₁ = some c → color e₂ ≠ some c

namespace Vizing

variable {N Q : ℕ} {G : SimpleGraph (Fin N)}

/-- Helper: build an element of `G.edgeSet` from `G.Adj u v`. -/
def mkEdge {u v : Fin N} (h : G.Adj u v) : G.edgeSet :=
  ⟨s(u, v), G.mem_edgeSet.2 h⟩

lemma mkEdge_symm {u v : Fin N} (h : G.Adj u v) :
    mkEdge h.symm = mkEdge h :=
  Subtype.ext Sym2.eq_swap

lemma mkEdge_inj_right {x u v : Fin N} (hu : G.Adj x u) (hv : G.Adj x v)
    (heq : mkEdge hu = mkEdge hv) : u = v := by
  have hs : s(x, u) = s(x, v) := congrArg Subtype.val heq
  rw [Sym2.eq_iff] at hs
  rcases hs with ⟨_, huv⟩ | ⟨_, hux⟩
  · exact huv
  · exfalso
    rw [hux] at hu
    exact G.loopless.irrefl x hu

lemma proper_at_vertex (φ : PartialEdgeColoring G Q) {x u v : Fin N}
    (hu : G.Adj x u) (hv : G.Adj x v) {c : Fin Q}
    (h1 : φ.color (mkEdge hu) = some c) (h2 : φ.color (mkEdge hv) = some c) :
    u = v := by
  by_contra hne
  have hne_e : mkEdge hu ≠ mkEdge hv := fun heq => hne (mkEdge_inj_right hu hv heq)
  exact φ.proper _ _ hne_e ⟨x, Sym2.mem_mk_left x u, Sym2.mem_mk_left x v⟩ c h1 h2

/-- Color `c` is free (unused) at vertex `v` under partial edge coloring `φ`. -/
def IsFree (φ : PartialEdgeColoring G Q) (v : Fin N) (c : Fin Q) : Prop :=
  ∀ u : Fin N, ∀ h : G.Adj v u, φ.color (mkEdge h) ≠ some c

/-- The partial matching formed by edges of color `c` in `φ`. -/
noncomputable def colorMatching (φ : PartialEdgeColoring G Q) (c : Fin Q) :
    PartialMatching (Fin N) where
  mate u := by
    classical
    exact if h : ∃ v : Fin N, ∃ hadj : G.Adj u v, φ.color (mkEdge hadj) = some c
      then some (Classical.choose h)
      else none
  symm := by
    classical
    intro u v h
    by_cases hu : ∃ w : Fin N, ∃ hadj : G.Adj u w, φ.color (mkEdge hadj) = some c
    · simp only [hu, dite_true] at h
      have hv_eq : Classical.choose hu = v := Option.some.inj h
      obtain ⟨hadj, hcol⟩ := Classical.choose_spec hu
      have hadj' : G.Adj u v := hv_eq ▸ hadj
      have hcol' : φ.color (mkEdge hadj') = some c := by
        have heq : mkEdge hadj' = mkEdge hadj := Subtype.ext (congrArg (s(u, ·)) hv_eq.symm)
        rwa [heq]
      have hv : ∃ w : Fin N, ∃ hadj'' : G.Adj v w, φ.color (mkEdge hadj'') = some c :=
        ⟨u, hadj'.symm, by rwa [mkEdge_symm]⟩
      simp only [hv, dite_true]
      congr 1
      obtain ⟨hadj'', hcol''⟩ := Classical.choose_spec hv
      exact proper_at_vertex φ hadj'' hadj'.symm hcol'' (by rwa [mkEdge_symm])
    · simp only [hu, dite_false] at h
      simp at h
  irrefl := by
    classical
    intro u h
    by_cases hu : ∃ w : Fin N, ∃ hadj : G.Adj u w, φ.color (mkEdge hadj) = some c
    · simp only [hu, dite_true] at h
      have hu_eq : Classical.choose hu = u := Option.some.inj h
      obtain ⟨hadj, _⟩ := Classical.choose_spec hu
      rw [hu_eq] at hadj
      exact G.loopless.irrefl u hadj
    · simp only [hu, dite_false] at h
      simp at h

lemma colorMatching_mate_eq_some_iff (φ : PartialEdgeColoring G Q) (c : Fin Q) (u v : Fin N) :
    (colorMatching φ c).mate u = some v ↔
      ∃ hadj : G.Adj u v, φ.color (mkEdge hadj) = some c := by
  classical
  constructor
  · intro h
    dsimp [colorMatching] at h
    by_cases hu : ∃ w : Fin N, ∃ hadj : G.Adj u w, φ.color (mkEdge hadj) = some c
    · simp only [hu, dite_true] at h
      have hv_eq : Classical.choose hu = v := Option.some.inj h
      obtain ⟨hadj, hcol⟩ := Classical.choose_spec hu
      have hadj' : G.Adj u v := hv_eq ▸ hadj
      refine ⟨hadj', ?_⟩
      have heq : mkEdge hadj' = mkEdge hadj := Subtype.ext (congrArg (s(u, ·)) hv_eq.symm)
      rwa [heq]
    · simp only [hu, dite_false] at h
      simp at h
  · rintro ⟨hadj, hcol⟩
    dsimp [colorMatching]
    have hu : ∃ w : Fin N, ∃ hadj' : G.Adj u w, φ.color (mkEdge hadj') = some c :=
      ⟨v, hadj, hcol⟩
    simp only [hu, dite_true]
    congr 1
    obtain ⟨hadj', hcol'⟩ := Classical.choose_spec hu
    exact proper_at_vertex φ hadj' hadj hcol' hcol

lemma colorMatching_mate_eq_none_iff (φ : PartialEdgeColoring G Q) (c : Fin Q) (u : Fin N) :
    (colorMatching φ c).mate u = none ↔ IsFree φ u c := by
  constructor
  · intro h v hadj hcol
    have hs := (colorMatching_mate_eq_some_iff φ c u v).2 ⟨hadj, hcol⟩
    rw [h] at hs
    simp at hs
  · intro hfree
    cases hm : (colorMatching φ c).mate u with
    | none => rfl
    | some v =>
      obtain ⟨hadj, hcol⟩ := (colorMatching_mate_eq_some_iff φ c u v).1 hm
      exact absurd hcol (hfree v hadj)

/-- Every vertex has at least one free color when `G.maxDegree + 1 ≤ Q`. -/
lemma exists_free_color [DecidableRel G.Adj] (φ : PartialEdgeColoring G Q)
    (hQ : G.maxDegree + 1 ≤ Q) (v : Fin N) :
    ∃ c : Fin Q, IsFree φ v c := by
  classical
  let used : Finset (Fin Q) :=
    (G.neighborFinset v).attach.biUnion fun w =>
      match φ.color (mkEdge ((G.mem_neighborFinset v w.1).1 w.2)) with
      | some c => {c}
      | none => ∅
  have hcard : used.card ≤ G.maxDegree := by
    have h1 : used.card ≤ ∑ w ∈ (G.neighborFinset v).attach,
        (match φ.color (mkEdge ((G.mem_neighborFinset v w.1).1 w.2)) with
          | some c => ({c} : Finset (Fin Q))
          | none => ∅).card := Finset.card_biUnion_le
    have h2 : ∑ w ∈ (G.neighborFinset v).attach,
        (match φ.color (mkEdge ((G.mem_neighborFinset v w.1).1 w.2)) with
          | some c => ({c} : Finset (Fin Q))
          | none => ∅).card ≤ ∑ _w ∈ (G.neighborFinset v).attach, 1 := by
      refine Finset.sum_le_sum fun w _ => ?_
      cases φ.color (mkEdge ((G.mem_neighborFinset v w.1).1 w.2)) <;> simp
    have h3 : (∑ _w ∈ (G.neighborFinset v).attach, 1) = G.degree v := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_attach,
        G.card_neighborFinset_eq_degree]
    exact le_trans h1 (le_trans h2 (by rw [h3]; exact G.degree_le_maxDegree v))
  have hlt : used.card < (Finset.univ : Finset (Fin Q)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨c, fun u hadj hcol => hc_not ?_⟩
  refine Finset.mem_biUnion.2 ⟨⟨u, (G.mem_neighborFinset v u).2 hadj⟩, Finset.mem_attach _ _, ?_⟩
  simp [hcol]

/-- Number of uncolored edges in `φ`. -/
noncomputable def uncoloredCount (φ : PartialEdgeColoring G Q) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : G.edgeSet => φ.color e = none).card

/-- Assign color `c` to an uncolored edge `(x, y)` where `c` is free at both `x` and `y`. -/
noncomputable def colorEdge (φ : PartialEdgeColoring G Q) {x y : Fin N}
    (hxy : G.Adj x y) (c : Fin Q)
    (_huncol : φ.color (mkEdge hxy) = none)
    (hfx : IsFree φ x c) (hfy : IsFree φ y c) :
    PartialEdgeColoring G Q where
  color e := by
    classical
    exact if e = mkEdge hxy then some c else φ.color e
  proper := by
    classical
    intro e₁ e₂ hne ⟨w, hw₁, hw₂⟩ c' h1 h2
    by_cases he1 : e₁ = mkEdge hxy <;> by_cases he2 : e₂ = mkEdge hxy
    · exact hne (he1.trans he2.symm)
    · simp only [he1, ite_true] at h1
      simp only [he2, ite_false] at h2
      have hcc : c = c' := Option.some.inj h1
      subst hcc
      have hw : w = x ∨ w = y := by
        rw [he1] at hw₁
        simpa [mkEdge, Sym2.mem_iff] using hw₁
      rcases e₂ with ⟨z, hz⟩
      induction z using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeSet.1 hz
        have hw2' : w = u ∨ w = v := by simpa [Sym2.mem_iff] using hw₂
        rcases hw with hwx | hwy <;> rcases hw2' with hwu | hwv
        · have hxu : x = u := hwx.symm.trans hwu
          subst hxu; exact hfx v huv h2
        · have hxv : x = v := hwx.symm.trans hwv
          subst hxv; exact hfx u huv.symm (by rwa [mkEdge_symm])
        · have hyu : y = u := hwy.symm.trans hwu
          subst hyu; exact hfy v huv h2
        · have hyv : y = v := hwy.symm.trans hwv
          subst hyv; exact hfy u huv.symm (by rwa [mkEdge_symm])
    · simp only [he1, ite_false] at h1
      simp only [he2, ite_true] at h2
      have hcc : c = c' := Option.some.inj h2
      subst hcc
      have hw : w = x ∨ w = y := by
        rw [he2] at hw₂
        simpa [mkEdge, Sym2.mem_iff] using hw₂
      rcases e₁ with ⟨z, hz⟩
      induction z using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeSet.1 hz
        have hw1' : w = u ∨ w = v := by simpa [Sym2.mem_iff] using hw₁
        rcases hw with hwx | hwy <;> rcases hw1' with hwu | hwv
        · have hxu : x = u := hwx.symm.trans hwu
          subst hxu; exact hfx v huv h1
        · have hxv : x = v := hwx.symm.trans hwv
          subst hxv; exact hfx u huv.symm (by rwa [mkEdge_symm])
        · have hyu : y = u := hwy.symm.trans hwu
          subst hyu; exact hfy v huv h1
        · have hyv : y = v := hwy.symm.trans hwv
          subst hyv; exact hfy u huv.symm (by rwa [mkEdge_symm])
    · simp only [he1, ite_false] at h1
      simp only [he2, ite_false] at h2
      exact φ.proper e₁ e₂ hne ⟨w, hw₁, hw₂⟩ c' h1 h2

lemma uncoloredCount_colorEdge (φ : PartialEdgeColoring G Q) {x y : Fin N}
    (hxy : G.Adj x y) (c : Fin Q)
    (huncol : φ.color (mkEdge hxy) = none)
    (hfx : IsFree φ x c) (hfy : IsFree φ y c) :
    uncoloredCount (colorEdge φ hxy c huncol hfx hfy) < uncoloredCount φ := by
  classical
  unfold uncoloredCount
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro e he
    have he' : (colorEdge φ hxy c huncol hfx hfy).color e = none := (Finset.mem_filter.1 he).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ e, ?_⟩
    dsimp only [colorEdge] at he'
    by_cases h : e = mkEdge hxy
    · simp [h] at he'
    · simpa [h] using he'
  · intro heq
    have hmem : mkEdge hxy ∈ Finset.univ.filter (fun e : G.edgeSet => φ.color e = none) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, huncol⟩
    rw [← heq] at hmem
    have hnone : (colorEdge φ hxy c huncol hfx hfy).color (mkEdge hxy) = none :=
      (Finset.mem_filter.1 hmem).2
    dsimp only [colorEdge] at hnone
    simp at hnone

/-- Swap two colors `α` and `β`. -/
def swapOpt (α β : Fin Q) : Option (Fin Q) → Option (Fin Q)
  | some c => if c = α then some β else if c = β then some α else some c
  | none => none

lemma swapOpt_other {α β c : Fin Q} (hα : c ≠ α) (hβ : c ≠ β) :
    swapOpt α β (some c) = some c := by
  simp [swapOpt, hα, hβ]

lemma swapOpt_left (α β : Fin Q) : swapOpt α β (some α) = some β := by
  simp [swapOpt]

lemma swapOpt_right {α β : Fin Q} (hne : α ≠ β) : swapOpt α β (some β) = some α := by
  simp [swapOpt, hne.symm]

lemma swapOpt_injective {α β : Fin Q} (hne : α ≠ β) {c₁ c₂ : Fin Q}
    (h : swapOpt α β (some c₁) = swapOpt α β (some c₂)) : c₁ = c₂ := by
  dsimp only [swapOpt] at h
  split_ifs at h <;> grind

/-- Kempe swap of colors `α` and `β` on all edges touching a closed vertex set `W`
(i.e. `W` is closed under both `colorMatching φ α` and `colorMatching φ β`). -/
noncomputable def kempeSwap (φ : PartialEdgeColoring G Q) (α β : Fin Q) (hne : α ≠ β)
    (W : Finset (Fin N))
    (hWα : ∀ u v, u ∈ W → (colorMatching φ α).mate u = some v → v ∈ W)
    (hWβ : ∀ u v, u ∈ W → (colorMatching φ β).mate u = some v → v ∈ W) :
    PartialEdgeColoring G Q where
  color e := by
    classical
    exact if ∃ u ∈ (e : Sym2 (Fin N)), u ∈ W then swapOpt α β (φ.color e) else φ.color e
  proper := by
    classical
    have hmem_iff : ∀ (u v : Fin N) (hadj : G.Adj u v) (c : Fin Q),
        (c = α ∨ c = β) → φ.color (mkEdge hadj) = some c → (u ∈ W ↔ v ∈ W) := by
      intro u v hadj c hc hcol
      rcases hc with hca | hcb
      · rw [hca] at hcol
        constructor
        · intro hu
          exact hWα u v hu ((colorMatching_mate_eq_some_iff φ α u v).2 ⟨hadj, hcol⟩)
        · intro hv
          exact hWα v u hv
            ((colorMatching_mate_eq_some_iff φ α v u).2 ⟨hadj.symm, by rwa [mkEdge_symm]⟩)
      · rw [hcb] at hcol
        constructor
        · intro hu
          exact hWβ u v hu ((colorMatching_mate_eq_some_iff φ β u v).2 ⟨hadj, hcol⟩)
        · intro hv
          exact hWβ v u hv
            ((colorMatching_mate_eq_some_iff φ β v u).2 ⟨hadj.symm, by rwa [mkEdge_symm]⟩)
    have hcolor_at : ∀ (e : G.edgeSet) (w : Fin N), w ∈ (e : Sym2 (Fin N)) →
        (if ∃ u ∈ (e : Sym2 (Fin N)), u ∈ W then swapOpt α β (φ.color e) else φ.color e) =
        (if w ∈ W then swapOpt α β (φ.color e) else φ.color e) := by
      intro e w hw
      rcases e with ⟨z, hz⟩
      induction z using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeSet.1 hz
        cases hcol : φ.color (mkEdge huv) with
        | none =>
          change (if ∃ t ∈ s(u, v), t ∈ W then swapOpt α β (φ.color (mkEdge huv))
                  else φ.color (mkEdge huv)) =
                 (if w ∈ W then swapOpt α β (φ.color (mkEdge huv))
                  else φ.color (mkEdge huv))
          simp [hcol, swapOpt]
        | some c =>
          change (if ∃ t ∈ s(u, v), t ∈ W then swapOpt α β (φ.color (mkEdge huv))
                  else φ.color (mkEdge huv)) =
                 (if w ∈ W then swapOpt α β (φ.color (mkEdge huv))
                  else φ.color (mkEdge huv))
          rw [hcol]
          by_cases hc : c = α ∨ c = β
          · have huvW : u ∈ W ↔ v ∈ W := hmem_iff u v huv c hc hcol
            have hiff : (∃ t ∈ s(u, v), t ∈ W) ↔ w ∈ W := by
              have hwu : w = u ∨ w = v := by simpa [Sym2.mem_iff] using hw
              constructor
              · rintro ⟨t, ht, htW⟩
                have htu : t = u ∨ t = v := by simpa [Sym2.mem_iff] using ht
                rcases htu with h1 | h2 <;> rcases hwu with h3 | h4
                · rw [h3, ← h1]; exact htW
                · rw [h4]; exact huvW.1 (h1 ▸ htW)
                · rw [h3]; exact huvW.2 (h2 ▸ htW)
                · rw [h4, ← h2]; exact htW
              · intro hwW
                exact ⟨w, hw, hwW⟩
            rw [if_congr hiff rfl rfl]
          · push Not at hc
            rw [swapOpt_other hc.1 hc.2]
            simp
    intro e₁ e₂ hne_e ⟨w, hw₁, hw₂⟩ c' h1 h2
    rw [hcolor_at e₁ w hw₁] at h1
    rw [hcolor_at e₂ w hw₂] at h2
    by_cases hwW : w ∈ W
    · simp only [hwW, ite_true] at h1 h2
      cases hc1 : φ.color e₁ with
      | none => rw [hc1] at h1; simp [swapOpt] at h1
      | some c1 =>
        cases hc2 : φ.color e₂ with
        | none => rw [hc2] at h2; simp [swapOpt] at h2
        | some c2 =>
          rw [hc1] at h1; rw [hc2] at h2
          have hceq : c1 = c2 := swapOpt_injective hne (h1.trans h2.symm)
          subst hceq
          exact φ.proper e₁ e₂ hne_e ⟨w, hw₁, hw₂⟩ c1 hc1 hc2
    · simp only [hwW, ite_false] at h1 h2
      exact φ.proper e₁ e₂ hne_e ⟨w, hw₁, hw₂⟩ c' h1 h2

lemma kempeSwap_color_eq_none_iff (φ : PartialEdgeColoring G Q) (α β : Fin Q) (hne : α ≠ β)
    (W : Finset (Fin N))
    (hWα : ∀ u v, u ∈ W → (colorMatching φ α).mate u = some v → v ∈ W)
    (hWβ : ∀ u v, u ∈ W → (colorMatching φ β).mate u = some v → v ∈ W)
    (e : G.edgeSet) :
    (kempeSwap φ α β hne W hWα hWβ).color e = none ↔ φ.color e = none := by
  classical
  dsimp [kempeSwap]
  split_ifs
  · cases φ.color e <;> simp [swapOpt]
    split_ifs <;> simp
  · rfl

lemma uncoloredCount_kempeSwap (φ : PartialEdgeColoring G Q) (α β : Fin Q) (hne : α ≠ β)
    (W : Finset (Fin N))
    (hWα : ∀ u v, u ∈ W → (colorMatching φ α).mate u = some v → v ∈ W)
    (hWβ : ∀ u v, u ∈ W → (colorMatching φ β).mate u = some v → v ∈ W) :
    uncoloredCount (kempeSwap φ α β hne W hWα hWβ) = uncoloredCount φ := by
  classical
  unfold uncoloredCount
  congr 1
  ext e
  simp [kempeSwap_color_eq_none_iff]

lemma kempeSwap_color_other (φ : PartialEdgeColoring G Q) (α β : Fin Q) (hne : α ≠ β)
    (W : Finset (Fin N))
    (hWα : ∀ u v, u ∈ W → (colorMatching φ α).mate u = some v → v ∈ W)
    (hWβ : ∀ u v, u ∈ W → (colorMatching φ β).mate u = some v → v ∈ W)
    {e : G.edgeSet} {c : Fin Q} (hα : c ≠ α) (hβ : c ≠ β) :
    (kempeSwap φ α β hne W hWα hWβ).color e = some c ↔ φ.color e = some c := by
  classical
  dsimp [kempeSwap]
  split_ifs
  · cases hce : φ.color e with
    | none => simp [swapOpt]
    | some c₀ =>
      simp only [swapOpt]
      split_ifs with h1 h2
      · subst h1; simp [hβ.symm, hα.symm]
      · subst h2; simp [hα.symm, hβ.symm]
      · rfl
  · rfl

lemma kempeSwap_isFree_other (φ : PartialEdgeColoring G Q) (α β : Fin Q) (hne : α ≠ β)
    (W : Finset (Fin N))
    (hWα : ∀ u v, u ∈ W → (colorMatching φ α).mate u = some v → v ∈ W)
    (hWβ : ∀ u v, u ∈ W → (colorMatching φ β).mate u = some v → v ∈ W)
    {v : Fin N} {c : Fin Q} (hα : c ≠ α) (hβ : c ≠ β) :
    IsFree (kempeSwap φ α β hne W hWα hWβ) v c ↔ IsFree φ v c := by
  constructor
  · intro hf u hadj hcol
    exact hf u hadj ((kempeSwap_color_other φ α β hne W hWα hWβ hα hβ).2 hcol)
  · intro hf u hadj hcol
    exact hf u hadj ((kempeSwap_color_other φ α β hne W hWα hWβ hα hβ).1 hcol)

lemma kempeSwap_isFree_outside (φ : PartialEdgeColoring G Q) (α β : Fin Q) (hne : α ≠ β)
    (W : Finset (Fin N))
    (hWα : ∀ u v, u ∈ W → (colorMatching φ α).mate u = some v → v ∈ W)
    (hWβ : ∀ u v, u ∈ W → (colorMatching φ β).mate u = some v → v ∈ W)
    {v : Fin N} (hv : v ∉ W) (c : Fin Q) :
    IsFree (kempeSwap φ α β hne W hWα hWβ) v c ↔ IsFree φ v c := by
  classical
  have hcol_eq : ∀ u (hadj : G.Adj v u),
      (kempeSwap φ α β hne W hWα hWβ).color (mkEdge hadj) = φ.color (mkEdge hadj) := by
    intro u hadj
    dsimp [kempeSwap]
    split_ifs with h
    · cases hc : φ.color (mkEdge hadj) with
      | none => simp [swapOpt]
      | some c₀ =>
        by_cases h0 : c₀ = α ∨ c₀ = β
        · rcases h with ⟨t, ht, htW⟩
          have htv : t = v ∨ t = u := by simpa [mkEdge, Sym2.mem_iff] using ht
          rcases htv with h1 | h2
          · exact absurd (h1 ▸ htW) hv
          · exfalso
            apply hv
            have huW : u ∈ W := h2 ▸ htW
            rcases h0 with hca | hcb
            · rw [hca] at hc
              exact hWα u v huW
                ((colorMatching_mate_eq_some_iff φ α u v).2 ⟨hadj.symm, by rwa [mkEdge_symm]⟩)
            · rw [hcb] at hc
              exact hWβ u v huW
                ((colorMatching_mate_eq_some_iff φ β u v).2 ⟨hadj.symm, by rwa [mkEdge_symm]⟩)
        · push Not at h0
          exact swapOpt_other h0.1 h0.2
    · rfl
  constructor
  · intro hf u hadj hcol
    exact hf u hadj (by rw [hcol_eq u hadj]; exact hcol)
  · intro hf u hadj hcol
    rw [hcol_eq u hadj] at hcol
    exact hf u hadj hcol

lemma kempeSwap_isFree_inside_β (φ : PartialEdgeColoring G Q) (α β : Fin Q) (hne : α ≠ β)
    (W : Finset (Fin N))
    (hWα : ∀ u v, u ∈ W → (colorMatching φ α).mate u = some v → v ∈ W)
    (hWβ : ∀ u v, u ∈ W → (colorMatching φ β).mate u = some v → v ∈ W)
    {v : Fin N} (hv : v ∈ W) (hf : IsFree φ v α) :
    IsFree (kempeSwap φ α β hne W hWα hWβ) v β := by
  classical
  intro u hadj hcol
  dsimp [kempeSwap] at hcol
  have hex : ∃ t ∈ (mkEdge hadj : Sym2 (Fin N)), t ∈ W := ⟨v, Sym2.mem_mk_left v u, hv⟩
  simp only [hex, ite_true] at hcol
  cases h0 : φ.color (mkEdge hadj) with
  | none => rw [h0] at hcol; simp [swapOpt] at hcol
  | some c₀ =>
    rw [h0] at hcol
    dsimp only [swapOpt] at hcol
    split_ifs at hcol with h1 h2
    · subst h1
      exact hf u hadj h0
    · exact hne (Option.some.inj hcol)
    · exact h2 (Option.some.inj hcol)

lemma kempeSwap_isFree_inside_α (φ : PartialEdgeColoring G Q) (α β : Fin Q) (hne : α ≠ β)
    (W : Finset (Fin N))
    (hWα : ∀ u v, u ∈ W → (colorMatching φ α).mate u = some v → v ∈ W)
    (hWβ : ∀ u v, u ∈ W → (colorMatching φ β).mate u = some v → v ∈ W)
    {v : Fin N} (hv : v ∈ W) (hf : IsFree φ v β) :
    IsFree (kempeSwap φ α β hne W hWα hWβ) v α := by
  classical
  intro u hadj hcol
  dsimp [kempeSwap] at hcol
  have hex : ∃ t ∈ (mkEdge hadj : Sym2 (Fin N)), t ∈ W := ⟨v, Sym2.mem_mk_left v u, hv⟩
  simp only [hex, ite_true] at hcol
  cases h0 : φ.color (mkEdge hadj) with
  | none => rw [h0] at hcol; simp [swapOpt] at hcol
  | some c₀ =>
    rw [h0] at hcol
    dsimp only [swapOpt] at hcol
    split_ifs at hcol with h1 h2
    · exact hne (Option.some.inj hcol).symm
    · subst h2
      exact hf u hadj h0
    · exact h1 (Option.some.inj hcol)

/-- A Vizing fan at vertex `x`: a nonempty list `F = [y₀, ..., y_k]` of distinct neighbors of `x`
with `(x, y₀)` uncolored and each `(x, y_i)` (`i ≥ 1`) colored with a color free at `y_{i-1}`. -/
structure VizingFan (φ : PartialEdgeColoring G Q) (x : Fin N) where
  verts : List (Fin N)
  nonempty : verts ≠ []
  nodup : verts.Nodup
  adj : ∀ y ∈ verts, G.Adj x y
  head_uncolored : ∀ h : 0 < verts.length,
    φ.color (mkEdge (adj verts[0] (List.getElem_mem h))) = none
  step_free : ∀ (i : ℕ) (hi : i + 1 < verts.length),
    ∃ c : Fin Q,
      φ.color (mkEdge (adj verts[i + 1] (List.getElem_mem hi))) = some c ∧
      IsFree φ verts[i] c

/-- Shift a single edge: move the color of `(x, y₁)` onto `(x, y₀)` when `(x, y₀)` is uncolored
and `φ.color (x, y₁) = some c` is free at `y₀`. -/
noncomputable def shiftStep (φ : PartialEdgeColoring G Q) {x y₀ y₁ : Fin N}
    (h0 : G.Adj x y₀) (h1 : G.Adj x y₁) (_hne_y : y₀ ≠ y₁) (c : Fin Q)
    (_huncol : φ.color (mkEdge h0) = none)
    (hcol1 : φ.color (mkEdge h1) = some c)
    (hfree0 : IsFree φ y₀ c) :
    PartialEdgeColoring G Q where
  color e := by
    classical
    exact if e = mkEdge h0 then some c else if e = mkEdge h1 then none else φ.color e
  proper := by
    classical
    intro e₁ e₂ hne_e ⟨w, hw₁, hw₂⟩ c' h1c h2c
    by_cases ha1 : e₁ = mkEdge h0
    · subst ha1
      simp only [ite_true] at h1c
      have hcc : c = c' := Option.some.inj h1c
      subst hcc
      have ha2 : e₂ ≠ mkEdge h0 := hne_e.symm
      simp only [ha2, ite_false] at h2c
      by_cases hb2 : e₂ = mkEdge h1
      · simp [hb2] at h2c
      · simp only [hb2, ite_false] at h2c
        have hw : w = x ∨ w = y₀ := by simpa [mkEdge, Sym2.mem_iff] using hw₁
        rcases hw with hwx | hwy
        · rw [hwx] at hw₂
          exact φ.proper (mkEdge h1) e₂ (Ne.symm hb2) ⟨x, Sym2.mem_mk_left x y₁, hw₂⟩ c hcol1 h2c
        · rw [hwy] at hw₂
          rcases e₂ with ⟨z, hz⟩
          induction z using Sym2.ind with
          | _ u v =>
            have huv : G.Adj u v := G.mem_edgeSet.1 hz
            have hw2' : y₀ = u ∨ y₀ = v := by simpa [Sym2.mem_iff] using hw₂
            rcases hw2' with h1' | h2'
            · subst h1'; exact hfree0 v huv h2c
            · subst h2'; exact hfree0 u huv.symm (by rwa [mkEdge_symm])
    · by_cases ha2 : e₂ = mkEdge h0
      · subst ha2
        simp only [ite_true] at h2c
        have hcc : c = c' := Option.some.inj h2c
        subst hcc
        simp only [ha1, ite_false] at h1c
        by_cases hb1 : e₁ = mkEdge h1
        · simp [hb1] at h1c
        · simp only [hb1, ite_false] at h1c
          have hw : w = x ∨ w = y₀ := by simpa [mkEdge, Sym2.mem_iff] using hw₂
          rcases hw with hwx | hwy
          · rw [hwx] at hw₁
            exact φ.proper (mkEdge h1) e₁ (Ne.symm hb1) ⟨x, Sym2.mem_mk_left x y₁, hw₁⟩ c hcol1 h1c
          · rw [hwy] at hw₁
            rcases e₁ with ⟨z, hz⟩
            induction z using Sym2.ind with
            | _ u v =>
              have huv : G.Adj u v := G.mem_edgeSet.1 hz
              have hw1' : y₀ = u ∨ y₀ = v := by simpa [Sym2.mem_iff] using hw₁
              rcases hw1' with h1' | h2'
              · subst h1'; exact hfree0 v huv h1c
              · subst h2'; exact hfree0 u huv.symm (by rwa [mkEdge_symm])
      · simp only [ha1, ha2, ite_false] at h1c h2c
        by_cases hb1 : e₁ = mkEdge h1
        · simp [hb1] at h1c
        · by_cases hb2 : e₂ = mkEdge h1
          · simp [hb2] at h2c
          · simp only [hb1, hb2, ite_false] at h1c h2c
            exact φ.proper e₁ e₂ hne_e ⟨w, hw₁, hw₂⟩ c' h1c h2c

lemma uncoloredCount_shiftStep (φ : PartialEdgeColoring G Q) {x y₀ y₁ : Fin N}
    (h0 : G.Adj x y₀) (h1 : G.Adj x y₁) (hne_y : y₀ ≠ y₁) (c : Fin Q)
    (huncol : φ.color (mkEdge h0) = none)
    (hcol1 : φ.color (mkEdge h1) = some c)
    (hfree0 : IsFree φ y₀ c) :
    uncoloredCount (shiftStep φ h0 h1 hne_y c huncol hcol1 hfree0) = uncoloredCount φ := by
  classical
  have he01 : mkEdge h0 ≠ mkEdge h1 := fun h => hne_y (mkEdge_inj_right h0 h1 h)
  let A := Finset.univ.filter fun e : G.edgeSet => φ.color e = none
  let B := Finset.univ.filter fun e : G.edgeSet =>
    (shiftStep φ h0 h1 hne_y c huncol hcol1 hfree0).color e = none
  change B.card = A.card
  have hB : B = insert (mkEdge h1) (A.erase (mkEdge h0)) := by
    ext e
    simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    dsimp only [shiftStep]
    by_cases h_e0 : e = mkEdge h0
    · subst h_e0; simp [he01]
    · by_cases h_e1 : e = mkEdge h1
      · subst h_e1; simp [he01.symm]
      · simp [h_e0, h_e1]
  have hmem0 : mkEdge h0 ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, huncol⟩
  have hnotmem1 : mkEdge h1 ∉ A.erase (mkEdge h0) := by
    simp [A, hcol1]
  rw [hB, Finset.card_insert_of_notMem hnotmem1, Finset.card_erase_of_mem hmem0]
  have hpos : 0 < A.card := Finset.card_pos.2 ⟨mkEdge h0, hmem0⟩
  omega

/-- If a Vizing fan `F` at `x` has a color `β` free at both `x` and its last vertex,
we can strictly decrease `uncoloredCount`. -/
lemma decrease_of_fan_free_last {φ : PartialEdgeColoring G Q} {x : Fin N}
    (F : VizingFan φ x) (β : Fin Q)
    (hfx : IsFree φ x β)
    (hflast : IsFree φ (F.verts[F.verts.length - 1]'(by
      have := List.length_pos_of_ne_nil F.nonempty; omega)) β) :
    ∃ φ' : PartialEdgeColoring G Q, uncoloredCount φ' < uncoloredCount φ := by
  generalize hlen : F.verts.length = len
  induction len generalizing φ F with
  | zero =>
    exact absurd (List.length_eq_zero_iff.1 hlen) F.nonempty
  | succ m ih =>
    cases m with
    | zero =>
      have h0lt : 0 < F.verts.length := by omega
      have hadj0 : G.Adj x F.verts[0] := F.adj F.verts[0] (List.getElem_mem h0lt)
      have huncol0 : φ.color (mkEdge hadj0) = none := F.head_uncolored h0lt
      have hfree0 : IsFree φ F.verts[0] β := by
        simpa [hlen] using hflast
      exact ⟨colorEdge φ hadj0 β huncol0 hfx hfree0,
        uncoloredCount_colorEdge φ hadj0 β huncol0 hfx hfree0⟩
    | succ m' =>
      have h0lt : 0 < F.verts.length := by omega
      have h1lt : 1 < F.verts.length := by omega
      let y₀ := F.verts[0]
      let y₁ := F.verts[1]
      have hadj0 : G.Adj x y₀ := F.adj y₀ (List.getElem_mem h0lt)
      have hadj1 : G.Adj x y₁ := F.adj y₁ (List.getElem_mem h1lt)
      have hne01 : y₀ ≠ y₁ := by
        intro heq
        have := (List.Nodup.getElem_inj_iff F.nodup).1 heq
        omega
      have huncol0 : φ.color (mkEdge hadj0) = none := F.head_uncolored h0lt
      obtain ⟨c₁, hcol1, hfree0⟩ := F.step_free 0 h1lt
      let φ₁ := shiftStep φ hadj0 hadj1 hne01 c₁ huncol0 hcol1 hfree0
      have hcnt : uncoloredCount φ₁ = uncoloredCount φ :=
        uncoloredCount_shiftStep φ hadj0 hadj1 hne01 c₁ huncol0 hcol1 hfree0
      have hc1_ne_β : c₁ ≠ β := by
        intro heq
        subst heq
        exact hfx y₁ hadj1 hcol1
      have hfx1 : IsFree φ₁ x β := by
        intro u hadj hcol
        dsimp [φ₁, shiftStep] at hcol
        split_ifs at hcol with h_0 h_1
        · exact hc1_ne_β (Option.some.inj hcol)
        · exact hfx u hadj hcol
      -- Tail of `F.verts` is a valid Vizing fan of length `m' + 1` in `φ₁`
      let tailV := F.verts.tail
      have htail_len : tailV.length = m' + 1 := by
        simp [tailV, List.length_tail, hlen]
      have htail_get : ∀ (i : ℕ) (hi : i < tailV.length),
          tailV[i] = F.verts[i + 1]'(by omega) := fun i hi => List.getElem_tail hi
      have htail_ne : tailV ≠ [] := by
        intro heq
        rw [heq] at htail_len
        simp at htail_len
      have htail_nodup : tailV.Nodup := F.nodup.tail
      have htail_sub : ∀ y ∈ tailV, y ∈ F.verts := fun y hy => List.mem_of_mem_tail hy
      have htail_adj : ∀ y ∈ tailV, G.Adj x y := fun y hy => F.adj y (htail_sub y hy)
      have hy0_not_tail : y₀ ∉ tailV := by
        rcases F with ⟨verts, hne, hnd, hadjF, hhd, hst⟩
        cases verts with
        | nil => exact absurd rfl hne
        | cons a l => exact (List.nodup_cons.1 hnd).1
      have hcol_tail_eq : ∀ (y : Fin N), y ∈ tailV → ∀ (u : Fin N) (hadj : G.Adj y u),
          mkEdge hadj ≠ mkEdge hadj1 →
          φ₁.color (mkEdge hadj) = φ.color (mkEdge hadj) := by
        intro y hy u hadj hne1
        dsimp [φ₁, shiftStep]
        have hne0 : mkEdge hadj ≠ mkEdge hadj0 := by
          intro heq
          have hy_mem : y ∈ (mkEdge hadj0 : Sym2 (Fin N)) := by
            rw [← heq]; exact Sym2.mem_mk_left y u
          have hy_or : y = x ∨ y = y₀ := by simpa [mkEdge, Sym2.mem_iff] using hy_mem
          rcases hy_or with rfl | rfl
          · exact G.loopless.irrefl y (htail_adj y hy)
          · exact hy0_not_tail hy
        simp [hne0, hne1]
      have hfree_tail : ∀ (y : Fin N), y ∈ tailV → ∀ (c : Fin Q),
          IsFree φ y c → IsFree φ₁ y c := by
        intro y hy c hf u hadj hcol
        by_cases h1e : mkEdge hadj = mkEdge hadj1
        · dsimp [φ₁, shiftStep] at hcol
          have hne10 : mkEdge hadj1 ≠ mkEdge hadj0 :=
            fun h => hne01 (mkEdge_inj_right hadj0 hadj1 h.symm)
          rw [h1e] at hcol
          simp [hne10] at hcol
        · rw [hcol_tail_eq y hy u hadj h1e] at hcol
          exact hf u hadj hcol
      let F₁ : VizingFan φ₁ x :=
        { verts := tailV
          nonempty := htail_ne
          nodup := htail_nodup
          adj := htail_adj
          head_uncolored := fun h0' => by
            have h0eq : tailV[0] = y₁ := htail_get 0 h0'
            have he_eq : mkEdge (htail_adj tailV[0] (List.getElem_mem h0')) = mkEdge hadj1 := by
              apply Subtype.ext; simp [mkEdge, h0eq]
            dsimp [φ₁, shiftStep]
            rw [he_eq]
            have hne10 : mkEdge hadj1 ≠ mkEdge hadj0 :=
              fun h => hne01 (mkEdge_inj_right hadj0 hadj1 h.symm)
            simp [hne10]
          step_free := fun i hi => by
            have hi1 : i + 1 + 1 < F.verts.length := by omega
            obtain ⟨c, hcol, hfree⟩ := F.step_free (i + 1) hi1
            refine ⟨c, ?_, ?_⟩
            · have hget : tailV[i + 1] = F.verts[i + 1 + 1]'(by omega) := htail_get (i + 1) hi
              have hne_y1 : tailV[i + 1] ≠ y₁ := by
                rw [hget]
                intro heq
                have := (List.Nodup.getElem_inj_iff F.nodup).1 heq
                omega
              have hadj_ti := htail_adj tailV[i + 1] (List.getElem_mem hi)
              have hne_e1 : mkEdge hadj_ti ≠ mkEdge hadj1 :=
                fun h => hne_y1 (mkEdge_inj_right hadj_ti hadj1 h)
              have hne_e1' : mkEdge hadj_ti.symm ≠ mkEdge hadj1 := by
                rwa [mkEdge_symm]
              change φ₁.color (mkEdge hadj_ti) = some c
              rw [← mkEdge_symm hadj_ti,
                hcol_tail_eq tailV[i + 1] (List.getElem_mem hi) x hadj_ti.symm hne_e1',
                mkEdge_symm hadj_ti]
              have he_eq : mkEdge hadj_ti =
                  mkEdge (F.adj F.verts[i + 1 + 1] (List.getElem_mem hi1)) := by
                apply Subtype.ext; simp [mkEdge, hget]
              rw [he_eq]
              exact hcol
            · have hget_i : tailV[i] = F.verts[i + 1]'(by omega) := htail_get i (by omega)
              rw [hget_i]
              exact hfree_tail F.verts[i + 1] (by rw [← hget_i]; exact List.getElem_mem (by omega))
                c hfree }
      have hflast1 : IsFree φ₁ (F₁.verts[F₁.verts.length - 1]'(by
          change tailV.length - 1 < tailV.length; omega)) β := by
        have hgetL : F₁.verts[F₁.verts.length - 1]'(by
            change tailV.length - 1 < tailV.length; omega) =
            F.verts[F.verts.length - 1]'(by omega) := by
          have h1 := htail_get (tailV.length - 1) (by omega)
          simpa [F₁, htail_len, hlen] using h1
        rw [hgetL]
        exact hfree_tail _ (by rw [← hgetL]; exact List.getElem_mem (by
          change tailV.length - 1 < tailV.length; omega)) β hflast
      obtain ⟨φ₂, hlt2⟩ := ih F₁ hfx1 hflast1 htail_len
      exact ⟨φ₂, by omega⟩

/-- One Vizing augmentation step: if there is an uncolored edge in `φ`, there is a proper
partial edge coloring with strictly fewer uncolored edges. -/
lemma exists_smaller_uncolored [DecidableRel G.Adj] (φ : PartialEdgeColoring G Q)
    (hQ : G.maxDegree + 1 ≤ Q) (hpos : 0 < uncoloredCount φ) :
    ∃ φ' : PartialEdgeColoring G Q, uncoloredCount φ' < uncoloredCount φ := by
  classical
  have hex_uncol : ∃ e : G.edgeSet, φ.color e = none := by
    unfold uncoloredCount at hpos
    obtain ⟨e, he⟩ := Finset.card_pos.1 hpos
    exact ⟨e, (Finset.mem_filter.1 he).2⟩
  obtain ⟨⟨z, hz⟩, huncol_z⟩ := hex_uncol
  induction z using Sym2.ind with
  | _ x y₀ =>
    have hxy0 : G.Adj x y₀ := G.mem_edgeSet.1 hz
    have hfan_exists : ∃ k : ℕ, ∃ F : VizingFan φ x, F.verts.length = k := by
      let F0 : VizingFan φ x :=
        { verts := [y₀]
          nonempty := by simp
          nodup := List.nodup_singleton y₀
          adj := fun y hy => by simp at hy; subst hy; exact hxy0
          head_uncolored := fun _ => huncol_z
          step_free := fun i hi => by simp at hi }
      exact ⟨1, F0, rfl⟩
    have hfan_le : ∀ F : VizingFan φ x, F.verts.length ≤ N := by
      intro F
      have h1 : F.verts.toFinset.card = F.verts.length := List.toFinset_card_of_nodup F.nodup
      have h2 : F.verts.toFinset.card ≤ Fintype.card (Fin N) := Finset.card_le_univ _
      rw [Fintype.card_fin] at h2
      omega
    let ks : Finset ℕ := (Finset.range (N + 1)).filter fun k =>
      ∃ F : VizingFan φ x, F.verts.length = k
    have hks_ne : ks.Nonempty := by
      obtain ⟨k, F, hk⟩ := hfan_exists
      exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := hfan_le F; omega), F, hk⟩⟩
    let kmax := ks.max' hks_ne
    have hkmax_mem : kmax ∈ ks := Finset.max'_mem ks hks_ne
    obtain ⟨F, hFlen⟩ := (Finset.mem_filter.1 hkmax_mem).2
    have hFmax : ∀ F' : VizingFan φ x, F'.verts.length ≤ F.verts.length := by
      intro F'
      have hmem : F'.verts.length ∈ ks :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := hfan_le F'; omega), F', rfl⟩
      have hle := Finset.le_max' ks F'.verts.length hmem
      omega
    have hlen_pos : 0 < F.verts.length := List.length_pos_of_ne_nil F.nonempty
    let yk := F.verts[F.verts.length - 1]'(by omega)
    obtain ⟨α, hα_free⟩ := exists_free_color φ hQ x
    obtain ⟨β, hβ_free⟩ := exists_free_color φ hQ yk
    by_cases hβx : IsFree φ x β
    · exact decrease_of_fan_free_last F β hβx hβ_free
    · have hα_ne_β : α ≠ β := by
        intro heq; subst heq; exact hβx hα_free
      have hex_z : ∃ z : Fin N, ∃ hadj : G.Adj x z, φ.color (mkEdge hadj) = some β := by
        by_contra hnone
        apply hβx
        intro u hadj hcol
        exact hnone ⟨u, hadj, hcol⟩
      obtain ⟨z, hxz, hcol_xz⟩ := hex_z
      have hz_mem : z ∈ F.verts := by
        by_contra hz_not
        have hadj_app : ∀ y ∈ F.verts ++ [z], G.Adj x y := fun y hy => by
          rcases List.mem_append.1 hy with hy1 | hy2
          · exact F.adj y hy1
          · simp at hy2; rw [hy2]; exact hxz
        let Fext : VizingFan φ x :=
          { verts := F.verts ++ [z]
            nonempty := by simp
            nodup := by
              rw [List.nodup_append]
              refine ⟨F.nodup, List.nodup_singleton z, ?_⟩
              intro a ha b hb heq
              simp at hb
              subst hb; subst heq
              exact hz_not ha
            adj := hadj_app
            head_uncolored := fun h0 => by
              have hget : (F.verts ++ [z])[0] = F.verts[0] :=
                List.getElem_append_left hlen_pos
              have heq : mkEdge (hadj_app (F.verts ++ [z])[0] (List.getElem_mem h0)) =
                  mkEdge (F.adj F.verts[0] (List.getElem_mem hlen_pos)) := by
                apply Subtype.ext; simp [mkEdge, hget]
              rw [heq]
              exact F.head_uncolored hlen_pos
            step_free := fun i hi => by
              have hlen_app : (F.verts ++ [z]).length = F.verts.length + 1 := by simp
              by_cases hilt : i + 1 < F.verts.length
              · have hget1 : (F.verts ++ [z])[i + 1] = F.verts[i + 1] :=
                  List.getElem_append_left hilt
                have hget0 : (F.verts ++ [z])[i] = F.verts[i] :=
                  List.getElem_append_left (by omega)
                obtain ⟨c, hcol, hfr⟩ := F.step_free i hilt
                refine ⟨c, ?_, ?_⟩
                · have heq : mkEdge (hadj_app (F.verts ++ [z])[i + 1] (List.getElem_mem hi)) =
                      mkEdge (F.adj F.verts[i + 1] (List.getElem_mem hilt)) := by
                    apply Subtype.ext; simp [mkEdge, hget1]
                  rw [heq]; exact hcol
                · rw [hget0]; exact hfr
              · have hi_eq : i = F.verts.length - 1 := by omega
                have hget1 : (F.verts ++ [z])[i + 1] = z := by
                  have : i + 1 = F.verts.length := by omega
                  simp [this]
                have hget0 : (F.verts ++ [z])[i] = yk := by
                  rw [List.getElem_append_left (by omega)]
                  simp [yk, hi_eq]
                refine ⟨β, ?_, ?_⟩
                · have heq : mkEdge (hadj_app (F.verts ++ [z])[i + 1] (List.getElem_mem hi)) =
                      mkEdge hxz := by
                    apply Subtype.ext; simp [mkEdge, hget1]
                  rw [heq]; exact hcol_xz
                · rw [hget0]; exact hβ_free }
        have hle := hFmax Fext
        simp [Fext] at hle
      obtain ⟨j, hjlt, hzj⟩ := List.getElem_of_mem hz_mem
      have hj_pos : 0 < j := by
        by_contra h0j
        have hj0 : j = 0 := by omega
        subst hj0
        have heq : mkEdge hxz = mkEdge (F.adj F.verts[0] (List.getElem_mem hlen_pos)) := by
          apply Subtype.ext; simp [mkEdge, hzj]
        rw [heq, F.head_uncolored hlen_pos] at hcol_xz
        simp at hcol_xz
      have hj_lt_last : j < F.verts.length - 1 := by
        by_contra hge
        have hjeq : j = F.verts.length - 1 := by omega
        have hzy : z = yk := by
          rw [← hzj]; simp [yk, hjeq]
        have hxyk : G.Adj x yk := hzy ▸ hxz
        have hcol_xyk : φ.color (mkEdge hxyk) = some β := by
          have heq : mkEdge hxyk = mkEdge hxz := by apply Subtype.ext; simp [mkEdge, hzy]
          rwa [heq]
        exact hβ_free x hxyk.symm (by rwa [mkEdge_symm])
      have hβ_free_jm1 : IsFree φ (F.verts[j - 1]'(by omega)) β := by
        have hstep := F.step_free (j - 1) (by omega)
        obtain ⟨c, hcol, hfr⟩ := hstep
        have hidx : j - 1 + 1 = j := by omega
        have heq : mkEdge (F.adj (F.verts[j - 1 + 1]'(by omega)) (List.getElem_mem (by omega))) =
            mkEdge hxz := by
          apply Subtype.ext
          simp [mkEdge, hidx, hzj]
        rw [heq, hcol_xz] at hcol
        have hcb : c = β := Option.some.inj hcol.symm
        subst hcb
        exact hfr
      let Mβ := colorMatching φ β
      let Mα := colorMatching φ α
      have hα_none : Mα.mate x = none := (colorMatching_mate_eq_none_iff φ α x).2 hα_free
      let W := PartialMatching.altVerts Mβ Mα x hα_none
      let w := PartialMatching.altEnd Mβ Mα x hα_none
      have hxW : x ∈ W := PartialMatching.start_mem_altVerts hα_none
      have hWβ : ∀ u v, u ∈ W → Mβ.mate u = some v → v ∈ W :=
        fun _ _ hu hm => PartialMatching.mem_altVerts_of_mate₁ hα_none hu hm
      have hWα : ∀ u v, u ∈ W → Mα.mate u = some v → v ∈ W :=
        fun _ _ hu hm => PartialMatching.mem_altVerts_of_mate₂ hα_none hu hm
      let φ' := kempeSwap φ α β hα_ne_β W hWα hWβ
      have hcnt' : uncoloredCount φ' = uncoloredCount φ :=
        uncoloredCount_kempeSwap φ α β hα_ne_β W hWα hWβ
      have hβx' : IsFree φ' x β :=
        kempeSwap_isFree_inside_β φ α β hα_ne_β W hWα hWβ hxW hα_free
      have hcol_ne_αβ : ∀ (i : ℕ) (hi : i + 1 < F.verts.length), i + 1 ≠ j →
          ∀ c : Fin Q, φ.color (mkEdge (F.adj F.verts[i + 1] (List.getElem_mem hi))) = some c →
            c ≠ α ∧ c ≠ β := by
        intro i hi hnej c hcol
        refine ⟨fun h => ?_, fun h => ?_⟩
        · subst h; exact hα_free _ _ hcol
        · subst h
          have heq := proper_at_vertex φ (F.adj F.verts[i + 1] (List.getElem_mem hi)) hxz hcol hcol_xz
          rw [← hzj] at heq
          have := (List.Nodup.getElem_inj_iff F.nodup).1 heq
          omega
      by_cases hjm1_W : F.verts[j - 1]'(by omega) ∈ W
      · have hjm1_ne_x : F.verts[j - 1]'(by omega) ≠ x := by
          intro heq
          have hadj := F.adj _ (List.getElem_mem (by omega : j - 1 < F.verts.length))
          rw [heq] at hadj
          exact G.loopless.irrefl x hadj
        have hjm1_eq_w : F.verts[j - 1]'(by omega) = w := by
          have hor := PartialMatching.mem_altVerts_eq_start_or_end hα_none hjm1_W
            (Or.inl ((colorMatching_mate_eq_none_iff φ β _).2 hβ_free_jm1))
          exact hor.resolve_left hjm1_ne_x
        have hyk_notW : yk ∉ W := by
          intro hykW
          have hyk_ne_x : yk ≠ x := by
            intro heq
            have hadj := F.adj yk (List.getElem_mem (by omega))
            rw [heq] at hadj
            exact G.loopless.irrefl x hadj
          have hyk_eq_w : yk = w :=
            (PartialMatching.mem_altVerts_eq_start_or_end hα_none hykW
              (Or.inl ((colorMatching_mate_eq_none_iff φ β yk).2 hβ_free))).resolve_left hyk_ne_x
          have hsame : F.verts[j - 1]'(by omega) = F.verts[F.verts.length - 1]'(by omega) :=
            hjm1_eq_w.trans hyk_eq_w.symm
          have := (List.Nodup.getElem_inj_iff F.nodup).1 hsame
          omega
        have hβ_free_yk' : IsFree φ' yk β :=
          (kempeSwap_isFree_outside φ α β hα_ne_β W hWα hWβ hyk_notW β).2 hβ_free
        have hα_free_jm1' : IsFree φ' (F.verts[j - 1]'(by omega)) α :=
          kempeSwap_isFree_inside_α φ α β hα_ne_β W hWα hWβ hjm1_W hβ_free_jm1
        let F' : VizingFan φ' x :=
          { verts := F.verts
            nonempty := F.nonempty
            nodup := F.nodup
            adj := F.adj
            head_uncolored := fun h0 =>
              (kempeSwap_color_eq_none_iff φ α β hα_ne_β W hWα hWβ _).2 (F.head_uncolored h0)
            step_free := fun i hi => by
              by_cases hij : i + 1 = j
              · refine ⟨α, ?_, ?_⟩
                · have heq_e : mkEdge (F.adj F.verts[i + 1] (List.getElem_mem hi)) = mkEdge hxz := by
                    apply Subtype.ext; simp [mkEdge, hij, hzj]
                  rw [heq_e]
                  dsimp [φ', kempeSwap]
                  have hexW : ∃ t ∈ (mkEdge hxz : Sym2 (Fin N)), t ∈ W :=
                    ⟨x, Sym2.mem_mk_left x z, hxW⟩
                  simp only [hexW, ite_true, hcol_xz]
                  exact swapOpt_right hα_ne_β
                · have hi_eq : i = j - 1 := by omega
                  simpa [hi_eq] using hα_free_jm1'
              · obtain ⟨c, hcol, hfr⟩ := F.step_free i hi
                obtain ⟨hcα, hcβ⟩ := hcol_ne_αβ i hi hij c hcol
                exact ⟨c,
                  (kempeSwap_color_other φ α β hα_ne_β W hWα hWβ hcα hcβ).2 hcol,
                  (kempeSwap_isFree_other φ α β hα_ne_β W hWα hWβ hcα hcβ).2 hfr⟩ }
        obtain ⟨φ₂, hlt2⟩ := decrease_of_fan_free_last F' β hβx' hβ_free_yk'
        exact ⟨φ₂, by omega⟩
      · have hβ_free_jm1' : IsFree φ' (F.verts[j - 1]'(by omega)) β :=
          (kempeSwap_isFree_outside φ α β hα_ne_β W hWα hWβ hjm1_W β).2 hβ_free_jm1
        let pref := F.verts.take j
        have hpref_len : pref.length = j := by
          simp [pref, List.length_take, Nat.min_eq_left (Nat.le_of_lt hjlt)]
        have hpref_ne : pref ≠ [] := by
          intro h
          rw [h] at hpref_len
          simp at hpref_len
          omega
        have hpref_nodup : pref.Nodup := F.nodup.sublist (List.take_sublist j F.verts)
        have hpref_get : ∀ (i : ℕ) (hi : i < pref.length),
            pref[i] = F.verts[i]'(by omega) := fun i hi => List.getElem_take
        have hpref_adj : ∀ y ∈ pref, G.Adj x y :=
          fun y hy => F.adj y (List.mem_of_mem_take hy)
        let Fpref : VizingFan φ' x :=
          { verts := pref
            nonempty := hpref_ne
            nodup := hpref_nodup
            adj := hpref_adj
            head_uncolored := fun h0 => by
              have hget0 : pref[0] = F.verts[0] := hpref_get 0 h0
              have heq_e : mkEdge (hpref_adj pref[0] (List.getElem_mem h0)) =
                  mkEdge (F.adj F.verts[0] (List.getElem_mem hlen_pos)) := by
                apply Subtype.ext; simp [mkEdge, hget0]
              rw [heq_e]
              exact (kempeSwap_color_eq_none_iff φ α β hα_ne_β W hWα hWβ _).2
                (F.head_uncolored hlen_pos)
            step_free := fun i hi => by
              have hi_lt_j : i + 1 < j := by omega
              have hi_F : i + 1 < F.verts.length := by omega
              obtain ⟨c, hcol, hfr⟩ := F.step_free i hi_F
              obtain ⟨hcα, hcβ⟩ := hcol_ne_αβ i hi_F (by omega) c hcol
              have hget1 : pref[i + 1] = F.verts[i + 1] := hpref_get (i + 1) hi
              have hget0 : pref[i] = F.verts[i] := hpref_get i (by omega)
              refine ⟨c, ?_, ?_⟩
              · have heq_e : mkEdge (hpref_adj pref[i + 1] (List.getElem_mem hi)) =
                    mkEdge (F.adj F.verts[i + 1] (List.getElem_mem hi_F)) := by
                  apply Subtype.ext; simp [mkEdge, hget1]
                rw [heq_e]
                exact (kempeSwap_color_other φ α β hα_ne_β W hWα hWβ hcα hcβ).2 hcol
              · rw [hget0]
                exact (kempeSwap_isFree_other φ α β hα_ne_β W hWα hWβ hcα hcβ).2 hfr }
        have hflast' : IsFree φ' (Fpref.verts[Fpref.verts.length - 1]'(by
            change pref.length - 1 < pref.length; omega)) β := by
          have hgetL : Fpref.verts[Fpref.verts.length - 1]'(by
              change pref.length - 1 < pref.length; omega) =
              F.verts[j - 1]'(by omega) := by
            have := hpref_get (pref.length - 1) (by omega)
            simpa [Fpref, hpref_len] using this
          rw [hgetL]
          exact hβ_free_jm1'
        obtain ⟨φ₂, hlt2⟩ := decrease_of_fan_free_last Fpref β hβx' hflast'
        exact ⟨φ₂, by omega⟩

end Vizing

/-- **Vizing's Theorem** (Part (1) of `TCC4.M1Stmt`):
Every finite simple graph `G` on `Fin N` has a proper `(G.maxDegree + 1)`-edge coloring. -/
theorem vizing_edge_coloring (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    HasEdgeColoring G (G.maxDegree + 1) := by
  have hcomplete : ∀ k : ℕ, ∀ φ : PartialEdgeColoring G (G.maxDegree + 1),
      Vizing.uncoloredCount φ = k → HasEdgeColoring G (G.maxDegree + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro φ hk
      cases k with
      | zero =>
        have hall : ∀ e : G.edgeSet, (φ.color e).isSome := by
          intro e
          by_contra hnone
          have hEq : φ.color e = none := Option.not_isSome_iff_eq_none.1 hnone
          unfold Vizing.uncoloredCount at hk
          have hempty := Finset.card_eq_zero.1 hk
          have hnot := Finset.eq_empty_iff_forall_notMem.1 hempty e
          simp [hEq] at hnot
        refine ⟨fun e => (φ.color e).get (hall e), ?_⟩
        intro e₁ e₂ hne hsh heq
        dsimp only at heq
        have h1 : φ.color e₁ = some ((φ.color e₁).get (hall e₁)) := (Option.some_get _).symm
        have h2 : φ.color e₂ = some ((φ.color e₂).get (hall e₂)) := (Option.some_get _).symm
        rw [← heq] at h2
        exact φ.proper e₁ e₂ hne hsh _ h1 h2
      | succ m =>
        obtain ⟨φ', hlt⟩ := Vizing.exists_smaller_uncolored φ le_rfl (by omega)
        exact ih (Vizing.uncoloredCount φ') (by omega) φ' rfl
  let φ0 : PartialEdgeColoring G (G.maxDegree + 1) :=
    { color := fun _ => none
      proper := fun _ _ _ _ _ h => by simp at h }
  exact hcomplete (Vizing.uncoloredCount φ0) φ0 rfl

end TCC4.M1
