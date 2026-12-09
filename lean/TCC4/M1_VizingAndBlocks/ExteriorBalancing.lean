module

public import TCC4.Contracts
public import TCC4.M1_VizingAndBlocks.AlternatingPaths

@[expose] public section

/-!
# Exterior Seed Balancing (Section 2 of TCC4)

Given pairwise disjoint blocks `blockVerts : Fin numBlocks → Finset (Fin N)` and a
proper `(d + 1)`-edge coloring `φ` (omitting color `d` in Class 1), minimizes
`∑_{i, c} n(i, c)^2` over proper colorings of the exterior subgraph `Gext` to
achieve `|n(i, c₁) - n(i, c₂)| ≤ 2` for every block `i` and all old colors `c₁, c₂`,
and hence `n(i, c) ≤ |∂D_i| / d + 2` even in Class 1.
-/

namespace TCC4.M1

open scoped BigOperators
open TCC4.SpecGate

namespace ExteriorBalancing

/-- The exterior subgraph of `G` with respect to `blockVerts`: edges not internal to any single block. -/
def extGraph {N numBlocks : ℕ} (G : SimpleGraph (Fin N))
    (blockVerts : Fin numBlocks → Finset (Fin N)) : SimpleGraph (Fin N) where
  Adj u v := G.Adj u v ∧ ¬ ∃ i : Fin numBlocks, u ∈ blockVerts i ∧ v ∈ blockVerts i
  symm := ⟨fun _ _ ⟨hadj, hnot⟩ =>
    ⟨hadj.symm, fun ⟨i, hv, hu⟩ => hnot ⟨i, hu, hv⟩⟩⟩
  loopless := ⟨fun u ⟨hadj, _⟩ => G.loopless.irrefl u hadj⟩

/-- Helper: build an element of `H.edgeSet` from `H.Adj u v`. -/
def mkEdge {N : ℕ} {H : SimpleGraph (Fin N)} {u v : Fin N} (h : H.Adj u v) : H.edgeSet :=
  ⟨s(u, v), H.mem_edgeSet.2 h⟩

lemma mkEdge_symm {N : ℕ} {H : SimpleGraph (Fin N)} {u v : Fin N} (h : H.Adj u v) :
    mkEdge h.symm = mkEdge h :=
  Subtype.ext Sym2.eq_swap

lemma proper_at_vertex {N K : ℕ} {H : SimpleGraph (Fin N)} {ψ : H.edgeSet → Fin K}
    (hψ : IsProperEdgeColoring H K ψ) {x u v : Fin N}
    (hu : H.Adj x u) (hv : H.Adj x v) {c : Fin K}
    (h1 : ψ (mkEdge hu) = c) (h2 : ψ (mkEdge hv) = c) : u = v := by
  by_contra hne
  have hne_e : mkEdge hu ≠ mkEdge hv := by
    intro heq
    have hs : s(x, u) = s(x, v) := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨_, huv⟩ | ⟨_, hux⟩
    · exact hne huv
    · rw [hux] at hu; exact H.loopless.irrefl x hu
  exact hψ _ _ hne_e ⟨x, Sym2.mem_mk_left x u, Sym2.mem_mk_left x v⟩ (h1.trans h2.symm)

/-- Partial matching formed by edges of color `c` in a proper edge coloring `ψ`. -/
noncomputable def colorMatching {N K : ℕ} {H : SimpleGraph (Fin N)}
    (ψ : H.edgeSet → Fin K) (hψ : IsProperEdgeColoring H K ψ) (c : Fin K) :
    PartialMatching (Fin N) where
  mate u := by
    classical
    exact if h : ∃ v : Fin N, ∃ hadj : H.Adj u v, ψ (mkEdge hadj) = c
      then some (Classical.choose h)
      else none
  symm := by
    classical
    intro u v h
    by_cases hu : ∃ w : Fin N, ∃ hadj : H.Adj u w, ψ (mkEdge hadj) = c
    · simp only [hu, dite_true] at h
      have hv_eq : Classical.choose hu = v := Option.some.inj h
      obtain ⟨hadj, hcol⟩ := Classical.choose_spec hu
      have hadj' : H.Adj u v := hv_eq ▸ hadj
      have hcol' : ψ (mkEdge hadj') = c := by
        have heq : mkEdge hadj' = mkEdge hadj := Subtype.ext (congrArg (s(u, ·)) hv_eq.symm)
        rwa [heq]
      have hv : ∃ w : Fin N, ∃ hadj'' : H.Adj v w, ψ (mkEdge hadj'') = c :=
        ⟨u, hadj'.symm, by rwa [mkEdge_symm]⟩
      simp only [hv, dite_true]
      congr 1
      obtain ⟨hadj'', hcol''⟩ := Classical.choose_spec hv
      exact proper_at_vertex hψ hadj'' hadj'.symm hcol'' (by rwa [mkEdge_symm])
    · simp only [hu, dite_false] at h
      simp at h
  irrefl := by
    classical
    intro u h
    by_cases hu : ∃ w : Fin N, ∃ hadj : H.Adj u w, ψ (mkEdge hadj) = c
    · simp only [hu, dite_true] at h
      have hu_eq : Classical.choose hu = u := Option.some.inj h
      obtain ⟨hadj, _⟩ := Classical.choose_spec hu
      rw [hu_eq] at hadj
      exact H.loopless.irrefl u hadj
    · simp only [hu, dite_false] at h
      simp at h

lemma colorMatching_mate_eq_some_iff {N K : ℕ} {H : SimpleGraph (Fin N)}
    (ψ : H.edgeSet → Fin K) (hψ : IsProperEdgeColoring H K ψ) (c : Fin K) (u v : Fin N) :
    (colorMatching ψ hψ c).mate u = some v ↔
      ∃ hadj : H.Adj u v, ψ (mkEdge hadj) = c := by
  classical
  constructor
  · intro h
    dsimp [colorMatching] at h
    by_cases hu : ∃ w : Fin N, ∃ hadj : H.Adj u w, ψ (mkEdge hadj) = c
    · simp only [hu, dite_true] at h
      have hv_eq : Classical.choose hu = v := Option.some.inj h
      obtain ⟨hadj, hcol⟩ := Classical.choose_spec hu
      have hadj' : H.Adj u v := hv_eq ▸ hadj
      refine ⟨hadj', ?_⟩
      have heq : mkEdge hadj' = mkEdge hadj := Subtype.ext (congrArg (s(u, ·)) hv_eq.symm)
      rwa [heq]
    · simp only [hu, dite_false] at h
      simp at h
  · rintro ⟨hadj, hcol⟩
    dsimp [colorMatching]
    have hu : ∃ w : Fin N, ∃ hadj' : H.Adj u w, ψ (mkEdge hadj') = c := ⟨v, hadj, hcol⟩
    simp only [hu, dite_true]
    congr 1
    obtain ⟨hadj', hcol'⟩ := Classical.choose_spec hu
    exact proper_at_vertex hψ hadj' hadj hcol' hcol

lemma colorMatching_isSome_iff {N K : ℕ} {H : SimpleGraph (Fin N)}
    (ψ : H.edgeSet → Fin K) (hψ : IsProperEdgeColoring H K ψ) (c : Fin K) (u : Fin N) :
    ((colorMatching ψ hψ c).mate u).isSome ↔
      ∃ v : Fin N, ∃ hadj : H.Adj u v, ψ (mkEdge hadj) = c := by
  rw [Option.isSome_iff_exists]
  exact exists_congr fun v => colorMatching_mate_eq_some_iff ψ hψ c u v

/-- Number of vertices in `blockVerts i` incident to a `c`-edge in `H`. -/
noncomputable def blockColorCount {N K numBlocks : ℕ} {H : SimpleGraph (Fin N)}
    (blockVerts : Fin numBlocks → Finset (Fin N))
    (ψ : H.edgeSet → Fin K) (i : Fin numBlocks) (c : Fin K) : ℕ := by
  classical
  exact ((blockVerts i).filter fun w =>
    ∃ u : Fin N, ∃ h : H.Adj w u, ψ (mkEdge h) = c).card

/-- Sum of squares potential `∑_{i, c} n(i, c)^2`. -/
noncomputable def balancePotential {N K numBlocks : ℕ} {H : SimpleGraph (Fin N)}
    (blockVerts : Fin numBlocks → Finset (Fin N))
    (ψ : H.edgeSet → Fin K) : ℕ :=
  ∑ i : Fin numBlocks, ∑ c : Fin K, (blockColorCount blockVerts ψ i c) ^ 2

/-- Swap two colors `c₁, c₂` in `Fin K`. -/
def swapCol {K : ℕ} (c₁ c₂ c : Fin K) : Fin K :=
  if c = c₁ then c₂ else if c = c₂ then c₁ else c

lemma swapCol_injective {K : ℕ} (c₁ c₂ : Fin K) : Function.Injective (swapCol c₁ c₂) := by
  intro a b h
  unfold swapCol at h
  split_ifs at h <;> grind

/-- Swap colors `c₁` and `c₂` on all edges touching a closed vertex set `W`. -/
noncomputable def swapColorsOn {N K : ℕ} {H : SimpleGraph (Fin N)}
    (ψ : H.edgeSet → Fin K) (c₁ c₂ : Fin K) (W : Finset (Fin N)) :
    H.edgeSet → Fin K := by
  classical
  exact fun e => if ∃ u ∈ (e : Sym2 (Fin N)), u ∈ W then swapCol c₁ c₂ (ψ e) else ψ e

lemma swapColorsOn_proper {N K : ℕ} {H : SimpleGraph (Fin N)}
    (ψ : H.edgeSet → Fin K) (hψ : IsProperEdgeColoring H K ψ)
    (c₁ c₂ : Fin K) (W : Finset (Fin N))
    (hW1 : ∀ u v, u ∈ W → (colorMatching ψ hψ c₁).mate u = some v → v ∈ W)
    (hW2 : ∀ u v, u ∈ W → (colorMatching ψ hψ c₂).mate u = some v → v ∈ W) :
    IsProperEdgeColoring H K (swapColorsOn ψ c₁ c₂ W) := by
  classical
  have hmem_iff : ∀ (u v : Fin N) (hadj : H.Adj u v),
      (ψ (mkEdge hadj) = c₁ ∨ ψ (mkEdge hadj) = c₂) → (u ∈ W ↔ v ∈ W) := by
    intro u v hadj hc
    rcases hc with h1 | h2
    · constructor
      · intro hu
        exact hW1 u v hu ((colorMatching_mate_eq_some_iff ψ hψ c₁ u v).2 ⟨hadj, h1⟩)
      · intro hv
        exact hW1 v u hv
          ((colorMatching_mate_eq_some_iff ψ hψ c₁ v u).2 ⟨hadj.symm, by rwa [mkEdge_symm]⟩)
    · constructor
      · intro hu
        exact hW2 u v hu ((colorMatching_mate_eq_some_iff ψ hψ c₂ u v).2 ⟨hadj, h2⟩)
      · intro hv
        exact hW2 v u hv
          ((colorMatching_mate_eq_some_iff ψ hψ c₂ v u).2 ⟨hadj.symm, by rwa [mkEdge_symm]⟩)
  have hval_at : ∀ (e : H.edgeSet) (w : Fin N), w ∈ (e : Sym2 (Fin N)) →
      swapColorsOn ψ c₁ c₂ W e = if w ∈ W then swapCol c₁ c₂ (ψ e) else ψ e := by
    intro e w hw
    rcases e with ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ u v =>
      have huv : H.Adj u v := H.mem_edgeSet.1 hz
      change (if ∃ t ∈ s(u, v), t ∈ W then swapCol c₁ c₂ (ψ (mkEdge huv)) else ψ (mkEdge huv)) =
             (if w ∈ W then swapCol c₁ c₂ (ψ (mkEdge huv)) else ψ (mkEdge huv))
      by_cases hc : ψ (mkEdge huv) = c₁ ∨ ψ (mkEdge huv) = c₂
      · have huvW := hmem_iff u v huv hc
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
          · intro hwW; exact ⟨w, hw, hwW⟩
        rw [if_congr hiff rfl rfl]
      · push Not at hc
        have hsw : swapCol c₁ c₂ (ψ (mkEdge huv)) = ψ (mkEdge huv) := by
          simp [swapCol, hc.1, hc.2]
        rw [hsw]
        simp
  intro e₁ e₂ hne ⟨w, hw₁, hw₂⟩ heq
  rw [hval_at e₁ w hw₁, hval_at e₂ w hw₂] at heq
  by_cases hwW : w ∈ W
  · simp only [hwW, ite_true] at heq
    exact hψ e₁ e₂ hne ⟨w, hw₁, hw₂⟩ (swapCol_injective c₁ c₂ heq)
  · simp only [hwW, ite_false] at heq
    exact hψ e₁ e₂ hne ⟨w, hw₁, hw₂⟩ heq

/-- Pointwise incidence predicate after `swapColorsOn`:
at `w ∈ W`, colors `c₁` and `c₂` swap; at `w ∉ W` (or for `c ∉ {c₁, c₂}`), incidence is unchanged. -/
lemma swapColorsOn_hasColor_iff {N K : ℕ} {H : SimpleGraph (Fin N)}
    (ψ : H.edgeSet → Fin K) (hψ : IsProperEdgeColoring H K ψ)
    (c₁ c₂ : Fin K) (W : Finset (Fin N))
    (hW1 : ∀ u v, u ∈ W → (colorMatching ψ hψ c₁).mate u = some v → v ∈ W)
    (hW2 : ∀ u v, u ∈ W → (colorMatching ψ hψ c₂).mate u = some v → v ∈ W)
    (w : Fin N) (c : Fin K) :
    (∃ u : Fin N, ∃ h : H.Adj w u, swapColorsOn ψ c₁ c₂ W (mkEdge h) = c) ↔
    (∃ u : Fin N, ∃ h : H.Adj w u, ψ (mkEdge h) = (if w ∈ W then swapCol c₁ c₂ c else c)) := by
  classical
  have hmem_iff : ∀ (u v : Fin N) (hadj : H.Adj u v),
      (ψ (mkEdge hadj) = c₁ ∨ ψ (mkEdge hadj) = c₂) → (u ∈ W ↔ v ∈ W) := by
    intro u v hadj hc
    rcases hc with h1 | h2
    · constructor
      · intro hu
        exact hW1 u v hu ((colorMatching_mate_eq_some_iff ψ hψ c₁ u v).2 ⟨hadj, h1⟩)
      · intro hv
        exact hW1 v u hv
          ((colorMatching_mate_eq_some_iff ψ hψ c₁ v u).2 ⟨hadj.symm, by rwa [mkEdge_symm]⟩)
    · constructor
      · intro hu
        exact hW2 u v hu ((colorMatching_mate_eq_some_iff ψ hψ c₂ u v).2 ⟨hadj, h2⟩)
      · intro hv
        exact hW2 v u hv
          ((colorMatching_mate_eq_some_iff ψ hψ c₂ v u).2 ⟨hadj.symm, by rwa [mkEdge_symm]⟩)
  have hval : ∀ (u : Fin N) (h : H.Adj w u),
      swapColorsOn ψ c₁ c₂ W (mkEdge h) = if w ∈ W then swapCol c₁ c₂ (ψ (mkEdge h)) else ψ (mkEdge h) := by
    intro u h
    dsimp [swapColorsOn]
    by_cases hc : ψ (mkEdge h) = c₁ ∨ ψ (mkEdge h) = c₂
    · have hwW := hmem_iff w u h hc
      have hiff : (∃ t ∈ (mkEdge h : Sym2 (Fin N)), t ∈ W) ↔ w ∈ W := by
        constructor
        · rintro ⟨t, ht, htW⟩
          have htu : t = w ∨ t = u := by simpa [mkEdge, Sym2.mem_iff] using ht
          rcases htu with rfl | rfl
          · exact htW
          · exact hwW.2 htW
        · intro hw'; exact ⟨w, Sym2.mem_mk_left w u, hw'⟩
      rw [if_congr hiff rfl rfl]
    · push Not at hc
      have hsw : swapCol c₁ c₂ (ψ (mkEdge h)) = ψ (mkEdge h) := by simp [swapCol, hc.1, hc.2]
      rw [hsw]; simp
  have hinv : ∀ x : Fin K, swapCol c₁ c₂ (swapCol c₁ c₂ x) = x := by
    intro x; unfold swapCol; split_ifs <;> grind
  refine exists_congr fun u => exists_congr fun h => ?_
  rw [hval u h]
  by_cases hw : w ∈ W
  · simp only [hw, ite_true]
    constructor
    · intro hEq; rw [← hEq, hinv]
    · intro hEq; rw [hEq, hinv]
  · simp only [hw, ite_false]

/-- Helper: given disjoint finite sets `A` and `B`, build a maximum matching between `A` and `B`
using list indices `0 .. min |A| |B| - 1`. -/
noncomputable def pairDisjointLists {α : Type*} [DecidableEq α] (A B : Finset α) :
    α → Option α :=
  let LA := A.toList
  let LB := B.toList
  fun x =>
    if hxA : x ∈ LA then
      let idx := LA.idxOf x
      if h : idx < LB.length then some LB[idx] else none
    else if hxB : x ∈ LB then
      let idx := LB.idxOf x
      if h : idx < LA.length then some LA[idx] else none
    else none

lemma pairDisjointLists_spec {α : Type*} [DecidableEq α] {A B : Finset α}
    (hdisj : Disjoint A B) :
    (∀ x y, pairDisjointLists A B x = some y → pairDisjointLists A B y = some x) ∧
    (∀ x y, pairDisjointLists A B x = some y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) ∧
    (∀ x ∈ A, pairDisjointLists A B x = none → B.card < A.card) ∧
    (∀ x ∈ B, pairDisjointLists A B x = none → A.card < B.card) := by
  have hndA : A.toList.Nodup := Finset.nodup_toList A
  have hndB : B.toList.Nodup := Finset.nodup_toList B
  have hlenA : A.toList.length = A.card := Finset.length_toList A
  have hlenB : B.toList.length = B.card := Finset.length_toList B
  have hmemA : ∀ x, x ∈ A.toList ↔ x ∈ A := fun x => Finset.mem_toList
  have hmemB : ∀ x, x ∈ B.toList ↔ x ∈ B := fun x => Finset.mem_toList
  have hdisjL : ∀ x, x ∈ A.toList → x ∉ B.toList := fun x hxA hxB =>
    Finset.disjoint_left.1 hdisj ((hmemA x).1 hxA) ((hmemB x).1 hxB)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hxy
    dsimp [pairDisjointLists] at hxy ⊢
    by_cases hxA : x ∈ A.toList
    · simp only [hxA, ite_true] at hxy
      split_ifs at hxy with hlt
      · have hy_eq : B.toList[A.toList.idxOf x] = y := Option.some.inj hxy
        have hyB : y ∈ B.toList := hy_eq ▸ List.getElem_mem hlt
        have hy_notA : y ∉ A.toList := fun h => hdisjL y h hyB
        simp only [hy_notA, ite_false, hyB, ite_true]
        have hidx_y : B.toList.idxOf y = A.toList.idxOf x := by
          rw [← hy_eq]
          exact List.Nodup.idxOf_getElem hndB (A.toList.idxOf x) hlt
        have hltA : B.toList.idxOf y < A.toList.length := by
          rw [hidx_y]
          exact List.idxOf_lt_length_of_mem hxA
        rw [dite_eq_left_of_eq_true (eq_true hltA)]
        congr 1
        simp only [hidx_y, List.getElem_idxOf]
    · simp only [hxA, ite_false] at hxy
      by_cases hxB : x ∈ B.toList
      · simp only [hxB, ite_true] at hxy
        split_ifs at hxy with hlt
        · have hy_eq : A.toList[B.toList.idxOf x] = y := Option.some.inj hxy
          have hyA : y ∈ A.toList := hy_eq ▸ List.getElem_mem hlt
          simp only [hyA, ite_true]
          have hidx_y : A.toList.idxOf y = B.toList.idxOf x := by
            rw [← hy_eq]
            exact List.Nodup.idxOf_getElem hndA (B.toList.idxOf x) hlt
          have hltB : A.toList.idxOf y < B.toList.length := by
            rw [hidx_y]
            exact List.idxOf_lt_length_of_mem hxB
          rw [dite_eq_left_of_eq_true (eq_true hltB)]
          congr 1
          simp only [hidx_y, List.getElem_idxOf]
      · simp only [hxB, ite_false] at hxy
        simp at hxy
  · intro x y hxy
    dsimp [pairDisjointLists] at hxy
    by_cases hxA : x ∈ A.toList
    · simp only [hxA, ite_true] at hxy
      split_ifs at hxy with hlt
      · have hy_eq : B.toList[A.toList.idxOf x] = y := Option.some.inj hxy
        exact Or.inl ⟨(hmemA x).1 hxA, (hmemB y).1 (hy_eq ▸ List.getElem_mem hlt)⟩
    · simp only [hxA, ite_false] at hxy
      by_cases hxB : x ∈ B.toList
      · simp only [hxB, ite_true] at hxy
        split_ifs at hxy with hlt
        · have hy_eq : A.toList[B.toList.idxOf x] = y := Option.some.inj hxy
          exact Or.inr ⟨(hmemB x).1 hxB, (hmemA y).1 (hy_eq ▸ List.getElem_mem hlt)⟩
      · simp only [hxB, ite_false] at hxy
        simp at hxy
  · intro x hxA hnone
    have hxLA : x ∈ A.toList := (hmemA x).2 hxA
    dsimp [pairDisjointLists] at hnone
    simp only [hxLA, ite_true] at hnone
    have hltA : A.toList.idxOf x < A.toList.length := List.idxOf_lt_length_of_mem hxLA
    by_cases hltB : A.toList.idxOf x < B.toList.length
    · rw [dite_eq_left_of_eq_true (eq_true hltB)] at hnone; simp at hnone
    · omega
  · intro x hxB hnone
    have hxLB : x ∈ B.toList := (hmemB x).2 hxB
    have hx_notA : x ∉ A.toList := fun h => hdisjL x h hxLB
    dsimp [pairDisjointLists] at hnone
    simp only [hx_notA, ite_false, hxLB, ite_true] at hnone
    have hltB : B.toList.idxOf x < B.toList.length := List.idxOf_lt_length_of_mem hxLB
    by_cases hltA : B.toList.idxOf x < A.toList.length
    · rw [dite_eq_left_of_eq_true (eq_true hltA)] at hnone; simp at hnone
    · omega

/-- Core balancing step: if `ψ` is a proper `K`-edge coloring of `H` where some block `i₀` has
`n(i₀, c₁) ≥ n(i₀, c₂) + 3`, then there exists another proper `K`-edge coloring `ψ'` with
strictly smaller `balancePotential`. -/
theorem exists_smaller_potential {N K numBlocks : ℕ} {H : SimpleGraph (Fin N)}
    (blockVerts : Fin numBlocks → Finset (Fin N))
    (hblocks_disj : Pairwise fun i j => Disjoint (blockVerts i) (blockVerts j))
    (ψ : H.edgeSet → Fin K) (hψ : IsProperEdgeColoring H K ψ)
    {i₀ : Fin numBlocks} {c₁ c₂ : Fin K}
    (hdiff : blockColorCount blockVerts ψ i₀ c₂ + 3 ≤ blockColorCount blockVerts ψ i₀ c₁) :
    ∃ ψ' : H.edgeSet → Fin K,
      IsProperEdgeColoring H K ψ' ∧
      balancePotential blockVerts ψ' < balancePotential blockVerts ψ := by
  classical
  have hc_ne : c₁ ≠ c₂ := by
    intro h; subst h; omega
  let M₁ := colorMatching ψ hψ c₁
  let M₂ := colorMatching ψ hψ c₂
  let endsPlus : Finset (Fin N) :=
    Finset.univ.filter fun w => (M₁.mate w).isSome ∧ M₂.mate w = none
  let endsMinus : Finset (Fin N) :=
    Finset.univ.filter fun w => M₁.mate w = none ∧ (M₂.mate w).isSome
  let ends : Finset (Fin N) := endsPlus ∪ endsMinus
  have hdisj_pm : Disjoint endsPlus endsMinus := by
    rw [Finset.disjoint_left]
    intro w hp hm
    have h1 := (Finset.mem_filter.1 hp).2
    have h2 := (Finset.mem_filter.1 hm).2
    rw [h2.1] at h1
    simp at h1
  -- Express `n(i, c₁) - n(i, c₂)` via `endsPlus` and `endsMinus`
  have hcount_diff : ∀ i : Fin numBlocks,
      (blockColorCount blockVerts ψ i c₁ : ℤ) - (blockColorCount blockVerts ψ i c₂ : ℤ) =
        ((blockVerts i ∩ endsPlus).card : ℤ) - ((blockVerts i ∩ endsMinus).card : ℤ) := by
    intro i
    let both := (blockVerts i).filter fun w => (M₁.mate w).isSome ∧ (M₂.mate w).isSome
    let S1 := (blockVerts i).filter fun w => ∃ u, ∃ h : H.Adj w u, ψ (mkEdge h) = c₁
    let S2 := (blockVerts i).filter fun w => ∃ u, ∃ h : H.Adj w u, ψ (mkEdge h) = c₂
    have hS1_eq : S1 = (blockVerts i ∩ endsPlus) ∪ both := by
      ext w
      simp only [S1, both, endsPlus, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and, ← colorMatching_isSome_iff ψ hψ c₁ w]
      constructor
      · intro ⟨hw, h1⟩
        cases h2 : M₂.mate w with
        | none => exact Or.inl ⟨hw, h1, rfl⟩
        | some _ => exact Or.inr ⟨hw, h1, by simp⟩
      · rintro (⟨hw, h1, _⟩ | ⟨hw, h1, _⟩) <;> exact ⟨hw, h1⟩
    have hS2_eq : S2 = (blockVerts i ∩ endsMinus) ∪ both := by
      ext w
      simp only [S2, both, endsMinus, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and, ← colorMatching_isSome_iff ψ hψ c₂ w]
      constructor
      · intro ⟨hw, h2⟩
        cases h1 : M₁.mate w with
        | none => exact Or.inl ⟨hw, rfl, h2⟩
        | some _ => exact Or.inr ⟨hw, by simp, h2⟩
      · rintro (⟨hw, _, h2⟩ | ⟨hw, _, h2⟩) <;> exact ⟨hw, h2⟩
    have hd1 : Disjoint (blockVerts i ∩ endsPlus) both := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      have hp := (Finset.mem_filter.1 (Finset.mem_inter.1 h1).2).2
      have hb := (Finset.mem_filter.1 h2).2
      rw [hp.2] at hb; simp at hb
    have hd2 : Disjoint (blockVerts i ∩ endsMinus) both := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      have hm := (Finset.mem_filter.1 (Finset.mem_inter.1 h1).2).2
      have hb := (Finset.mem_filter.1 h2).2
      rw [hm.1] at hb; simp at hb
    have hc1 : blockColorCount blockVerts ψ i c₁ = (blockVerts i ∩ endsPlus).card + both.card := by
      change S1.card = _
      rw [hS1_eq, Finset.card_union_of_disjoint hd1]
    have hc2 : blockColorCount blockVerts ψ i c₂ = (blockVerts i ∩ endsMinus).card + both.card := by
      change S2.card = _
      rw [hS2_eq, Finset.card_union_of_disjoint hd2]
    omega
  -- Helper: endpoint mate and vertex set of the alternating `(M₁, M₂)` path from any `u ∈ ends`
  let pathEnd : Fin N → Option (Fin N) := fun u =>
    if h : M₂.mate u = none ∧ (M₁.mate u).isSome then
      some (PartialMatching.altEnd M₁ M₂ u h.1)
    else if h' : M₁.mate u = none ∧ (M₂.mate u).isSome then
      some (PartialMatching.altEnd M₂ M₁ u h'.1)
    else none
  let pathSet : Fin N → Finset (Fin N) := fun u =>
    if h : M₂.mate u = none ∧ (M₁.mate u).isSome then
      PartialMatching.altVerts M₁ M₂ u h.1
    else if h' : M₁.mate u = none ∧ (M₂.mate u).isSome then
      PartialMatching.altVerts M₂ M₁ u h'.1
    else ∅
  -- Prove `pathEnd` is a `PartialMatching` pairing `ends` to `ends`
  have hpath_symm : ∀ {u v : Fin N}, pathEnd u = some v → pathEnd v = some u := by
    intro u v huv
    dsimp only [pathEnd] at huv ⊢
    by_cases h1 : M₂.mate u = none ∧ (M₁.mate u).isSome
    · rw [dite_eq_left_of_eq_true (eq_true h1)] at huv
      have hv_eq : PartialMatching.altEnd M₁ M₂ u h1.1 = v := Option.some.inj huv
      have h1ne : M₁.mate u ≠ none := Option.isSome_iff_ne_none.1 h1.2
      have hrev := PartialMatching.altWalk_reverse (M₁ := M₁) (M₂ := M₂) h1.1
      have hend_none := PartialMatching.altEnd_mate_none (M₁ := M₁) (M₂ := M₂) h1.1
      have hend_other := PartialMatching.altEnd_other_mate_ne_none (M₁ := M₁) (M₂ := M₂) h1.1 h1ne
      set L := PartialMatching.altLen M₁ M₂ u h1.1
      rw [hv_eq] at hend_none hend_other
      by_cases hev : Even L
      · simp only [hev, ite_true] at hend_none hend_other hrev
        have hnot1 : ¬ (M₂.mate v = none ∧ (M₁.mate v).isSome) := by
          rintro ⟨h2, _⟩; exact hend_other h2
        have hv2 : M₁.mate v = none ∧ (M₂.mate v).isSome :=
          ⟨hend_none, Option.isSome_iff_ne_none.2 hend_other⟩
        rw [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_left_of_eq_true (eq_true hv2)]
        congr 1
        have hlen_v : PartialMatching.altLen M₂ M₁ v hv2.1 = L := by
          apply PartialMatching.altLen_unique
          · rw [← hv_eq, hrev.1 L le_rfl, Nat.sub_self]; rfl
          · rw [← hv_eq]; exact hrev.2
        have hwL := PartialMatching.altWalk_altLen_eq_some_altEnd (M₁ := M₂) (M₂ := M₁) hv2.1
        rw [hlen_v] at hwL
        have hwL' : PartialMatching.altWalk M₂ M₁ v L = some u := by
          rw [← hv_eq, hrev.1 L le_rfl, Nat.sub_self, PartialMatching.altWalk_zero]
        rw [hwL'] at hwL
        exact Option.some.inj hwL.symm
      · simp only [hev, ite_false] at hend_none hend_other hrev
        have hv1 : M₂.mate v = none ∧ (M₁.mate v).isSome :=
          ⟨hend_none, Option.isSome_iff_ne_none.2 hend_other⟩
        rw [dite_eq_left_of_eq_true (eq_true hv1)]
        congr 1
        have hlen_v : PartialMatching.altLen M₁ M₂ v hv1.1 = L := by
          apply PartialMatching.altLen_unique
          · rw [← hv_eq, hrev.1 L le_rfl, Nat.sub_self]; rfl
          · rw [← hv_eq]; exact hrev.2
        have hwL := PartialMatching.altWalk_altLen_eq_some_altEnd (M₁ := M₁) (M₂ := M₂) hv1.1
        rw [hlen_v] at hwL
        have hwL' : PartialMatching.altWalk M₁ M₂ v L = some u := by
          rw [← hv_eq, hrev.1 L le_rfl, Nat.sub_self, PartialMatching.altWalk_zero]
        rw [hwL'] at hwL
        exact Option.some.inj hwL.symm
    · rw [dite_eq_right_of_eq_false (eq_false h1)] at huv
      by_cases h2 : M₁.mate u = none ∧ (M₂.mate u).isSome
      · rw [dite_eq_left_of_eq_true (eq_true h2)] at huv
        have hv_eq : PartialMatching.altEnd M₂ M₁ u h2.1 = v := Option.some.inj huv
        have h2ne : M₂.mate u ≠ none := Option.isSome_iff_ne_none.1 h2.2
        have hrev := PartialMatching.altWalk_reverse (M₁ := M₂) (M₂ := M₁) h2.1
        have hend_none := PartialMatching.altEnd_mate_none (M₁ := M₂) (M₂ := M₁) h2.1
        have hend_other := PartialMatching.altEnd_other_mate_ne_none (M₁ := M₂) (M₂ := M₁) h2.1 h2ne
        set L := PartialMatching.altLen M₂ M₁ u h2.1
        rw [hv_eq] at hend_none hend_other
        by_cases hev : Even L
        · simp only [hev, ite_true] at hend_none hend_other hrev
          have hv1 : M₂.mate v = none ∧ (M₁.mate v).isSome :=
            ⟨hend_none, Option.isSome_iff_ne_none.2 hend_other⟩
          rw [dite_eq_left_of_eq_true (eq_true hv1)]
          congr 1
          have hlen_v : PartialMatching.altLen M₁ M₂ v hv1.1 = L := by
            apply PartialMatching.altLen_unique
            · rw [← hv_eq, hrev.1 L le_rfl, Nat.sub_self]; rfl
            · rw [← hv_eq]; exact hrev.2
          have hwL := PartialMatching.altWalk_altLen_eq_some_altEnd (M₁ := M₁) (M₂ := M₂) hv1.1
          rw [hlen_v] at hwL
          have hwL' : PartialMatching.altWalk M₁ M₂ v L = some u := by
            rw [← hv_eq, hrev.1 L le_rfl, Nat.sub_self, PartialMatching.altWalk_zero]
          rw [hwL'] at hwL
          exact Option.some.inj hwL.symm
        · simp only [hev, ite_false] at hend_none hend_other hrev
          have hnot1 : ¬ (M₂.mate v = none ∧ (M₁.mate v).isSome) := by
            rintro ⟨h2v, _⟩; exact hend_other h2v
          have hv2 : M₁.mate v = none ∧ (M₂.mate v).isSome :=
            ⟨hend_none, Option.isSome_iff_ne_none.2 hend_other⟩
          rw [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_left_of_eq_true (eq_true hv2)]
          congr 1
          have hlen_v : PartialMatching.altLen M₂ M₁ v hv2.1 = L := by
            apply PartialMatching.altLen_unique
            · rw [← hv_eq, hrev.1 L le_rfl, Nat.sub_self]; rfl
            · rw [← hv_eq]; exact hrev.2
          have hwL := PartialMatching.altWalk_altLen_eq_some_altEnd (M₁ := M₂) (M₂ := M₁) hv2.1
          rw [hlen_v] at hwL
          have hwL' : PartialMatching.altWalk M₂ M₁ v L = some u := by
            rw [← hv_eq, hrev.1 L le_rfl, Nat.sub_self, PartialMatching.altWalk_zero]
          rw [hwL'] at hwL
          exact Option.some.inj hwL.symm
      · rw [dite_eq_right_of_eq_false (eq_false h2)] at huv
        simp at huv
  have hpath_irrefl : ∀ u : Fin N, pathEnd u ≠ some u := by
    intro u h
    dsimp only [pathEnd] at h
    by_cases h1 : M₂.mate u = none ∧ (M₁.mate u).isSome
    · rw [dite_eq_left_of_eq_true (eq_true h1)] at h
      exact PartialMatching.altEnd_ne_start_of_mate_ne_none h1.1
        (Option.isSome_iff_ne_none.1 h1.2) (Option.some.inj h)
    · rw [dite_eq_right_of_eq_false (eq_false h1)] at h
      by_cases h2 : M₁.mate u = none ∧ (M₂.mate u).isSome
      · rw [dite_eq_left_of_eq_true (eq_true h2)] at h
        exact PartialMatching.altEnd_ne_start_of_mate_ne_none h2.1
          (Option.isSome_iff_ne_none.1 h2.2) (Option.some.inj h)
      · rw [dite_eq_right_of_eq_false (eq_false h2)] at h
        simp at h
  let Mpath : PartialMatching (Fin N) := ⟨pathEnd, hpath_symm, hpath_irrefl⟩
  have hMpath_isSome_iff : ∀ u : Fin N, (Mpath.mate u).isSome ↔ u ∈ ends := by
    intro u
    simp only [Mpath, pathEnd, ends, endsPlus, endsMinus, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases h1 : M₂.mate u = none ∧ (M₁.mate u).isSome
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      simp [h1.1, h1.2]
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      by_cases h2 : M₁.mate u = none ∧ (M₂.mate u).isSome
      · rw [dite_eq_left_of_eq_true (eq_true h2)]
        simp [h2.1, h2.2]
      · rw [dite_eq_right_of_eq_false (eq_false h2)]
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_or]
        exact ⟨fun ⟨a, b⟩ => h1 ⟨b, a⟩, h2⟩
  -- Construct `Mgroup : PartialMatching (Fin N)` pairing `blockVerts i ∩ endsPlus` with `blockVerts i ∩ endsMinus`
  let groupMate : Fin N → Option (Fin N) := fun x =>
    if h : ∃ i : Fin numBlocks, x ∈ blockVerts i then
      let i := Classical.choose h
      pairDisjointLists (blockVerts i ∩ endsPlus) (blockVerts i ∩ endsMinus) x
    else none
  have hblock_unique : ∀ {i j : Fin numBlocks} {x : Fin N},
      x ∈ blockVerts i → x ∈ blockVerts j → i = j := by
    intro i j x hi hj
    by_contra hne
    exact Finset.disjoint_left.1 (hblocks_disj hne) hi hj
  have hgroup_eq_at : ∀ (i : Fin numBlocks) (x : Fin N), x ∈ blockVerts i →
      groupMate x = pairDisjointLists (blockVerts i ∩ endsPlus) (blockVerts i ∩ endsMinus) x := by
    intro i x hx
    dsimp only [groupMate]
    have hex : ∃ j : Fin numBlocks, x ∈ blockVerts j := ⟨i, hx⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    have heq : Classical.choose hex = i := hblock_unique (Classical.choose_spec hex) hx
    rw [heq]
  have hgroup_block_disj : ∀ i : Fin numBlocks,
      Disjoint (blockVerts i ∩ endsPlus) (blockVerts i ∩ endsMinus) := by
    intro i
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact Finset.disjoint_left.1 hdisj_pm (Finset.mem_inter.1 h1).2 (Finset.mem_inter.1 h2).2
  have hgroup_spec : ∀ x y : Fin N, groupMate x = some y →
      ∃ i : Fin numBlocks, x ∈ blockVerts i ∧ y ∈ blockVerts i ∧
        ((x ∈ endsPlus ∧ y ∈ endsMinus) ∨ (x ∈ endsMinus ∧ y ∈ endsPlus)) := by
    intro x y hxy
    dsimp only [groupMate] at hxy
    by_cases hex : ∃ i : Fin numBlocks, x ∈ blockVerts i
    · rw [dite_eq_left_of_eq_true (eq_true hex)] at hxy
      let i := Classical.choose hex
      have hsp := (pairDisjointLists_spec (hgroup_block_disj i)).2.1 x y hxy
      rcases hsp with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact ⟨i, (Finset.mem_inter.1 hx).1, (Finset.mem_inter.1 hy).1,
          Or.inl ⟨(Finset.mem_inter.1 hx).2, (Finset.mem_inter.1 hy).2⟩⟩
      · exact ⟨i, (Finset.mem_inter.1 hx).1, (Finset.mem_inter.1 hy).1,
          Or.inr ⟨(Finset.mem_inter.1 hx).2, (Finset.mem_inter.1 hy).2⟩⟩
    · rw [dite_eq_right_of_eq_false (eq_false hex)] at hxy
      simp at hxy
  have hgroup_symm : ∀ {x y : Fin N}, groupMate x = some y → groupMate y = some x := by
    intro x y hxy
    obtain ⟨i, hx, hy, _⟩ := hgroup_spec x y hxy
    rw [hgroup_eq_at i x hx] at hxy
    rw [hgroup_eq_at i y hy]
    exact (pairDisjointLists_spec (hgroup_block_disj i)).1 x y hxy
  have hgroup_irrefl : ∀ x : Fin N, groupMate x ≠ some x := by
    intro x hx
    obtain ⟨_, _, _, hor⟩ := hgroup_spec x x hx
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Finset.disjoint_left.1 hdisj_pm h1 h2
    · exact Finset.disjoint_left.1 hdisj_pm h2 h1
  let Mgroup : PartialMatching (Fin N) := ⟨groupMate, hgroup_symm, hgroup_irrefl⟩
  -- Pick an unpaired `+` end `a ∈ blockVerts i₀ ∩ endsPlus`
  have hi0_diff : (blockVerts i₀ ∩ endsMinus).card + 3 ≤ (blockVerts i₀ ∩ endsPlus).card := by
    have hd := hcount_diff i₀
    omega
  have hex_a : ∃ a ∈ blockVerts i₀ ∩ endsPlus, Mgroup.mate a = none := by
    set A := blockVerts i₀ ∩ endsPlus
    set B := blockVerts i₀ ∩ endsMinus
    have hlt : B.card < A.card := by omega
    have hlenA : A.toList.length = A.card := Finset.length_toList A
    have hlenB : B.toList.length = B.card := Finset.length_toList B
    let a := A.toList[B.card]'(by omega)
    have haLA : a ∈ A.toList := List.getElem_mem (by omega)
    have haA : a ∈ A := Finset.mem_toList.1 haLA
    refine ⟨a, haA, ?_⟩
    change groupMate a = none
    rw [hgroup_eq_at i₀ a (Finset.mem_inter.1 haA).1]
    dsimp only [pairDisjointLists]
    rw [dite_eq_left_of_eq_true (eq_true haLA)]
    have hidx : A.toList.idxOf a = B.card :=
      List.Nodup.idxOf_getElem (Finset.nodup_toList A) B.card (by omega)
    have hnot : ¬ (A.toList.idxOf a < B.toList.length) := by omega
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
  obtain ⟨a, ha_mem, ha_unpaired⟩ := hex_a
  have ha_block : a ∈ blockVerts i₀ := (Finset.mem_inter.1 ha_mem).1
  have ha_plus : a ∈ endsPlus := (Finset.mem_inter.1 ha_mem).2
  have ha_ends : a ∈ ends := Finset.mem_union_left _ ha_plus
  -- Trace the maximal `(Mpath, Mgroup)` alternating chain `C` starting at `a`
  let Lc := PartialMatching.altLen Mpath Mgroup a ha_unpaired
  let b := PartialMatching.altEnd Mpath Mgroup a ha_unpaired
  let C := PartialMatching.altVerts Mpath Mgroup a ha_unpaired
  -- Every vertex in `C` belongs to `ends`
  have hC_sub_ends : ∀ x ∈ C, x ∈ ends := by
    intro x hx
    rcases (PartialMatching.mem_altVerts_iff ha_unpaired).1 hx with ⟨k, _, hwk⟩
    induction k generalizing x with
    | zero =>
      have hxu : x = a := Option.some.inj hwk.symm
      exact hxu ▸ ha_ends
    | succ k ih =>
      obtain ⟨y, hy⟩ := PartialMatching.altWalk_exists_of_le hwk (Nat.le_succ k)
      rw [PartialMatching.altWalk_succ_of_some hy] at hwk
      by_cases hev : Even k
      · simp only [hev, ite_true] at hwk
        have hsym := Mpath.symm hwk
        exact (hMpath_isSome_iff x).1 (by simp [hsym])
      · simp only [hev, ite_false] at hwk
        obtain ⟨_, _, _, hor⟩ := hgroup_spec y x hwk
        rcases hor with ⟨_, hxM⟩ | ⟨_, hxP⟩
        · exact Finset.mem_union_right _ hxM
        · exact Finset.mem_union_left _ hxP
  -- Therefore `b ∈ ends`, so `Mpath.mate b ≠ none`, hence `Odd Lc` and `Mgroup.mate b = none`
  have hb_ends : b ∈ ends := hC_sub_ends b (PartialMatching.end_mem_altVerts ha_unpaired)
  have hb_path_ne : Mpath.mate b ≠ none :=
    Option.isSome_iff_ne_none.1 ((hMpath_isSome_iff b).2 hb_ends)
  have hLc_odd : ¬ Even Lc := by
    intro hev
    have hnone := PartialMatching.altEnd_mate_none (M₁ := Mpath) (M₂ := Mgroup) ha_unpaired
    change (if Even Lc then Mpath.mate b else Mgroup.mate b) = none at hnone
    simp only [hev, ite_true] at hnone
    exact hb_path_ne hnone
  have hb_unpaired : Mgroup.mate b = none := by
    have hnone := PartialMatching.altEnd_mate_none (M₁ := Mpath) (M₂ := Mgroup) ha_unpaired
    change (if Even Lc then Mpath.mate b else Mgroup.mate b) = none at hnone
    simp only [hLc_odd, ite_false] at hnone
    exact hnone
  have ha_path_ne : Mpath.mate a ≠ none :=
    Option.isSome_iff_ne_none.1 ((hMpath_isSome_iff a).2 ha_ends)
  have hb_ne_a : b ≠ a :=
    PartialMatching.altEnd_ne_start_of_mate_ne_none ha_unpaired ha_path_ne
  -- Build `W := C.biUnion pathSet` and show `W` is closed under `M₁, M₂` and `W ∩ ends = C`
  let W : Finset (Fin N) := C.biUnion pathSet
  have hpathSet_closed : ∀ u : Fin N,
      (∀ x y, x ∈ pathSet u → M₁.mate x = some y → y ∈ pathSet u) ∧
      (∀ x y, x ∈ pathSet u → M₂.mate x = some y → y ∈ pathSet u) := by
    intro u
    dsimp only [pathSet]
    by_cases h1 : M₂.mate u = none ∧ (M₁.mate u).isSome
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      exact ⟨fun _ _ hx hm => PartialMatching.mem_altVerts_of_mate₁ h1.1 hx hm,
             fun _ _ hx hm => PartialMatching.mem_altVerts_of_mate₂ h1.1 hx hm⟩
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      by_cases h2 : M₁.mate u = none ∧ (M₂.mate u).isSome
      · rw [dite_eq_left_of_eq_true (eq_true h2)]
        exact ⟨fun _ _ hx hm => PartialMatching.mem_altVerts_of_mate₂ h2.1 hx hm,
               fun _ _ hx hm => PartialMatching.mem_altVerts_of_mate₁ h2.1 hx hm⟩
      · rw [dite_eq_right_of_eq_false (eq_false h2)]
        exact ⟨fun _ _ hx _ => absurd hx (Finset.notMem_empty _),
               fun _ _ hx _ => absurd hx (Finset.notMem_empty _)⟩
  have hW1 : ∀ x y, x ∈ W → M₁.mate x = some y → y ∈ W := by
    intro x y hx hm
    rcases Finset.mem_biUnion.1 hx with ⟨u, huC, hxu⟩
    exact Finset.mem_biUnion.2 ⟨u, huC, (hpathSet_closed u).1 x y hxu hm⟩
  have hW2 : ∀ x y, x ∈ W → M₂.mate x = some y → y ∈ W := by
    intro x y hx hm
    rcases Finset.mem_biUnion.1 hx with ⟨u, huC, hxu⟩
    exact Finset.mem_biUnion.2 ⟨u, huC, (hpathSet_closed u).2 x y hxu hm⟩
  have hW_inter_ends : W ∩ ends = C := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_inter.1 hx with ⟨hxW, hxE⟩
      rcases Finset.mem_biUnion.1 hxW with ⟨u, huC, hxu⟩
      have hmiss : M₁.mate x = none ∨ M₂.mate x = none := by
        rcases Finset.mem_union.1 hxE with hp | hm
        · exact Or.inr (Finset.mem_filter.1 hp).2.2
        · exact Or.inl (Finset.mem_filter.1 hm).2.1
      dsimp only [pathSet] at hxu
      by_cases h1 : M₂.mate u = none ∧ (M₁.mate u).isSome
      · rw [dite_eq_left_of_eq_true (eq_true h1)] at hxu
        rcases PartialMatching.mem_altVerts_eq_start_or_end h1.1 hxu hmiss with rfl | rfl
        · exact huC
        · have hm : Mpath.mate u = some (PartialMatching.altEnd M₁ M₂ u h1.1) := by
            dsimp only [Mpath, pathEnd]
            rw [dite_eq_left_of_eq_true (eq_true h1)]
          exact PartialMatching.mem_altVerts_of_mate₁ ha_unpaired huC hm
      · rw [dite_eq_right_of_eq_false (eq_false h1)] at hxu
        by_cases h2 : M₁.mate u = none ∧ (M₂.mate u).isSome
        · rw [dite_eq_left_of_eq_true (eq_true h2)] at hxu
          rcases PartialMatching.mem_altVerts_eq_start_or_end h2.1 hxu hmiss.symm with rfl | rfl
          · exact huC
          · have hm : Mpath.mate u = some (PartialMatching.altEnd M₂ M₁ u h2.1) := by
              dsimp only [Mpath, pathEnd]
              rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
            exact PartialMatching.mem_altVerts_of_mate₁ ha_unpaired huC hm
        · rw [dite_eq_right_of_eq_false (eq_false h2)] at hxu
          exact absurd hxu (Finset.notMem_empty _)
    · intro hxC
      have hxE : x ∈ ends := hC_sub_ends x hxC
      refine Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨x, hxC, ?_⟩, hxE⟩
      dsimp only [pathSet]
      rcases Finset.mem_union.1 hxE with hp | hm
      · have h1 : M₂.mate x = none ∧ (M₁.mate x).isSome :=
          ⟨(Finset.mem_filter.1 hp).2.2, (Finset.mem_filter.1 hp).2.1⟩
        rw [dite_eq_left_of_eq_true (eq_true h1)]
        exact PartialMatching.start_mem_altVerts h1.1
      · have h2 : M₁.mate x = none ∧ (M₂.mate x).isSome := (Finset.mem_filter.1 hm).2
        have hnot1 : ¬ (M₂.mate x = none ∧ (M₁.mate x).isSome) := by
          rintro ⟨_, h1s⟩; rw [h2.1] at h1s; simp at h1s
        rw [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_left_of_eq_true (eq_true h2)]
        exact PartialMatching.start_mem_altVerts h2.1
  -- Swap `c₁ ↔ c₂` on `W`
  let ψ' := swapColorsOn ψ c₁ c₂ W
  have hψ' : IsProperEdgeColoring H K ψ' := swapColorsOn_proper ψ hψ c₁ c₂ W hW1 hW2
  -- Compute `blockColorCount` change for every block `i`
  let signIn : Fin numBlocks → Fin N → ℤ := fun i x =>
    if x ∈ blockVerts i then (if x ∈ endsPlus then 1 else if x ∈ endsMinus then -1 else 0) else 0
  have hsum_C_eq : ∀ i : Fin numBlocks,
      ∑ x ∈ C, signIn i x = signIn i a + signIn i b := by
    intro i
    -- Express `C` as `range (Lc + 1)` via `altVert`
    have hLc_eq : ∃ r : ℕ, Lc = 2 * r + 1 := by
      rcases Nat.even_or_odd Lc with he | ⟨r, hr⟩
      · exact absurd he hLc_odd
      · exact ⟨r, hr⟩
    obtain ⟨r, hr⟩ := hLc_eq
    let v : ℕ → Fin N := fun k =>
      if hk : k ≤ Lc then PartialMatching.altVert Mpath Mgroup a ha_unpaired k hk else a
    have hv_inj : ∀ k₁ ≤ Lc, ∀ k₂ ≤ Lc, v k₁ = v k₂ → k₁ = k₂ := by
      intro k₁ hk₁ k₂ hk₂ heq
      dsimp only [v] at heq
      rw [dite_eq_left_of_eq_true (eq_true hk₁), dite_eq_left_of_eq_true (eq_true hk₂)] at heq
      have h1 := PartialMatching.altWalk_eq_some_altVert (M₁ := Mpath) ha_unpaired hk₁
      have h2 := PartialMatching.altWalk_eq_some_altVert (M₁ := Mpath) ha_unpaired hk₂
      rw [heq] at h1
      exact PartialMatching.altWalk_injective ha_unpaired h1 h2
    have hC_img : C = (Finset.range (Lc + 1)).image v := by
      ext x
      rw [PartialMatching.mem_altVerts_iff ha_unpaired, Finset.mem_image]
      constructor
      · rintro ⟨k, hkle, hwk⟩
        refine ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hkle), ?_⟩
        dsimp only [v]
        rw [dite_eq_left_of_eq_true (eq_true hkle)]
        have hv' := PartialMatching.altWalk_eq_some_altVert (M₁ := Mpath) ha_unpaired hkle
        rw [hwk] at hv'
        exact Option.some.inj hv'.symm
      · rintro ⟨k, hk, rfl⟩
        have hkle : k ≤ Lc := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        refine ⟨k, hkle, ?_⟩
        dsimp only [v]
        rw [dite_eq_left_of_eq_true (eq_true hkle)]
        exact PartialMatching.altWalk_eq_some_altVert (M₁ := Mpath) ha_unpaired hkle
    have hsum_range : ∑ x ∈ C, signIn i x = ∑ k ∈ Finset.range (Lc + 1), signIn i (v k) := by
      rw [hC_img, Finset.sum_image]
      intro k₁ hk₁ k₂ hk₂ heq
      exact hv_inj k₁ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk₁))
        k₂ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk₂)) heq
    -- Every `Mgroup`-pair `(v (2t + 1), v (2t + 2))` cancels to `0` in `signIn i`!
    have hpair_zero : ∀ t < r, signIn i (v (2 * t + 1)) + signIn i (v (2 * t + 2)) = 0 := by
      intro t ht
      have hk1 : 2 * t + 1 ≤ Lc := by omega
      have hk2 : 2 * t + 2 ≤ Lc := by omega
      have hw1 : PartialMatching.altWalk Mpath Mgroup a (2 * t + 1) = some (v (2 * t + 1)) := by
        dsimp only [v]; rw [dite_eq_left_of_eq_true (eq_true hk1)]
        exact PartialMatching.altWalk_eq_some_altVert (M₁ := Mpath) ha_unpaired hk1
      have hw2 : PartialMatching.altWalk Mpath Mgroup a (2 * t + 2) = some (v (2 * t + 2)) := by
        dsimp only [v]; rw [dite_eq_left_of_eq_true (eq_true hk2)]
        exact PartialMatching.altWalk_eq_some_altVert (M₁ := Mpath) ha_unpaired hk2
      have hodd : ¬ Even (2 * t + 1) := by rintro ⟨m, hm⟩; omega
      have hgm : groupMate (v (2 * t + 1)) = some (v (2 * t + 2)) := by
        have hstep := PartialMatching.altWalk_succ_of_some hw1
        rw [hw2] at hstep
        simpa [hodd, Mgroup] using hstep.symm
      obtain ⟨j, h1j, h2j, hor⟩ := hgroup_spec _ _ hgm
      by_cases hij : i = j
      · subst hij
        rcases hor with ⟨hp, hm⟩ | ⟨hm, hp⟩
        · have hnotP : v (2 * t + 2) ∉ endsPlus := Finset.disjoint_right.1 hdisj_pm hm
          simp [signIn, h1j, h2j, hp, hm, hnotP]
        · have hnotP : v (2 * t + 1) ∉ endsPlus := Finset.disjoint_right.1 hdisj_pm hm
          simp [signIn, h1j, h2j, hp, hm, hnotP]
      · have h1not : v (2 * t + 1) ∉ blockVerts i := Finset.disjoint_right.1 (hblocks_disj hij) h1j
        have h2not : v (2 * t + 2) ∉ blockVerts i := Finset.disjoint_right.1 (hblocks_disj hij) h2j
        simp [signIn, h1not, h2not]
    have hv0 : v 0 = a := by
      dsimp only [v]
      rw [dite_eq_left_of_eq_true (eq_true (Nat.zero_le Lc))]
      have h0 := PartialMatching.altWalk_eq_some_altVert (M₁ := Mpath) ha_unpaired (Nat.zero_le Lc)
      rw [PartialMatching.altWalk_zero] at h0
      exact Option.some.inj h0.symm
    have hvL : v Lc = b := by
      dsimp only [v]
      rw [dite_eq_left_of_eq_true (eq_true le_rfl)]
      rfl
    -- Telescope `∑ k ∈ range (2*r + 2), f k = f 0 + f (2*r + 1) + ∑ t ∈ range r, (f (2*t+1) + f (2*t+2))`
    have htele : ∀ m : ℕ, (∀ t < m, signIn i (v (2 * t + 1)) + signIn i (v (2 * t + 2)) = 0) →
        ∑ k ∈ Finset.range (2 * m + 2), signIn i (v k) =
          signIn i (v 0) + signIn i (v (2 * m + 1)) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp [Finset.sum_range_succ]
      | succ m ih =>
        intro hm
        have h1 : 2 * (m + 1) + 2 = (2 * m + 2) + 2 := by omega
        rw [h1, Finset.sum_range_succ, Finset.sum_range_succ,
          ih (fun t ht => hm t (by omega))]
        have hpair := hm m (Nat.lt_succ_self m)
        have ha1 : 2 * m + 2 = 2 * m + 1 + 1 := by omega
        have ha2 : 2 * (m + 1) + 1 = 2 * m + 2 + 1 := by omega
        rw [ha2]
        linarith
    rw [hsum_range, hr, htele r hpair_zero, hv0, ← hr, hvL]
  -- Now relate `blockColorCount blockVerts ψ' i c` to `blockColorCount blockVerts ψ i c`!
  have hcount_other : ∀ (i : Fin numBlocks) (c : Fin K), c ≠ c₁ → c ≠ c₂ →
      blockColorCount blockVerts ψ' i c = blockColorCount blockVerts ψ i c := by
    intro i c h1 h2
    unfold blockColorCount
    congr 1
    ext w
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    rw [swapColorsOn_hasColor_iff ψ hψ c₁ c₂ W hW1 hW2 w c]
    have hsw : swapCol c₁ c₂ c = c := by simp [swapCol, h1, h2]
    simp [hsw]
  have hcount_12 : ∀ i : Fin numBlocks,
      let δ := ∑ x ∈ C, signIn i x
      (blockColorCount blockVerts ψ' i c₁ : ℤ) = (blockColorCount blockVerts ψ i c₁ : ℤ) - δ ∧
      (blockColorCount blockVerts ψ' i c₂ : ℤ) = (blockColorCount blockVerts ψ i c₂ : ℤ) + δ := by
    intro i
    let δ := ∑ x ∈ C, signIn i x
    -- Compare vertex-by-vertex indicator sums over `blockVerts i`
    have hind_sum : ∀ (ψ₀ : H.edgeSet → Fin K) (c : Fin K),
        (blockColorCount blockVerts ψ₀ i c : ℤ) =
          ∑ w ∈ blockVerts i, if (∃ u, ∃ h : H.Adj w u, ψ₀ (mkEdge h) = c) then (1 : ℤ) else 0 := by
      intro ψ₀ c
      unfold blockColorCount
      rw [Finset.sum_boole]
    have hδ_eq : δ = ∑ w ∈ blockVerts i, if w ∈ C then signIn i w else 0 := by
      dsimp only [δ]
      have h1 : ∑ x ∈ C, signIn i x = ∑ x ∈ C ∩ blockVerts i, signIn i x := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun x hx hnot => ?_
        have hxNot : x ∉ blockVerts i := fun h => hnot (Finset.mem_inter.2 ⟨hx, h⟩)
        simp [signIn, hxNot]
      have h2 : (∑ w ∈ blockVerts i, if w ∈ C then signIn i w else 0) =
          ∑ w ∈ blockVerts i ∩ C, signIn i w := by
        rw [← Finset.sum_filter]
        congr 1
      rw [h1, h2, Finset.inter_comm]
    have hdiff_c1 :
        (blockColorCount blockVerts ψ' i c₁ : ℤ) - (blockColorCount blockVerts ψ i c₁ : ℤ) = -δ := by
      rw [hind_sum ψ' c₁, hind_sum ψ c₁, hδ_eq, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [if_congr (swapColorsOn_hasColor_iff ψ hψ c₁ c₂ W hW1 hW2 w c₁) rfl rfl]
      by_cases hwW : w ∈ W
      · simp only [hwW, ite_true, swapCol, ite_true]
        rw [if_congr (colorMatching_isSome_iff ψ hψ c₂ w).symm rfl rfl,
            if_congr (colorMatching_isSome_iff ψ hψ c₁ w).symm rfl rfl]
        cases hm1 : M₁.mate w <;> cases hm2 : M₂.mate w
        · have hwC : w ∉ C := by
            intro h; have := hC_sub_ends w h
            simp [ends, endsPlus, endsMinus, hm1, hm2] at this
          simp [hwC]
        · have hwM : w ∈ endsMinus := by simp [endsMinus, hm1, hm2]
          have hwC : w ∈ C := by rw [← hW_inter_ends]; exact Finset.mem_inter.2 ⟨hwW, Finset.mem_union_right _ hwM⟩
          have hw_notP : w ∉ endsPlus := Finset.disjoint_right.1 hdisj_pm hwM
          simp [hwC, signIn, hw, hwM, hw_notP]
        · have hwP : w ∈ endsPlus := by simp [endsPlus, hm1, hm2]
          have hwC : w ∈ C := by rw [← hW_inter_ends]; exact Finset.mem_inter.2 ⟨hwW, Finset.mem_union_left _ hwP⟩
          simp [hwC, signIn, hw, hwP]
        · have hwC : w ∉ C := by
            intro h; have := hC_sub_ends w h
            simp [ends, endsPlus, endsMinus, hm1, hm2] at this
          simp [hwC]
      · have hwC : w ∉ C := by
          intro h; rw [← hW_inter_ends] at h; exact hwW (Finset.mem_inter.1 h).1
        simp [hwW, hwC]
    have hdiff_c2 :
        (blockColorCount blockVerts ψ' i c₂ : ℤ) - (blockColorCount blockVerts ψ i c₂ : ℤ) = δ := by
      rw [hind_sum ψ' c₂, hind_sum ψ c₂, hδ_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [if_congr (swapColorsOn_hasColor_iff ψ hψ c₁ c₂ W hW1 hW2 w c₂) rfl rfl]
      by_cases hwW : w ∈ W
      · simp only [hwW, ite_true, swapCol, hc_ne.symm, ite_false, ite_true]
        rw [if_congr (colorMatching_isSome_iff ψ hψ c₁ w).symm rfl rfl,
            if_congr (colorMatching_isSome_iff ψ hψ c₂ w).symm rfl rfl]
        cases hm1 : M₁.mate w <;> cases hm2 : M₂.mate w
        · have hwC : w ∉ C := by
            intro h; have := hC_sub_ends w h
            simp [ends, endsPlus, endsMinus, hm1, hm2] at this
          simp [hwC]
        · have hwM : w ∈ endsMinus := by simp [endsMinus, hm1, hm2]
          have hwC : w ∈ C := by rw [← hW_inter_ends]; exact Finset.mem_inter.2 ⟨hwW, Finset.mem_union_right _ hwM⟩
          have hw_notP : w ∉ endsPlus := Finset.disjoint_right.1 hdisj_pm hwM
          simp [hwC, signIn, hw, hwM, hw_notP]
        · have hwP : w ∈ endsPlus := by simp [endsPlus, hm1, hm2]
          have hwC : w ∈ C := by rw [← hW_inter_ends]; exact Finset.mem_inter.2 ⟨hwW, Finset.mem_union_left _ hwP⟩
          simp [hwC, signIn, hw, hwP]
        · have hwC : w ∉ C := by
            intro h; have := hC_sub_ends w h
            simp [ends, endsPlus, endsMinus, hm1, hm2] at this
          simp [hwC]
      · have hwC : w ∉ C := by
          intro h; rw [← hW_inter_ends] at h; exact hwW (Finset.mem_inter.1 h).1
        simp [hwW, hwC]
    exact ⟨by omega, by omega⟩
  -- Compare `balancePotential` block-by-block!
  have hblock_pot_diff : ∀ i : Fin numBlocks,
      (∑ c : Fin K, ((blockColorCount blockVerts ψ' i c : ℤ) ^ 2)) -
      (∑ c : Fin K, ((blockColorCount blockVerts ψ i c : ℤ) ^ 2)) =
        2 * (signIn i a + signIn i b) *
          ((signIn i a + signIn i b) -
            ((blockColorCount blockVerts ψ i c₁ : ℤ) - (blockColorCount blockVerts ψ i c₂ : ℤ))) := by
    intro i
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∑ c : Fin K,
        (((blockColorCount blockVerts ψ' i c : ℤ) ^ 2) - ((blockColorCount blockVerts ψ i c : ℤ) ^ 2)) =
        (((blockColorCount blockVerts ψ' i c₁ : ℤ) ^ 2) - ((blockColorCount blockVerts ψ i c₁ : ℤ) ^ 2)) +
        (((blockColorCount blockVerts ψ' i c₂ : ℤ) ^ 2) - ((blockColorCount blockVerts ψ i c₂ : ℤ) ^ 2)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₁)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hc_ne.symm, Finset.mem_univ c₂⟩)]
      have hrest : ∑ c ∈ (Finset.univ.erase c₁).erase c₂,
          (((blockColorCount blockVerts ψ' i c : ℤ) ^ 2) - ((blockColorCount blockVerts ψ i c : ℤ) ^ 2)) = 0 := by
        refine Finset.sum_eq_zero fun c hc => ?_
        have h2 : c ≠ c₂ := (Finset.mem_erase.1 hc).1
        have h1 : c ≠ c₁ := (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).1
        rw [hcount_other i c h1 h2, sub_self]
      rw [hrest, add_zero]
    rw [hsplit]
    obtain ⟨h1', h2'⟩ := hcount_12 i
    rw [hsum_C_eq i] at h1' h2'
    rw [h1', h2']
    ring
  -- Check that block `i₀` strictly decreases and every other block `i ≠ i₀` is non-increasing!
  have hi0_neg :
      (∑ c : Fin K, ((blockColorCount blockVerts ψ' i₀ c : ℤ) ^ 2)) <
      (∑ c : Fin K, ((blockColorCount blockVerts ψ i₀ c : ℤ) ^ 2)) := by
    have hpot := hblock_pot_diff i₀
    have ha_sign : signIn i₀ a = 1 := by simp [signIn, ha_block, ha_plus]
    have hb_sign : signIn i₀ b = 1 ∨ signIn i₀ b = 0 := by
      by_cases hb0 : b ∈ blockVerts i₀
      · left
        have hbP : b ∈ endsPlus := by
          rcases Finset.mem_union.1 hb_ends with hp | hm
          · exact hp
          · exfalso
            have hb_unp : pairDisjointLists (blockVerts i₀ ∩ endsPlus) (blockVerts i₀ ∩ endsMinus) b = none := by
              rw [← hgroup_eq_at i₀ b hb0]; exact hb_unpaired
            have hlt := (pairDisjointLists_spec (hgroup_block_disj i₀)).2.2.2 b
              (Finset.mem_inter.2 ⟨hb0, hm⟩) hb_unp
            omega
        simp [signIn, hb0, hbP]
      · right; simp [signIn, hb0]
    rcases hb_sign with h1 | h0
    · rw [ha_sign, h1] at hpot; omega
    · rw [ha_sign, h0] at hpot; omega
  have hother_le : ∀ i : Fin numBlocks, i ≠ i₀ →
      (∑ c : Fin K, ((blockColorCount blockVerts ψ' i c : ℤ) ^ 2)) ≤
      (∑ c : Fin K, ((blockColorCount blockVerts ψ i c : ℤ) ^ 2)) := by
    intro i hne
    have hpot := hblock_pot_diff i
    have ha_not : a ∉ blockVerts i := Finset.disjoint_right.1 (hblocks_disj hne) ha_block
    have ha_sign : signIn i a = 0 := by simp [signIn, ha_not]
    rw [ha_sign, zero_add] at hpot
    by_cases hbi : b ∈ blockVerts i
    · have hb_unp : pairDisjointLists (blockVerts i ∩ endsPlus) (blockVerts i ∩ endsMinus) b = none := by
        rw [← hgroup_eq_at i b hbi]; exact hb_unpaired
      rcases Finset.mem_union.1 hb_ends with hp | hm
      · have hb_sign : signIn i b = 1 := by simp [signIn, hbi, hp]
        have hlt := (pairDisjointLists_spec (hgroup_block_disj i)).2.2.1 b
          (Finset.mem_inter.2 ⟨hbi, hp⟩) hb_unp
        have hd := hcount_diff i
        rw [hb_sign] at hpot
        omega
      · have hnotP : b ∉ endsPlus := Finset.disjoint_right.1 hdisj_pm hm
        have hb_sign : signIn i b = -1 := by simp [signIn, hbi, hm, hnotP]
        have hlt := (pairDisjointLists_spec (hgroup_block_disj i)).2.2.2 b
          (Finset.mem_inter.2 ⟨hbi, hm⟩) hb_unp
        have hd := hcount_diff i
        rw [hb_sign] at hpot
        omega
    · have hb_sign : signIn i b = 0 := by simp [signIn, hbi]
      rw [hb_sign] at hpot
      omega
  refine ⟨ψ', hψ', ?_⟩
  have hlt_int : (balancePotential blockVerts ψ' : ℤ) < (balancePotential blockVerts ψ : ℤ) := by
    unfold balancePotential
    push_cast
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, hi0_neg⟩
    by_cases hi : i = i₀
    · subst hi; exact le_of_lt hi0_neg
    · exact hother_le i hi
  exact_mod_cast hlt_int

end ExteriorBalancing

/-- **Balanced Exterior Edge Coloring** (Section 2):
Discards internal block colors and re-balances exterior colors so every color occurs on at most
`|∂D_i| / d + 2` cut edges of each block `D_i`, preserving Class 1 (`c < d`). -/
theorem exists_balanced_exterior_coloring
    {N d numBlocks : ℕ} (hd : 0 < d)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (blockVerts : Fin numBlocks → Finset (Fin N))
    (hblocks_disj : Pairwise fun i j => Disjoint (blockVerts i) (blockVerts j))
    (isClass1 : Prop)
    (φ : G.edgeSet → Fin (d + 1))
    (hφ : IsProperEdgeColoring G (d + 1) φ)
    (hC1 : isClass1 → ∀ e : G.edgeSet, (φ e).1 < d) :
    ∃ φ_ext : G.edgeSet → Option (Fin (d + 1)),
      (∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
        (∃ w : Fin N, w ∈ (e₁ : Sym2 (Fin N)) ∧ w ∈ (e₂ : Sym2 (Fin N))) →
        ∀ c : Fin (d + 1), φ_ext e₁ = some c → φ_ext e₂ ≠ some c) ∧
      (∀ e : G.edgeSet,
        (φ_ext e).isNone ↔ ∃ i : Fin numBlocks, ∀ u ∈ (e : Sym2 (Fin N)), u ∈ blockVerts i) ∧
      (isClass1 → ∀ e c, φ_ext e = some c → c.1 < d) ∧
      (∀ (i : Fin numBlocks) (c : Fin (d + 1)),
        ((G.edgeFinset.filter fun e =>
          (∃ u ∈ e, u ∈ blockVerts i) ∧
          (∃ v ∈ e, v ∉ blockVerts i) ∧
          ∃ h : e ∈ G.edgeSet, φ_ext ⟨e, h⟩ = some c).card : ℝ) ≤
        ((G.edgeFinset.filter fun e =>
          (∃ u ∈ e, u ∈ blockVerts i) ∧ (∃ v ∈ e, v ∉ blockVerts i)).card : ℝ) / (d : ℝ) + 2) := by
  classical
  let H := ExteriorBalancing.extGraph G blockVerts
  let K : ℕ := if isClass1 then d else d + 1
  have hK_ge_d : d ≤ K := by dsimp [K]; split_ifs <;> omega
  have hK_le : K ≤ d + 1 := by dsimp [K]; split_ifs <;> omega
  have hH_sub : ∀ e : H.edgeSet, (e : Sym2 (Fin N)) ∈ G.edgeSet := by
    intro ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ u v => exact G.mem_edgeSet.2 (H.mem_edgeSet.1 hz).1
  -- Initial proper `K`-edge coloring of `H` obtained by restricting `φ`
  have hex_init : ∃ m : ℕ, ∃ ψ : H.edgeSet → Fin K,
      IsProperEdgeColoring H K ψ ∧ ExteriorBalancing.balancePotential blockVerts ψ = m := by
    let ψ₀ : H.edgeSet → Fin K := fun e =>
      if h : isClass1 then
        ⟨(φ ⟨e.1, hH_sub e⟩).1, by
          have hlt := hC1 h ⟨e.1, hH_sub e⟩
          dsimp [K]; simp [h, hlt]⟩
      else
        ⟨(φ ⟨e.1, hH_sub e⟩).1, by
          have hlt := (φ ⟨e.1, hH_sub e⟩).2
          dsimp [K]; simp [h, hlt]⟩
    have hψ₀ : IsProperEdgeColoring H K ψ₀ := by
      intro e₁ e₂ hne hsh heq
      have hneG : (⟨e₁.1, hH_sub e₁⟩ : G.edgeSet) ≠ ⟨e₂.1, hH_sub e₂⟩ :=
        fun h => hne (Subtype.ext (by simpa using congrArg Subtype.val h))
      have hval : (φ ⟨e₁.1, hH_sub e₁⟩).1 = (φ ⟨e₂.1, hH_sub e₂⟩).1 := by
        have hv := congrArg Fin.val heq
        dsimp only [ψ₀] at hv
        split_ifs at hv <;> exact hv
      exact hφ _ _ hneG hsh (Fin.ext hval)
    exact ⟨ExteriorBalancing.balancePotential blockVerts ψ₀, ψ₀, hψ₀, rfl⟩
  -- Minimize `balancePotential` via `Nat.find`
  let mMin := Nat.find hex_init
  obtain ⟨ψ, hψ, hpot_min⟩ := Nat.find_spec hex_init
  have hmin : ∀ ψ' : H.edgeSet → Fin K, IsProperEdgeColoring H K ψ' →
      ExteriorBalancing.balancePotential blockVerts ψ ≤
        ExteriorBalancing.balancePotential blockVerts ψ' := by
    intro ψ' hψ'
    rw [hpot_min]
    exact Nat.find_min' hex_init ⟨ψ', hψ', rfl⟩
  -- Hence every block has color range `≤ 2`
  have hrange : ∀ (i : Fin numBlocks) (c₁ c₂ : Fin K),
      ExteriorBalancing.blockColorCount blockVerts ψ i c₁ ≤
        ExteriorBalancing.blockColorCount blockVerts ψ i c₂ + 2 := by
    intro i c₁ c₂
    by_contra hgt
    have hge : ExteriorBalancing.blockColorCount blockVerts ψ i c₂ + 3 ≤
        ExteriorBalancing.blockColorCount blockVerts ψ i c₁ := by omega
    obtain ⟨ψ', hψ', hlt⟩ := ExteriorBalancing.exists_smaller_potential blockVerts hblocks_disj ψ hψ hge
    have hle := hmin ψ' hψ'
    omega
  -- Lift `ψ` to `φ_ext : G.edgeSet → Option (Fin (d + 1))`
  let φ_ext : G.edgeSet → Option (Fin (d + 1)) := fun e =>
    if h : (e : Sym2 (Fin N)) ∈ H.edgeSet then
      some (Fin.castLE hK_le (ψ ⟨e.1, h⟩))
    else none
  -- Helper: `e ∈ H.edgeSet ↔ ¬ ∃ i, ∀ u ∈ e, u ∈ blockVerts i` for `e ∈ G.edgeSet`
  have hmem_H_iff : ∀ e : G.edgeSet,
      (e : Sym2 (Fin N)) ∈ H.edgeSet ↔ ¬ ∃ i : Fin numBlocks, ∀ u ∈ (e : Sym2 (Fin N)), u ∈ blockVerts i := by
    intro ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.1 hz
      change (G.Adj u v ∧ ¬ ∃ i, u ∈ blockVerts i ∧ v ∈ blockVerts i) ↔
        ¬ ∃ i, ∀ w ∈ s(u, v), w ∈ blockVerts i
      constructor
      · rintro ⟨_, hnot⟩ ⟨i, hall⟩
        exact hnot ⟨i, hall u (Sym2.mem_mk_left u v), hall v (Sym2.mem_mk_right u v)⟩
      · intro hnot
        refine ⟨huv, fun ⟨i, hu, hv⟩ => hnot ⟨i, fun w hw => ?_⟩⟩
        rcases (by simpa [Sym2.mem_iff] using hw : w = u ∨ w = v) with rfl | rfl
        · exact hu
        · exact hv
  refine ⟨φ_ext, ?_, ?_, ?_, ?_⟩
  · -- Properness of `φ_ext`
    intro e₁ e₂ hne hsh c h1 h2
    dsimp only [φ_ext] at h1 h2
    by_cases he1 : (e₁ : Sym2 (Fin N)) ∈ H.edgeSet
    · by_cases he2 : (e₂ : Sym2 (Fin N)) ∈ H.edgeSet
      · rw [dite_eq_left_of_eq_true (eq_true he1)] at h1
        rw [dite_eq_left_of_eq_true (eq_true he2)] at h2
        have h1' := Option.some.inj h1
        have h2' := Option.some.inj h2
        have hneH : (⟨e₁.1, he1⟩ : H.edgeSet) ≠ ⟨e₂.1, he2⟩ :=
          fun h => hne (Subtype.ext (by simpa using congrArg Subtype.val h))
        exact hψ _ _ hneH hsh (Fin.castLE_injective hK_le (h1'.trans h2'.symm))
      · rw [dite_eq_right_of_eq_false (eq_false he2)] at h2; simp at h2
    · rw [dite_eq_right_of_eq_false (eq_false he1)] at h1; simp at h1
  · -- Exact domain `hφ_ext_dom`
    intro e
    dsimp only [φ_ext]
    by_cases he : (e : Sym2 (Fin N)) ∈ H.edgeSet
    · rw [dite_eq_left_of_eq_true (eq_true he)]
      simp [(hmem_H_iff e).1 he]
    · rw [dite_eq_right_of_eq_false (eq_false he)]
      have hnot := (hmem_H_iff e).not.1 he
      push Not at hnot
      simp [hnot]
  · -- Class 1 preservation
    intro hClass e c hcol
    dsimp only [φ_ext] at hcol
    by_cases he : (e : Sym2 (Fin N)) ∈ H.edgeSet
    · rw [dite_eq_left_of_eq_true (eq_true he)] at hcol
      have hEq := Option.some.inj hcol
      rw [← hEq, Fin.val_castLE]
      have hKeq : K = d := by simp [K, hClass]
      exact hKeq ▸ (ψ ⟨e.1, he⟩).2
    · rw [dite_eq_right_of_eq_false (eq_false he)] at hcol; simp at hcol
  · -- Color-cut balance bound `≤ |∂D_i| / d + 2`
    intro i c
    -- First relate the cut-edge filter for color `c` to `blockColorCount`
    let cutAll := G.edgeFinset.filter fun e =>
      (∃ u ∈ e, u ∈ blockVerts i) ∧ (∃ v ∈ e, v ∉ blockVerts i)
    let cutCol := G.edgeFinset.filter fun e =>
      (∃ u ∈ e, u ∈ blockVerts i) ∧ (∃ v ∈ e, v ∉ blockVerts i) ∧
      ∃ h : e ∈ G.edgeSet, φ_ext ⟨e, h⟩ = some c
    change (cutCol.card : ℝ) ≤ (cutAll.card : ℝ) / (d : ℝ) + 2
    -- Every cut edge is in `H.edgeSet`!
    have hcut_in_H : ∀ e ∈ cutAll, e ∈ H.edgeSet := by
      intro e he
      have h1 := Finset.mem_filter.1 he
      have heG : e ∈ G.edgeSet := G.mem_edgeFinset.1 h1.1
      refine (hmem_H_iff ⟨e, heG⟩).2 ?_
      rintro ⟨j, hall⟩
      rcases h1.2 with ⟨⟨u, hu, huB⟩, ⟨v, hv, hvNot⟩⟩
      have hj : j = i := by
        by_contra hne
        exact Finset.disjoint_left.1 (hblocks_disj hne) (hall u hu) huB
      subst hj
      exact hvNot (hall v hv)
    -- For any `c₀ : Fin K`, `blockColorCount blockVerts ψ i c₀` equals the number of cut edges of color `c₀`
    have hcount_eq_cut : ∀ c₀ : Fin K,
        ExteriorBalancing.blockColorCount blockVerts ψ i c₀ =
        (cutAll.filter fun e => ∃ h : e ∈ H.edgeSet, ψ ⟨e, h⟩ = c₀).card := by
      intro c₀
      unfold ExteriorBalancing.blockColorCount
      refine Finset.card_bij
        (fun w hw =>
          have h := (Finset.mem_filter.1 hw).2
          s(w, Classical.choose h)) ?_ ?_ ?_
      · intro w hw
        obtain ⟨hwB, hex⟩ := Finset.mem_filter.1 hw
        obtain ⟨hadj, hcol⟩ := Classical.choose_spec hex
        set u := Classical.choose hex
        have hu_notB : u ∉ blockVerts i := fun huB => hadj.2 ⟨i, hwB, huB⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨G.mem_edgeFinset.2 hadj.1,
          ⟨w, Sym2.mem_mk_left w u, hwB⟩, ⟨u, Sym2.mem_mk_right w u, hu_notB⟩⟩,
          H.mem_edgeSet.2 hadj, hcol⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        obtain ⟨hw1B, hex1⟩ := Finset.mem_filter.1 hw₁
        obtain ⟨hw2B, hex2⟩ := Finset.mem_filter.1 hw₂
        obtain ⟨hadj1, _⟩ := Classical.choose_spec hex1
        obtain ⟨hadj2, _⟩ := Classical.choose_spec hex2
        have hu1_notB : Classical.choose hex1 ∉ blockVerts i := fun h => hadj1.2 ⟨i, hw1B, h⟩
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h12, _⟩ | ⟨h12, h21⟩
        · exact h12
        · exfalso; rw [h21] at hu1_notB; exact hu1_notB hw2B
      · intro e he
        obtain ⟨heCut, heH, hcol⟩ := Finset.mem_filter.1 he
        obtain ⟨_, ⟨w, hw_e, hwB⟩, ⟨v, hv_e, hvNot⟩⟩ := Finset.mem_filter.1 heCut
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : H.Adj x y := H.mem_edgeSet.1 heH
          have hwor : w = x ∨ w = y := by simpa [Sym2.mem_iff] using hw_e
          have hpair : ∃ u, ∃ hadj : H.Adj w u, s(w, u) = s(x, y) ∧ ψ (ExteriorBalancing.mkEdge hadj) = c₀ := by
            rcases hwor with rfl | rfl
            · exact ⟨y, hxy, rfl, hcol⟩
            · exact ⟨x, hxy.symm, Sym2.eq_swap, by rwa [ExteriorBalancing.mkEdge_symm]⟩
          obtain ⟨u, hadj, hsym, hcol'⟩ := hpair
          have hw_mem : w ∈ (blockVerts i).filter (fun w => ∃ u, ∃ h : H.Adj w u, ψ (ExteriorBalancing.mkEdge h) = c₀) :=
            Finset.mem_filter.2 ⟨hwB, u, hadj, hcol'⟩
          refine ⟨w, hw_mem, ?_⟩
          have hex := (Finset.mem_filter.1 hw_mem).2
          obtain ⟨hadj_ch, hcol_ch⟩ := Classical.choose_spec hex
          have hu_eq : Classical.choose hex = u :=
            ExteriorBalancing.proper_at_vertex hψ hadj_ch hadj hcol_ch hcol'
          dsimp only
          rw [hu_eq, hsym]
    -- Sum of `blockColorCount` over all `c₀ : Fin K` equals `cutAll.card`!
    have hsum_cut : ∑ c₀ : Fin K, ExteriorBalancing.blockColorCount blockVerts ψ i c₀ = cutAll.card := by
      calc
        ∑ c₀ : Fin K, ExteriorBalancing.blockColorCount blockVerts ψ i c₀
          = ∑ c₀ : Fin K, (cutAll.filter fun e => ∃ h : e ∈ H.edgeSet, ψ ⟨e, h⟩ = c₀).card :=
              Finset.sum_congr rfl fun c₀ _ => hcount_eq_cut c₀
        _ = (Finset.univ.biUnion fun c₀ : Fin K =>
              cutAll.filter fun e => ∃ h : e ∈ H.edgeSet, ψ ⟨e, h⟩ = c₀).card := by
              symm
              refine Finset.card_biUnion fun c₁ _ c₂ _ hne => ?_
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro e h1 h2
              obtain ⟨_, hH1, hc1⟩ := Finset.mem_filter.1 h1
              obtain ⟨_, hH2, hc2⟩ := Finset.mem_filter.1 h2
              exact hne (hc1.symm.trans hc2)
        _ = cutAll.card := by
              congr 1
              ext e
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
              constructor
              · rintro ⟨_, he, _, _⟩; exact he
              · intro he
                have heH := hcut_in_H e he
                exact ⟨ψ ⟨e, heH⟩, he, heH, rfl⟩
    -- Now check whether `c.1 < K`
    by_cases hcK : c.1 < K
    · let cK : Fin K := ⟨c.1, hcK⟩
      have hcutCol_eq : cutCol.card = ExteriorBalancing.blockColorCount blockVerts ψ i cK := by
        rw [hcount_eq_cut cK]
        congr 1
        ext e
        simp only [cutCol, cutAll, Finset.mem_filter]
        constructor
        · rintro ⟨heG, hu, hv, heG', hcol⟩
          have heCut : e ∈ cutAll := Finset.mem_filter.2 ⟨heG, hu, hv⟩
          have heH : e ∈ H.edgeSet := hcut_in_H e heCut
          refine ⟨⟨heG, hu, hv⟩, heH, ?_⟩
          dsimp only [φ_ext] at hcol
          rw [dite_eq_left_of_eq_true (eq_true heH)] at hcol
          have hEq := Option.some.inj hcol
          exact Fin.ext (by simpa [cK] using congrArg Fin.val hEq)
        · rintro ⟨⟨heG, hu, hv⟩, heH, hcol⟩
          have heG' : e ∈ G.edgeSet := G.mem_edgeFinset.1 heG
          refine ⟨heG, hu, hv, heG', ?_⟩
          dsimp only [φ_ext]
          rw [dite_eq_left_of_eq_true (eq_true heH)]
          congr 1
          exact Fin.ext (by simpa [cK] using congrArg Fin.val hcol)
      have hnat_bound : K * cutCol.card ≤ cutAll.card + 2 * K := by
        rw [hcutCol_eq, ← hsum_cut]
        calc
          K * ExteriorBalancing.blockColorCount blockVerts ψ i cK
            = ∑ _c' : Fin K, ExteriorBalancing.blockColorCount blockVerts ψ i cK := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ ∑ c' : Fin K, (ExteriorBalancing.blockColorCount blockVerts ψ i c' + 2) :=
                Finset.sum_le_sum fun c' _ => hrange i cK c'
          _ = (∑ c' : Fin K, ExteriorBalancing.blockColorCount blockVerts ψ i c') + 2 * K := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  smul_eq_mul, mul_comm]
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (by omega)
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
      have hreal_bound : (K : ℝ) * (cutCol.card : ℝ) ≤ (cutAll.card : ℝ) + 2 * (K : ℝ) := by
        exact_mod_cast hnat_bound
      have hdiv_K : (cutCol.card : ℝ) ≤ (cutAll.card : ℝ) / (K : ℝ) + 2 := by
        rw [← sub_le_iff_le_add, le_div_iff₀ hK_pos]
        linarith
      have hdiv_le : (cutAll.card : ℝ) / (K : ℝ) ≤ (cutAll.card : ℝ) / (d : ℝ) := by
        have hKd : (d : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge_d
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd_pos hKd
      linarith
    · -- `c.1 ≥ K`: `cutCol` is empty (color `d` is unused in Class 1)!
      have hempty : cutCol = ∅ := by
        ext e
        simp only [cutCol, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨heG, hu, hv, heG', hcol⟩
        have heCut : e ∈ cutAll := Finset.mem_filter.2 ⟨heG, hu, hv⟩
        have heH : e ∈ H.edgeSet := hcut_in_H e heCut
        dsimp only [φ_ext] at hcol
        rw [dite_eq_left_of_eq_true (eq_true heH)] at hcol
        have hEq := Option.some.inj hcol
        have hlt : c.1 < K := by
          have hv' := congrArg Fin.val hEq
          simp only [Fin.val_castLE] at hv'
          rw [← hv']
          exact (ψ ⟨e, heH⟩).2
        exact hcK hlt
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      have hnonneg : (0 : ℝ) ≤ (cutAll.card : ℝ) / (d : ℝ) := by positivity
      linarith

end TCC4.M1
