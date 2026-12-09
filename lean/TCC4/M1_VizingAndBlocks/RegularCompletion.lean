module

public import TCC4.Contracts

@[expose] public section

/-!
# Regular Completion by Doubling (Part (2) of `TCC4.M1Stmt`)

Embeds any finite simple graph `(G, φ)` with `G.maxDegree = d > 0` and proper
edge coloring `φ : G.edgeSet → Fin q₀` (`q₀ ≤ q`, `d + 1 ≤ q`) as an induced
subgraph of a `d`-regular graph `(G*, φ*)` such that:
- every vertex of `G*` has the exact same `neighborhoodEdgeCount` as some vertex of `G`;
- Class 1 (`∀ e, (φ e).1 < d`) is preserved.
-/

namespace TCC4.M1

open TCC4.SpecGate

namespace RegularCompletion

/-- Left copy embedding `Fin N ↪ Fin (N + N)`. -/
def inlN {N : ℕ} : Fin N ↪ Fin (N + N) where
  toFun v := ⟨v.1, by omega⟩
  inj' := fun u v h => Fin.ext (by simpa using congrArg Fin.val h)

/-- Right copy embedding `Fin N ↪ Fin (N + N)`. -/
def inrN {N : ℕ} : Fin N ↪ Fin (N + N) where
  toFun v := ⟨v.1 + N, by omega⟩
  inj' := fun u v h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

/-- Projection `Fin (N + N) → Fin N` identifying each copy with its source vertex. -/
def projN {N : ℕ} (x : Fin (N + N)) : Fin N :=
  if h : x.1 < N then ⟨x.1, h⟩ else ⟨x.1 - N, by omega⟩

/-- Copy indicator (`true` for left copy `x < N`, `false` for right copy `x ≥ N`). -/
def isLeft {N : ℕ} (x : Fin (N + N)) : Bool :=
  decide (x.1 < N)

/-- Put vertex `v` in copy `b`. -/
def mkCopy {N : ℕ} (b : Bool) (v : Fin N) : Fin (N + N) :=
  if b then inlN v else inrN v

lemma projN_inlN {N : ℕ} (v : Fin N) : projN (inlN v) = v := by
  apply Fin.ext
  change (if h : v.1 < N then (⟨v.1, h⟩ : Fin N) else ⟨v.1 - N, by omega⟩).1 = v.1
  simp [v.2]

lemma projN_inrN {N : ℕ} (v : Fin N) : projN (inrN v) = v := by
  apply Fin.ext
  have hnot : ¬ (v.1 + N < N) := by omega
  change (if h : v.1 + N < N then (⟨v.1 + N, h⟩ : Fin N) else ⟨v.1 + N - N, by omega⟩).1 = v.1
  simp [hnot]

lemma isLeft_inlN {N : ℕ} (v : Fin N) : isLeft (inlN v) = true := by
  change decide (v.1 < N) = true
  simp [v.2]

lemma isLeft_inrN {N : ℕ} (v : Fin N) : isLeft (inrN v) = false := by
  have hnot : ¬ (v.1 + N < N) := by omega
  change decide (v.1 + N < N) = false
  simp [hnot]

lemma projN_mkCopy {N : ℕ} (b : Bool) (v : Fin N) : projN (mkCopy b v) = v := by
  cases b <;> simp [mkCopy, projN_inlN, projN_inrN]

lemma isLeft_mkCopy {N : ℕ} (b : Bool) (v : Fin N) : isLeft (mkCopy b v) = b := by
  cases b <;> simp [mkCopy, isLeft_inlN, isLeft_inrN]

lemma mkCopy_eq {N : ℕ} (x : Fin (N + N)) : mkCopy (isLeft x) (projN x) = x := by
  apply Fin.ext
  by_cases h : x.1 < N
  · have hl : isLeft x = true := by simp [isLeft, h]
    have hp : (projN x).1 = x.1 := by simp [projN, h]
    rw [hl]
    change (projN x).1 = x.1
    exact hp
  · have hl : isLeft x = false := by simp [isLeft, h]
    have hp : (projN x).1 = x.1 - N := by simp [projN, h]
    rw [hl]
    change (projN x).1 + N = x.1
    omega

lemma eq_of_isLeft_eq_projN_eq {N : ℕ} {x y : Fin (N + N)}
    (hb : isLeft x = isLeft y) (hp : projN x = projN y) : x = y := by
  rw [← mkCopy_eq x, ← mkCopy_eq y, hb, hp]

/-- One doubling step graph on `Fin (N + N)`: two disjoint copies of `G`, plus cross-edges
joining copies of each vertex with degree `< d`. -/
def doubleGraph {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (d : ℕ) :
    SimpleGraph (Fin (N + N)) where
  Adj x y :=
    (isLeft x = isLeft y ∧ G.Adj (projN x) (projN y)) ∨
    (isLeft x ≠ isLeft y ∧ projN x = projN y ∧ G.degree (projN x) < d)
  symm := ⟨fun x y h => by
    rcases h with ⟨hb, hadj⟩ | ⟨hb, hp, hd⟩
    · exact Or.inl ⟨hb.symm, hadj.symm⟩
    · exact Or.inr ⟨hb.symm, hp.symm, hp ▸ hd⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨_, hadj⟩ | ⟨hb, _, _⟩
    · exact G.loopless.irrefl _ hadj
    · exact hb rfl⟩

instance instDecidableRelDoubleGraph {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (d : ℕ) : DecidableRel (doubleGraph G d).Adj := by
  intro x y
  unfold doubleGraph
  dsimp only
  infer_instance

/-- Every vertex `v` of degree `< d` has a color in `Fin d` not appearing on any edge incident to `v`. -/
lemma exists_missing_color_lt_d {N d q : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (φ : G.edgeSet → Fin q) (v : Fin N) (hv : G.degree v < d) :
    ∃ c : Fin d, ∀ (u : Fin N) (h : G.Adj v u), (φ ⟨s(v, u), G.mem_edgeSet.2 h⟩).1 ≠ c.1 := by
  classical
  let used : Finset (Fin d) :=
    (G.neighborFinset v).attach.biUnion fun u =>
      let col := φ ⟨s(v, u.1), G.mem_edgeSet.2 ((G.mem_neighborFinset v u.1).1 u.2)⟩
      if hc : col.1 < d then {⟨col.1, hc⟩} else ∅
  have hcard : used.card ≤ G.degree v := by
    have h1 : used.card ≤ ∑ u ∈ (G.neighborFinset v).attach,
        (let col := φ ⟨s(v, u.1), G.mem_edgeSet.2 ((G.mem_neighborFinset v u.1).1 u.2)⟩
         if hc : col.1 < d then ({⟨col.1, hc⟩} : Finset (Fin d)) else ∅).card :=
      Finset.card_biUnion_le
    have h2 : (∑ u ∈ (G.neighborFinset v).attach,
        (let col := φ ⟨s(v, u.1), G.mem_edgeSet.2 ((G.mem_neighborFinset v u.1).1 u.2)⟩
         if hc : col.1 < d then ({⟨col.1, hc⟩} : Finset (Fin d)) else ∅).card) ≤
        ∑ _u ∈ (G.neighborFinset v).attach, 1 := by
      refine Finset.sum_le_sum fun u _ => ?_
      dsimp only
      split_ifs <;> simp
    have h3 : (∑ _u ∈ (G.neighborFinset v).attach, 1) = G.degree v := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_attach,
        G.card_neighborFinset_eq_degree]
    exact le_trans h1 (le_trans h2 (le_of_eq h3))
  have hlt : used.card < (Finset.univ : Finset (Fin d)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨c, fun u h heq => hc_not ?_⟩
  refine Finset.mem_biUnion.2 ⟨⟨u, (G.mem_neighborFinset v u).2 h⟩, Finset.mem_attach _ _, ?_⟩
  dsimp only
  have hlt_c : (φ ⟨s(v, u), G.mem_edgeSet.2 h⟩).1 < d := heq ▸ c.2
  simp only [hlt_c, dite_true, Finset.mem_singleton]
  exact Fin.ext heq.symm

/-- Chosen missing color `< d` for a vertex of degree `< d`. -/
noncomputable def missingColor {N d q : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (φ : G.edgeSet → Fin q) (v : Fin N) (hv : G.degree v < d) : Fin d :=
  Classical.choose (exists_missing_color_lt_d G φ v hv)

lemma missingColor_spec {N d q : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (φ : G.edgeSet → Fin q) (v : Fin N) (hv : G.degree v < d)
    (u : Fin N) (h : G.Adj v u) :
    (φ ⟨s(v, u), G.mem_edgeSet.2 h⟩).1 ≠ (missingColor G φ v hv).1 :=
  Classical.choose_spec (exists_missing_color_lt_d G φ v hv) u h

lemma missingColor_congr {N d q : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (φ : G.edgeSet → Fin q) {u v : Fin N} (h : u = v)
    (hu : G.degree u < d) (hv : G.degree v < d) :
    missingColor G φ u hu = missingColor G φ v hv := by
  subst h; rfl

/-- Symmetric raw color function on pairs of vertices of `doubleGraph G d`. -/
noncomputable def doubleColorRaw {N d q : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (φ : G.edgeSet → Fin q) (hq : d + 1 ≤ q) (x y : Fin (N + N)) : Fin q :=
  if h1 : isLeft x = isLeft y ∧ G.Adj (projN x) (projN y) then
    φ ⟨s(projN x, projN y), G.mem_edgeSet.2 h1.2⟩
  else if h2 : projN x = projN y ∧ G.degree (projN x) < d then
    Fin.castLE (by omega : d ≤ q) (missingColor G φ (projN x) h2.2)
  else
    ⟨0, by omega⟩

lemma doubleColorRaw_symm {N d q : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (φ : G.edgeSet → Fin q) (hq : d + 1 ≤ q) (x y : Fin (N + N)) :
    doubleColorRaw G φ hq x y = doubleColorRaw G φ hq y x := by
  unfold doubleColorRaw
  by_cases h1 : isLeft x = isLeft y ∧ G.Adj (projN x) (projN y)
  · have h1' : isLeft y = isLeft x ∧ G.Adj (projN y) (projN x) := ⟨h1.1.symm, h1.2.symm⟩
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h1')]
    congr 1
    exact Subtype.ext Sym2.eq_swap
  · have h1' : ¬ (isLeft y = isLeft x ∧ G.Adj (projN y) (projN x)) :=
      fun h => h1 ⟨h.1.symm, h.2.symm⟩
    rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h1')]
    by_cases h2 : projN x = projN y ∧ G.degree (projN x) < d
    · have h2' : projN y = projN x ∧ G.degree (projN y) < d := ⟨h2.1.symm, h2.1 ▸ h2.2⟩
      rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h2')]
      congr 1
      exact missingColor_congr G φ h2.1 h2.2 h2'.2
    · have h2' : ¬ (projN y = projN x ∧ G.degree (projN y) < d) :=
        fun h => h2 ⟨h.1.symm, h.1 ▸ h.2⟩
      rw [dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h2')]

/-- Edge coloring of `doubleGraph G d`. -/
noncomputable def doubleColor {N d q : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (φ : G.edgeSet → Fin q) (hq : d + 1 ≤ q) :
    (doubleGraph G d).edgeSet → Fin q :=
  fun e => Sym2.lift ⟨doubleColorRaw G φ hq, doubleColorRaw_symm G φ hq⟩ e.1

lemma doubleColor_mk {N d q : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (φ : G.edgeSet → Fin q) (hq : d + 1 ≤ q) {x y : Fin (N + N)}
    (h : (doubleGraph G d).Adj x y) :
    doubleColor G φ hq ⟨s(x, y), (doubleGraph G d).mem_edgeSet.2 h⟩ =
      doubleColorRaw G φ hq x y := rfl

lemma doubleColor_proper {N d q : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (φ : G.edgeSet → Fin q) (hq : d + 1 ≤ q) (hφ : IsProperEdgeColoring G q φ) :
    IsProperEdgeColoring (doubleGraph G d) q (doubleColor G φ hq) := by
  intro e₁ e₂ hne ⟨w, hw₁, hw₂⟩ heq
  rcases e₁ with ⟨z₁, hz₁⟩
  rcases e₂ with ⟨z₂, hz₂⟩
  induction z₁ using Sym2.ind with
  | _ x₁ y₁ =>
    induction z₂ using Sym2.ind with
    | _ x₂ y₂ =>
      -- Orient both edges so `w` is the left endpoint
      have horient : ∀ (a b : Fin (N + N)) (h : (doubleGraph G d).Adj a b),
          w ∈ s(a, b) → ∃ u : Fin (N + N), ∃ hu : (doubleGraph G d).Adj w u,
            (⟨s(a, b), (doubleGraph G d).mem_edgeSet.2 h⟩ : (doubleGraph G d).edgeSet) =
              ⟨s(w, u), (doubleGraph G d).mem_edgeSet.2 hu⟩ := by
        intro a b h hw
        have hor : w = a ∨ w = b := by simpa [Sym2.mem_iff] using hw
        rcases hor with rfl | rfl
        · exact ⟨b, h, rfl⟩
        · exact ⟨a, h.symm, Subtype.ext Sym2.eq_swap⟩
      obtain ⟨u₁, hu₁, he1⟩ := horient x₁ y₁ ((doubleGraph G d).mem_edgeSet.1 hz₁) hw₁
      obtain ⟨u₂, hu₂, he2⟩ := horient x₂ y₂ ((doubleGraph G d).mem_edgeSet.1 hz₂) hw₂
      rw [he1, he2] at hne heq
      have hu_ne : u₁ ≠ u₂ := fun h => hne (by subst h; rfl)
      rw [doubleColor_mk G φ hq hu₁, doubleColor_mk G φ hq hu₂] at heq
      unfold doubleColorRaw at heq
      rcases hu₁ with ⟨hb1, hadj1⟩ | ⟨hb1, hp1, hdeg1⟩ <;>
      rcases hu₂ with ⟨hb2, hadj2⟩ | ⟨hb2, hp2, hdeg2⟩
      · -- Both are copy edges
        have hc1 : isLeft w = isLeft u₁ ∧ G.Adj (projN w) (projN u₁) := ⟨hb1, hadj1⟩
        have hc2 : isLeft w = isLeft u₂ ∧ G.Adj (projN w) (projN u₂) := ⟨hb2, hadj2⟩
        rw [dite_eq_left_of_eq_true (eq_true hc1), dite_eq_left_of_eq_true (eq_true hc2)] at heq
        have hpu_ne : projN u₁ ≠ projN u₂ := fun hp =>
          hu_ne (eq_of_isLeft_eq_projN_eq (hb1.symm.trans hb2) hp)
        have hne_G : (⟨s(projN w, projN u₁), G.mem_edgeSet.2 hadj1⟩ : G.edgeSet) ≠
            ⟨s(projN w, projN u₂), G.mem_edgeSet.2 hadj2⟩ := by
          intro hs
          have hsym : s(projN w, projN u₁) = s(projN w, projN u₂) := congrArg Subtype.val hs
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨_, h12⟩ | ⟨_, h21⟩
          · exact hpu_ne h12
          · rw [h21] at hadj1; exact G.loopless.irrefl _ hadj1
        exact hφ _ _ hne_G
          ⟨projN w, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩ heq
      · -- `u₁` copy edge, `u₂` cross edge
        have hc1 : isLeft w = isLeft u₁ ∧ G.Adj (projN w) (projN u₁) := ⟨hb1, hadj1⟩
        have hnot2 : ¬ (isLeft w = isLeft u₂ ∧ G.Adj (projN w) (projN u₂)) := fun h => hb2 h.1
        have hc2' : projN w = projN u₂ ∧ G.degree (projN w) < d := ⟨hp2, hdeg2⟩
        rw [dite_eq_left_of_eq_true (eq_true hc1), dite_eq_right_of_eq_false (eq_false hnot2),
            dite_eq_left_of_eq_true (eq_true hc2')] at heq
        have hval := congrArg Fin.val heq
        simp only [Fin.val_castLE] at hval
        exact missingColor_spec G φ (projN w) hdeg2 (projN u₁) hadj1 hval
      · -- `u₁` cross edge, `u₂` copy edge
        have hnot1 : ¬ (isLeft w = isLeft u₁ ∧ G.Adj (projN w) (projN u₁)) := fun h => hb1 h.1
        have hc1' : projN w = projN u₁ ∧ G.degree (projN w) < d := ⟨hp1, hdeg1⟩
        have hc2 : isLeft w = isLeft u₂ ∧ G.Adj (projN w) (projN u₂) := ⟨hb2, hadj2⟩
        rw [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_left_of_eq_true (eq_true hc1'),
            dite_eq_left_of_eq_true (eq_true hc2)] at heq
        have hval := congrArg Fin.val heq
        simp only [Fin.val_castLE] at hval
        exact missingColor_spec G φ (projN w) hdeg1 (projN u₂) hadj2 hval.symm
      · -- Both are cross edges: impossible since `u₁ ≠ u₂`
        have hb12 : isLeft u₁ = isLeft u₂ := by
          have aux : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide
          exact aux (isLeft w) (isLeft u₁) (isLeft u₂) hb1 hb2
        exact hu_ne (eq_of_isLeft_eq_projN_eq hb12 (hp1.symm.trans hp2))

lemma doubleColor_class1 {N d q : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (φ : G.edgeSet → Fin q) (hq : d + 1 ≤ q)
    (hC1 : ∀ e : G.edgeSet, (φ e).1 < d) :
    ∀ e : (doubleGraph G d).edgeSet, (doubleColor G φ hq e).1 < d := by
  intro ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ x y =>
    have hxy : (doubleGraph G d).Adj x y := (doubleGraph G d).mem_edgeSet.1 hz
    change (doubleColor G φ hq ⟨s(x, y), (doubleGraph G d).mem_edgeSet.2 hxy⟩).1 < d
    rw [doubleColor_mk G φ hq hxy]
    unfold doubleColorRaw
    rcases hxy with ⟨hb, hadj⟩ | ⟨hb, hp, hdeg⟩
    · have hc : isLeft x = isLeft y ∧ G.Adj (projN x) (projN y) := ⟨hb, hadj⟩
      rw [dite_eq_left_of_eq_true (eq_true hc)]
      exact hC1 ⟨s(projN x, projN y), G.mem_edgeSet.2 hadj⟩
    · have hnot : ¬ (isLeft x = isLeft y ∧ G.Adj (projN x) (projN y)) := fun h => hb h.1
      have hc2 : projN x = projN y ∧ G.degree (projN x) < d := ⟨hp, hdeg⟩
      rw [dite_eq_right_of_eq_false (eq_false hnot), dite_eq_left_of_eq_true (eq_true hc2)]
      simp only [Fin.val_castLE]
      exact (missingColor G φ (projN x) hdeg).2

lemma doubleGraph_degree {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin (N + N)) :
    (doubleGraph G d).degree x =
      if G.degree (projN x) < d then G.degree (projN x) + 1 else G.degree (projN x) := by
  let sameSet : Finset (Fin (N + N)) := (G.neighborFinset (projN x)).image (mkCopy (isLeft x))
  have hsame_card : sameSet.card = (G.neighborFinset (projN x)).card := by
    refine Finset.card_image_of_injective _ ?_
    intro u v h
    have := congrArg projN h
    simpa [projN_mkCopy] using this
  let twin : Fin (N + N) := mkCopy (!(isLeft x)) (projN x)
  have htwin_notMem : twin ∉ sameSet := by
    intro hmem
    rcases Finset.mem_image.1 hmem with ⟨u, _, hu⟩
    have := congrArg isLeft hu
    simp [twin, isLeft_mkCopy] at this
  by_cases hlt : G.degree (projN x) < d
  · simp only [hlt, ite_true]
    rw [← (doubleGraph G d).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have hset : (doubleGraph G d).neighborFinset x = insert twin sameSet := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, sameSet, Finset.mem_image]
      constructor
      · intro hadj
        rcases hadj with ⟨hb, hadjG⟩ | ⟨hb, hp, _⟩
        · right
          refine ⟨projN y, hadjG, ?_⟩
          rw [hb, mkCopy_eq]
        · left
          apply eq_of_isLeft_eq_projN_eq
          · rw [isLeft_mkCopy]
            cases hx : isLeft x <;> cases hy : isLeft y <;> simp_all
          · rw [projN_mkCopy, hp]
      · rintro (rfl | ⟨u, hu, rfl⟩)
        · right
          refine ⟨?_, (projN_mkCopy _ _).symm, hlt⟩
          rw [isLeft_mkCopy]
          cases isLeft x <;> decide
        · left
          exact ⟨(isLeft_mkCopy _ _).symm, by rwa [projN_mkCopy]⟩
    rw [hset, Finset.card_insert_of_notMem htwin_notMem, hsame_card]
  · simp only [hlt, ite_false]
    rw [← (doubleGraph G d).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    have hset : (doubleGraph G d).neighborFinset x = sameSet := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, sameSet, Finset.mem_image]
      constructor
      · intro hadj
        rcases hadj with ⟨hb, hadjG⟩ | ⟨_, _, hd⟩
        · refine ⟨projN y, hadjG, ?_⟩
          rw [hb, mkCopy_eq]
        · exact absurd hd hlt
      · rintro ⟨u, hu, rfl⟩
        exact Or.inl ⟨(isLeft_mkCopy _ _).symm, by rwa [projN_mkCopy]⟩
    rw [hset, hsame_card]

lemma doubleGraph_neighborhoodEdgeCount {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (x : Fin (N + N)) :
    neighborhoodEdgeCount (doubleGraph G d) x = neighborhoodEdgeCount G (projN x) := by
  classical
  unfold neighborhoodEdgeCount
  refine Finset.card_bij (fun e _ => Sym2.map projN e) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he ⊢
    rcases he with ⟨hedge, hall⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : (doubleGraph G d).Adj a b := (doubleGraph G d).mem_edgeSet.1 hedge
      have hxa : (doubleGraph G d).Adj x a := hall a (Sym2.mem_mk_left a b)
      have hxb : (doubleGraph G d).Adj x b := hall b (Sym2.mem_mk_right a b)
      -- Both `a` and `b` must be in the same copy as `x` (cross-edges form no triangles!)
      have hsame_a : isLeft x = isLeft a ∧ G.Adj (projN x) (projN a) := by
        rcases hxa with h1 | ⟨hba, hpa, _⟩
        · exact h1
        · exfalso
          rcases hxb with ⟨hbb, hadjb⟩ | ⟨hbb, hpb, _⟩
          · -- `a` is twin of `x`, `b` is in same copy as `x`, so `isLeft a ≠ isLeft b`
            have hbab : isLeft a ≠ isLeft b := by rw [← hbb]; exact hba.symm
            rcases hab with ⟨hab_eq, _⟩ | ⟨_, hpab, _⟩
            · exact hbab hab_eq
            · rw [← hpab, ← hpa] at hadjb
              exact G.loopless.irrefl _ hadjb
          · -- Both `a` and `b` are twin of `x`, so `a = b`, contradicting loopless!
            have hab_eq : a = b := eq_of_isLeft_eq_projN_eq
              (by cases hx : isLeft x <;> cases ha : isLeft a <;> cases hb : isLeft b <;> simp_all)
              (hpa.symm.trans hpb)
            subst hab_eq
            exact (doubleGraph G d).loopless.irrefl _ hab
      have hsame_b : isLeft x = isLeft b ∧ G.Adj (projN x) (projN b) := by
        rcases hxb with h1 | ⟨hbb, hpb, _⟩
        · exact h1
        · exfalso
          have hbab : isLeft a ≠ isLeft b := by rw [← hsame_a.1]; exact hbb
          rcases hab with ⟨hab_eq, _⟩ | ⟨_, hpab, _⟩
          · exact hbab hab_eq
          · have hadja := hsame_a.2
            rw [hpab, ← hpb] at hadja
            exact G.loopless.irrefl _ hadja
      have habG : G.Adj (projN a) (projN b) := by
        rcases hab with ⟨_, hG⟩ | ⟨hneq, _, _⟩
        · exact hG
        · exact absurd (hsame_a.1.symm.trans hsame_b.1) hneq
      refine ⟨G.mem_edgeSet.2 habG, ?_⟩
      intro w hw
      have hwor : w = projN a ∨ w = projN b := by simpa [Sym2.mem_iff] using hw
      rcases hwor with rfl | rfl
      · exact hsame_a.2
      · exact hsame_b.2
  · intro e₁ he₁ e₂ he₂ heq
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he₁ he₂
    have hcopy : ∀ e, e ∈ (doubleGraph G d).edgeSet →
        (∀ w ∈ e, (doubleGraph G d).Adj x w) →
        ∀ w ∈ e, isLeft w = isLeft x := by
      intro e hedge hall
      induction e using Sym2.ind with
      | _ a b =>
        have hab := (doubleGraph G d).mem_edgeSet.1 hedge
        have hxa := hall a (Sym2.mem_mk_left a b)
        have hxb := hall b (Sym2.mem_mk_right a b)
        have hba : isLeft a = isLeft x := by
          rcases hxa with ⟨h, _⟩ | ⟨hba, hpa, _⟩
          · exact h.symm
          · exfalso
            rcases hxb with ⟨hbb, hadjb⟩ | ⟨hbb, hpb, _⟩
            · rcases hab with ⟨hab_eq, _⟩ | ⟨_, hpab, _⟩
              · exact hba (hbb.trans hab_eq.symm)
              · rw [← hpab, ← hpa] at hadjb; exact G.loopless.irrefl _ hadjb
            · have hab_eq : a = b := eq_of_isLeft_eq_projN_eq
                (by cases hx : isLeft x <;> cases ha : isLeft a <;> cases hb : isLeft b <;> simp_all)
                (hpa.symm.trans hpb)
              subst hab_eq; exact (doubleGraph G d).loopless.irrefl _ hab
        have hbb : isLeft b = isLeft x := by
          rcases hxb with ⟨h, _⟩ | ⟨hbb, hpb, _⟩
          · exact h.symm
          · exfalso
            rcases hab with ⟨hab_eq, _⟩ | ⟨_, hpab, _⟩
            · exact hbb (hba.symm.trans hab_eq)
            · rcases hxa with ⟨_, hadja⟩ | ⟨hba', _, _⟩
              · rw [hpab, ← hpb] at hadja; exact G.loopless.irrefl _ hadja
              · exact hba' hba.symm
        intro w hw
        rcases (by simpa [Sym2.mem_iff] using hw : w = a ∨ w = b) with rfl | rfl
        · exact hba
        · exact hbb
    have hc1 := hcopy e₁ he₁.1 he₁.2
    have hc2 := hcopy e₂ he₂.1 he₂.2
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        change s(projN a₁, projN b₁) = s(projN a₂, projN b₂) at heq
        rw [Sym2.eq_iff] at heq
        have ha1 := hc1 a₁ (Sym2.mem_mk_left _ _)
        have hb1 := hc1 b₁ (Sym2.mem_mk_right _ _)
        have ha2 := hc2 a₂ (Sym2.mem_mk_left _ _)
        have hb2 := hc2 b₂ (Sym2.mem_mk_right _ _)
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [eq_of_isLeft_eq_projN_eq (ha1.trans ha2.symm) h1,
              eq_of_isLeft_eq_projN_eq (hb1.trans hb2.symm) h2]
        · rw [eq_of_isLeft_eq_projN_eq (ha1.trans hb2.symm) h1,
              eq_of_isLeft_eq_projN_eq (hb1.trans ha2.symm) h2, Sym2.eq_swap]
  · intro eG heG
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at heG
    rcases heG with ⟨hedgeG, hallG⟩
    refine ⟨Sym2.map (mkCopy (isLeft x)) eG, ?_, ?_⟩
    · simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      induction eG using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeSet.1 hedgeG
        refine ⟨?_, ?_⟩
        · change (doubleGraph G d).Adj (mkCopy (isLeft x) u) (mkCopy (isLeft x) v)
          exact Or.inl ⟨by simp [isLeft_mkCopy], by simpa [projN_mkCopy] using huv⟩
        · intro w hw
          have hwor : w = mkCopy (isLeft x) u ∨ w = mkCopy (isLeft x) v := by
            simpa [Sym2.mem_iff] using hw
          rcases hwor with rfl | rfl
          · exact Or.inl ⟨(isLeft_mkCopy _ _).symm, by
              simpa [projN_mkCopy] using hallG u (Sym2.mem_mk_left u v)⟩
          · exact Or.inl ⟨(isLeft_mkCopy _ _).symm, by
              simpa [projN_mkCopy] using hallG v (Sym2.mem_mk_right u v)⟩
    · rw [Sym2.map_map]
      have hid : (projN (N := N)) ∘ mkCopy (isLeft x) = id := funext (projN_mkCopy (isLeft x))
      rw [hid, Sym2.map_id]; rfl

/-- Step-wise induction on the maximum degree deficit `m ≥ max_v (d - G.degree v)`. -/
lemma regular_completion_ind (m : ℕ) :
    ∀ (N d q : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
      (φ : G.edgeSet → Fin q),
    (∀ v : Fin N, G.degree v ≤ d) →
    (∀ v : Fin N, d - G.degree v ≤ m) →
    d + 1 ≤ q →
    IsProperEdgeColoring G q φ →
    Nonempty (RegularSeedEmbedding (d := d) G φ q) := by
  induction m with
  | zero =>
    intro N d q G _ φ hle hdef _ hφ
    refine ⟨{
      hq_le := le_rfl
      Nstar := N
      Gstar := G
      decAdj := inferInstance
      hreg := fun v => by
        have h1 := hle v
        have h2 := hdef v
        convert (show G.degree v = d by omega)
      φstar := φ
      hφstar := hφ
      ι := Function.Embedding.refl (Fin N)
      hadj := fun _ _ => Iff.rfl
      hseed := fun u v h => by simp
      hnbhd_all := fun w => ⟨w, rfl⟩
      hclass1 := fun h => h }⟩
  | succ m ih =>
    intro N d q G _ φ hle hdef hq hφ
    let G' := doubleGraph G d
    let φ' := doubleColor G φ hq
    have hφ' : IsProperEdgeColoring G' q φ' := doubleColor_proper G φ hq hφ
    have hle' : ∀ x : Fin (N + N), G'.degree x ≤ d := by
      intro x
      rw [doubleGraph_degree]
      have hx := hle (projN x)
      split_ifs <;> omega
    have hdef' : ∀ x : Fin (N + N), d - G'.degree x ≤ m := by
      intro x
      rw [doubleGraph_degree]
      have hx := hdef (projN x)
      have hxle := hle (projN x)
      split_ifs <;> omega
    obtain ⟨emb'⟩ := ih (N + N) d q G' φ' hle' hdef' hq hφ'
    have hinl_adj : ∀ u v : Fin N, G'.Adj (inlN u) (inlN v) ↔ G.Adj u v := by
      intro u v
      constructor
      · rintro (⟨_, hadj⟩ | ⟨hb, _, _⟩)
        · simpa [projN_inlN] using hadj
        · simp [isLeft_inlN] at hb
      · intro hadj
        exact Or.inl ⟨by simp [isLeft_inlN], by simpa [projN_inlN] using hadj⟩
    have hinl_seed : ∀ (u v : Fin N) (h : G.Adj u v),
        φ' ⟨s(inlN u, inlN v), G'.mem_edgeSet.2 ((hinl_adj u v).2 h)⟩ =
          φ ⟨s(u, v), G.mem_edgeSet.2 h⟩ := by
      intro u v h
      change doubleColor G φ hq ⟨s(inlN u, inlN v), (doubleGraph G d).mem_edgeSet.2 ((hinl_adj u v).2 h)⟩ =
        φ ⟨s(u, v), G.mem_edgeSet.2 h⟩
      rw [doubleColor_mk G φ hq ((hinl_adj u v).2 h)]
      unfold doubleColorRaw
      have hcond : isLeft (inlN u) = isLeft (inlN v) ∧ G.Adj (projN (inlN u)) (projN (inlN v)) :=
        ⟨by simp [isLeft_inlN], by simpa [projN_inlN] using h⟩
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      congr 1
      apply Subtype.ext
      simp [projN_inlN]
    refine ⟨{
      hq_le := le_rfl
      Nstar := emb'.Nstar
      Gstar := emb'.Gstar
      decAdj := emb'.decAdj
      hreg := emb'.hreg
      φstar := emb'.φstar
      hφstar := emb'.hφstar
      ι := inlN.trans emb'.ι
      hadj := fun u v => (emb'.hadj (inlN u) (inlN v)).trans (hinl_adj u v)
      hseed := fun u v h => by
        have h1 := emb'.hseed (inlN u) (inlN v) ((hinl_adj u v).2 h)
        have h2 := hinl_seed u v h
        simpa [Function.Embedding.trans_apply, h2] using h1
      hnbhd_all := fun w => by
        obtain ⟨x, hx⟩ := emb'.hnbhd_all w
        refine ⟨projN x, ?_⟩
        rw [hx]
        exact doubleGraph_neighborhoodEdgeCount G x
      hclass1 := fun hC1 => emb'.hclass1 (doubleColor_class1 G φ hq hC1) }⟩

end RegularCompletion

/-- **Regular Completion by Doubling** (Part (2) of `TCC4.M1Stmt`). -/
theorem regular_seed_completion (N d q₀ q : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (φ : G.edgeSet → Fin q₀)
    (_hd : 0 < d) (hmax : G.maxDegree = d) (hq₀ : q₀ ≤ q) (hq : d + 1 ≤ q)
    (hφ : IsProperEdgeColoring G q₀ φ) :
    Nonempty (RegularSeedEmbedding (d := d) G φ q) := by
  let φ₁ : G.edgeSet → Fin q := fun e => Fin.castLE hq₀ (φ e)
  have hφ₁ : IsProperEdgeColoring G q φ₁ := by
    intro e₁ e₂ hne hsh heq
    exact hφ e₁ e₂ hne hsh (Fin.castLE_injective hq₀ heq)
  have hle : ∀ v : Fin N, G.degree v ≤ d := fun v => hmax ▸ G.degree_le_maxDegree v
  have hdef : ∀ v : Fin N, d - G.degree v ≤ d := fun _ => Nat.sub_le _ _
  obtain ⟨emb⟩ := RegularCompletion.regular_completion_ind d N d q G φ₁ hle hdef hq hφ₁
  refine ⟨{
    hq_le := hq₀
    Nstar := emb.Nstar
    Gstar := emb.Gstar
    decAdj := emb.decAdj
    hreg := emb.hreg
    φstar := emb.φstar
    hφstar := emb.hφstar
    ι := emb.ι
    hadj := emb.hadj
    hseed := fun u v h => by
      have hs := emb.hseed u v h
      simpa [φ₁] using hs
    hnbhd_all := emb.hnbhd_all
    hclass1 := fun hC1 => emb.hclass1 (fun e => by simpa [φ₁] using hC1 e) }⟩

end TCC4.M1
