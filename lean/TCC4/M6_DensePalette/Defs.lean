module

public import TCC4.Contracts
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Core Augmented Graph Definitions and Basic Estimates for `M6` (`DensePalette`)

Sets up the augmented graph `B` (rows `Fin m`, colors `Fin Q₀`, real edges and palette requests),
allowed triangles, balance, triangle decompositions, equivalence with `HasPrescribedEdgeColoring`,
and the elementary degree/palette/walk-counting inequalities for `OrdinaryPaletteInstance η_p`.
-/

namespace TCC4.M6

open scoped BigOperators
open TCC4 TCC4.SpecGate

/-- Vertices of the augmented graph: rows `Fin m` and colors `Fin q`. -/
abbrev AugVert (m q : ℕ) := Fin m ⊕ Fin q

/-- Edges of the augmented graph: real edges `e : Sym2 (Fin m)` and requests `(v, c)`. -/
inductive AugEdge (m q : ℕ) where
  | real (e : Sym2 (Fin m))
  | req (v : Fin m) (c : Fin q)
  deriving DecidableEq

/-- Canonical equivalence `AugEdge m q ≃ Sym2 (Fin m) ⊕ (Fin m × Fin q)`. -/
def augEdgeEquiv (m q : ℕ) : AugEdge m q ≃ Sym2 (Fin m) ⊕ (Fin m × Fin q) where
  toFun
    | .real e => .inl e
    | .req v c => .inr (v, c)
  invFun
    | .inl e => .real e
    | .inr (v, c) => .req v c
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with e | ⟨v, c⟩ <;> rfl

instance (m q : ℕ) : Fintype (AugEdge m q) :=
  Fintype.ofEquiv _ (augEdgeEquiv m q).symm

/-- An allowed-triangle candidate: a real edge `e : Sym2 (Fin m)` together with a color `c : Fin q`. -/
structure AugTriangle (m q : ℕ) where
  e : Sym2 (Fin m)
  c : Fin q
  deriving DecidableEq

/-- Canonical equivalence `AugTriangle m q ≃ Sym2 (Fin m) × Fin q`. -/
def augTriangleEquiv (m q : ℕ) : AugTriangle m q ≃ Sym2 (Fin m) × Fin q where
  toFun T := (T.e, T.c)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (m q : ℕ) : Fintype (AugTriangle m q) :=
  Fintype.ofEquiv _ (augTriangleEquiv m q).symm

/-- The augmented edges belonging to triangle `T = (e, c)`: the real edge `e` and all requests
`(v, c)` for `v ∈ e`. When `¬ T.e.IsDiag`, this has cardinality `3`. -/
def triEdges {m q : ℕ} (T : AugTriangle m q) : Finset (AugEdge m q) :=
  insert (AugEdge.real T.e)
    ((Finset.univ.filter fun v : Fin m => v ∈ T.e).image fun v => AugEdge.req v T.c)

lemma mem_triEdges_real {m q : ℕ} (T : AugTriangle m q) (e : Sym2 (Fin m)) :
    AugEdge.real e ∈ triEdges T ↔ e = T.e := by
  simp [triEdges]

lemma mem_triEdges_req {m q : ℕ} (T : AugTriangle m q) (v : Fin m) (c : Fin q) :
    AugEdge.req v c ∈ triEdges T ↔ v ∈ T.e ∧ c = T.c := by
  simp [triEdges]
  aesop

lemma triEdges_mk {m q : ℕ} (u v : Fin m) (c : Fin q) :
    triEdges ⟨s(u, v), c⟩ =
      {AugEdge.real s(u, v), AugEdge.req u c, AugEdge.req v c} := by
  ext ae
  cases ae with
  | real e => simp [mem_triEdges_real]
  | req w c' =>
    simp only [mem_triEdges_req, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton,
      AugEdge.req.injEq, reduceCtorEq, false_or]
    tauto

lemma triEdges_card_eq_three {m q : ℕ} {T : AugTriangle m q} (hnd : ¬ T.e.IsDiag) :
    (triEdges T).card = 3 := by
  rcases T with ⟨e, c⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
    rw [triEdges_mk]
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; injection h with h1 _; exact huv h1
    · simp

/-- Linearity of triangles: two non-diagonal triangles sharing two distinct augmented edges are equal. -/
lemma eq_of_two_mem_triEdges {m q : ℕ} {T₁ T₂ : AugTriangle m q}
    (h1 : ¬ T₁.e.IsDiag) (h2 : ¬ T₂.e.IsDiag)
    {a b : AugEdge m q} (hab : a ≠ b)
    (ha1 : a ∈ triEdges T₁) (ha2 : a ∈ triEdges T₂)
    (hb1 : b ∈ triEdges T₁) (hb2 : b ∈ triEdges T₂) :
    T₁ = T₂ := by
  cases a with
  | real ea =>
    have he1 : ea = T₁.e := (mem_triEdges_real T₁ ea).1 ha1
    have he2 : ea = T₂.e := (mem_triEdges_real T₂ ea).1 ha2
    cases b with
    | real eb =>
      have heb1 : eb = T₁.e := (mem_triEdges_real T₁ eb).1 hb1
      exact absurd (by rw [he1, heb1]) hab
    | req vb cb =>
      have hcb1 : cb = T₁.c := ((mem_triEdges_req T₁ vb cb).1 hb1).2
      have hcb2 : cb = T₂.c := ((mem_triEdges_req T₂ vb cb).1 hb2).2
      rcases T₁ with ⟨e1, c1⟩; rcases T₂ with ⟨e2, c2⟩
      dsimp at he1 he2 hcb1 hcb2
      subst he1 he2 hcb1 hcb2; rfl
  | req va ca =>
    have hva1 := (mem_triEdges_req T₁ va ca).1 ha1
    have hva2 := (mem_triEdges_req T₂ va ca).1 ha2
    cases b with
    | real eb =>
      have he1 : eb = T₁.e := (mem_triEdges_real T₁ eb).1 hb1
      have he2 : eb = T₂.e := (mem_triEdges_real T₂ eb).1 hb2
      rcases T₁ with ⟨e1, c1⟩; rcases T₂ with ⟨e2, c2⟩
      dsimp at hva1 hva2 he1 he2
      rw [← he1, he2, ← hva1.2, hva2.2]
    | req vb cb =>
      have hvb1 := (mem_triEdges_req T₁ vb cb).1 hb1
      have hvb2 := (mem_triEdges_req T₂ vb cb).1 hb2
      have hc : T₁.c = T₂.c := hva1.2.symm.trans hva2.2
      have hca_cb : ca = cb := hva1.2.trans hvb1.2.symm
      have hvab : va ≠ vb := fun h => hab (by rw [h, hca_cb])
      have he1 : T₁.e = s(va, vb) := by
        rcases T₁ with ⟨e1, c1⟩
        induction e1 using Sym2.ind with
        | _ x y =>
          dsimp at hva1 hvb1 h1
          have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using h1
          simp only [Sym2.mem_iff] at hva1 hvb1
          rcases hva1.1 with rfl | rfl <;> rcases hvb1.1 with rfl | rfl
          · exact absurd rfl hvab
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hvab
      have he2 : T₂.e = s(va, vb) := by
        rcases T₂ with ⟨e2, c2⟩
        induction e2 using Sym2.ind with
        | _ x y =>
          dsimp at hva2 hvb2 h2
          have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using h2
          simp only [Sym2.mem_iff] at hva2 hvb2
          rcases hva2.1 with rfl | rfl <;> rcases hvb2.1 with rfl | rfl
          · exact absurd rfl hvab
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hvab
      rcases T₁ with ⟨e1, c1⟩; rcases T₂ with ⟨e2, c2⟩
      dsimp at hc he1 he2
      rw [he1, he2, hc]

/-! ### Incidence, Degrees, and Balance -/

/-- Incidence between an augmented vertex and an augmented edge. -/
def incident {m q : ℕ} : AugVert m q → AugEdge m q → Prop
  | .inl v, .real e => v ∈ e
  | .inl v, .req u _ => v = u
  | .inr _, .real _ => False
  | .inr c, .req _ c' => c = c'

instance {m q : ℕ} (x : AugVert m q) (ae : AugEdge m q) : Decidable (incident x ae) := by
  cases x <;> cases ae <;> unfold incident <;> infer_instance

/-- Real-edge incidence predicate at row `v`. -/
def isRealInc {m q : ℕ} (v : Fin m) : AugEdge m q → Prop
  | .real e => v ∈ e
  | .req _ _ => False

instance {m q : ℕ} (v : Fin m) (ae : AugEdge m q) : Decidable (isRealInc v ae) := by
  cases ae <;> unfold isRealInc <;> infer_instance

/-- Request-edge incidence predicate at row `v`. -/
def isReqRow {m q : ℕ} (v : Fin m) : AugEdge m q → Prop
  | .real _ => False
  | .req u _ => u = v

instance {m q : ℕ} (v : Fin m) (ae : AugEdge m q) : Decidable (isReqRow v ae) := by
  cases ae <;> unfold isReqRow <;> infer_instance

/-- Request-edge incidence predicate at color `c`. -/
def isReqCol {m q : ℕ} (c : Fin q) : AugEdge m q → Prop
  | .real _ => False
  | .req _ c' => c' = c

instance {m q : ℕ} (c : Fin q) (ae : AugEdge m q) : Decidable (isReqCol c ae) := by
  cases ae <;> unfold isReqCol <;> infer_instance

/-- Total augmented degree of `x` in `E`. -/
def augDeg {m q : ℕ} (E : Finset (AugEdge m q)) (x : AugVert m q) : ℕ :=
  (E.filter (incident x)).card

/-- Real-edge degree of row `v` in `E`. -/
def realDeg {m q : ℕ} (E : Finset (AugEdge m q)) (v : Fin m) : ℕ :=
  (E.filter (isRealInc v)).card

/-- Request degree of row `v` in `E`. -/
def reqDeg {m q : ℕ} (E : Finset (AugEdge m q)) (v : Fin m) : ℕ :=
  (E.filter (isReqRow v)).card

/-- Request degree of color `c` in `E`. -/
def colDeg {m q : ℕ} (E : Finset (AugEdge m q)) (c : Fin q) : ℕ :=
  (E.filter (isReqCol c)).card

/-- Maximum augmented degree of `E` across all rows and colors. -/
def maxAugDeg {m q : ℕ} (E : Finset (AugEdge m q)) : ℕ :=
  Finset.univ.sup (augDeg E)

lemma augDeg_le_maxAugDeg {m q : ℕ} (E : Finset (AugEdge m q)) (x : AugVert m q) :
    augDeg E x ≤ maxAugDeg E :=
  Finset.le_sup (f := augDeg E) (Finset.mem_univ x)

lemma augDeg_row_eq {m q : ℕ} (E : Finset (AugEdge m q)) (v : Fin m) :
    augDeg E (.inl v) = realDeg E v + reqDeg E v := by
  unfold augDeg realDeg reqDeg
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext ae
    cases ae <;> simp [incident, isRealInc, isReqRow, eq_comm]
  · rw [Finset.disjoint_left]
    intro ae h1 h2
    cases ae <;> simp [isRealInc, isReqRow] at h1 h2

lemma augDeg_col_eq {m q : ℕ} (E : Finset (AugEdge m q)) (c : Fin q) :
    augDeg E (.inr c) = colDeg E c := by
  unfold augDeg colDeg
  congr 1
  ext ae
  cases ae <;> simp [incident, isReqCol, eq_comm]

lemma realDeg_union_of_disjoint {m q : ℕ} {E₁ E₂ : Finset (AugEdge m q)}
    (h : Disjoint E₁ E₂) (v : Fin m) :
    realDeg (E₁ ∪ E₂) v = realDeg E₁ v + realDeg E₂ v := by
  unfold realDeg
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h

lemma reqDeg_union_of_disjoint {m q : ℕ} {E₁ E₂ : Finset (AugEdge m q)}
    (h : Disjoint E₁ E₂) (v : Fin m) :
    reqDeg (E₁ ∪ E₂) v = reqDeg E₁ v + reqDeg E₂ v := by
  unfold reqDeg
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h

lemma colDeg_union_of_disjoint {m q : ℕ} {E₁ E₂ : Finset (AugEdge m q)}
    (h : Disjoint E₁ E₂) (c : Fin q) :
    colDeg (E₁ ∪ E₂) c = colDeg E₁ c + colDeg E₂ c := by
  unfold colDeg
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h

lemma augDeg_union_of_disjoint {m q : ℕ} {E₁ E₂ : Finset (AugEdge m q)}
    (h : Disjoint E₁ E₂) (x : AugVert m q) :
    augDeg (E₁ ∪ E₂) x = augDeg E₁ x + augDeg E₂ x := by
  unfold augDeg
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h

lemma augDeg_mono {m q : ℕ} {E₁ E₂ : Finset (AugEdge m q)} (h : E₁ ⊆ E₂) (x : AugVert m q) :
    augDeg E₁ x ≤ augDeg E₂ x :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma augDeg_union_le {m q : ℕ} (E₁ E₂ : Finset (AugEdge m q)) (x : AugVert m q) :
    augDeg (E₁ ∪ E₂) x ≤ augDeg E₁ x + augDeg E₂ x := by
  unfold augDeg
  rw [Finset.filter_union]
  exact Finset.card_union_le _ _

/-- An augmented edge set `E` is balanced if every row has equal real and request degrees,
and every color has even request degree. -/
def IsBalanced {m q : ℕ} (E : Finset (AugEdge m q)) : Prop :=
  (∀ v : Fin m, realDeg E v = reqDeg E v) ∧ (∀ c : Fin q, Even (colDeg E c))

lemma IsBalanced.empty {m q : ℕ} : IsBalanced (∅ : Finset (AugEdge m q)) :=
  ⟨fun _ => rfl, fun _ => ⟨0, rfl⟩⟩

lemma IsBalanced.union {m q : ℕ} {E₁ E₂ : Finset (AugEdge m q)}
    (hdisj : Disjoint E₁ E₂) (h1 : IsBalanced E₁) (h2 : IsBalanced E₂) :
    IsBalanced (E₁ ∪ E₂) := by
  refine ⟨fun v => ?_, fun c => ?_⟩
  · rw [realDeg_union_of_disjoint hdisj, reqDeg_union_of_disjoint hdisj, h1.1 v, h2.1 v]
  · rw [colDeg_union_of_disjoint hdisj]
    exact (h1.2 c).add (h2.2 c)

lemma IsBalanced.sdiff {m q : ℕ} {E₁ E₂ : Finset (AugEdge m q)}
    (hsub : E₂ ⊆ E₁) (h1 : IsBalanced E₁) (h2 : IsBalanced E₂) :
    IsBalanced (E₁ \ E₂) := by
  have hdisj : Disjoint (E₁ \ E₂) E₂ := Finset.sdiff_disjoint
  have hunion : (E₁ \ E₂) ∪ E₂ = E₁ := Finset.sdiff_union_of_subset hsub
  refine ⟨fun v => ?_, fun c => ?_⟩
  · have hr := realDeg_union_of_disjoint hdisj v
    have hq := reqDeg_union_of_disjoint hdisj v
    rw [hunion] at hr hq
    have := h1.1 v
    have := h2.1 v
    omega
  · have hc := colDeg_union_of_disjoint hdisj c
    rw [hunion] at hc
    rcases h1.2 c with ⟨k1, hk1⟩
    rcases h2.2 c with ⟨k2, hk2⟩
    refine ⟨k1 - k2, ?_⟩
    omega

lemma IsBalanced.triEdges {m q : ℕ} {T : AugTriangle m q} (hnd : ¬ T.e.IsDiag) :
    IsBalanced (triEdges T) := by
  rcases T with ⟨e, c⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
    rw [triEdges_mk]
    refine ⟨fun w => ?_, fun c' => ?_⟩
    · unfold realDeg reqDeg
      by_cases hwu : w = u
      · subst hwu
        have h1 : Finset.filter (isRealInc w)
            {AugEdge.real s(w, v), AugEdge.req w c, AugEdge.req v c} = {AugEdge.real s(w, v)} := by
          ext ae; cases ae <;> (simp [isRealInc]; try aesop)
        have h2 : Finset.filter (isReqRow w)
            {AugEdge.real s(w, v), AugEdge.req w c, AugEdge.req v c} = {AugEdge.req w c} := by
          ext ae; cases ae <;> (simp [isReqRow]; try aesop)
        rw [h1, h2]; simp
      · by_cases hwv : w = v
        · subst hwv
          have h1 : Finset.filter (isRealInc w)
              {AugEdge.real s(u, w), AugEdge.req u c, AugEdge.req w c} = {AugEdge.real s(u, w)} := by
            ext ae; cases ae <;> (simp [isRealInc]; try aesop)
          have h2 : Finset.filter (isReqRow w)
              {AugEdge.real s(u, w), AugEdge.req u c, AugEdge.req w c} = {AugEdge.req w c} := by
            ext ae; cases ae <;> (simp [isReqRow]; try aesop)
          rw [h1, h2]; simp
        · have h1 : Finset.filter (isRealInc w)
              {AugEdge.real s(u, v), AugEdge.req u c, AugEdge.req v c} = ∅ := by
            ext ae; cases ae <;> (simp [isRealInc]; try aesop)
          have h2 : Finset.filter (isReqRow w)
              {AugEdge.real s(u, v), AugEdge.req u c, AugEdge.req v c} = ∅ := by
            ext ae; cases ae <;> (simp [isReqRow]; try aesop)
          rw [h1, h2]
    · unfold colDeg
      by_cases hcc : c' = c
      · subst hcc
        have h1 : Finset.filter (isReqCol c')
            {AugEdge.real s(u, v), AugEdge.req u c', AugEdge.req v c'} =
            {AugEdge.req u c', AugEdge.req v c'} := by
          ext ae; cases ae <;> (simp [isReqCol]; try aesop)
        rw [h1, Finset.card_pair]
        · exact ⟨1, rfl⟩
        · intro h; injection h with h1 _; exact huv h1
      · have h1 : Finset.filter (isReqCol c')
            {AugEdge.real s(u, v), AugEdge.req u c, AugEdge.req v c} = ∅ := by
          ext ae; cases ae <;> (simp [isReqCol]; try aesop)
        rw [h1]; exact ⟨0, rfl⟩

lemma IsBalanced.biUnion {m q : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Finset (AugEdge m q))
    (hdisj : (s : Set ι).PairwiseDisjoint f)
    (hbal : ∀ i ∈ s, IsBalanced (f i)) :
    IsBalanced (s.biUnion f) := by
  induction s using Finset.induction with
  | empty => simpa using IsBalanced.empty
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert]
    have hdisj_a : Disjoint (f a) (s.biUnion f) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj (Finset.mem_coe.2 (Finset.mem_insert_self a s))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hb)) (fun h => ha (h ▸ hb))
    refine IsBalanced.union hdisj_a (hbal a (Finset.mem_insert_self a s)) ?_
    exact ih (hdisj.subset (Finset.coe_subset.2 (Finset.subset_insert a s)))
      (fun b hb => hbal b (Finset.mem_insert_of_mem hb))

/-! ### Instance Augmented Graph, Allowed Triangles, and Decomposition -/

namespace Instance

variable {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p)

/-- The full augmented edge set `E(B)` of `inst`. -/
noncomputable def augEdges : Finset (AugEdge inst.m inst.Q₀) := by
  classical
  exact (inst.C.edgeFinset.image AugEdge.real) ∪
    (Finset.univ.biUnion fun v : Fin inst.m => (inst.P v).image fun c => AugEdge.req v c)

lemma mem_augEdges_real (e : Sym2 (Fin inst.m)) :
    AugEdge.real e ∈ augEdges inst ↔ e ∈ inst.C.edgeSet := by
  classical
  simp [augEdges]

lemma mem_augEdges_req (v : Fin inst.m) (c : Fin inst.Q₀) :
    AugEdge.req v c ∈ augEdges inst ↔ c ∈ inst.P v := by
  classical
  simp [augEdges]

lemma not_isDiag_of_mem_augEdges {e : Sym2 (Fin inst.m)}
    (h : AugEdge.real e ∈ augEdges inst) : ¬ e.IsDiag :=
  inst.C.not_isDiag_of_mem_edgeSet ((mem_augEdges_real inst e).1 h)

/-- An allowed triangle in `inst`: `e ∈ E(C)` and `c ∈ P_v` for both ends `v ∈ e`. -/
def IsAllowedTri (T : AugTriangle inst.m inst.Q₀) : Prop :=
  T.e ∈ inst.C.edgeSet ∧ ∀ v : Fin inst.m, v ∈ T.e → T.c ∈ inst.P v

lemma IsAllowedTri.not_isDiag {T : AugTriangle inst.m inst.Q₀} (h : IsAllowedTri inst T) :
    ¬ T.e.IsDiag :=
  inst.C.not_isDiag_of_mem_edgeSet h.1

lemma triEdges_subset_augEdges_iff (T : AugTriangle inst.m inst.Q₀) :
    triEdges T ⊆ augEdges inst ↔ IsAllowedTri inst T := by
  constructor
  · intro hsub
    refine ⟨(mem_augEdges_real inst T.e).1 (hsub ((mem_triEdges_real T T.e).2 rfl)), ?_⟩
    intro v hv
    exact (mem_augEdges_req inst v T.c).1 (hsub ((mem_triEdges_req T v T.c).2 ⟨hv, rfl⟩))
  · rintro ⟨he, hP⟩ ae hae
    cases ae with
    | real e' =>
      rw [(mem_triEdges_real T e').1 hae]
      exact (mem_augEdges_real inst T.e).2 he
    | req v c' =>
      rcases (mem_triEdges_req T v c').1 hae with ⟨hv, rfl⟩
      exact (mem_augEdges_req inst v T.c).2 (hP v hv)

/-- All allowed triangles of `inst`. -/
noncomputable def allowedTris : Finset (AugTriangle inst.m inst.Q₀) := by
  classical
  exact Finset.univ.filter (IsAllowedTri inst)

lemma mem_allowedTris (T : AugTriangle inst.m inst.Q₀) :
    T ∈ allowedTris inst ↔ IsAllowedTri inst T := by
  classical
  simp [allowedTris]

lemma realDeg_augEdges (v : Fin inst.m) :
    realDeg (augEdges inst) v = @SimpleGraph.degree _ inst.C v (by classical infer_instance) := by
  classical
  unfold realDeg
  rw [← inst.C.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun ae _ => match ae with
      | .real e => if h : ∃ u, e = s(v, u) then Classical.choose h else v
      | .req _ _ => v) ?_ ?_ ?_
  · intro ae hae
    simp only [Finset.mem_filter] at hae
    cases ae with
    | real e =>
      have hv : v ∈ e := hae.2
      have hedge : e ∈ inst.C.edgeSet := (mem_augEdges_real inst e).1 hae.1
      have hex : ∃ u, e = s(v, u) := Sym2.mem_iff_exists.1 hv
      simp only [dite_eq_left, hex, SimpleGraph.mem_neighborFinset]
      have hspec := Classical.choose_spec hex
      rw [hspec] at hedge
      exact inst.C.mem_edgeSet.1 hedge
    | req _ _ => simp [isRealInc] at hae
  · intro ae₁ h1 ae₂ h2 heq
    simp only [Finset.mem_filter] at h1 h2
    cases ae₁ with
    | req _ _ => simp [isRealInc] at h1
    | real e₁ =>
      cases ae₂ with
      | req _ _ => simp [isRealInc] at h2
      | real e₂ =>
        have hex₁ : ∃ u, e₁ = s(v, u) := Sym2.mem_iff_exists.1 h1.2
        have hex₂ : ∃ u, e₂ = s(v, u) := Sym2.mem_iff_exists.1 h2.2
        simp only [dite_eq_left, hex₁, hex₂] at heq
        congr 1
        rw [Classical.choose_spec hex₁, Classical.choose_spec hex₂, heq]
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    refine ⟨AugEdge.real s(v, u), ?_, ?_⟩
    · simp only [Finset.mem_filter]
      exact ⟨(mem_augEdges_real inst s(v, u)).2 (inst.C.mem_edgeSet.2 hu), Sym2.mem_mk_left v u⟩
    · have hex : ∃ w, s(v, u) = s(v, w) := ⟨u, rfl⟩
      simp only [dite_eq_left, hex]
      have hspec := Classical.choose_spec hex
      rw [Sym2.eq_iff] at hspec
      rcases hspec with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2.symm
      · rw [h2] at hu; exact absurd hu (inst.C.loopless.irrefl v)

lemma reqDeg_augEdges (v : Fin inst.m) :
    reqDeg (augEdges inst) v = (inst.P v).card := by
  classical
  unfold reqDeg
  refine Finset.card_bij (fun ae _ => match ae with | .req _ c => c | .real _ => ⟨0, inst.hQ₀_pos⟩)
    ?_ ?_ ?_
  · intro ae hae
    simp only [Finset.mem_filter] at hae
    cases ae with
    | real _ => simp [isReqRow] at hae
    | req u c =>
      have hu : u = v := hae.2
      subst hu
      exact (mem_augEdges_req inst u c).1 hae.1
  · intro ae₁ h1 ae₂ h2 heq
    simp only [Finset.mem_filter] at h1 h2
    cases ae₁ with
    | real _ => simp [isReqRow] at h1
    | req u₁ c₁ =>
      cases ae₂ with
      | real _ => simp [isReqRow] at h2
      | req u₂ c₂ =>
        dsimp at heq
        have hu1 : u₁ = v := h1.2
        have hu2 : u₂ = v := h2.2
        rw [hu1, hu2, heq]
  · intro c hc
    refine ⟨AugEdge.req v c, ?_, rfl⟩
    simp only [Finset.mem_filter]
    exact ⟨(mem_augEdges_req inst v c).2 hc, rfl⟩

lemma colDeg_augEdges (c : Fin inst.Q₀) :
    colDeg (augEdges inst) c = (Finset.univ.filter fun v : Fin inst.m => c ∈ inst.P v).card := by
  classical
  unfold colDeg
  refine (Finset.card_bij (fun v _ => AugEdge.req v c) ?_ ?_ ?_).symm
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨(mem_augEdges_req inst v c).2 hv, rfl⟩
  · intro v₁ _ v₂ _ heq
    injection heq
  · intro ae hae
    simp only [Finset.mem_filter] at hae
    cases ae with
    | real _ => simp [isReqCol] at hae
    | req v c' =>
      have hc' : c' = c := hae.2
      subst hc'
      refine ⟨v, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (mem_augEdges_req inst v c').1 hae.1

lemma isBalanced_augEdges : IsBalanced (augEdges inst) := by
  refine ⟨fun v => ?_, fun c => ?_⟩
  · rw [realDeg_augEdges, reqDeg_augEdges, inst.hdeg v]
  · rw [colDeg_augEdges]
    exact inst.heven_supp c

/-- A collection `𝒯` of allowed triangles decomposes an augmented edge set `E` if all triangles
in `𝒯` are allowed, their edge sets are pairwise disjoint, and their union equals `E`. -/
def Decomposes (𝒯 : Finset (AugTriangle inst.m inst.Q₀))
    (E : Finset (AugEdge inst.m inst.Q₀)) : Prop :=
  (∀ T ∈ 𝒯, IsAllowedTri inst T) ∧
  (𝒯 : Set (AugTriangle inst.m inst.Q₀)).PairwiseDisjoint triEdges ∧
  𝒯.biUnion triEdges = E

/-- Existence of a decomposition of `E` into allowed triangles of `inst`. -/
def HasDecomposition (E : Finset (AugEdge inst.m inst.Q₀)) : Prop :=
  ∃ 𝒯 : Finset (AugTriangle inst.m inst.Q₀), Decomposes inst 𝒯 E

lemma Decomposes.isBalanced {𝒯 : Finset (AugTriangle inst.m inst.Q₀)}
    {E : Finset (AugEdge inst.m inst.Q₀)} (h : Decomposes inst 𝒯 E) :
    IsBalanced E := by
  rw [← h.2.2]
  exact IsBalanced.biUnion 𝒯 triEdges h.2.1 fun T hT =>
    IsBalanced.triEdges (h.1 T hT).not_isDiag

lemma Decomposes.union {𝒯₁ 𝒯₂ : Finset (AugTriangle inst.m inst.Q₀)}
    {E₁ E₂ : Finset (AugEdge inst.m inst.Q₀)}
    (h1 : Decomposes inst 𝒯₁ E₁) (h2 : Decomposes inst 𝒯₂ E₂) (hdisj : Disjoint E₁ E₂) :
    Decomposes inst (𝒯₁ ∪ 𝒯₂) (E₁ ∪ E₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    rcases Finset.mem_union.1 hT with h | h
    · exact h1.1 T h
    · exact h2.1 T h
  · intro T₁ hT₁ T₂ hT₂ hne
    have hsub1 : ∀ T ∈ 𝒯₁, triEdges T ⊆ E₁ := fun T hT => by
      rw [← h1.2.2]; exact Finset.subset_biUnion_of_mem triEdges hT
    have hsub2 : ∀ T ∈ 𝒯₂, triEdges T ⊆ E₂ := fun T hT => by
      rw [← h2.2.2]; exact Finset.subset_biUnion_of_mem triEdges hT
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hT₁) with h1a | h1b <;>
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hT₂) with h2a | h2b
    · exact h1.2.1 (Finset.mem_coe.2 h1a) (Finset.mem_coe.2 h2a) hne
    · exact hdisj.mono (hsub1 T₁ h1a) (hsub2 T₂ h2b)
    · exact hdisj.symm.mono (hsub2 T₁ h1b) (hsub1 T₂ h2a)
    · exact h2.2.1 (Finset.mem_coe.2 h1b) (Finset.mem_coe.2 h2b) hne
  · rw [Finset.union_biUnion, h1.2.2, h2.2.2]

/-- A decomposition of `augEdges inst` into allowed triangles yields `inst.HasPrescribedEdgeColoring`. -/
theorem hasPrescribedEdgeColoring_of_decomposes
    (hdec : HasDecomposition inst (augEdges inst)) :
    inst.HasPrescribedEdgeColoring := by
  classical
  rcases hdec with ⟨𝒯, hall, hdisj, hunion⟩
  have hex : ∀ e : inst.C.edgeSet, ∃ T ∈ 𝒯, T.e = (e : Sym2 (Fin inst.m)) := by
    intro e
    have hmem : AugEdge.real (e : Sym2 (Fin inst.m)) ∈ 𝒯.biUnion triEdges := by
      rw [hunion]
      exact (mem_augEdges_real inst _).2 e.2
    rcases Finset.mem_biUnion.1 hmem with ⟨T, hT, hre⟩
    exact ⟨T, hT, ((mem_triEdges_real T _).1 hre).symm⟩
  let Tof : inst.C.edgeSet → AugTriangle inst.m inst.Q₀ := fun e => Classical.choose (hex e)
  have hTof_mem : ∀ e, Tof e ∈ 𝒯 := fun e => (Classical.choose_spec (hex e)).1
  have hTof_e : ∀ e, (Tof e).e = (e : Sym2 (Fin inst.m)) := fun e => (Classical.choose_spec (hex e)).2
  let φ : inst.C.edgeSet → Fin inst.Q₀ := fun e => (Tof e).c
  refine ⟨φ, ?_, ?_⟩
  · intro e₁ e₂ hne ⟨w, hw₁, hw₂⟩ hcol
    have hTne : Tof e₁ ≠ Tof e₂ := by
      intro heq
      apply hne
      apply Subtype.ext
      rw [← hTof_e e₁, ← hTof_e e₂, heq]
    have hd := hdisj (Finset.mem_coe.2 (hTof_mem e₁)) (Finset.mem_coe.2 (hTof_mem e₂)) hTne
    have h1 : AugEdge.req w (φ e₁) ∈ triEdges (Tof e₁) :=
      (mem_triEdges_req (Tof e₁) w (φ e₁)).2 ⟨by rw [hTof_e e₁]; exact hw₁, rfl⟩
    have h2 : AugEdge.req w (φ e₁) ∈ triEdges (Tof e₂) :=
      (mem_triEdges_req (Tof e₂) w (φ e₁)).2 ⟨by rw [hTof_e e₂]; exact hw₂, hcol⟩
    exact Finset.disjoint_left.1 hd h1 h2
  · intro v c
    constructor
    · intro hc
      have hmem : AugEdge.req v c ∈ 𝒯.biUnion triEdges := by
        rw [hunion]
        exact (mem_augEdges_req inst v c).2 hc
      rcases Finset.mem_biUnion.1 hmem with ⟨T, hT, hreq⟩
      rcases (mem_triEdges_req T v c).1 hreq with ⟨hvT, hcT⟩
      have hTe : T.e ∈ inst.C.edgeSet := (hall T hT).1
      rcases Sym2.mem_iff_exists.1 hvT with ⟨u, hu⟩
      have hadj : inst.C.Adj v u := by
        rw [hu] at hTe
        exact inst.C.mem_edgeSet.1 hTe
      let e : inst.C.edgeSet := ⟨s(v, u), inst.C.mem_edgeSet.2 hadj⟩
      have hTeq : Tof e = T := by
        by_contra hne
        have hd := hdisj (Finset.mem_coe.2 (hTof_mem e)) (Finset.mem_coe.2 hT) hne
        have h1 : AugEdge.real T.e ∈ triEdges (Tof e) :=
          (mem_triEdges_real (Tof e) T.e).2 (by rw [hTof_e e]; exact hu)
        have h2 : AugEdge.real T.e ∈ triEdges T :=
          (mem_triEdges_real T T.e).2 rfl
        exact Finset.disjoint_left.1 hd h1 h2
      exact ⟨u, hadj, by dsimp [φ]; rw [hTeq, ← hcT]⟩
    · rintro ⟨u, hadj, rfl⟩
      let e : inst.C.edgeSet := ⟨s(v, u), inst.C.mem_edgeSet.2 hadj⟩
      have hallT := hall (Tof e) (hTof_mem e)
      exact hallT.2 v (by rw [hTof_e e]; exact Sym2.mem_mk_left v u)

/-! ### Quantitative Degree, Palette, and Walk Estimates -/

/-- Minimum degree bound `d_C(u) ≥ (1/5) m` from the `3`-walk hypothesis `inst.hwalks`. -/
lemma minDegree_ge (hm : 0 < inst.m) (u : Fin inst.m) :
    (1 : ℝ) / 5 * (inst.m : ℝ) ≤
      ((@SimpleGraph.degree _ inst.C u (by classical infer_instance) : ℕ) : ℝ) := by
  classical
  have hw := inst.hwalks u u
  have hcard_le :
      (Finset.univ.filter fun xy : Fin inst.m × Fin inst.m =>
        inst.C.Adj u xy.1 ∧ inst.C.Adj xy.1 xy.2 ∧ inst.C.Adj xy.2 u).card ≤
      (@SimpleGraph.degree _ inst.C u (by classical infer_instance)) * inst.m := by
    rw [← inst.C.card_neighborFinset_eq_degree]
    have hsub :
        (Finset.univ.filter fun xy : Fin inst.m × Fin inst.m =>
          inst.C.Adj u xy.1 ∧ inst.C.Adj xy.1 xy.2 ∧ inst.C.Adj xy.2 u) ⊆
        (inst.C.neighborFinset u) ×ˢ (Finset.univ : Finset (Fin inst.m)) := by
      intro xy hxy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        SimpleGraph.mem_neighborFinset, and_true] at hxy ⊢
      exact hxy.1
    calc
      _ ≤ ((inst.C.neighborFinset u) ×ˢ (Finset.univ : Finset (Fin inst.m))).card :=
        Finset.card_le_card hsub
      _ = (inst.C.neighborFinset u).card * inst.m := by simp [Finset.card_product]
  have hreal : (1 : ℝ) / 5 * ((inst.m : ℝ) ^ 2) ≤
      ((@SimpleGraph.degree _ inst.C u (by classical infer_instance) : ℕ) : ℝ) * (inst.m : ℝ) := by
    have h1 : (((Finset.univ.filter fun xy : Fin inst.m × Fin inst.m =>
          inst.C.Adj u xy.1 ∧ inst.C.Adj xy.1 xy.2 ∧ inst.C.Adj xy.2 u).card : ℕ) : ℝ) ≤
        ((@SimpleGraph.degree _ inst.C u (by classical infer_instance) : ℕ) : ℝ) * (inst.m : ℝ) := by
      exact_mod_cast hcard_le
    exact hw.trans h1
  have hm_pos : (0 : ℝ) < (inst.m : ℝ) := Nat.cast_pos.2 hm
  nlinarith

lemma palette_card_ge (hm : 0 < inst.m) (u : Fin inst.m) :
    (1 : ℝ) / 5 * (inst.m : ℝ) ≤ ((inst.P u).card : ℝ) := by
  rw [inst.hdeg u]
  exact minDegree_ge inst hm u

lemma palette_card_lt_m (u : Fin inst.m) : (inst.P u).card ≤ inst.m := by
  classical
  rw [inst.hdeg u, ← inst.C.card_neighborFinset_eq_degree]
  exact le_trans (Finset.card_le_univ _) (by simp)

lemma Q₀_ge (hm : 0 < inst.m) : (1 : ℝ) / 5 * (inst.m : ℝ) ≤ (inst.Q₀ : ℝ) := by
  let u₀ : Fin inst.m := ⟨0, hm⟩
  have h1 := palette_card_ge inst hm u₀
  have h2 : ((inst.P u₀).card : ℝ) ≤ (inst.Q₀ : ℝ) := by
    exact_mod_cast (le_trans (Finset.card_le_univ _) (by simp))
  exact h1.trans h2

lemma Q₀_le (hm : 0 < inst.m) : (inst.Q₀ : ℝ) ≤ (1 + η_p) * (inst.m : ℝ) := by
  let u₀ : Fin inst.m := ⟨0, hm⟩
  have hle : (inst.P u₀).card ≤ inst.Q₀ := le_trans (Finset.card_le_univ _) (by simp)
  have hrow := inst.hrow_omit u₀
  rw [Nat.cast_sub hle] at hrow
  have hpm : ((inst.P u₀).card : ℝ) ≤ (inst.m : ℝ) := by exact_mod_cast palette_card_lt_m inst u₀
  linarith

lemma palette_card_ge_Q₀_sub (u : Fin inst.m) :
    (inst.Q₀ : ℝ) - η_p * (inst.m : ℝ) ≤ ((inst.P u).card : ℝ) := by
  have hle : (inst.P u).card ≤ inst.Q₀ := le_trans (Finset.card_le_univ _) (by simp)
  have hrow := inst.hrow_omit u
  rw [Nat.cast_sub hle] at hrow
  linarith

lemma commonPalette_card_ge (u v : Fin inst.m) :
    (inst.Q₀ : ℝ) - 2 * η_p * (inst.m : ℝ) ≤ ((inst.P u ∩ inst.P v).card : ℝ) := by
  have hsub : (Finset.univ : Finset (Fin inst.Q₀)) \ (inst.P u ∩ inst.P v) ⊆
      ((Finset.univ : Finset (Fin inst.Q₀)) \ inst.P u) ∪
      ((Finset.univ : Finset (Fin inst.Q₀)) \ inst.P v) := by
    intro c hc
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter,
      Finset.mem_union] at hc ⊢
    tauto
  have hcard : inst.Q₀ - (inst.P u ∩ inst.P v).card ≤
      (inst.Q₀ - (inst.P u).card) + (inst.Q₀ - (inst.P v).card) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      ((Finset.univ : Finset (Fin inst.Q₀)) \ inst.P u)
      ((Finset.univ : Finset (Fin inst.Q₀)) \ inst.P v)
    have h3 := h1.trans h2
    simp only [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at h3
    exact h3
  have hle : (inst.P u ∩ inst.P v).card ≤ inst.Q₀ :=
    le_trans (Finset.card_le_univ _) (by simp)
  have hreal : (inst.Q₀ : ℝ) - ((inst.P u ∩ inst.P v).card : ℝ) ≤
      ((inst.Q₀ - (inst.P u).card : ℕ) : ℝ) + ((inst.Q₀ - (inst.P v).card : ℕ) : ℝ) := by
    rw [← Nat.cast_sub hle]
    exact_mod_cast hcard
  linarith [inst.hrow_omit u, inst.hrow_omit v]

/-- Counting surviving `3`-walks `(u, x, y, v)` avoiding forbidden vertex sets `bad₁, bad₂`
and a forbidden real edge set `F` of maximum real degree `≤ s`. -/
lemma walks_surviving_exclusions (u v : Fin inst.m)
    (bad₁ bad₂ : Finset (Fin inst.m))
    (F : Finset (AugEdge inst.m inst.Q₀)) (s : ℕ)
    (hF : ∀ w : Fin inst.m, realDeg F w ≤ s) :
    (1 : ℝ) / 5 * ((inst.m : ℝ) ^ 2) -
      (((bad₁.card + bad₂.card + 3 * s : ℕ) : ℝ) * (inst.m : ℝ)) ≤
      (((Finset.univ.filter fun xy : Fin inst.m × Fin inst.m =>
          inst.C.Adj u xy.1 ∧ inst.C.Adj xy.1 xy.2 ∧ inst.C.Adj xy.2 v ∧
          xy.1 ∉ bad₁ ∧ xy.2 ∉ bad₂ ∧
          AugEdge.real s(u, xy.1) ∉ F ∧
          AugEdge.real s(xy.1, xy.2) ∉ F ∧
          AugEdge.real s(xy.2, v) ∉ F).card : ℕ) : ℝ) := by
  classical
  let W := Finset.univ.filter fun xy : Fin inst.m × Fin inst.m =>
    inst.C.Adj u xy.1 ∧ inst.C.Adj xy.1 xy.2 ∧ inst.C.Adj xy.2 v
  let G := Finset.univ.filter fun xy : Fin inst.m × Fin inst.m =>
    inst.C.Adj u xy.1 ∧ inst.C.Adj xy.1 xy.2 ∧ inst.C.Adj xy.2 v ∧
    xy.1 ∉ bad₁ ∧ xy.2 ∉ bad₂ ∧
    AugEdge.real s(u, xy.1) ∉ F ∧
    AugEdge.real s(xy.1, xy.2) ∉ F ∧
    AugEdge.real s(xy.2, v) ∉ F
  let B₁ := bad₁ ×ˢ (Finset.univ : Finset (Fin inst.m))
  let B₂ := (Finset.univ : Finset (Fin inst.m)) ×ˢ bad₂
  let B₃ := (Finset.univ.filter fun x : Fin inst.m => AugEdge.real s(u, x) ∈ F) ×ˢ
    (Finset.univ : Finset (Fin inst.m))
  let B₄ := Finset.univ.filter fun xy : Fin inst.m × Fin inst.m => AugEdge.real s(xy.1, xy.2) ∈ F
  let B₅ := (Finset.univ : Finset (Fin inst.m)) ×ˢ
    (Finset.univ.filter fun y : Fin inst.m => AugEdge.real s(y, v) ∈ F)
  have hsub : W ⊆ G ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ := by
    intro xy hxy
    simp only [W, G, B₁, B₂, B₃, B₄, B₅, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, and_true] at hxy ⊢
    by_cases h1 : xy.1 ∈ bad₁
    · left; left; left; left; right; exact h1
    by_cases h2 : xy.2 ∈ bad₂
    · left; left; left; right; exact h2
    by_cases h3 : AugEdge.real s(u, xy.1) ∈ F
    · left; left; right; exact h3
    by_cases h4 : AugEdge.real s(xy.1, xy.2) ∈ F
    · left; right; exact h4
    by_cases h5 : AugEdge.real s(xy.2, v) ∈ F
    · right; exact h5
    left; left; left; left; left
    exact ⟨hxy.1, hxy.2.1, hxy.2.2, h1, h2, h3, h4, h5⟩
  have hB₁ : B₁.card = bad₁.card * inst.m := by simp [B₁]
  have hB₂ : B₂.card = inst.m * bad₂.card := by simp [B₂]
  have hfilt_le : ∀ w : Fin inst.m,
      (Finset.univ.filter fun x : Fin inst.m => AugEdge.real s(w, x) ∈ F).card ≤ realDeg F w := by
    intro w
    unfold realDeg
    refine Finset.card_le_card_of_injOn (fun x => AugEdge.real s(w, x)) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hx, Sym2.mem_mk_left w x⟩
    · intro x₁ _ x₂ _ heq
      have hsym : s(w, x₁) = s(w, x₂) := by injection heq
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
  have hB₃ : B₃.card ≤ s * inst.m := by
    simp only [B₃, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right inst.m ((hfilt_le u).trans (hF u))
  have hB₅ : B₅.card ≤ inst.m * s := by
    simp only [B₅, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hsw : (Finset.univ.filter fun y : Fin inst.m => AugEdge.real s(y, v) ∈ F) =
        (Finset.univ.filter fun y : Fin inst.m => AugEdge.real s(v, y) ∈ F) := by
      ext y; simp [Sym2.eq_swap]
    rw [hsw]
    exact Nat.mul_le_mul_left inst.m ((hfilt_le v).trans (hF v))
  have hB₄ : B₄.card ≤ inst.m * s := by
    have hcard_eq : B₄.card =
        ∑ x : Fin inst.m, (Finset.univ.filter fun y : Fin inst.m => AugEdge.real s(x, y) ∈ F).card := by
      have hpart : B₄ = Finset.univ.biUnion fun x : Fin inst.m =>
          (Finset.univ.filter fun y : Fin inst.m => AugEdge.real s(x, y) ∈ F).image (fun y => (x, y)) := by
        ext ⟨x, y⟩
        simp [B₄]
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.card_image_of_injective _ (fun y₁ y₂ h => by injection h)]
      · intro x₁ _ x₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_image] at hp1 hp2
        rcases hp1 with ⟨y₁, _, rfl⟩
        rcases hp2 with ⟨y₂, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
    rw [hcard_eq]
    calc
      ∑ x : Fin inst.m, (Finset.univ.filter fun y : Fin inst.m => AugEdge.real s(x, y) ∈ F).card
          ≤ ∑ _x : Fin inst.m, s := Finset.sum_le_sum fun x _ => (hfilt_le x).trans (hF x)
      _ = inst.m * s := by simp
  have hWle : W.card ≤ G.card + (bad₁.card + bad₂.card + 3 * s) * inst.m := by
    have hu := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le (G ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄) B₅
    have hu2 := Finset.card_union_le (G ∪ B₁ ∪ B₂ ∪ B₃) B₄
    have hu3 := Finset.card_union_le (G ∪ B₁ ∪ B₂) B₃
    have hu4 := Finset.card_union_le (G ∪ B₁) B₂
    have hu5 := Finset.card_union_le G B₁
    have htot : W.card ≤ G.card + B₁.card + B₂.card + B₃.card + B₄.card + B₅.card := by omega
    nlinarith
  have hw := inst.hwalks u v
  have hreal : (W.card : ℝ) ≤ (G.card : ℝ) + ((bad₁.card + bad₂.card + 3 * s : ℕ) : ℝ) * (inst.m : ℝ) := by
    exact_mod_cast hWle
  change (1 : ℝ) / 5 * ((inst.m : ℝ) ^ 2) -
      (((bad₁.card + bad₂.card + 3 * s : ℕ) : ℝ) * (inst.m : ℝ)) ≤ (G.card : ℝ)
  change (1 : ℝ) / 5 * ((inst.m : ℝ) ^ 2) ≤ (W.card : ℝ) at hw
  linarith

end Instance

end TCC4.M6
