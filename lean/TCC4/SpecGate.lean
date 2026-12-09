module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Spec-Gate for `Total coloring with three colors above the chromatic index`

This module states all main theorems directly on Mathlib's `SimpleGraph V`
(`G.edgeSet`, `Sym2 V`, `SimpleGraph.maxDegree`, `Nat.choose`) with zero
internal proof dependencies:
- **Theorem 1** (`TotalColoringStmt`):
  `χ''(G) ≤ χ'(G) + 3 ≤ Δ(G) + 4` for all sufficiently large `Δ(G)`, and
  `χ''(G) ≤ Δ(G) + 3` in Class 1 (`χ'(G) = Δ(G)`).
- **Theorem 2(a)** (`PrescribedSeedSparseStmt`):
  Prescribed proper edge coloring `φ : E(G) → Fin q` (`q ≥ Δ + 1`) on graphs
  with `e(G[N(v)]) ≤ (1 - ε) * C(Δ, 2)` admits a proper `f : V → Fin q` with
  incoming load `I_f(w) ≤ 2` everywhere.
- **Theorem 2(b)** (`PrescribedSeedSurplusStmt`):
  Same conclusion without neighborhood sparsity whenever `q ≥ (1 + λ) * Δ`.
- **Corollary** (`PrescribedSeedCorollaryStmt`):
  Under Theorem 2(a), every optimal proper edge coloring extends to a
  `(χ'(G) + 3)`-total coloring by recoloring only the conflict edges, and the
  conflict graph has maximum degree at most `3` with every component having at
  most as many edges as vertices (tree or unicyclic).
-/

namespace TCC4.SpecGate

universe u v

/-! ### 1. Core Graph Coloring Definitions -/

/-- A proper vertex coloring `fv : V → Fin K`: adjacent vertices receive distinct colors. -/
def IsProperVertexColoring {V : Type u} (G : SimpleGraph V) (K : ℕ)
    (fv : V → Fin K) : Prop :=
  ∀ u v : V, G.Adj u v → fv u ≠ fv v

/-- A proper edge coloring `fe : G.edgeSet → Fin Q`: distinct edges sharing a
vertex receive distinct colors. -/
def IsProperEdgeColoring {V : Type u} (G : SimpleGraph V) (Q : ℕ)
    (fe : G.edgeSet → Fin Q) : Prop :=
  ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
    (∃ w : V, w ∈ (e₁ : Sym2 V) ∧ w ∈ (e₂ : Sym2 V)) → fe e₁ ≠ fe e₂

/-- A proper total coloring `(fv, fe)` with `K` colors: adjacent vertices,
adjacent edges, and incident vertex–edge pairs receive distinct colors. -/
def IsTotalColoring {V : Type u} (G : SimpleGraph V) (K : ℕ)
    (fv : V → Fin K) (fe : G.edgeSet → Fin K) : Prop :=
  IsProperVertexColoring G K fv ∧
  IsProperEdgeColoring G K fe ∧
  ∀ (w : V) (e : G.edgeSet), w ∈ (e : Sym2 V) → fv w ≠ fe e

/-- Existence of a proper `Q`-edge coloring of `G`. -/
def HasEdgeColoring {V : Type u} (G : SimpleGraph V) (Q : ℕ) : Prop :=
  ∃ fe : G.edgeSet → Fin Q, IsProperEdgeColoring G Q fe

/-- Existence of a proper `K`-total coloring of `G`. -/
def HasTotalColoring {V : Type u} (G : SimpleGraph V) (K : ℕ) : Prop :=
  ∃ (fv : V → Fin K) (fe : G.edgeSet → Fin K), IsTotalColoring G K fv fe

lemma HasEdgeColoring.mono {V : Type u} {G : SimpleGraph V} {q₁ q₂ : ℕ}
    (hle : q₁ ≤ q₂) (h : HasEdgeColoring G q₁) : HasEdgeColoring G q₂ := by
  rcases h with ⟨fe, hfe⟩
  refine ⟨fun e => Fin.castLE hle (fe e), ?_⟩
  intro e₁ e₂ hne hinc heq
  exact hfe e₁ e₂ hne hinc (Fin.castLE_injective hle heq)

lemma HasTotalColoring.mono {V : Type u} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : HasTotalColoring G k₁) : HasTotalColoring G k₂ := by
  rcases h with ⟨fv, fe, hfv, hfe, hinc⟩
  refine ⟨fun x => Fin.castLE hle (fv x), fun e => Fin.castLE hle (fe e), ?_, ?_, ?_⟩
  · intro x y hxy heq
    exact hfv x y hxy (Fin.castLE_injective hle heq)
  · intro e₁ e₂ hne hsh heq
    exact hfe e₁ e₂ hne hsh (Fin.castLE_injective hle heq)
  · intro x e hx heq
    exact hinc x e hx (Fin.castLE_injective hle heq)

lemma exists_hasEdgeColoring {V : Type u} [Fintype V] (G : SimpleGraph V) :
    ∃ Q : ℕ, HasEdgeColoring G Q := by
  classical
  refine ⟨Fintype.card G.edgeSet, Fintype.equivFin G.edgeSet, ?_⟩
  intro e₁ e₂ hne _ heq
  exact hne ((Fintype.equivFin G.edgeSet).injective heq)

lemma exists_hasTotalColoring {V : Type u} [Fintype V] (G : SimpleGraph V) :
    ∃ K : ℕ, HasTotalColoring G K := by
  classical
  let eAll := Fintype.equivFin (V ⊕ G.edgeSet)
  refine ⟨Fintype.card (V ⊕ G.edgeSet), fun x => eAll (.inl x), fun e => eAll (.inr e), ?_, ?_, ?_⟩
  · intro x y hxy heq
    have h := eAll.injective heq
    cases h
    exact G.loopless.irrefl x hxy
  · intro e₁ e₂ hne _ heq
    have h := eAll.injective heq
    cases h
    exact hne rfl
  · intro x e _ heq
    have h := eAll.injective heq
    cases h

/-- The chromatic index `χ'(G)` of a finite simple graph. -/
noncomputable def chromaticIndex {V : Type u} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (exists_hasEdgeColoring G)

/-- The total chromatic number `χ''(G)` of a finite simple graph. -/
noncomputable def totalChromaticNumber {V : Type u} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.find (exists_hasTotalColoring G)

lemma chromaticIndex_hasEdgeColoring {V : Type u} [Fintype V] (G : SimpleGraph V) :
    HasEdgeColoring G (chromaticIndex G) := by
  classical
  exact Nat.find_spec (exists_hasEdgeColoring G)

lemma chromaticIndex_le_iff {V : Type u} [Fintype V] (G : SimpleGraph V) {q : ℕ} :
    chromaticIndex G ≤ q ↔ HasEdgeColoring G q := by
  classical
  constructor
  · intro hle
    exact (chromaticIndex_hasEdgeColoring G).mono hle
  · intro hq
    exact Nat.find_min' (exists_hasEdgeColoring G) hq

lemma totalChromaticNumber_hasTotalColoring {V : Type u} [Fintype V] (G : SimpleGraph V) :
    HasTotalColoring G (totalChromaticNumber G) := by
  classical
  exact Nat.find_spec (exists_hasTotalColoring G)

lemma totalChromaticNumber_le_iff {V : Type u} [Fintype V] (G : SimpleGraph V) {K : ℕ} :
    totalChromaticNumber G ≤ K ↔ HasTotalColoring G K := by
  classical
  constructor
  · intro hle
    exact (totalChromaticNumber_hasTotalColoring G).mono hle
  · intro hK
    exact Nat.find_min' (exists_hasTotalColoring G) hK

lemma maxDegree_le_chromaticIndex {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.maxDegree ≤ chromaticIndex G := by
  classical
  obtain ⟨fe, hfe⟩ := chromaticIndex_hasEdgeColoring G
  by_cases hne : Nonempty V
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    rw [hv, ← G.card_neighborFinset_eq_degree]
    let f : {u : V // u ∈ G.neighborFinset v} → Fin (chromaticIndex G) := fun u =>
      fe ⟨s(v, u.1), G.mem_edgeSet.2 ((G.mem_neighborFinset v u.1).1 u.2)⟩
    have hinj : Function.Injective f := by
      intro u₁ u₂ heq
      by_contra hne_u
      have hne_e :
          (⟨s(v, u₁.1), G.mem_edgeSet.2 ((G.mem_neighborFinset v u₁.1).1 u₁.2)⟩ : G.edgeSet) ≠
          ⟨s(v, u₂.1), G.mem_edgeSet.2 ((G.mem_neighborFinset v u₂.1).1 u₂.2)⟩ := by
        intro hsub
        have hsym : s(v, u₁.1) = s(v, u₂.1) := congrArg Subtype.val hsub
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨_, h12⟩ | ⟨_, h1v⟩
        · exact hne_u (Subtype.ext h12)
        · have hadj := (G.mem_neighborFinset v u₁.1).1 u₁.2
          rw [h1v] at hadj
          exact G.loopless.irrefl v hadj
      exact hfe _ _ hne_e ⟨v, Sym2.mem_mk_left v u₁.1, Sym2.mem_mk_left v u₂.1⟩ heq
    have hcard := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_coe, Fintype.card_fin] at hcard
    exact hcard
  · have : IsEmpty V := not_nonempty_iff.1 hne
    have h0 : G.maxDegree = 0 := by
      unfold SimpleGraph.maxDegree
      simp
    omega

/-! ### 2. Incoming Load, Neighborhood Sparsity, and Conflict Graph -/

/-- Incoming load `I_f(w) = |{v ∈ N(w) : f(v) = φ(vw)}|` at vertex `w`. -/
noncomputable def incomingLoad {V : Type u} [Fintype V] (G : SimpleGraph V) {q : ℕ}
    (φ : G.edgeSet → Fin q) (f : V → Fin q) (w : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun x : V =>
    ∃ h : G.Adj x w, f x = φ ⟨s(x, w), G.mem_edgeSet.2 h⟩).card

/-- Number of edges spanned by the open neighborhood `N(v)` of vertex `v`,
i.e., `e(G[N(v)])`. -/
noncomputable def neighborhoodEdgeCount {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : ℕ := by
  classical
  exact (G.edgeFinset.filter fun e => ∀ w ∈ e, G.Adj v w).card

/-- The conflict subgraph of `(G, φ, f)`: edges `uv` of `G` where either
`f(u) = φ(uv)` or `f(v) = φ(uv)`. -/
def conflictGraph {V : Type u} (G : SimpleGraph V) {q : ℕ}
    (φ : G.edgeSet → Fin q) (f : V → Fin q) : SimpleGraph V where
  Adj u w := ∃ h : G.Adj u w,
    f u = φ ⟨s(u, w), G.mem_edgeSet.2 h⟩ ∨ f w = φ ⟨s(u, w), G.mem_edgeSet.2 h⟩
  symm := ⟨fun u w ⟨h, hor⟩ => by
    refine ⟨h.symm, ?_⟩
    have heq : (⟨s(w, u), G.mem_edgeSet.2 h.symm⟩ : G.edgeSet) =
        ⟨s(u, w), G.mem_edgeSet.2 h⟩ := Subtype.ext Sym2.eq_swap
    rw [heq]
    exact hor.symm⟩
  loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩

/-- Every vertex in `H` has degree at most `3`. -/
def MaxDegreeLeThree {V : Type u} [Fintype V] (H : SimpleGraph V) : Prop := by
  classical
  exact ∀ w : V, (Finset.univ.filter fun u : V => H.Adj w u).card ≤ 3

/-- Every connected component of a finite graph `H` is a tree or unicyclic iff
every connected component `C` satisfies `|E(C)| ≤ |V(C)|`. -/
def EachComponentTreeOrUnicyclic {V : Type u} [Fintype V] (H : SimpleGraph V) : Prop := by
  classical
  exact ∀ c : H.ConnectedComponent,
    (H.edgeFinset.filter fun e => ∀ x ∈ e, H.connectedComponentMk x = c).card ≤
    (Finset.univ.filter fun x : V => H.connectedComponentMk x = c).card

/-! ### 3. Main Theorem Statements (Arbitrary `Fintype V` and `Fin N`) -/

/-- **Theorem 1** (`Total coloring with three colors above the chromatic index`):
There is an absolute integer `d₀` such that every finite simple graph `G` with
`Δ(G) ≥ d₀` satisfies `χ''(G) ≤ χ'(G) + 3 ≤ Δ(G) + 4`, and in particular
`χ''(G) ≤ Δ(G) + 3` in Class 1 (`χ'(G) = Δ(G)`). -/
def TotalColoringStmt : Prop :=
  ∃ d₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    d₀ ≤ G.maxDegree →
      totalChromaticNumber G ≤ chromaticIndex G + 3 ∧
      totalChromaticNumber G ≤ G.maxDegree + 4 ∧
      (chromaticIndex G = G.maxDegree → totalChromaticNumber G ≤ G.maxDegree + 3)

/-- `Fin N` specialization of Theorem 1. -/
def TotalColoringFinStmt : Prop :=
  ∃ d₀ : ℕ, ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
    d₀ ≤ G.maxDegree →
      totalChromaticNumber G ≤ chromaticIndex G + 3 ∧
      totalChromaticNumber G ≤ G.maxDegree + 4 ∧
      (chromaticIndex G = G.maxDegree → totalChromaticNumber G ≤ G.maxDegree + 3)

/-- **Theorem 2(a)** (Prescribed seed with sparse neighborhoods). -/
def PrescribedSeedSparseStmt : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ d₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      d₀ ≤ G.maxDegree →
      (∀ w : V, (neighborhoodEdgeCount G w : ℝ) ≤ (1 - ε) * ((G.maxDegree.choose 2 : ℕ) : ℝ)) →
      ∀ (q : ℕ) (φ : G.edgeSet → Fin q),
        G.maxDegree + 1 ≤ q →
        IsProperEdgeColoring G q φ →
        ∃ f : V → Fin q,
          IsProperVertexColoring G q f ∧ ∀ w : V, incomingLoad G φ f w ≤ 2

/-- `Fin N` specialization of Theorem 2(a). -/
def PrescribedSeedSparseFinStmt : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ d₀ : ℕ, ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      d₀ ≤ G.maxDegree →
      (∀ w : Fin N, (neighborhoodEdgeCount G w : ℝ) ≤ (1 - ε) * ((G.maxDegree.choose 2 : ℕ) : ℝ)) →
      ∀ (q : ℕ) (φ : G.edgeSet → Fin q),
        G.maxDegree + 1 ≤ q →
        IsProperEdgeColoring G q φ →
        ∃ f : Fin N → Fin q,
          IsProperVertexColoring G q f ∧ ∀ w : Fin N, incomingLoad G φ f w ≤ 2

/-- **Theorem 2(b)** (Prescribed seed with linear color surplus `q ≥ (1 + λ) d`). -/
def PrescribedSeedSurplusStmt : Prop :=
  ∀ lam : ℝ, 0 < lam →
    ∃ d₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      d₀ ≤ G.maxDegree →
      ∀ (q : ℕ) (φ : G.edgeSet → Fin q),
        (1 + lam) * (G.maxDegree : ℝ) ≤ (q : ℝ) →
        G.maxDegree + 1 ≤ q →
        IsProperEdgeColoring G q φ →
        ∃ f : V → Fin q,
          IsProperVertexColoring G q f ∧ ∀ w : V, incomingLoad G φ f w ≤ 2

/-- `Fin N` specialization of Theorem 2(b). -/
def PrescribedSeedSurplusFinStmt : Prop :=
  ∀ lam : ℝ, 0 < lam →
    ∃ d₀ : ℕ, ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      d₀ ≤ G.maxDegree →
      ∀ (q : ℕ) (φ : G.edgeSet → Fin q),
        (1 + lam) * (G.maxDegree : ℝ) ≤ (q : ℝ) →
        G.maxDegree + 1 ≤ q →
        IsProperEdgeColoring G q φ →
        ∃ f : Fin N → Fin q,
          IsProperVertexColoring G q f ∧ ∀ w : Fin N, incomingLoad G φ f w ≤ 2

/-- **Corollary to Theorem 2**: Under hypothesis (a), every prescribed optimal
edge coloring `φ : E(G) → Fin (χ'(G))` extends to a `(χ'(G) + 3)`-total coloring
by recoloring only conflict edges, and the conflict graph has `Δ ≤ 3` with every
component a tree or unicyclic. -/
def PrescribedSeedCorollaryStmt : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ d₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      d₀ ≤ G.maxDegree →
      (∀ w : V, (neighborhoodEdgeCount G w : ℝ) ≤ (1 - ε) * ((G.maxDegree.choose 2 : ℕ) : ℝ)) →
      ∀ (φ : G.edgeSet → Fin (chromaticIndex G)),
        IsProperEdgeColoring G (chromaticIndex G) φ →
        ∃ (fv : V → Fin (chromaticIndex G + 3))
          (fe : G.edgeSet → Fin (chromaticIndex G + 3)),
          IsTotalColoring G (chromaticIndex G + 3) fv fe ∧
          (∀ e : G.edgeSet,
            (∀ w ∈ (e : Sym2 V), fv w ≠ Fin.castLE (Nat.le_add_right _ 3) (φ e)) →
              fe e = Fin.castLE (Nat.le_add_right _ 3) (φ e)) ∧
          (let φ' : G.edgeSet → Fin (chromaticIndex G + 3) :=
              fun e => Fin.castLE (Nat.le_add_right _ 3) (φ e)
           let H := conflictGraph G φ' fv
           MaxDegreeLeThree H ∧
           EachComponentTreeOrUnicyclic H)

/-- `Fin N` specialization of the Corollary to Theorem 2. -/
def PrescribedSeedCorollaryFinStmt : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ d₀ : ℕ, ∀ (N : ℕ) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj],
      d₀ ≤ G.maxDegree →
      (∀ w : Fin N, (neighborhoodEdgeCount G w : ℝ) ≤ (1 - ε) * ((G.maxDegree.choose 2 : ℕ) : ℝ)) →
      ∀ (φ : G.edgeSet → Fin (chromaticIndex G)),
        IsProperEdgeColoring G (chromaticIndex G) φ →
        ∃ (fv : Fin N → Fin (chromaticIndex G + 3))
          (fe : G.edgeSet → Fin (chromaticIndex G + 3)),
          IsTotalColoring G (chromaticIndex G + 3) fv fe ∧
          (∀ e : G.edgeSet,
            (∀ w ∈ (e : Sym2 (Fin N)), fv w ≠ Fin.castLE (Nat.le_add_right _ 3) (φ e)) →
              fe e = Fin.castLE (Nat.le_add_right _ 3) (φ e)) ∧
          (let φ' : G.edgeSet → Fin (chromaticIndex G + 3) :=
              fun e => Fin.castLE (Nat.le_add_right _ 3) (φ e)
           let H := conflictGraph G φ' fv
           MaxDegreeLeThree H ∧
           EachComponentTreeOrUnicyclic H)

/-! ### 4. Isomorphism Transport & `Fin N → Type u` Lifting -/

lemma IsProperVertexColoring.comap_iso {V : Type u} {W : Type v}
    {G : SimpleGraph V} {G' : SimpleGraph W} (iso : G ≃g G')
    {K : ℕ} {fv' : W → Fin K} (h : IsProperVertexColoring G' K fv') :
    IsProperVertexColoring G K (fun x => fv' (iso x)) := by
  intro x y hxy
  exact h (iso x) (iso y) (iso.map_rel_iff.2 hxy)

lemma IsProperEdgeColoring.comap_iso {V : Type u} {W : Type v}
    {G : SimpleGraph V} {G' : SimpleGraph W} (iso : G ≃g G')
    {Q : ℕ} {fe' : G'.edgeSet → Fin Q} (h : IsProperEdgeColoring G' Q fe') :
    IsProperEdgeColoring G Q (fun e => fe' (iso.mapEdgeSet e)) := by
  intro e₁ e₂ hne ⟨x, hx₁, hx₂⟩
  apply h (iso.mapEdgeSet e₁) (iso.mapEdgeSet e₂)
  · exact fun heq => hne (iso.mapEdgeSet.injective heq)
  · exact ⟨iso x, Sym2.mem_map.2 ⟨x, hx₁, rfl⟩, Sym2.mem_map.2 ⟨x, hx₂, rfl⟩⟩

lemma IsTotalColoring.comap_iso {V : Type u} {W : Type v}
    {G : SimpleGraph V} {G' : SimpleGraph W} (iso : G ≃g G')
    {K : ℕ} {fv' : W → Fin K} {fe' : G'.edgeSet → Fin K}
    (h : IsTotalColoring G' K fv' fe') :
    IsTotalColoring G K (fun x => fv' (iso x)) (fun e => fe' (iso.mapEdgeSet e)) := by
  refine ⟨h.1.comap_iso iso, h.2.1.comap_iso iso, ?_⟩
  intro x e hx
  exact h.2.2 (iso x) (iso.mapEdgeSet e) (Sym2.mem_map.2 ⟨x, hx, rfl⟩)

lemma chromaticIndex_eq_of_iso {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (iso : G ≃g G') :
    chromaticIndex G = chromaticIndex G' := by
  apply le_antisymm
  · rw [chromaticIndex_le_iff]
    obtain ⟨fe', hfe'⟩ := chromaticIndex_hasEdgeColoring G'
    exact ⟨fun e => fe' (iso.mapEdgeSet e), hfe'.comap_iso iso⟩
  · rw [chromaticIndex_le_iff]
    obtain ⟨fe, hfe⟩ := chromaticIndex_hasEdgeColoring G
    exact ⟨fun e => fe (iso.symm.mapEdgeSet e), hfe.comap_iso iso.symm⟩

lemma totalChromaticNumber_eq_of_iso {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (iso : G ≃g G') :
    totalChromaticNumber G = totalChromaticNumber G' := by
  apply le_antisymm
  · rw [totalChromaticNumber_le_iff]
    obtain ⟨fv', fe', h'⟩ := totalChromaticNumber_hasTotalColoring G'
    exact ⟨fun x => fv' (iso x), fun e => fe' (iso.mapEdgeSet e), h'.comap_iso iso⟩
  · rw [totalChromaticNumber_le_iff]
    obtain ⟨fv, fe, h⟩ := totalChromaticNumber_hasTotalColoring G
    exact ⟨fun x => fv (iso.symm x), fun e => fe (iso.symm.mapEdgeSet e), h.comap_iso iso.symm⟩

lemma incomingLoad_comap_iso {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (iso : G ≃g G')
    {q : ℕ} (φ' : G'.edgeSet → Fin q) (f' : W → Fin q) (w : V) :
    incomingLoad G (fun e => φ' (iso.mapEdgeSet e)) (fun x => f' (iso x)) w =
      incomingLoad G' φ' f' (iso w) := by
  classical
  unfold incomingLoad
  refine Finset.card_bij (fun x _ => iso x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with ⟨hadj, heq⟩
    refine ⟨iso.map_rel_iff.2 hadj, ?_⟩
    have hmap : iso.mapEdgeSet ⟨s(x, w), G.mem_edgeSet.2 hadj⟩ =
        ⟨s(iso x, iso w), G'.mem_edgeSet.2 (iso.map_rel_iff.2 hadj)⟩ :=
      Subtype.ext rfl
    simpa [hmap] using heq
  · intro x₁ _ x₂ _ h
    exact iso.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with ⟨hadj, heq⟩
    refine ⟨iso.symm y, ?_, iso.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hadj' : G.Adj (iso.symm y) w := by
      rw [← iso.map_rel_iff, iso.apply_symm_apply]
      exact hadj
    refine ⟨hadj', ?_⟩
    have hmap : iso.mapEdgeSet ⟨s(iso.symm y, w), G.mem_edgeSet.2 hadj'⟩ =
        ⟨s(y, iso w), G'.mem_edgeSet.2 hadj⟩ := by
      apply Subtype.ext
      change Sym2.map iso s(iso.symm y, w) = s(y, iso w)
      simp
    simpa [hmap] using heq

lemma neighborhoodEdgeCount_iso {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (iso : G ≃g G') (w : V) :
    neighborhoodEdgeCount G w = neighborhoodEdgeCount G' (iso w) := by
  classical
  unfold neighborhoodEdgeCount
  refine Finset.card_bij (fun e _ => Sym2.map iso e) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he ⊢
    rcases he with ⟨hedge, hall⟩
    refine ⟨?_, ?_⟩
    · have hmap := (iso.mapEdgeSet ⟨e, hedge⟩).2
      exact hmap
    · intro y hy
      rcases Sym2.mem_map.1 hy with ⟨x, hx, rfl⟩
      exact iso.map_rel_iff.2 (hall x hx)
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective iso.injective heq
  · intro e' he'
    simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he'
    rcases he' with ⟨hedge', hall'⟩
    refine ⟨Sym2.map iso.symm e', ?_, ?_⟩
    · simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
      refine ⟨(iso.symm.mapEdgeSet ⟨e', hedge'⟩).2, ?_⟩
      intro x hx
      rcases Sym2.mem_map.1 hx with ⟨y, hy, rfl⟩
      rw [← iso.map_rel_iff, iso.apply_symm_apply]
      exact hall' y hy
    · rw [Sym2.map_map]
      have hid : (iso : V → W) ∘ (iso.symm : W → V) = id := funext iso.apply_symm_apply
      rw [hid, Sym2.map_id]; rfl

/-- Lift Theorem 1 from `Fin N` to arbitrary `Fintype V`. -/
theorem lift_totalColoring : TotalColoringFinStmt → TotalColoringStmt.{u} := by
  intro hfin
  obtain ⟨d₀, hd₀⟩ := hfin
  refine ⟨d₀, fun {V} _ G _ hdeg => ?_⟩
  classical
  let N := Fintype.card V
  let G' := G.overFin (rfl : Fintype.card V = N)
  let iso := G.overFinIso (rfl : Fintype.card V = N)
  have hdeg' : d₀ ≤ G'.maxDegree := by rwa [← iso.maxDegree_eq]
  have hres := hd₀ N G' hdeg'
  rw [chromaticIndex_eq_of_iso iso, totalChromaticNumber_eq_of_iso iso, iso.maxDegree_eq]
  exact hres

/-- Lift Theorem 2(a) from `Fin N` to arbitrary `Fintype V`. -/
theorem lift_prescribedSeedSparse :
    PrescribedSeedSparseFinStmt → PrescribedSeedSparseStmt.{u} := by
  intro hfin ε hε
  obtain ⟨d₀, hd₀⟩ := hfin ε hε
  refine ⟨d₀, fun {V} _ G _ hdeg hsp q φ hq hφ => ?_⟩
  classical
  let N := Fintype.card V
  let G' := G.overFin (rfl : Fintype.card V = N)
  let iso := G.overFinIso (rfl : Fintype.card V = N)
  have hdeg' : d₀ ≤ G'.maxDegree := by rwa [← iso.maxDegree_eq]
  have hsp' : ∀ w : Fin N,
      (neighborhoodEdgeCount G' w : ℝ) ≤ (1 - ε) * ((G'.maxDegree.choose 2 : ℕ) : ℝ) := by
    intro w
    have h1 := hsp (iso.symm w)
    rw [neighborhoodEdgeCount_iso iso (iso.symm w), iso.apply_symm_apply, iso.maxDegree_eq] at h1
    exact h1
  have hq' : G'.maxDegree + 1 ≤ q := by rwa [← iso.maxDegree_eq]
  let φ' : G'.edgeSet → Fin q := fun e => φ (iso.symm.mapEdgeSet e)
  have hφ' : IsProperEdgeColoring G' q φ' := hφ.comap_iso iso.symm
  obtain ⟨f', hf'p, hf'load⟩ := hd₀ N G' hdeg' hsp' q φ' hq' hφ'
  refine ⟨fun x => f' (iso x), hf'p.comap_iso iso, ?_⟩
  intro w
  have hφeq : (fun e : G.edgeSet => φ' (iso.mapEdgeSet e)) = φ := by
    funext e
    dsimp [φ']
    congr 1
    apply Subtype.ext
    change Sym2.map iso.symm (Sym2.map iso (e : Sym2 V)) = (e : Sym2 V)
    rw [Sym2.map_map]
    have hid : (iso.symm : Fin N → V) ∘ (iso : V → Fin N) = id := funext iso.symm_apply_apply
    rw [hid, Sym2.map_id]; rfl
  have hload := incomingLoad_comap_iso iso φ' f' w
  rw [hφeq] at hload
  rw [hload]
  exact hf'load (iso w)

/-- Lift Theorem 2(b) from `Fin N` to arbitrary `Fintype V`. -/
theorem lift_prescribedSeedSurplus :
    PrescribedSeedSurplusFinStmt → PrescribedSeedSurplusStmt.{u} := by
  intro hfin lam hlam
  obtain ⟨d₀, hd₀⟩ := hfin lam hlam
  refine ⟨d₀, fun {V} _ G _ hdeg q φ hsur hq hφ => ?_⟩
  classical
  let N := Fintype.card V
  let G' := G.overFin (rfl : Fintype.card V = N)
  let iso := G.overFinIso (rfl : Fintype.card V = N)
  have hdeg' : d₀ ≤ G'.maxDegree := by rwa [← iso.maxDegree_eq]
  have hsur' : (1 + lam) * (G'.maxDegree : ℝ) ≤ (q : ℝ) := by rwa [← iso.maxDegree_eq]
  have hq' : G'.maxDegree + 1 ≤ q := by rwa [← iso.maxDegree_eq]
  let φ' : G'.edgeSet → Fin q := fun e => φ (iso.symm.mapEdgeSet e)
  have hφ' : IsProperEdgeColoring G' q φ' := hφ.comap_iso iso.symm
  obtain ⟨f', hf'p, hf'load⟩ := hd₀ N G' hdeg' q φ' hsur' hq' hφ'
  refine ⟨fun x => f' (iso x), hf'p.comap_iso iso, ?_⟩
  intro w
  have hφeq : (fun e : G.edgeSet => φ' (iso.mapEdgeSet e)) = φ := by
    funext e
    dsimp [φ']
    congr 1
    apply Subtype.ext
    change Sym2.map iso.symm (Sym2.map iso (e : Sym2 V)) = (e : Sym2 V)
    rw [Sym2.map_map]
    have hid : (iso.symm : Fin N → V) ∘ (iso : V → Fin N) = id := funext iso.symm_apply_apply
    rw [hid, Sym2.map_id]; rfl
  have hload := incomingLoad_comap_iso iso φ' f' w
  rw [hφeq] at hload
  rw [hload]
  exact hf'load (iso w)

/-- Lift Corollary to Theorem 2 from `Fin N` to arbitrary `Fintype V`. -/
theorem lift_prescribedSeedCorollary :
    PrescribedSeedCorollaryFinStmt → PrescribedSeedCorollaryStmt.{u} := by
  intro hfin ε hε
  obtain ⟨d₀, hd₀⟩ := hfin ε hε
  refine ⟨d₀, fun {V} _ G _ hdeg hsp φ hφ => ?_⟩
  classical
  let N := Fintype.card V
  let G' := G.overFin (rfl : Fintype.card V = N)
  let iso := G.overFinIso (rfl : Fintype.card V = N)
  have hdeg' : d₀ ≤ G'.maxDegree := by rwa [← iso.maxDegree_eq]
  have hsp' : ∀ w : Fin N,
      (neighborhoodEdgeCount G' w : ℝ) ≤ (1 - ε) * ((G'.maxDegree.choose 2 : ℕ) : ℝ) := by
    intro w
    have h1 := hsp (iso.symm w)
    rw [neighborhoodEdgeCount_iso iso (iso.symm w), iso.apply_symm_apply, iso.maxDegree_eq] at h1
    exact h1
  have hchi : chromaticIndex G = chromaticIndex G' := chromaticIndex_eq_of_iso iso
  let φ' : G'.edgeSet → Fin (chromaticIndex G') := fun e =>
    Fin.cast hchi (φ (iso.symm.mapEdgeSet e))
  have hφ' : IsProperEdgeColoring G' (chromaticIndex G') φ' := by
    intro e₁ e₂ hne hinc heq
    exact (hφ.comap_iso iso.symm) e₁ e₂ hne hinc (Fin.cast_injective hchi heq)
  obtain ⟨fv', fe', htot', hkeep', hdegH', hcompH'⟩ := hd₀ N G' hdeg' hsp' φ' hφ'
  let fv : V → Fin (chromaticIndex G + 3) := fun x =>
    Fin.cast (by omega : chromaticIndex G' + 3 = chromaticIndex G + 3) (fv' (iso x))
  let fe : G.edgeSet → Fin (chromaticIndex G + 3) := fun e =>
    Fin.cast (by omega : chromaticIndex G' + 3 = chromaticIndex G + 3) (fe' (iso.mapEdgeSet e))
  have htot : IsTotalColoring G (chromaticIndex G + 3) fv fe := by
    have ht := htot'.comap_iso iso
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy heq
      exact ht.1 x y hxy (Fin.cast_injective _ heq)
    · intro e₁ e₂ hne hinc heq
      exact ht.2.1 e₁ e₂ hne hinc (Fin.cast_injective _ heq)
    · intro x e hx heq
      exact ht.2.2 x e hx (Fin.cast_injective _ heq)
  have hsymm_map : ∀ e : G.edgeSet, iso.symm.mapEdgeSet (iso.mapEdgeSet e) = e := by
    intro e
    apply Subtype.ext
    change Sym2.map iso.symm (Sym2.map iso (e : Sym2 V)) = (e : Sym2 V)
    rw [Sym2.map_map]
    have hid : (iso.symm : Fin N → V) ∘ (iso : V → Fin N) = id := funext iso.symm_apply_apply
    rw [hid, Sym2.map_id]; rfl
  have hkeep : ∀ e : G.edgeSet,
      (∀ w ∈ (e : Sym2 V), fv w ≠ Fin.castLE (Nat.le_add_right _ 3) (φ e)) →
        fe e = Fin.castLE (Nat.le_add_right _ 3) (φ e) := by
    intro e hall
    have hall' : ∀ w' ∈ ((iso.mapEdgeSet e : G'.edgeSet) : Sym2 (Fin N)),
        fv' w' ≠ Fin.castLE (Nat.le_add_right _ 3) (φ' (iso.mapEdgeSet e)) := by
      intro w' hw' heq'
      rcases Sym2.mem_map.1 hw' with ⟨w, hw, rfl⟩
      apply hall w hw
      apply Fin.ext
      have hval := congrArg Fin.val heq'
      simp only [Fin.val_castLE, Fin.val_cast, φ', hsymm_map] at hval
      exact hval
    have hke := hkeep' (iso.mapEdgeSet e) hall'
    apply Fin.ext
    have hval := congrArg Fin.val hke
    simp only [Fin.val_castLE, Fin.val_cast, φ', hsymm_map] at hval
    simpa only [fe, Fin.val_cast, Fin.val_castLE] using hval
  let φ_lift : G.edgeSet → Fin (chromaticIndex G + 3) :=
    fun e => Fin.castLE (Nat.le_add_right _ 3) (φ e)
  let φ'_lift : G'.edgeSet → Fin (chromaticIndex G' + 3) :=
    fun e => Fin.castLE (Nat.le_add_right _ 3) (φ' e)
  let H := conflictGraph G φ_lift fv
  let H' := conflictGraph G' φ'_lift fv'
  have hisoH : H ≃g H' :=
    { toEquiv := iso.toEquiv
      map_rel_iff' := by
        intro x y
        constructor
        · intro ⟨hadj', hor'⟩
          have hadj : G.Adj x y := iso.map_rel_iff.1 hadj'
          refine ⟨hadj, ?_⟩
          have hmap : iso.mapEdgeSet ⟨s(x, y), G.mem_edgeSet.2 hadj⟩ =
              ⟨s(iso x, iso y), G'.mem_edgeSet.2 hadj'⟩ := Subtype.ext rfl
          have hback := hsymm_map ⟨s(x, y), G.mem_edgeSet.2 hadj⟩
          rw [hmap] at hback
          rcases hor' with h1 | h2
          · left
            apply Fin.ext
            have hv := congrArg Fin.val h1
            simp only [φ'_lift, φ', Fin.val_castLE, Fin.val_cast, RelIso.coe_fn_toEquiv] at hv
            rw [hback] at hv
            exact hv
          · right
            apply Fin.ext
            have hv := congrArg Fin.val h2
            simp only [φ'_lift, φ', Fin.val_castLE, Fin.val_cast, RelIso.coe_fn_toEquiv] at hv
            rw [hback] at hv
            exact hv
        · intro ⟨hadj, hor⟩
          have hadj' : G'.Adj (iso x) (iso y) := iso.map_rel_iff.2 hadj
          refine ⟨hadj', ?_⟩
          have hmap : iso.mapEdgeSet ⟨s(x, y), G.mem_edgeSet.2 hadj⟩ =
              ⟨s(iso x, iso y), G'.mem_edgeSet.2 hadj'⟩ := Subtype.ext rfl
          have hback := hsymm_map ⟨s(x, y), G.mem_edgeSet.2 hadj⟩
          rw [hmap] at hback
          rcases hor with h1 | h2
          · left
            apply Fin.ext
            have hv := congrArg Fin.val h1
            simp only [fv, φ_lift, Fin.val_cast, Fin.val_castLE] at hv
            simp only [φ'_lift, φ', Fin.val_castLE, Fin.val_cast, RelIso.coe_fn_toEquiv]
            rw [hback]
            exact hv
          · right
            apply Fin.ext
            have hv := congrArg Fin.val h2
            simp only [fv, φ_lift, Fin.val_cast, Fin.val_castLE] at hv
            simp only [φ'_lift, φ', Fin.val_castLE, Fin.val_cast, RelIso.coe_fn_toEquiv]
            rw [hback]
            exact hv }
  refine ⟨fv, fe, htot, hkeep, ?_, ?_⟩
  · intro w
    classical
    have hcard : (Finset.univ.filter fun u : V => H.Adj w u).card =
        (Finset.univ.filter fun u' : Fin N => H'.Adj (hisoH w) u').card := by
      refine Finset.card_bij (fun u _ => hisoH u) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hisoH.map_rel_iff.2 hu
      · intro u₁ _ u₂ _ h
        exact hisoH.injective h
      · intro u' hu'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu'
        refine ⟨hisoH.symm u', ?_, hisoH.apply_symm_apply u'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hisoH.map_rel_iff, hisoH.apply_symm_apply]
        exact hu'
    change (Finset.univ.filter fun u : V => H.Adj w u).card ≤ 3
    rw [hcard]
    convert hdegH' (hisoH w)
  · intro c
    classical
    let c' : H'.ConnectedComponent := c.map hisoH.toHom
    have hreach_iff : ∀ x : V, H.connectedComponentMk x = c ↔
        H'.connectedComponentMk (hisoH x) = c' := by
      intro x
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ r =>
        dsimp only [c']
        change H.connectedComponentMk x = H.connectedComponentMk r ↔
          H'.connectedComponentMk (hisoH x) = (H.connectedComponentMk r).map hisoH.toHom
        rw [SimpleGraph.ConnectedComponent.map_mk]
        simp only [SimpleGraph.ConnectedComponent.eq]
        constructor
        · intro hr
          exact hr.map hisoH.toHom
        · intro hr'
          have hback := hr'.map hisoH.symm.toHom
          simpa using hback
    have hE :
        (H.edgeFinset.filter fun e => ∀ x ∈ e, H.connectedComponentMk x = c).card =
        (H'.edgeFinset.filter fun e' => ∀ x' ∈ e', H'.connectedComponentMk x' = c').card := by
      refine Finset.card_bij (fun e _ => Sym2.map hisoH e) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he ⊢
        refine ⟨(hisoH.mapEdgeSet ⟨e, he.1⟩).2, ?_⟩
        intro y hy
        rcases Sym2.mem_map.1 hy with ⟨x, hx, rfl⟩
        exact (hreach_iff x).1 (he.2 x hx)
      · intro e₁ _ e₂ _ h
        exact Sym2.map.injective hisoH.injective h
      · intro e' he'
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he'
        refine ⟨Sym2.map hisoH.symm e', ?_, ?_⟩
        · simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
          refine ⟨(hisoH.symm.mapEdgeSet ⟨e', he'.1⟩).2, ?_⟩
          intro x hx
          rcases Sym2.mem_map.1 hx with ⟨y, hy, rfl⟩
          rw [hreach_iff, hisoH.apply_symm_apply]
          exact he'.2 y hy
        · rw [Sym2.map_map]
          have hid : (hisoH : V → Fin N) ∘ (hisoH.symm : Fin N → V) = id :=
            funext hisoH.apply_symm_apply
          rw [hid, Sym2.map_id]; rfl
    have hV :
        (Finset.univ.filter fun x : V => H.connectedComponentMk x = c).card =
        (Finset.univ.filter fun x' : Fin N => H'.connectedComponentMk x' = c').card := by
      refine Finset.card_bij (fun x _ => hisoH x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact (hreach_iff x).1 hx
      · intro x₁ _ x₂ _ h
        exact hisoH.injective h
      · intro x' hx'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
        refine ⟨hisoH.symm x', ?_, hisoH.apply_symm_apply x'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hreach_iff, hisoH.apply_symm_apply]
        exact hx'
    change (H.edgeFinset.filter fun e => ∀ x ∈ e, H.connectedComponentMk x = c).card ≤
        (Finset.univ.filter fun x : V => H.connectedComponentMk x = c).card
    rw [hE, hV]
    convert hcompH' c'

end TCC4.SpecGate
