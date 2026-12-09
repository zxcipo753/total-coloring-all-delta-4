module

public import TCC4.M6_DensePalette.Defs
public import TCC4.M6_DensePalette.BalancedLift
public import TCC4.M6_DensePalette.CircuitNetwork
public import TCC4.M6_DensePalette.AbsorberEmbed
public import TCC4.M6_DensePalette.Bernstein

@[expose] public section

/-!
# Section 6.3 & Proposition 5.1: Private Length-3 Switches and Universal Absorber (`PhysicalAbsorber`)

Completes the physical realization of the universal absorber `R`:
1. Constructs the private length-3 switch gadget `SwitchData` for each circuit `f : net.Circ`,
   proving both State-0 (`Decomposes inst (state0Tris) (switchEdges)`) and State-1
   (`Decomposes inst (state1Tris) (switchEdges ∪ circPhysEdges E f)`) decompositions.
2. Sequentially constructs pairwise edge-disjoint switches across all `f : net.Circ`
   (`build_all_switches`), disjoint from `D ∪ auxEdges`, with capped interior row and base color
   hits (`≤ M_free`).
3. Wires `exists_balanced_lift`, `build_circuit_network`, `embed_all_trails`, and
   `build_all_switches` with `Nat.clog` / `rpow` parameter asymptotics to export
   **Proposition 5.1 (`exists_universal_absorber`)**.
-/

namespace TCC4.M6

open scoped BigOperators
open TCC4

/-! ### 0. Local Degree Helpers -/

private lemma augDeg_biUnion_le {m q : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Finset (AugEdge m q)) (u : AugVert m q) :
    augDeg (s.biUnion f) u ≤ ∑ i ∈ s, augDeg (f i) u := by
  induction s using Finset.induction_on with
  | empty => simp [augDeg]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (augDeg_union_le (f a) (s.biUnion f) u).trans (Nat.add_le_add_left ih _)

private lemma realDeg_le_augDeg {m q : ℕ} (E : Finset (AugEdge m q)) (v : Fin m) :
    realDeg E v ≤ augDeg E (.inl v) := by
  rw [augDeg_row_eq]; omega

private lemma reqDeg_le_augDeg {m q : ℕ} (E : Finset (AugEdge m q)) (v : Fin m) :
    reqDeg E v ≤ augDeg E (.inl v) := by
  rw [augDeg_row_eq]; omega

private lemma colDeg_le_augDeg {m q : ℕ} (E : Finset (AugEdge m q)) (c : Fin q) :
    colDeg E c ≤ augDeg E (.inr c) := by
  rw [augDeg_col_eq]

/-! ### 1. Private Length-3 Switch Gadget (`SwitchData`) -/

section SwitchGadget

variable {η_p : ℝ} {inst : OrdinaryPaletteInstance η_p}
  {D : Finset (AugEdge inst.m inst.Q₀)}
  {net : CircuitNetworkData
    (fun p : {p : AugEdge inst.m inst.Q₀ × Bool // p.1 ∈ D} => liftTail p.1)
    (fun p : {p : AugEdge inst.m inst.Q₀ × Bool // p.1 ∈ D} => liftHead p.1)}
  {ι_new : net.V_new ↪ Fin inst.Q₀} {M_free : ℕ}

/-- The Finset of row vertices touched by a circuit `f` (equals both `rowsM.toFinset` and
`rowsV.toFinset`). -/
def circRows (E : EmbeddedTrails inst D net ι_new M_free) (f : net.Circ) : Finset (Fin inst.m) :=
  ((circMatching E f).flatMap fun p => [p.1, p.2]).toFinset

/-- The 7 edges contributed by one length-3 switch path `(x, a, b, y)` for visit `(x, c, y)`
and base color `z`. -/
def pathEdgeFinset {m q : ℕ} (x y a b : Fin m) (c z : Fin q) : Finset (AugEdge m q) :=
  { AugEdge.real s(x, a), AugEdge.real s(a, b), AugEdge.real s(b, y),
    AugEdge.req a c, AugEdge.req a z, AugEdge.req b c, AugEdge.req b z }

/-- Private length-3 switch data for a single circuit `f : net.Circ`. -/
structure SwitchData (E : EmbeddedTrails inst D net ι_new M_free) (f : net.Circ) where
  z : Fin inst.Q₀
  path : Fin (circVisits E f).length → Fin inst.m × Fin inst.m
  hz_ne_visit : ∀ k : Fin (circVisits E f).length, ((circVisits E f)[k]).2.1 ≠ z
  hz_pal_rows : ∀ r ∈ circRows E f, z ∈ inst.P r
  hpath_adj : ∀ k : Fin (circVisits E f).length,
    let t := (circVisits E f)[k]
    let p := path k
    inst.C.Adj t.1 p.1 ∧ inst.C.Adj p.1 p.2 ∧ inst.C.Adj p.2 t.2.2 ∧ p.1 ≠ p.2
  hpath_pal : ∀ k : Fin (circVisits E f).length,
    let t := (circVisits E f)[k]
    let p := path k
    t.2.1 ∈ inst.P p.1 ∧ z ∈ inst.P p.1 ∧ t.2.1 ∈ inst.P p.2 ∧ z ∈ inst.P p.2
  hpath_notin_rows : ∀ k : Fin (circVisits E f).length,
    (path k).1 ∉ circRows E f ∧ (path k).2 ∉ circRows E f
  hpath_disj : ∀ k₁ k₂ : Fin (circVisits E f).length, k₁ ≠ k₂ →
    (path k₁).1 ≠ (path k₂).1 ∧ (path k₁).1 ≠ (path k₂).2 ∧
    (path k₁).2 ≠ (path k₂).1 ∧ (path k₁).2 ≠ (path k₂).2

/-- The set of private interior rows used by a switch `sw`. -/
def SwitchData.intRows {E : EmbeddedTrails inst D net ι_new M_free} {f : net.Circ}
    (sw : SwitchData E f) : Finset (Fin inst.m) :=
  Finset.univ.biUnion fun k : Fin (circVisits E f).length => {(sw.path k).1, (sw.path k).2}

/-- The set of physical edges of the private switch `sw` for circuit `f`. -/
def SwitchData.edgeFinset {E : EmbeddedTrails inst D net ι_new M_free} {f : net.Circ}
    (sw : SwitchData E f) : Finset (AugEdge inst.m inst.Q₀) :=
  ((circRows E f).image fun r => AugEdge.req r sw.z) ∪
  Finset.univ.biUnion fun k : Fin (circVisits E f).length =>
    let t := (circVisits E f)[k]
    let p := sw.path k
    pathEdgeFinset t.1 t.2.2 p.1 p.2 t.2.1 sw.z

/-- State-0 triangle family (circuit `f` OFF): decomposes `sw.edgeFinset`. -/
def SwitchData.state0Tris {E : EmbeddedTrails inst D net ι_new M_free} {f : net.Circ}
    (sw : SwitchData E f) : Finset (AugTriangle inst.m inst.Q₀) :=
  Finset.univ.biUnion fun k : Fin (circVisits E f).length =>
    let t := (circVisits E f)[k]
    let p := sw.path k
    { ⟨s(t.1, p.1), sw.z⟩, ⟨s(p.1, p.2), t.2.1⟩, ⟨s(p.2, t.2.2), sw.z⟩ }

/-- State-1 triangle family (circuit `f` ON): decomposes `sw.edgeFinset ∪ circPhysEdges E f`. -/
def SwitchData.state1Tris {E : EmbeddedTrails inst D net ι_new M_free} {f : net.Circ}
    (sw : SwitchData E f) : Finset (AugTriangle inst.m inst.Q₀) :=
  ((circMatching E f).toFinset.image fun p => (⟨s(p.1, p.2), sw.z⟩ : AugTriangle inst.m inst.Q₀)) ∪
  Finset.univ.biUnion fun k : Fin (circVisits E f).length =>
    let t := (circVisits E f)[k]
    let p := sw.path k
    { ⟨s(t.1, p.1), t.2.1⟩, ⟨s(p.1, p.2), sw.z⟩, ⟨s(p.2, t.2.2), t.2.1⟩ }

/-- `SwitchData.edgeFinset ⊆ Instance.augEdges inst`. -/
lemma SwitchData.edgeFinset_sub_augEdges
    {E : EmbeddedTrails inst D net ι_new M_free} {f : net.Circ} (sw : SwitchData E f) :
    sw.edgeFinset ⊆ Instance.augEdges inst := by
  intro ae hae
  simp only [SwitchData.edgeFinset, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_univ, true_and, pathEdgeFinset, Finset.mem_insert, Finset.mem_singleton] at hae
  rcases hae with ⟨r, hr, rfl⟩ | ⟨k, h⟩
  · exact (Instance.mem_augEdges_req inst r sw.z).2 (sw.hz_pal_rows r hr)
  · have hadj := sw.hpath_adj k
    have hpal := sw.hpath_pal k
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Instance.mem_augEdges_real inst _).2 hadj.1
    · exact (Instance.mem_augEdges_real inst _).2 hadj.2.1
    · exact (Instance.mem_augEdges_real inst _).2 hadj.2.2.1
    · exact (Instance.mem_augEdges_req inst _ _).2 hpal.1
    · exact (Instance.mem_augEdges_req inst _ _).2 hpal.2.1
    · exact (Instance.mem_augEdges_req inst _ _).2 hpal.2.2.1
    · exact (Instance.mem_augEdges_req inst _ _).2 hpal.2.2.2

/-- Helper: `rowsV.toFinset = circRows E f`. -/
private lemma rowsV_toFinset_eq_circRows (hD : D ⊆ Instance.augEdges inst)
    (E : EmbeddedTrails inst D net ι_new M_free) (f : net.Circ) :
    ((circVisits E f).flatMap fun t => [t.1, t.2.2]).toFinset = circRows E f := by
  have hspec := circ_matching_visits_spec hD E f
  ext r
  simp only [circRows, List.mem_toFinset]
  exact hspec.2.2.1.mem_iff.symm

/-- Helper: endpoint rows of distinct visit indices in `circVisits E f` are pairwise distinct,
and within each visit `t.1 ≠ t.2.2`. -/
private lemma circVisits_rows_disj (hD : D ⊆ Instance.augEdges inst)
    (E : EmbeddedTrails inst D net ι_new M_free) (f : net.Circ) :
    (∀ k : Fin (circVisits E f).length, ((circVisits E f)[k]).1 ≠ ((circVisits E f)[k]).2.2) ∧
    (∀ k₁ k₂ : Fin (circVisits E f).length, k₁ ≠ k₂ →
      ((circVisits E f)[k₁]).1 ≠ ((circVisits E f)[k₂]).1 ∧
      ((circVisits E f)[k₁]).1 ≠ ((circVisits E f)[k₂]).2.2 ∧
      ((circVisits E f)[k₁]).2.2 ≠ ((circVisits E f)[k₂]).1 ∧
      ((circVisits E f)[k₁]).2.2 ≠ ((circVisits E f)[k₂]).2.2) := by
  have hnodup : ((circVisits E f).flatMap fun t => [t.1, t.2.2]).Nodup :=
    (circ_matching_visits_spec hD E f).2.1
  have hflat : ∀ l : List (Fin inst.m × Fin inst.Q₀ × Fin inst.m),
      (l.flatMap fun t => [t.1, t.2.2]).Nodup →
      (∀ k : Fin l.length, l[k].1 ≠ l[k].2.2) ∧
      (∀ k₁ k₂ : Fin l.length, k₁ ≠ k₂ →
        l[k₁].1 ≠ l[k₂].1 ∧ l[k₁].1 ≠ l[k₂].2.2 ∧ l[k₁].2.2 ≠ l[k₂].1 ∧ l[k₁].2.2 ≠ l[k₂].2.2) := by
    intro l
    induction l with
    | nil => intro _; exact ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩
    | cons t ts ih =>
      intro hn
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, not_or, not_exists, not_and] at hn
      rcases hn with ⟨⟨hne_t, hnot1⟩, hnot2, hnts⟩
      obtain ⟨ih1, ih2⟩ := ih hnts
      constructor
      · intro k
        refine Fin.cases ?_ ?_ k
        · exact hne_t
        · intro j; exact ih1 j
      · intro k₁ k₂ hne
        revert hne
        refine Fin.cases ?_ ?_ k₁
        · refine Fin.cases ?_ ?_ k₂
          · intro hne; exact absurd rfl hne
          · intro j _
            have hj : ts[j] ∈ ts := List.getElem_mem j.isLt
            exact ⟨(hnot1 ts[j] hj).1, (hnot1 ts[j] hj).2,
              (hnot2 ts[j] hj).1, (hnot2 ts[j] hj).2⟩
        · intro i
          refine Fin.cases ?_ ?_ k₂
          · intro _
            have hi : ts[i] ∈ ts := List.getElem_mem i.isLt
            exact ⟨Ne.symm (hnot1 ts[i] hi).1, Ne.symm (hnot2 ts[i] hi).1,
              Ne.symm (hnot1 ts[i] hi).2, Ne.symm (hnot2 ts[i] hi).2⟩
          · intro j hne
            have hij : i ≠ j := fun h => hne (congrArg Fin.succ h)
            exact ih2 i j hij
  exact hflat (circVisits E f) hnodup

/-- Helper: endpoint rows of distinct matching pairs in `circMatching E f` are pairwise distinct,
and within each pair `p.1 ≠ p.2`. -/
private lemma circMatching_rows_disj (hD : D ⊆ Instance.augEdges inst)
    (E : EmbeddedTrails inst D net ι_new M_free) (f : net.Circ) :
    (∀ p ∈ circMatching E f, p.1 ≠ p.2) ∧
    (∀ p₁ ∈ circMatching E f, ∀ p₂ ∈ circMatching E f, s(p₁.1, p₁.2) ≠ s(p₂.1, p₂.2) →
      p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2) := by
  have hnodup : ((circMatching E f).flatMap fun p => [p.1, p.2]).Nodup :=
    (circ_matching_visits_spec hD E f).1
  have hgen : ∀ l : List (Fin inst.m × Fin inst.m),
      (l.flatMap fun p => [p.1, p.2]).Nodup →
      (∀ p ∈ l, p.1 ≠ p.2) ∧
      (∀ p₁ ∈ l, ∀ p₂ ∈ l, s(p₁.1, p₁.2) ≠ s(p₂.1, p₂.2) →
        p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons p ps ih =>
      intro hn
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, not_or, not_exists, not_and] at hn
      rcases hn with ⟨⟨hne_p, hnot1⟩, hnot2, hnps⟩
      obtain ⟨ih1, ih2⟩ := ih hnps
      refine ⟨?_, ?_⟩
      · intro q hq; rcases List.mem_cons.1 hq with rfl | hq' <;> [exact hne_p; exact ih1 q hq']
      · intro p₁ h1 p₂ h2 hne
        rcases List.mem_cons.1 h1 with rfl | h1' <;> rcases List.mem_cons.1 h2 with rfl | h2'
        · exact absurd rfl hne
        · exact ⟨(hnot1 p₂ h2').1, (hnot1 p₂ h2').2, (hnot2 p₂ h2').1, (hnot2 p₂ h2').2⟩
        · exact ⟨Ne.symm (hnot1 p₁ h1').1, Ne.symm (hnot2 p₁ h1').1,
            Ne.symm (hnot1 p₁ h1').2, Ne.symm (hnot2 p₁ h1').2⟩
        · exact ih2 p₁ h1' p₂ h2' hne
  exact hgen (circMatching E f) hnodup

/-- Helper: every `k`'s endpoints `t.1, t.2.2` belong to `circRows E f`. -/
private lemma circVisits_mem_circRows (hD : D ⊆ Instance.augEdges inst)
    (E : EmbeddedTrails inst D net ι_new M_free) (f : net.Circ)
    (k : Fin (circVisits E f).length) :
    ((circVisits E f)[k]).1 ∈ circRows E f ∧ ((circVisits E f)[k]).2.2 ∈ circRows E f := by
  rw [← rowsV_toFinset_eq_circRows hD E f]
  have hk : (circVisits E f)[k] ∈ circVisits E f := List.getElem_mem k.isLt
  constructor <;> exact List.mem_toFinset.2 (List.mem_flatMap.2 ⟨_, hk, by simp⟩)

/-- Helper: every `p ∈ circMatching E f` has `p.1, p.2 ∈ circRows E f`. -/
private lemma circMatching_mem_circRows (E : EmbeddedTrails inst D net ι_new M_free) (f : net.Circ)
    {p : Fin inst.m × Fin inst.m} (hp : p ∈ circMatching E f) :
    p.1 ∈ circRows E f ∧ p.2 ∈ circRows E f := by
  constructor <;> exact List.mem_toFinset.2 (List.mem_flatMap.2 ⟨p, hp, by simp⟩)

/-- Helper: every `r ∈ circRows E f` is `t.1` or `t.2.2` for some `k : Fin (circVisits E f).length`. -/
private lemma exists_visit_of_mem_circRows (hD : D ⊆ Instance.augEdges inst)
    (E : EmbeddedTrails inst D net ι_new M_free) (f : net.Circ)
    {r : Fin inst.m} (hr : r ∈ circRows E f) :
    ∃ k : Fin (circVisits E f).length, ((circVisits E f)[k]).1 = r ∨ ((circVisits E f)[k]).2.2 = r := by
  rw [← rowsV_toFinset_eq_circRows hD E f, List.mem_toFinset, List.mem_flatMap] at hr
  rcases hr with ⟨t, ht, hrt⟩
  rcases List.mem_iff_getElem.1 ht with ⟨idx, hidx, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrt
  exact ⟨⟨idx, hidx⟩, hrt.imp Eq.symm Eq.symm⟩

/-- Helper: every `r ∈ circRows E f` is `p.1` or `p.2` for some `p ∈ circMatching E f`. -/
private lemma exists_matching_of_mem_circRows (E : EmbeddedTrails inst D net ι_new M_free) (f : net.Circ)
    {r : Fin inst.m} (hr : r ∈ circRows E f) :
    ∃ p ∈ circMatching E f, p.1 = r ∨ p.2 = r := by
  simp only [circRows, List.mem_toFinset, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false] at hr
  rcases hr with ⟨p, hp, hrp⟩
  exact ⟨p, hp, hrp.imp Eq.symm Eq.symm⟩

/-- Helper: distinct triangles whose `triEdges` share an edge have overlapping endpoints/colors. -/
private lemma mem_triEdges_real_iff {m q : ℕ} (u v : Fin m) (c : Fin q) (e : Sym2 (Fin m)) :
    AugEdge.real e ∈ triEdges (⟨s(u, v), c⟩ : AugTriangle m q) ↔ e = s(u, v) := by
  rw [mem_triEdges_real]

private lemma mem_triEdges_req_iff {m q : ℕ} (u v : Fin m) (c : Fin q) (w : Fin m) (c' : Fin q) :
    AugEdge.req w c' ∈ triEdges (⟨s(u, v), c⟩ : AugTriangle m q) ↔ (w = u ∨ w = v) ∧ c' = c := by
  rw [mem_triEdges_req, Sym2.mem_iff]

/-- **State-0 decomposition**: `sw.state0Tris` decomposes `sw.edgeFinset`. -/
theorem SwitchData.state0_decomposes (hD : D ⊆ Instance.augEdges inst)
    {E : EmbeddedTrails inst D net ι_new M_free} {f : net.Circ} (sw : SwitchData E f) :
    Instance.Decomposes inst sw.state0Tris sw.edgeFinset := by
  have hspec := circ_matching_visits_spec hD E f
  obtain ⟨hv_ne, hv_disj⟩ := circVisits_rows_disj hD E f
  refine ⟨?_, ?_, ?_⟩
  · -- All State-0 triangles are allowed
    intro T hT
    simp only [SwitchData.state0Tris, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with ⟨k, rfl | rfl | rfl⟩
    · have hr := circVisits_mem_circRows hD E f k
      refine ⟨(sw.hpath_adj k).1, ?_⟩
      intro x hx; rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> [exact sw.hz_pal_rows _ hr.1; exact (sw.hpath_pal k).2.1]
    · refine ⟨(sw.hpath_adj k).2.1, ?_⟩
      intro x hx; rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> [exact (sw.hpath_pal k).1; exact (sw.hpath_pal k).2.2.1]
    · have hr := circVisits_mem_circRows hD E f k
      refine ⟨(sw.hpath_adj k).2.2.1, ?_⟩
      intro x hx; rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> [exact (sw.hpath_pal k).2.2.2; exact sw.hz_pal_rows _ hr.2]
  · -- Pairwise edge-disjointness of `state0Tris`
    intro T₁ h1 T₂ h2 hne
    simp only [Finset.mem_coe, SwitchData.state0Tris, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with ⟨k₁, h1'⟩
    rcases h2 with ⟨k₂, h2'⟩
    rw [Function.onFun, Finset.disjoint_left]
    intro ae ha1 ha2
    have hrow_of : ∀ (k : Fin (circVisits E f).length) (T : AugTriangle inst.m inst.Q₀),
        (T = ⟨s(((circVisits E f)[k]).1, (sw.path k).1), sw.z⟩ ∨
         T = ⟨s((sw.path k).1, (sw.path k).2), ((circVisits E f)[k]).2.1⟩ ∨
         T = ⟨s((sw.path k).2, ((circVisits E f)[k]).2.2), sw.z⟩) →
        ∀ e ∈ triEdges T, ∃ w : Fin inst.m, incident (.inl w) e ∧
          (w = ((circVisits E f)[k]).1 ∨ w = ((circVisits E f)[k]).2.2 ∨
           w = (sw.path k).1 ∨ w = (sw.path k).2) := by
      intro k T hT e he
      rcases hT with rfl | rfl | rfl
      · cases e with
        | real e' =>
          rw [mem_triEdges_real_iff] at he; subst he
          exact ⟨_, Sym2.mem_mk_left _ _, Or.inl rfl⟩
        | req w c' =>
          rw [mem_triEdges_req_iff] at he
          rcases he.1 with h1 | h2
          · exact ⟨w, rfl, Or.inl h1⟩
          · exact ⟨w, rfl, Or.inr (Or.inr (Or.inl h2))⟩
      · cases e with
        | real e' =>
          rw [mem_triEdges_real_iff] at he; subst he
          exact ⟨_, Sym2.mem_mk_left _ _, Or.inr (Or.inr (Or.inl rfl))⟩
        | req w c' =>
          rw [mem_triEdges_req_iff] at he
          rcases he.1 with h1 | h2
          · exact ⟨w, rfl, Or.inr (Or.inr (Or.inl h1))⟩
          · exact ⟨w, rfl, Or.inr (Or.inr (Or.inr h2))⟩
      · cases e with
        | real e' =>
          rw [mem_triEdges_real_iff] at he; subst he
          exact ⟨_, Sym2.mem_mk_left _ _, Or.inr (Or.inr (Or.inr rfl))⟩
        | req w c' =>
          rw [mem_triEdges_req_iff] at he
          rcases he.1 with h1 | h2
          · exact ⟨w, rfl, Or.inr (Or.inr (Or.inr h1))⟩
          · exact ⟨w, rfl, Or.inr (Or.inl h2)⟩
    by_cases hk : k₁ = k₂
    · subst hk
      have hr1 := circVisits_mem_circRows hD E f k₁
      have hni1 := sw.hpath_notin_rows k₁
      have hpne1 := (sw.hpath_adj k₁).2.2.2
      have hcz1 := sw.hz_ne_visit k₁
      have h12 : Disjoint
          (triEdges (⟨s(((circVisits E f)[k₁]).1, (sw.path k₁).1), sw.z⟩ : AugTriangle inst.m inst.Q₀))
          (triEdges (⟨s((sw.path k₁).1, (sw.path k₁).2), ((circVisits E f)[k₁]).2.1⟩ : AugTriangle inst.m inst.Q₀)) := by
        rw [Finset.disjoint_left]; intro e he1 he2
        cases e with
        | real e' =>
          rw [mem_triEdges_real_iff] at he1 he2
          have hEq := he1.symm.trans he2; rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨hA, _⟩ | ⟨hA, _⟩
          · exact hni1.1 (hA ▸ hr1.1)
          · exact hni1.2 (hA ▸ hr1.1)
        | req w c' =>
          rw [mem_triEdges_req_iff] at he1 he2
          exact hcz1 (he2.2.symm.trans he1.2)
      have h13 : Disjoint
          (triEdges (⟨s(((circVisits E f)[k₁]).1, (sw.path k₁).1), sw.z⟩ : AugTriangle inst.m inst.Q₀))
          (triEdges (⟨s((sw.path k₁).2, ((circVisits E f)[k₁]).2.2), sw.z⟩ : AugTriangle inst.m inst.Q₀)) := by
        rw [Finset.disjoint_left]; intro e he1 he2
        cases e with
        | real e' =>
          rw [mem_triEdges_real_iff] at he1 he2
          have hEq := he1.symm.trans he2; rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨hA, _⟩ | ⟨hA, _⟩
          · exact hni1.2 (hA ▸ hr1.1)
          · exact hv_ne k₁ hA
        | req w c' =>
          rw [mem_triEdges_req_iff] at he1 he2
          rcases he1.1 with rfl | rfl <;> rcases he2.1 with hW | hW
          · exact hni1.2 (hW ▸ hr1.1)
          · exact hv_ne k₁ hW
          · exact hpne1 hW
          · exact hni1.1 (hW.symm ▸ hr1.2)
      have h23 : Disjoint
          (triEdges (⟨s((sw.path k₁).1, (sw.path k₁).2), ((circVisits E f)[k₁]).2.1⟩ : AugTriangle inst.m inst.Q₀))
          (triEdges (⟨s((sw.path k₁).2, ((circVisits E f)[k₁]).2.2), sw.z⟩ : AugTriangle inst.m inst.Q₀)) := by
        rw [Finset.disjoint_left]; intro e he1 he2
        cases e with
        | real e' =>
          rw [mem_triEdges_real_iff] at he1 he2
          have hEq := he1.symm.trans he2; rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨hA, _⟩ | ⟨hA, _⟩
          · exact hpne1 hA
          · exact hni1.1 (hA.symm ▸ hr1.2)
        | req w c' =>
          rw [mem_triEdges_req_iff] at he1 he2
          exact hcz1 (he1.2.symm.trans he2.2)
      rcases h1' with rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl
      · exact hne rfl
      · exact Finset.disjoint_left.1 h12 ha1 ha2
      · exact Finset.disjoint_left.1 h13 ha1 ha2
      · exact Finset.disjoint_left.1 h12.symm ha1 ha2
      · exact hne rfl
      · exact Finset.disjoint_left.1 h23 ha1 ha2
      · exact Finset.disjoint_left.1 h13.symm ha1 ha2
      · exact Finset.disjoint_left.1 h23.symm ha1 ha2
      · exact hne rfl
    · have hvd := hv_disj k₁ k₂ hk
      have hd := sw.hpath_disj k₁ k₂ hk
      have hr1 := circVisits_mem_circRows hD E f k₁
      have hr2 := circVisits_mem_circRows hD E f k₂
      have hni1 := sw.hpath_notin_rows k₁
      have hni2 := sw.hpath_notin_rows k₂
      have hdisj_row : ∀ w₁ w₂ : Fin inst.m,
          (w₁ = ((circVisits E f)[k₁]).1 ∨ w₁ = ((circVisits E f)[k₁]).2.2 ∨
           w₁ = (sw.path k₁).1 ∨ w₁ = (sw.path k₁).2) →
          (w₂ = ((circVisits E f)[k₂]).1 ∨ w₂ = ((circVisits E f)[k₂]).2.2 ∨
           w₂ = (sw.path k₂).1 ∨ w₂ = (sw.path k₂).2) → w₁ ≠ w₂ := by
        intro w₁ w₂ hw1 hw2 heq
        subst heq
        rcases hw1 with rfl | rfl | rfl | rfl <;> rcases hw2 with hW | hW | hW | hW
        · exact hvd.1 hW
        · exact hvd.2.1 hW
        · exact hni2.1 (hW.symm ▸ hr1.1)
        · exact hni2.2 (hW.symm ▸ hr1.1)
        · exact hvd.2.2.1 hW
        · exact hvd.2.2.2 hW
        · exact hni2.1 (hW.symm ▸ hr1.2)
        · exact hni2.2 (hW.symm ▸ hr1.2)
        · exact hni1.1 (hW ▸ hr2.1)
        · exact hni1.1 (hW ▸ hr2.2)
        · exact hd.1 hW
        · exact hd.2.1 hW
        · exact hni1.2 (hW ▸ hr2.1)
        · exact hni1.2 (hW ▸ hr2.2)
        · exact hd.2.2.1 hW
        · exact hd.2.2.2 hW
      cases ae with
      | real e' =>
        have hmem_both : ∀ (k : Fin (circVisits E f).length) (T : AugTriangle inst.m inst.Q₀),
            (T = ⟨s(((circVisits E f)[k]).1, (sw.path k).1), sw.z⟩ ∨
             T = ⟨s((sw.path k).1, (sw.path k).2), ((circVisits E f)[k]).2.1⟩ ∨
             T = ⟨s((sw.path k).2, ((circVisits E f)[k]).2.2), sw.z⟩) →
            AugEdge.real e' ∈ triEdges T →
            ∀ w ∈ e', w = ((circVisits E f)[k]).1 ∨ w = ((circVisits E f)[k]).2.2 ∨
              w = (sw.path k).1 ∨ w = (sw.path k).2 := by
          intro k T hT he w hw
          rcases hT with rfl | rfl | rfl
          · rw [mem_triEdges_real_iff] at he; subst he; rw [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
          · rw [mem_triEdges_real_iff] at he; subst he; rw [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          · rw [mem_triEdges_real_iff] at he; subst he; rw [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact Or.inr (Or.inl rfl)
        obtain ⟨w, hw, hw1⟩ := hrow_of k₁ T₁ h1' (AugEdge.real e') ha1
        exact hdisj_row w w hw1 (hmem_both k₂ T₂ h2' ha2 w hw) rfl
      | req w c' =>
        obtain ⟨w₁, hw1_eq, hw1⟩ := hrow_of k₁ T₁ h1' (AugEdge.req w c') ha1
        obtain ⟨w₂, hw2_eq, hw2⟩ := hrow_of k₂ T₂ h2' (AugEdge.req w c') ha2
        exact hdisj_row w₁ w₂ hw1 hw2 (hw1_eq.trans hw2_eq.symm)
  · -- Exact union of `triEdges` equals `sw.edgeFinset`
    ext ae
    simp only [Finset.mem_biUnion, SwitchData.state0Tris, SwitchData.edgeFinset, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and, pathEdgeFinset, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨T, ⟨k, rfl | rfl | rfl⟩, hae⟩
      · have hr := circVisits_mem_circRows hD E f k
        cases ae with
        | real e =>
          rw [mem_triEdges_real_iff] at hae; right; exact ⟨k, Or.inl (congrArg AugEdge.real hae)⟩
        | req w c' =>
          rw [mem_triEdges_req_iff] at hae
          rcases hae with ⟨rfl | rfl, rfl⟩
          · left; exact ⟨_, hr.1, rfl⟩
          · right; exact ⟨k, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
      · cases ae with
        | real e =>
          rw [mem_triEdges_real_iff] at hae; right; exact ⟨k, Or.inr (Or.inl (congrArg AugEdge.real hae))⟩
        | req w c' =>
          rw [mem_triEdges_req_iff] at hae
          rcases hae with ⟨rfl | rfl, rfl⟩
          · right; exact ⟨k, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
          · right; exact ⟨k, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
      · have hr := circVisits_mem_circRows hD E f k
        cases ae with
        | real e =>
          rw [mem_triEdges_real_iff] at hae; right; exact ⟨k, Or.inr (Or.inr (Or.inl (congrArg AugEdge.real hae)))⟩
        | req w c' =>
          rw [mem_triEdges_req_iff] at hae
          rcases hae with ⟨rfl | rfl, rfl⟩
          · right; exact ⟨k, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩
          · left; exact ⟨_, hr.2, rfl⟩
    · rintro (⟨r, hr, rfl⟩ | ⟨k, h⟩)
      · obtain ⟨k, hk1 | hk2⟩ := exists_visit_of_mem_circRows hD E f hr
        · refine ⟨⟨s(((circVisits E f)[k]).1, (sw.path k).1), sw.z⟩, ⟨k, Or.inl rfl⟩, ?_⟩
          rw [mem_triEdges_req_iff]; exact ⟨Or.inl hk1.symm, rfl⟩
        · refine ⟨⟨s((sw.path k).2, ((circVisits E f)[k]).2.2), sw.z⟩, ⟨k, Or.inr (Or.inr rfl)⟩, ?_⟩
          rw [mem_triEdges_req_iff]; exact ⟨Or.inr hk2.symm, rfl⟩
      · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨_, ⟨k, Or.inl rfl⟩, (mem_triEdges_real_iff ..).2 rfl⟩
        · exact ⟨_, ⟨k, Or.inr (Or.inl rfl)⟩, (mem_triEdges_real_iff ..).2 rfl⟩
        · exact ⟨_, ⟨k, Or.inr (Or.inr rfl)⟩, (mem_triEdges_real_iff ..).2 rfl⟩
        · exact ⟨_, ⟨k, Or.inr (Or.inl rfl)⟩, (mem_triEdges_req_iff ..).2 ⟨Or.inl rfl, rfl⟩⟩
        · exact ⟨_, ⟨k, Or.inl rfl⟩, (mem_triEdges_req_iff ..).2 ⟨Or.inr rfl, rfl⟩⟩
        · exact ⟨_, ⟨k, Or.inr (Or.inl rfl)⟩, (mem_triEdges_req_iff ..).2 ⟨Or.inr rfl, rfl⟩⟩
        · exact ⟨_, ⟨k, Or.inr (Or.inr rfl)⟩, (mem_triEdges_req_iff ..).2 ⟨Or.inl rfl, rfl⟩⟩

set_option maxHeartbeats 400000 in
/-- **State-1 decomposition**: `sw.state1Tris` decomposes `sw.edgeFinset ∪ circPhysEdges E f`. -/
theorem SwitchData.state1_decomposes (hD : D ⊆ Instance.augEdges inst)
    {E : EmbeddedTrails inst D net ι_new M_free} {f : net.Circ} (sw : SwitchData E f) :
    Instance.Decomposes inst sw.state1Tris (sw.edgeFinset ∪ circPhysEdges E f) := by
  have hspec := circ_matching_visits_spec hD E f
  obtain ⟨hv_ne, hv_disj⟩ := circVisits_rows_disj hD E f
  obtain ⟨hm_ne, hm_disj⟩ := circMatching_rows_disj hD E f
  refine ⟨?_, ?_, ?_⟩
  · -- All State-1 triangles are allowed
    intro T hT
    simp only [SwitchData.state1Tris, Finset.mem_union, Finset.mem_image, List.mem_toFinset,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with ⟨p, hp, rfl⟩ | ⟨k, rfl | rfl | rfl⟩
    · have hr := circMatching_mem_circRows E f hp
      refine ⟨hspec.2.2.2.2.2.1 p hp, ?_⟩
      intro x hx; rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> [exact sw.hz_pal_rows _ hr.1; exact sw.hz_pal_rows _ hr.2]
    · have hpal := hspec.2.2.2.2.2.2.1 _ (List.getElem_mem k.isLt)
      refine ⟨(sw.hpath_adj k).1, ?_⟩
      intro x hx; rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> [exact hpal.1; exact (sw.hpath_pal k).1]
    · refine ⟨(sw.hpath_adj k).2.1, ?_⟩
      intro x hx; rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> [exact (sw.hpath_pal k).2.1; exact (sw.hpath_pal k).2.2.2]
    · have hpal := hspec.2.2.2.2.2.2.1 _ (List.getElem_mem k.isLt)
      refine ⟨(sw.hpath_adj k).2.2.1, ?_⟩
      intro x hx; rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> [exact (sw.hpath_pal k).2.2.1; exact hpal.2]
  · -- Pairwise edge-disjointness of `state1Tris`
    intro T₁ h1 T₂ h2 hne
    simp only [Finset.mem_coe, SwitchData.state1Tris, Finset.mem_union, Finset.mem_image,
      List.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at h1 h2
    -- Helper: matching triangle vs any path triangle in `state1Tris` are disjoint
    have hmatch_path : ∀ (p : Fin inst.m × Fin inst.m), p ∈ circMatching E f →
        ∀ (k : Fin (circVisits E f).length) (T : AugTriangle inst.m inst.Q₀),
        (T = ⟨s(((circVisits E f)[k]).1, (sw.path k).1), ((circVisits E f)[k]).2.1⟩ ∨
         T = ⟨s((sw.path k).1, (sw.path k).2), sw.z⟩ ∨
         T = ⟨s((sw.path k).2, ((circVisits E f)[k]).2.2), ((circVisits E f)[k]).2.1⟩) →
        Disjoint (triEdges (⟨s(p.1, p.2), sw.z⟩ : AugTriangle inst.m inst.Q₀)) (triEdges T) := by
      intro p hp k T hT
      have hrp := circMatching_mem_circRows E f hp
      have hni := sw.hpath_notin_rows k
      have hcz := sw.hz_ne_visit k
      rw [Finset.disjoint_left]; intro ae ha1 ha2
      rcases hT with rfl | rfl | rfl
      · cases ae with
        | real e =>
          rw [mem_triEdges_real_iff] at ha1 ha2
          have hEq := ha1.symm.trans ha2; rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨_, hB⟩ | ⟨hA, _⟩ <;> [exact hni.1 (hB ▸ hrp.2); exact hni.1 (hA ▸ hrp.1)]
        | req w c' =>
          rw [mem_triEdges_req_iff] at ha1 ha2
          exact hcz (ha2.2.symm.trans ha1.2)
      · cases ae with
        | real e =>
          rw [mem_triEdges_real_iff] at ha1 ha2
          have hEq := ha1.symm.trans ha2; rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨hA, _⟩ | ⟨hA, _⟩ <;> [exact hni.1 (hA ▸ hrp.1); exact hni.2 (hA ▸ hrp.1)]
        | req w c' =>
          rw [mem_triEdges_req_iff] at ha1 ha2
          rcases ha1.1 with rfl | rfl <;> rcases ha2.1 with hW | hW
          · exact hni.1 (hW ▸ hrp.1)
          · exact hni.2 (hW ▸ hrp.1)
          · exact hni.1 (hW ▸ hrp.2)
          · exact hni.2 (hW ▸ hrp.2)
      · cases ae with
        | real e =>
          rw [mem_triEdges_real_iff] at ha1 ha2
          have hEq := ha1.symm.trans ha2; rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨hA, _⟩ | ⟨_, hB⟩ <;> [exact hni.2 (hA ▸ hrp.1); exact hni.2 (hB ▸ hrp.2)]
        | req w c' =>
          rw [mem_triEdges_req_iff] at ha1 ha2
          exact hcz (ha2.2.symm.trans ha1.2)
    rcases h1 with ⟨p₁, hp₁, rfl⟩ | ⟨k₁, h1'⟩ <;> rcases h2 with ⟨p₂, hp₂, rfl⟩ | ⟨k₂, h2'⟩
    · -- Matching vs Matching
      have hne_e : s(p₁.1, p₁.2) ≠ s(p₂.1, p₂.2) := fun h => hne (by rw [h])
      have hd := hm_disj p₁ hp₁ p₂ hp₂ hne_e
      rw [Function.onFun, Finset.disjoint_left]; intro ae ha1 ha2
      cases ae with
      | real e => rw [mem_triEdges_real_iff] at ha1 ha2; exact hne_e (ha1.symm.trans ha2)
      | req w c' =>
        rw [mem_triEdges_req_iff] at ha1 ha2
        rcases ha1.1 with rfl | rfl <;> rcases ha2.1 with hW | hW
        · exact hd.1 hW
        · exact hd.2.1 hW
        · exact hd.2.2.1 hW
        · exact hd.2.2.2 hW
    · -- Matching vs Path
      exact hmatch_path p₁ hp₁ k₂ T₂ h2'
    · -- Path vs Matching
      exact (hmatch_path p₂ hp₂ k₁ T₁ h1').symm
    · -- Path vs Path
      rw [Function.onFun, Finset.disjoint_left]
      intro ae ha1 ha2
      have hrow_of : ∀ (k : Fin (circVisits E f).length) (T : AugTriangle inst.m inst.Q₀),
          (T = ⟨s(((circVisits E f)[k]).1, (sw.path k).1), ((circVisits E f)[k]).2.1⟩ ∨
           T = ⟨s((sw.path k).1, (sw.path k).2), sw.z⟩ ∨
           T = ⟨s((sw.path k).2, ((circVisits E f)[k]).2.2), ((circVisits E f)[k]).2.1⟩) →
          ∀ e ∈ triEdges T, ∃ w : Fin inst.m, incident (.inl w) e ∧
            (w = ((circVisits E f)[k]).1 ∨ w = ((circVisits E f)[k]).2.2 ∨
             w = (sw.path k).1 ∨ w = (sw.path k).2) := by
        intro k T hT e he
        rcases hT with rfl | rfl | rfl
        · cases e with
          | real e' =>
            rw [mem_triEdges_real_iff] at he; subst he
            exact ⟨_, Sym2.mem_mk_left _ _, Or.inl rfl⟩
          | req w c' =>
            rw [mem_triEdges_req_iff] at he
            rcases he.1 with h1 | h2
            · exact ⟨w, rfl, Or.inl h1⟩
            · exact ⟨w, rfl, Or.inr (Or.inr (Or.inl h2))⟩
        · cases e with
          | real e' =>
            rw [mem_triEdges_real_iff] at he; subst he
            exact ⟨_, Sym2.mem_mk_left _ _, Or.inr (Or.inr (Or.inl rfl))⟩
          | req w c' =>
            rw [mem_triEdges_req_iff] at he
            rcases he.1 with h1 | h2
            · exact ⟨w, rfl, Or.inr (Or.inr (Or.inl h1))⟩
            · exact ⟨w, rfl, Or.inr (Or.inr (Or.inr h2))⟩
        · cases e with
          | real e' =>
            rw [mem_triEdges_real_iff] at he; subst he
            exact ⟨_, Sym2.mem_mk_left _ _, Or.inr (Or.inr (Or.inr rfl))⟩
          | req w c' =>
            rw [mem_triEdges_req_iff] at he
            rcases he.1 with h1 | h2
            · exact ⟨w, rfl, Or.inr (Or.inr (Or.inr h1))⟩
            · exact ⟨w, rfl, Or.inr (Or.inl h2)⟩
      by_cases hk : k₁ = k₂
      · subst hk
        have hr1 := circVisits_mem_circRows hD E f k₁
        have hni1 := sw.hpath_notin_rows k₁
        have hpne1 := (sw.hpath_adj k₁).2.2.2
        have hcz1 := sw.hz_ne_visit k₁
        have h12 : Disjoint
            (triEdges (⟨s(((circVisits E f)[k₁]).1, (sw.path k₁).1), ((circVisits E f)[k₁]).2.1⟩ : AugTriangle inst.m inst.Q₀))
            (triEdges (⟨s((sw.path k₁).1, (sw.path k₁).2), sw.z⟩ : AugTriangle inst.m inst.Q₀)) := by
          rw [Finset.disjoint_left]; intro e he1 he2
          cases e with
          | real e' =>
            rw [mem_triEdges_real_iff] at he1 he2
            have hEq := he1.symm.trans he2; rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨hA, _⟩ | ⟨hA, _⟩ <;> [exact hni1.1 (hA ▸ hr1.1); exact hni1.2 (hA ▸ hr1.1)]
          | req w c' =>
            rw [mem_triEdges_req_iff] at he1 he2
            exact hcz1 (he1.2.symm.trans he2.2)
        have h13 : Disjoint
            (triEdges (⟨s(((circVisits E f)[k₁]).1, (sw.path k₁).1), ((circVisits E f)[k₁]).2.1⟩ : AugTriangle inst.m inst.Q₀))
            (triEdges (⟨s((sw.path k₁).2, ((circVisits E f)[k₁]).2.2), ((circVisits E f)[k₁]).2.1⟩ : AugTriangle inst.m inst.Q₀)) := by
          rw [Finset.disjoint_left]; intro e he1 he2
          cases e with
          | real e' =>
            rw [mem_triEdges_real_iff] at he1 he2
            have hEq := he1.symm.trans he2; rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨hA, _⟩ | ⟨hA, _⟩ <;> [exact hni1.2 (hA ▸ hr1.1); exact hv_ne k₁ hA]
          | req w c' =>
            rw [mem_triEdges_req_iff] at he1 he2
            rcases he1.1 with rfl | rfl <;> rcases he2.1 with hW | hW
            · exact hni1.2 (hW ▸ hr1.1)
            · exact hv_ne k₁ hW
            · exact hpne1 hW
            · exact hni1.1 (hW.symm ▸ hr1.2)
        have h23 : Disjoint
            (triEdges (⟨s((sw.path k₁).1, (sw.path k₁).2), sw.z⟩ : AugTriangle inst.m inst.Q₀))
            (triEdges (⟨s((sw.path k₁).2, ((circVisits E f)[k₁]).2.2), ((circVisits E f)[k₁]).2.1⟩ : AugTriangle inst.m inst.Q₀)) := by
          rw [Finset.disjoint_left]; intro e he1 he2
          cases e with
          | real e' =>
            rw [mem_triEdges_real_iff] at he1 he2
            have hEq := he1.symm.trans he2; rw [Sym2.eq_iff] at hEq
            rcases hEq with ⟨hA, _⟩ | ⟨hA, _⟩ <;> [exact hpne1 hA; exact hni1.1 (hA.symm ▸ hr1.2)]
          | req w c' =>
            rw [mem_triEdges_req_iff] at he1 he2
            exact hcz1 (he2.2.symm.trans he1.2)
        rcases h1' with rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl
        · exact hne rfl
        · exact Finset.disjoint_left.1 h12 ha1 ha2
        · exact Finset.disjoint_left.1 h13 ha1 ha2
        · exact Finset.disjoint_left.1 h12.symm ha1 ha2
        · exact hne rfl
        · exact Finset.disjoint_left.1 h23 ha1 ha2
        · exact Finset.disjoint_left.1 h13.symm ha1 ha2
        · exact Finset.disjoint_left.1 h23.symm ha1 ha2
        · exact hne rfl
      · have hvd := hv_disj k₁ k₂ hk
        have hd := sw.hpath_disj k₁ k₂ hk
        have hr1 := circVisits_mem_circRows hD E f k₁
        have hr2 := circVisits_mem_circRows hD E f k₂
        have hni1 := sw.hpath_notin_rows k₁
        have hni2 := sw.hpath_notin_rows k₂
        have hdisj_row : ∀ w₁ w₂ : Fin inst.m,
            (w₁ = ((circVisits E f)[k₁]).1 ∨ w₁ = ((circVisits E f)[k₁]).2.2 ∨
             w₁ = (sw.path k₁).1 ∨ w₁ = (sw.path k₁).2) →
            (w₂ = ((circVisits E f)[k₂]).1 ∨ w₂ = ((circVisits E f)[k₂]).2.2 ∨
             w₂ = (sw.path k₂).1 ∨ w₂ = (sw.path k₂).2) → w₁ ≠ w₂ := by
          intro w₁ w₂ hw1 hw2 heq
          subst heq
          rcases hw1 with rfl | rfl | rfl | rfl <;> rcases hw2 with hW | hW | hW | hW
          · exact hvd.1 hW
          · exact hvd.2.1 hW
          · exact hni2.1 (hW.symm ▸ hr1.1)
          · exact hni2.2 (hW.symm ▸ hr1.1)
          · exact hvd.2.2.1 hW
          · exact hvd.2.2.2 hW
          · exact hni2.1 (hW.symm ▸ hr1.2)
          · exact hni2.2 (hW.symm ▸ hr1.2)
          · exact hni1.1 (hW ▸ hr2.1)
          · exact hni1.1 (hW ▸ hr2.2)
          · exact hd.1 hW
          · exact hd.2.1 hW
          · exact hni1.2 (hW ▸ hr2.1)
          · exact hni1.2 (hW ▸ hr2.2)
          · exact hd.2.2.1 hW
          · exact hd.2.2.2 hW
        cases ae with
        | real e' =>
          have hmem_both : ∀ (k : Fin (circVisits E f).length) (T : AugTriangle inst.m inst.Q₀),
              (T = ⟨s(((circVisits E f)[k]).1, (sw.path k).1), ((circVisits E f)[k]).2.1⟩ ∨
               T = ⟨s((sw.path k).1, (sw.path k).2), sw.z⟩ ∨
               T = ⟨s((sw.path k).2, ((circVisits E f)[k]).2.2), ((circVisits E f)[k]).2.1⟩) →
              AugEdge.real e' ∈ triEdges T →
              ∀ w ∈ e', w = ((circVisits E f)[k]).1 ∨ w = ((circVisits E f)[k]).2.2 ∨
                w = (sw.path k).1 ∨ w = (sw.path k).2 := by
            intro k T hT he w hw
            rcases hT with rfl | rfl | rfl
            · rw [mem_triEdges_real_iff] at he; subst he; rw [Sym2.mem_iff] at hw
              rcases hw with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
            · rw [mem_triEdges_real_iff] at he; subst he; rw [Sym2.mem_iff] at hw
              rcases hw with rfl | rfl
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl))
            · rw [mem_triEdges_real_iff] at he; subst he; rw [Sym2.mem_iff] at hw
              rcases hw with rfl | rfl
              · exact Or.inr (Or.inr (Or.inr rfl))
              · exact Or.inr (Or.inl rfl)
          obtain ⟨w, hw, hw1⟩ := hrow_of k₁ T₁ h1' (AugEdge.real e') ha1
          exact hdisj_row w w hw1 (hmem_both k₂ T₂ h2' ha2 w hw) rfl
        | req w c' =>
          obtain ⟨w₁, hw1_eq, hw1⟩ := hrow_of k₁ T₁ h1' (AugEdge.req w c') ha1
          obtain ⟨w₂, hw2_eq, hw2⟩ := hrow_of k₂ T₂ h2' (AugEdge.req w c') ha2
          exact hdisj_row w₁ w₂ hw1 hw2 (hw1_eq.trans hw2_eq.symm)
  · -- Exact union of `triEdges` equals `sw.edgeFinset ∪ circPhysEdges E f`
    rw [hspec.2.2.2.2.2.2.2]
    ext ae
    simp only [Finset.mem_biUnion, SwitchData.state1Tris, SwitchData.edgeFinset, Finset.mem_union,
      Finset.mem_image, List.mem_toFinset, Finset.mem_univ, true_and, pathEdgeFinset,
      Finset.mem_insert, Finset.mem_singleton, List.mem_map, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨T, ⟨p, hp, rfl⟩ | ⟨k, rfl | rfl | rfl⟩, hae⟩
      · have hr := circMatching_mem_circRows E f hp
        cases ae with
        | real e =>
          rw [mem_triEdges_real_iff] at hae; right; left; exact ⟨p, hp, congrArg AugEdge.real hae.symm⟩
        | req w c' =>
          rw [mem_triEdges_req_iff] at hae
          rcases hae with ⟨rfl | rfl, rfl⟩
          · left; left; exact ⟨_, hr.1, rfl⟩
          · left; left; exact ⟨_, hr.2, rfl⟩
      · cases ae with
        | real e =>
          rw [mem_triEdges_real_iff] at hae; left; right; exact ⟨k, Or.inl (congrArg AugEdge.real hae)⟩
        | req w c' =>
          rw [mem_triEdges_req_iff] at hae
          rcases hae with ⟨rfl | rfl, rfl⟩
          · right; right; exact ⟨_, List.getElem_mem k.isLt, Or.inl rfl⟩
          · left; right; exact ⟨k, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · cases ae with
        | real e =>
          rw [mem_triEdges_real_iff] at hae; left; right; exact ⟨k, Or.inr (Or.inl (congrArg AugEdge.real hae))⟩
        | req w c' =>
          rw [mem_triEdges_req_iff] at hae
          rcases hae with ⟨rfl | rfl, rfl⟩
          · left; right; exact ⟨k, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
          · left; right; exact ⟨k, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩
      · cases ae with
        | real e =>
          rw [mem_triEdges_real_iff] at hae; left; right; exact ⟨k, Or.inr (Or.inr (Or.inl (congrArg AugEdge.real hae)))⟩
        | req w c' =>
          rw [mem_triEdges_req_iff] at hae
          rcases hae with ⟨rfl | rfl, rfl⟩
          · left; right; exact ⟨k, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
          · right; right; exact ⟨_, List.getElem_mem k.isLt, Or.inr rfl⟩
    · rintro ((⟨r, hr, rfl⟩ | ⟨k, h⟩) | (⟨p, hp, rfl⟩ | ⟨t, ht, hreq⟩))
      · obtain ⟨p, hp, hp1 | hp2⟩ := exists_matching_of_mem_circRows E f hr
        · exact ⟨⟨s(p.1, p.2), sw.z⟩, Or.inl ⟨p, hp, rfl⟩,
            (mem_triEdges_req_iff ..).2 ⟨Or.inl hp1.symm, rfl⟩⟩
        · exact ⟨⟨s(p.1, p.2), sw.z⟩, Or.inl ⟨p, hp, rfl⟩,
            (mem_triEdges_req_iff ..).2 ⟨Or.inr hp2.symm, rfl⟩⟩
      · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨_, Or.inr ⟨k, Or.inl rfl⟩, (mem_triEdges_real_iff ..).2 rfl⟩
        · exact ⟨_, Or.inr ⟨k, Or.inr (Or.inl rfl)⟩, (mem_triEdges_real_iff ..).2 rfl⟩
        · exact ⟨_, Or.inr ⟨k, Or.inr (Or.inr rfl)⟩, (mem_triEdges_real_iff ..).2 rfl⟩
        · exact ⟨_, Or.inr ⟨k, Or.inl rfl⟩, (mem_triEdges_req_iff ..).2 ⟨Or.inr rfl, rfl⟩⟩
        · exact ⟨_, Or.inr ⟨k, Or.inr (Or.inl rfl)⟩, (mem_triEdges_req_iff ..).2 ⟨Or.inl rfl, rfl⟩⟩
        · exact ⟨_, Or.inr ⟨k, Or.inr (Or.inr rfl)⟩, (mem_triEdges_req_iff ..).2 ⟨Or.inl rfl, rfl⟩⟩
        · exact ⟨_, Or.inr ⟨k, Or.inr (Or.inl rfl)⟩, (mem_triEdges_req_iff ..).2 ⟨Or.inr rfl, rfl⟩⟩
      · exact ⟨⟨s(p.1, p.2), sw.z⟩, Or.inl ⟨p, hp, rfl⟩, (mem_triEdges_real_iff ..).2 rfl⟩
      · rcases List.mem_iff_getElem.1 ht with ⟨idx, hidx, rfl⟩
        let k : Fin (circVisits E f).length := ⟨idx, hidx⟩
        rcases hreq with rfl | rfl
        · exact ⟨_, Or.inr ⟨k, Or.inl rfl⟩, (mem_triEdges_req_iff ..).2 ⟨Or.inl rfl, rfl⟩⟩
        · exact ⟨_, Or.inr ⟨k, Or.inr (Or.inr rfl)⟩, (mem_triEdges_req_iff ..).2 ⟨Or.inr rfl, rfl⟩⟩

/-! ### 2. Per-Switch Degree Bounds -/

/-- Row degree of a single switch `sw`: `≤ 2` on `circRows E f`, `≤ 4` on `sw.intRows`, `0` elsewhere. -/
lemma SwitchData.row_deg_le (hD : D ⊆ Instance.augEdges inst)
    {E : EmbeddedTrails inst D net ι_new M_free} {f : net.Circ} (sw : SwitchData E f)
    (v : Fin inst.m) :
    augDeg sw.edgeFinset (.inl v) ≤
      (if v ∈ circRows E f then 2 else 0) + (if v ∈ sw.intRows then 4 else 0) := by
  classical
  obtain ⟨hv_ne, hv_disj⟩ := circVisits_rows_disj hD E f
  by_cases hrv : v ∈ circRows E f
  · rw [ite_eq_left hrv]
    obtain ⟨k₀, hk₀⟩ := exists_visit_of_mem_circRows hD E f hrv
    let ePath : AugEdge inst.m inst.Q₀ :=
      if ((circVisits E f)[k₀]).1 = v then
        AugEdge.real s(((circVisits E f)[k₀]).1, (sw.path k₀).1)
      else AugEdge.real s((sw.path k₀).2, ((circVisits E f)[k₀]).2.2)
    have hsub : sw.edgeFinset.filter (incident (.inl v)) ⊆ {AugEdge.req v sw.z, ePath} := by
      intro ae hae
      simp only [Finset.mem_filter, SwitchData.edgeFinset, Finset.mem_union, Finset.mem_image,
        Finset.mem_biUnion, Finset.mem_univ, true_and, pathEdgeFinset, Finset.mem_insert,
        Finset.mem_singleton] at hae ⊢
      rcases hae with ⟨⟨r, _, rfl⟩ | ⟨k, h⟩, hinc⟩
      · left; simp only [incident] at hinc; rw [hinc]
      · have hni := sw.hpath_notin_rows k
        have hkk : k = k₀ := by
          by_contra hne
          have hvd := hv_disj k k₀ hne
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [incident, Sym2.mem_iff] at hinc
          · rcases hinc with rfl | rfl
            · rcases hk₀ with h1 | h2 <;> [exact hvd.1 h1.symm; exact hvd.2.1 h2.symm]
            · exact hni.1 hrv
          · rcases hinc with rfl | rfl <;> [exact hni.1 hrv; exact hni.2 hrv]
          · rcases hinc with rfl | rfl
            · exact hni.2 hrv
            · rcases hk₀ with h1 | h2 <;> [exact hvd.2.2.1 h1.symm; exact hvd.2.2.2 h2.symm]
          · exact hni.1 (hinc ▸ hrv)
          · exact hni.1 (hinc ▸ hrv)
          · exact hni.2 (hinc ▸ hrv)
          · exact hni.2 (hinc ▸ hrv)
        subst hkk
        right
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [incident, Sym2.mem_iff] at hinc
        · rcases hinc with h1 | h2
          · dsimp only [ePath]; rw [ite_eq_left h1.symm]
          · exact absurd (h2 ▸ hrv) hni.1
        · rcases hinc with h1 | h2 <;> [exact absurd (h1 ▸ hrv) hni.1; exact absurd (h2 ▸ hrv) hni.2]
        · rcases hinc with h1 | h2
          · exact absurd (h1 ▸ hrv) hni.2
          · dsimp only [ePath]
            have hne1 : ((circVisits E f)[k]).1 ≠ v := fun h1' => hv_ne k (h1'.trans h2)
            rw [ite_eq_right hne1]
        · exact absurd (hinc ▸ hrv) hni.1
        · exact absurd (hinc ▸ hrv) hni.1
        · exact absurd (hinc ▸ hrv) hni.2
        · exact absurd (hinc ▸ hrv) hni.2
    have hcard : augDeg sw.edgeFinset (.inl v) ≤ 2 :=
      (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    omega
  · rw [ite_eq_right hrv, zero_add]
    by_cases hiv : v ∈ sw.intRows
    · rw [ite_eq_left hiv]
      simp only [SwitchData.intRows, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton] at hiv
      rcases hiv with ⟨k₀, hv1 | hv2⟩
      · have hsub : sw.edgeFinset.filter (incident (.inl v)) ⊆
            { AugEdge.real s(((circVisits E f)[k₀]).1, (sw.path k₀).1),
              AugEdge.real s((sw.path k₀).1, (sw.path k₀).2),
              AugEdge.req (sw.path k₀).1 ((circVisits E f)[k₀]).2.1,
              AugEdge.req (sw.path k₀).1 sw.z } := by
          intro ae hae
          simp only [Finset.mem_filter, SwitchData.edgeFinset, Finset.mem_union, Finset.mem_image,
            Finset.mem_biUnion, Finset.mem_univ, true_and, pathEdgeFinset, Finset.mem_insert,
            Finset.mem_singleton] at hae ⊢
          rcases hae with ⟨⟨r, hr, rfl⟩ | ⟨k, h⟩, hinc⟩
          · simp only [incident] at hinc; exact absurd (hinc ▸ hr) hrv
          · have hrk := circVisits_mem_circRows hD E f k
            have hkk : k = k₀ := by
              by_contra hne
              have hd := sw.hpath_disj k k₀ hne
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp only [incident, Sym2.mem_iff] at hinc
              · rcases hinc with rfl | rfl <;> [exact hrv hrk.1; exact hd.1 hv1]
              · rcases hinc with rfl | rfl <;> [exact hd.1 hv1; exact hd.2.2.1 hv1]
              · rcases hinc with rfl | rfl <;> [exact hd.2.2.1 hv1; exact hrv hrk.2]
              · exact hd.1 (hinc.symm.trans hv1)
              · exact hd.1 (hinc.symm.trans hv1)
              · exact hd.2.2.1 (hinc.symm.trans hv1)
              · exact hd.2.2.1 (hinc.symm.trans hv1)
            subst hkk
            have hpne := (sw.hpath_adj k).2.2.2
            rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [incident, Sym2.mem_iff] at hinc
            · left; rfl
            · right; left; rfl
            · rcases hinc with h1 | h2
              · exact absurd (hv1.symm.trans h1) hpne
              · exact absurd (h2 ▸ hrk.2) hrv
            · right; right; left; rfl
            · right; right; right; rfl
            · exact absurd (hv1.symm.trans hinc) hpne
            · exact absurd (hv1.symm.trans hinc) hpne
        exact (Finset.card_le_card hsub).trans
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1))
      · have hsub : sw.edgeFinset.filter (incident (.inl v)) ⊆
            { AugEdge.real s((sw.path k₀).1, (sw.path k₀).2),
              AugEdge.real s((sw.path k₀).2, ((circVisits E f)[k₀]).2.2),
              AugEdge.req (sw.path k₀).2 ((circVisits E f)[k₀]).2.1,
              AugEdge.req (sw.path k₀).2 sw.z } := by
          intro ae hae
          simp only [Finset.mem_filter, SwitchData.edgeFinset, Finset.mem_union, Finset.mem_image,
            Finset.mem_biUnion, Finset.mem_univ, true_and, pathEdgeFinset, Finset.mem_insert,
            Finset.mem_singleton] at hae ⊢
          rcases hae with ⟨⟨r, hr, rfl⟩ | ⟨k, h⟩, hinc⟩
          · simp only [incident] at hinc; exact absurd (hinc ▸ hr) hrv
          · have hrk := circVisits_mem_circRows hD E f k
            have hkk : k = k₀ := by
              by_contra hne
              have hd := sw.hpath_disj k k₀ hne
              rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp only [incident, Sym2.mem_iff] at hinc
              · rcases hinc with rfl | rfl <;> [exact hrv hrk.1; exact hd.2.1 hv2]
              · rcases hinc with rfl | rfl <;> [exact hd.2.1 hv2; exact hd.2.2.2 hv2]
              · rcases hinc with rfl | rfl <;> [exact hd.2.2.2 hv2; exact hrv hrk.2]
              · exact hd.2.1 (hinc.symm.trans hv2)
              · exact hd.2.1 (hinc.symm.trans hv2)
              · exact hd.2.2.2 (hinc.symm.trans hv2)
              · exact hd.2.2.2 (hinc.symm.trans hv2)
            subst hkk
            have hpne := (sw.hpath_adj k).2.2.2
            rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp only [incident, Sym2.mem_iff] at hinc
            · rcases hinc with h1 | h2
              · exact absurd (h1 ▸ hrk.1) hrv
              · exact absurd (h2.symm.trans hv2) hpne
            · left; rfl
            · right; left; rfl
            · exact absurd (hinc.symm.trans hv2) hpne
            · exact absurd (hinc.symm.trans hv2) hpne
            · right; right; left; rfl
            · right; right; right; rfl
        exact (Finset.card_le_card hsub).trans
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1))
    · rw [ite_eq_right hiv]
      have hemp : sw.edgeFinset.filter (incident (.inl v)) = ∅ := by
        ext ae
        simp only [Finset.mem_filter, SwitchData.edgeFinset, Finset.mem_union, Finset.mem_image,
          Finset.mem_biUnion, Finset.mem_univ, true_and, pathEdgeFinset, Finset.mem_insert,
          Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro (⟨r, hr, rfl⟩ | ⟨k, h⟩) hinc
        · simp only [incident] at hinc; exact hrv (hinc ▸ hr)
        · have hrk := circVisits_mem_circRows hD E f k
          have hin1 : (sw.path k).1 ∈ sw.intRows :=
            Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, Finset.mem_insert_self ..⟩
          have hin2 : (sw.path k).2 ∈ sw.intRows :=
            Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [incident, Sym2.mem_iff] at hinc
          · rcases hinc with rfl | rfl <;> [exact hrv hrk.1; exact hiv hin1]
          · rcases hinc with rfl | rfl <;> [exact hiv hin1; exact hiv hin2]
          · rcases hinc with rfl | rfl <;> [exact hiv hin2; exact hrv hrk.2]
          · exact hiv (hinc ▸ hin1)
          · exact hiv (hinc ▸ hin1)
          · exact hiv (hinc ▸ hin2)
          · exact hiv (hinc ▸ hin2)
      unfold augDeg; rw [hemp, Finset.card_empty]

/-- Color degree of a single switch `sw`: `≤ 40` at `sw.z`, plus `2` per visit of `f` using `c`. -/
lemma SwitchData.col_deg_le (hD : D ⊆ Instance.augEdges inst)
    {E : EmbeddedTrails inst D net ι_new M_free} {f : net.Circ} (sw : SwitchData E f)
    (c : Fin inst.Q₀) :
    augDeg sw.edgeFinset (.inr c) ≤
      (if c = sw.z then 40 else 0) +
      2 * (Finset.univ.filter fun k : Fin (circVisits E f).length => ((circVisits E f)[k]).2.1 = c).card := by
  classical
  have hspec := circ_matching_visits_spec hD E f
  have hR_le : (circRows E f).card ≤ 20 := by
    calc (circRows E f).card
        ≤ ((circMatching E f).flatMap fun p => [p.1, p.2]).length := List.toFinset_card_le _
      _ = 2 * (circMatching E f).length := by
          have : ∀ l : List (Fin inst.m × Fin inst.m), (l.flatMap fun p => [p.1, p.2]).length = 2 * l.length := by
            intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
          exact this _
      _ ≤ 20 := by have := hspec.2.2.2.1; omega
  have hV_le : (circVisits E f).length ≤ 10 := hspec.2.2.2.2.1
  by_cases hcz : c = sw.z
  · rw [ite_eq_left hcz]
    subst c
    let S1 := (circRows E f).image fun r => AugEdge.req r sw.z
    let S2 := (Finset.univ : Finset (Fin (circVisits E f).length)).biUnion fun k =>
      {AugEdge.req (sw.path k).1 sw.z, AugEdge.req (sw.path k).2 sw.z}
    have hsub : sw.edgeFinset.filter (incident (.inr sw.z)) ⊆ S1 ∪ S2 := by
      intro ae hae
      simp only [Finset.mem_filter, SwitchData.edgeFinset, Finset.mem_union, Finset.mem_image,
        Finset.mem_biUnion, Finset.mem_univ, true_and, pathEdgeFinset, Finset.mem_insert,
        Finset.mem_singleton, S1, S2] at hae ⊢
      rcases hae with ⟨⟨r, hr, rfl⟩ | ⟨k, h⟩, hinc⟩
      · left; exact ⟨r, hr, rfl⟩
      · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [incident] at hinc
        · exact absurd hinc.symm (sw.hz_ne_visit k)
        · right; exact ⟨k, Or.inl rfl⟩
        · exact absurd hinc.symm (sw.hz_ne_visit k)
        · right; exact ⟨k, Or.inr rfl⟩
    have h1 : S1.card ≤ 20 := Finset.card_image_le.trans hR_le
    have h2 : S2.card ≤ 20 := by
      calc S2.card
          ≤ ∑ k : Fin (circVisits E f).length, ({AugEdge.req (sw.path k).1 sw.z, AugEdge.req (sw.path k).2 sw.z} :
              Finset (AugEdge inst.m inst.Q₀)).card := Finset.card_biUnion_le
        _ ≤ ∑ _k : Fin (circVisits E f).length, 2 :=
            Finset.sum_le_sum fun k _ => (Finset.card_insert_le _ _).trans (by simp)
        _ = (circVisits E f).length * 2 := by simp
        _ ≤ 20 := by omega
    have htot := (Finset.card_le_card hsub).trans (Finset.card_union_le S1 S2)
    unfold augDeg; omega
  · rw [ite_eq_right hcz, zero_add]
    let K := Finset.univ.filter fun k : Fin (circVisits E f).length => ((circVisits E f)[k]).2.1 = c
    let S2 := K.biUnion fun k => {AugEdge.req (sw.path k).1 c, AugEdge.req (sw.path k).2 c}
    have hsub : sw.edgeFinset.filter (incident (.inr c)) ⊆ S2 := by
      intro ae hae
      simp only [Finset.mem_filter, SwitchData.edgeFinset, Finset.mem_union, Finset.mem_image,
        Finset.mem_biUnion, Finset.mem_univ, true_and, pathEdgeFinset, Finset.mem_insert,
        Finset.mem_singleton, S2, K] at hae ⊢
      rcases hae with ⟨⟨r, _, rfl⟩ | ⟨k, h⟩, hinc⟩
      · simp [incident] at hinc; exact absurd hinc hcz
      · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [incident] at hinc
        · exact ⟨k, hinc.symm, Or.inl (by simp [hinc])⟩
        · exact absurd hinc hcz
        · exact ⟨k, hinc.symm, Or.inr (by simp [hinc])⟩
        · exact absurd hinc hcz
    calc augDeg sw.edgeFinset (.inr c)
        ≤ S2.card := Finset.card_le_card hsub
      _ ≤ ∑ k ∈ K, ({AugEdge.req (sw.path k).1 c, AugEdge.req (sw.path k).2 c} :
            Finset (AugEdge inst.m inst.Q₀)).card := Finset.card_biUnion_le
      _ ≤ ∑ _k ∈ K, 2 := Finset.sum_le_sum fun k _ => (Finset.card_insert_le _ _).trans (by simp)
      _ = 2 * K.card := by simp [Nat.mul_comm]

/-! ### 3. Counting Lemmas Across All Circuits (`net.Circ`) -/

/-- Double counting: `Fintype.card net.Circ ≤ 5 * Fintype.card net.E_aux`. -/
lemma card_circ_le_five_mul_aux {V_old E_old : Type} [Fintype V_old] [DecidableEq V_old]
    [Fintype E_old] [DecidableEq E_old] {tailOld headOld : E_old → V_old}
    (net : CircuitNetworkData tailOld headOld) :
    Fintype.card net.Circ ≤ 5 * Fintype.card net.E_aux := by
  classical
  have hex_aux : ∀ f : net.Circ, ∃ a : net.E_aux, .inr a ∈ net.circArcs f := by
    intro f
    have hL : 2 ≤ (net.circArcs f).length := net.hcirc_len_lo f
    let a0 := (net.circArcs f)[0]'(by omega)
    let a1 := (net.circArcs f)[1]'(by omega)
    cases h0 : a0 with
    | inr a => exact ⟨a, h0 ▸ List.getElem_mem (by omega)⟩
    | inl e0 =>
      cases h1 : a1 with
      | inr a => exact ⟨a, h1 ▸ List.getElem_mem (by omega)⟩
      | inl e1 =>
        exfalso
        have hnodup := net.hcirc_nodup f
        have hne : a0 ≠ a1 := by
          intro hEq
          have hfin : (⟨0, by omega⟩ : Fin (net.circArcs f).length) = ⟨1, by omega⟩ :=
            (List.nodup_iff_injective_getElem.1 hnodup) hEq
          simp at hfin
        have hm0 : .inl e0 ∈ net.circArcs f := h0 ▸ List.getElem_mem (by omega)
        have hm1 : .inl e1 ∈ net.circArcs f := h1 ▸ List.getElem_mem (by omega)
        rcases net.hcirc_old_visits f with ⟨e, _, huniq, _⟩ | ⟨hno, _⟩
        · have he0 : e0 = e := huniq e0 hm0
          have he1 : e1 = e := huniq e1 hm1
          exact hne (by rw [h0, h1, he0, he1])
        · exact hno e0 hm0
  have hsub : (Finset.univ : Finset net.Circ) ⊆
      Finset.univ.biUnion fun a : net.E_aux => Finset.univ.filter fun f : net.Circ => .inr a ∈ net.circArcs f := by
    intro f _
    obtain ⟨a, ha⟩ := hex_aux f
    exact Finset.mem_biUnion.2 ⟨a, Finset.mem_univ a, Finset.mem_filter.2 ⟨Finset.mem_univ f, ha⟩⟩
  calc Fintype.card net.Circ
      = (Finset.univ : Finset net.Circ).card := rfl
    _ ≤ (Finset.univ.biUnion fun a : net.E_aux =>
          Finset.univ.filter fun f : net.Circ => .inr a ∈ net.circArcs f).card := Finset.card_le_card hsub
    _ ≤ ∑ a : net.E_aux, (Finset.univ.filter fun f : net.Circ => .inr a ∈ net.circArcs f).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _a : net.E_aux, 5 := Finset.sum_le_sum fun a _ => by convert net.haux_cong a
    _ = 5 * Fintype.card net.E_aux := by simp [Nat.mul_comm]

/-- Helper: in any circuit `f`, for any index `i` at least one of `(circArcs f)[i]` and
`(circArcs f)[prev]` is an auxiliary arc `.inr a`. -/
private lemma circ_exists_aux_at_or_prev {V_old E_old : Type} [Fintype V_old] [DecidableEq V_old]
    [Fintype E_old] [DecidableEq E_old] {tailOld headOld : E_old → V_old}
    (net : CircuitNetworkData tailOld headOld) (f : net.Circ) (i : Fin (net.circArcs f).length) :
    let L := (net.circArcs f).length
    let hL : 0 < L := by have := net.hcirc_len_lo f; omega
    let prev : Fin L := ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL⟩
    (∃ a, (net.circArcs f)[i] = .inr a) ∨ (∃ a, (net.circArcs f)[prev] = .inr a) := by
  intro L hL prev
  have hL2 : 2 ≤ L := net.hcirc_len_lo f
  cases hi : (net.circArcs f)[i] with
  | inr a => left; exact ⟨a, rfl⟩
  | inl e1 =>
    cases hp : (net.circArcs f)[prev] with
    | inr a => right; exact ⟨a, rfl⟩
    | inl e2 =>
      exfalso
      have hne_idx : i ≠ prev := by
        intro hEq
        have hv : i.1 = (i.1 + L - 1) % L := congrArg Fin.val hEq
        have hiLt := i.isLt
        by_cases h0 : i.1 = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · rw [show i.1 + L - 1 = (i.1 - 1) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hne_arc : (net.circArcs f)[i] ≠ (net.circArcs f)[prev] := fun hEq =>
        hne_idx ((List.nodup_iff_injective_getElem.1 (net.hcirc_nodup f)) hEq)
      rcases net.hcirc_old_visits f with ⟨e, _, huniq, _⟩ | ⟨hno, _⟩
      · have h1 := huniq e1 (hi ▸ List.getElem_mem i.isLt)
        have h2 := huniq e2 (hp ▸ List.getElem_mem prev.isLt)
        exact hne_arc (by rw [hi, hp, h1, h2])
      · exact hno e1 (hi ▸ List.getElem_mem i.isLt)

/-- Total number of circuits `f : net.Circ` whose `circRows E f` contains a given row `v`. -/
lemma circRows_hits_le (hD : D ⊆ Instance.augEdges inst)
    (E : EmbeddedTrails inst D net ι_new M_free)
    (Δ_presc : ℕ)
    (hpresc_row : ∀ v : Fin inst.m,
      (Finset.univ.filter fun a : net.E_aux =>
        vertRole ι_new (net.tailAux a) = .rowA v ∨ vertRole ι_new (net.tailAux a) = .rowB v ∨
        vertRole ι_new (net.headAux a) = .rowA v ∨ vertRole ι_new (net.headAux a) = .rowB v).card ≤ Δ_presc)
    (v : Fin inst.m) :
    (Finset.univ.filter fun f : net.Circ => v ∈ circRows E f).card ≤ 5 * Δ_presc + 5 * M_free := by
  classical
  let A_presc : Finset net.E_aux := Finset.univ.filter fun a =>
    vertRole ι_new (net.tailAux a) = .rowA v ∨ vertRole ι_new (net.tailAux a) = .rowB v ∨
    vertRole ι_new (net.headAux a) = .rowA v ∨ vertRole ι_new (net.headAux a) = .rowB v
  let A_free : Finset net.E_aux := Finset.univ.filter fun a => v ∈ (E.step a).freeRows
  have hsub : (Finset.univ.filter fun f : net.Circ => v ∈ circRows E f) ⊆
      (A_presc ∪ A_free).biUnion fun a => Finset.univ.filter fun f : net.Circ => .inr a ∈ net.circArcs f := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, circRows, List.mem_toFinset] at hf
    -- Any row in `rowsM` belongs either to `circPrescRows` or to `(E.step a).freeRows` for some `.inr a ∈ circArcs f`.
    have hmem_all : v ∈ circPrescRows net ι_new f ∨
        ∃ a : net.E_aux, .inr a ∈ net.circArcs f ∧ v ∈ (E.step a).freeRows := by
      rcases List.mem_flatMap.1 hf with ⟨p, hp, hvp⟩
      unfold circMatching at hp
      rcases List.mem_flatMap.1 hp with ⟨i, _, hpi⟩
      have hv_real : v ∈ (arcStepData E ((net.circArcs f)[i])).realPairs.flatMap fun q => [q.1, q.2] :=
        List.mem_flatMap.2 ⟨p, hpi, hvp⟩
      have hval := arcStepData_valid hD E ((net.circArcs f)[i])
      rw [hval.hperm_real.mem_iff] at hv_real
      simp only [List.mem_append] at hv_real
      rcases hv_real with (hvA | hvF) | hvB
      · left
        unfold circPrescRows
        refine List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩
        rw [← roleRowA_append_roleRowB]; exact List.mem_append_left _ hvA
      · cases hi_arc : (net.circArcs f)[i] with
        | inl e =>
          simp only [hi_arc, arcStepData] at hvF
          rcases e with ⟨⟨ae, b⟩, _⟩; cases ae <;> cases b <;> simp [oldStepData] at hvF
        | inr a =>
          right; exact ⟨a, hi_arc ▸ List.getElem_mem i.isLt, by simpa [hi_arc, arcStepData] using hvF⟩
      · left
        let L := (net.circArcs f).length
        have hL_pos : 0 < L := by have := net.hcirc_len_lo f; omega
        let next : Fin L := ⟨(i.1 + 1) % L, Nat.mod_lt _ hL_pos⟩
        have hclosed : circArcHead net ((net.circArcs f)[i]) = circArcTail net ((net.circArcs f)[next]) := by
          have hc := net.hcirc_closed f i
          cases h1 : (net.circArcs f)[i] <;>
            cases h2 : (net.circArcs f)[(i.1 + 1) % (net.circArcs f).length]'(Nat.mod_lt _ hL_pos) <;>
            simpa [circArcHead, circArcTail, next, h1, h2] using hc
        unfold circPrescRows
        refine List.mem_flatMap.2 ⟨next, List.mem_finRange next, ?_⟩
        rw [← hclosed, ← roleRowA_append_roleRowB]; exact List.mem_append_right _ hvB
    rcases hmem_all with hvP | ⟨a, hma, hvF⟩
    · unfold circPrescRows at hvP
      rcases List.mem_flatMap.1 hvP with ⟨i, _, hvi⟩
      have hrole : vertRole ι_new (circArcTail net ((net.circArcs f)[i])) = .rowA v ∨
          vertRole ι_new (circArcTail net ((net.circArcs f)[i])) = .rowB v := by
        cases h : vertRole ι_new (circArcTail net ((net.circArcs f)[i])) <;> (rw [h] at hvi; simp [roleRow] at hvi ⊢)
        · exact hvi.symm
        · exact hvi.symm
      let L := (net.circArcs f).length
      have hL_pos : 0 < L := by have := net.hcirc_len_lo f; omega
      let prev : Fin L := ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩
      rcases circ_exists_aux_at_or_prev net f i with ⟨a, ha⟩ | ⟨a, ha⟩
      · refine Finset.mem_biUnion.2 ⟨a, Finset.mem_union_left _ ?_,
          Finset.mem_filter.2 ⟨Finset.mem_univ f, ha ▸ List.getElem_mem i.isLt⟩⟩
        simp only [A_presc, Finset.mem_filter, Finset.mem_univ, true_and]
        simp only [ha, circArcTail] at hrole
        rcases hrole with h1 | h2 <;> [exact Or.inl h1; exact Or.inr (Or.inl h2)]
      · have hclosed_prev : circArcHead net ((net.circArcs f)[prev]) = circArcTail net ((net.circArcs f)[i]) := by
          have hc := net.hcirc_closed f prev
          have hidx_eq : ((prev.1 + 1) % L) = i.1 := by
            dsimp only [prev]
            have hi := i.isLt
            by_cases h0 : i.1 = 0
            · rw [h0, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hL_pos Nat.one_pos),
                Nat.sub_add_cancel hL_pos, Nat.mod_self]
            · rw [show i.1 + L - 1 = (i.1 - 1) + L by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : i.1 - 1 < L), Nat.sub_add_cancel (by omega),
                Nat.mod_eq_of_lt hi]
          have hget : (net.circArcs f)[(prev.1 + 1) % (net.circArcs f).length]'(Nat.mod_lt _ hL_pos) =
              (net.circArcs f)[i] := by
            congr 1
          cases h1 : (net.circArcs f)[prev] <;> cases h2 : (net.circArcs f)[i] <;>
            simpa [circArcHead, circArcTail, hget, h1, h2] using hc
        refine Finset.mem_biUnion.2 ⟨a, Finset.mem_union_left _ ?_,
          Finset.mem_filter.2 ⟨Finset.mem_univ f, ha ▸ List.getElem_mem prev.isLt⟩⟩
        simp only [A_presc, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hclosed_prev, ha] at hrole
        simp only [circArcHead] at hrole
        rcases hrole with h1 | h2 <;> [exact Or.inr (Or.inr (Or.inl h1)); exact Or.inr (Or.inr (Or.inr h2))]
    · exact Finset.mem_biUnion.2 ⟨a, Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ a, hvF⟩),
        Finset.mem_filter.2 ⟨Finset.mem_univ f, hma⟩⟩
  calc (Finset.univ.filter fun f : net.Circ => v ∈ circRows E f).card
      ≤ ((A_presc ∪ A_free).biUnion fun a =>
          Finset.univ.filter fun f : net.Circ => .inr a ∈ net.circArcs f).card := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ A_presc ∪ A_free, (Finset.univ.filter fun f : net.Circ => .inr a ∈ net.circArcs f).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ A_presc ∪ A_free, 5 := Finset.sum_le_sum fun a _ => by convert net.haux_cong a
    _ = (A_presc ∪ A_free).card * 5 := by simp
    _ ≤ (A_presc.card + A_free.card) * 5 := Nat.mul_le_mul_right 5 (Finset.card_union_le _ _)
    _ ≤ (Δ_presc + M_free) * 5 := Nat.mul_le_mul_right 5 (Nat.add_le_add (hpresc_row v) (E.hrow_hits v))
    _ = 5 * Δ_presc + 5 * M_free := by ring

private lemma circArcHead_eq_circArcTail_next {V_old E_old : Type} [Fintype V_old] [DecidableEq V_old]
    [Fintype E_old] [DecidableEq E_old] {tailOld headOld : E_old → V_old}
    (net : CircuitNetworkData tailOld headOld) (f : net.Circ)
    (hL : 0 < (net.circArcs f).length) (i : Fin (net.circArcs f).length) :
    circArcHead net ((net.circArcs f)[i]) =
      circArcTail net ((net.circArcs f)[(i.1 + 1) % (net.circArcs f).length]'(Nat.mod_lt _ hL)) := by
  have hc := net.hcirc_closed f i
  cases h1 : (net.circArcs f)[i] <;>
    cases h2 : (net.circArcs f)[(i.1 + 1) % (net.circArcs f).length]'(Nat.mod_lt _ hL) <;>
    simpa [circArcHead, circArcTail, h1, h2] using hc

set_option maxHeartbeats 1200000 in
/-- Total number of visits using color `c` across all circuits `f : net.Circ`. -/
lemma total_circVisits_col_le (hD : D ⊆ Instance.augEdges inst)
    (E : EmbeddedTrails inst D net ι_new M_free)
    (Δ_presc : ℕ)
    (hpresc_col : ∀ c : Fin inst.Q₀,
      (Finset.univ.filter fun a : net.E_aux => vertRole ι_new (net.tailAux a) = .col c).card +
      (Finset.univ.filter fun a : net.E_aux => vertRole ι_new (net.headAux a) = .col c).card ≤ Δ_presc)
    (c : Fin inst.Q₀) :
    ∑ f : net.Circ, (Finset.univ.filter fun k : Fin (circVisits E f).length =>
      ((circVisits E f)[k]).2.1 = c).card ≤ 5 * Δ_presc + 5 * M_free := by
  classical
  have hper_f : ∀ f : net.Circ,
      (Finset.univ.filter fun k : Fin (circVisits E f).length => ((circVisits E f)[k]).2.1 = c).card ≤
      (Finset.univ.filter fun a : net.E_aux => .inr a ∈ net.circArcs f ∧ c ∈ (E.step a).freeCols).card +
      (Finset.univ.filter fun a : net.E_aux => .inr a ∈ net.circArcs f ∧ vertRole ι_new (net.tailAux a) = .col c).card +
      (Finset.univ.filter fun a : net.E_aux => .inr a ∈ net.circArcs f ∧ vertRole ι_new (net.headAux a) = .col c).card := by
    intro f
    let L := (net.circArcs f).length
    have hL_pos : 0 < L := by have := net.hcirc_len_lo f; omega
    -- Count occurrences of `c` in `((circVisits E f).map (·.2.1))`
    have hcount_eq : (Finset.univ.filter fun k : Fin (circVisits E f).length =>
        ((circVisits E f)[k]).2.1 = c).card =
        ((circVisits E f).map fun t => t.2.1).count c := by
      have hgen : ∀ l : List (Fin inst.m × Fin inst.Q₀ × Fin inst.m),
          (Finset.univ.filter fun k : Fin l.length => (l[k]).2.1 = c).card =
          (l.map fun t => t.2.1).count c := by
        intro l
        induction l with
        | nil => simp
        | cons t ts ih =>
          rw [List.map_cons, List.count_cons, ← ih]
          have hbij : (Finset.univ.filter fun k : Fin (t :: ts).length => ((t :: ts)[k]).2.1 = c).card =
              (if t.2.1 = c then 1 else 0) +
              (Finset.univ.filter fun k : Fin ts.length => (ts[k]).2.1 = c).card := by
            have hdisj : Disjoint
                (Finset.univ.filter fun k : Fin (t :: ts).length => k = 0 ∧ ((t :: ts)[k]).2.1 = c)
                (Finset.univ.filter fun k : Fin (t :: ts).length => k ≠ 0 ∧ ((t :: ts)[k]).2.1 = c) :=
              Finset.disjoint_filter.2 fun _ _ h1 h2 => h2.1 h1.1
            have hunion : (Finset.univ.filter fun k : Fin (t :: ts).length => ((t :: ts)[k]).2.1 = c) =
                (Finset.univ.filter fun k : Fin (t :: ts).length => k = 0 ∧ ((t :: ts)[k]).2.1 = c) ∪
                (Finset.univ.filter fun k : Fin (t :: ts).length => k ≠ 0 ∧ ((t :: ts)[k]).2.1 = c) := by
              ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              by_cases h0 : k = 0 <;> simp [h0]
            rw [hunion, Finset.card_union_of_disjoint hdisj]
            congr 1
            · by_cases ht : t.2.1 = c
              · rw [ite_eq_left ht]
                have hEq : (Finset.univ.filter fun k : Fin (t :: ts).length =>
                    k = 0 ∧ ((t :: ts)[k]).2.1 = c) = {0} := by
                  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                  constructor
                  · intro h; exact h.1
                  · rintro rfl; exact ⟨rfl, ht⟩
                rw [hEq, Finset.card_singleton]
              · rw [ite_eq_right ht]
                have hEq : (Finset.univ.filter fun k : Fin (t :: ts).length =>
                    k = 0 ∧ ((t :: ts)[k]).2.1 = c) = ∅ := by
                  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                    iff_false, not_and]
                  rintro rfl; exact ht
                rw [hEq, Finset.card_empty]
            · refine Finset.card_bij (fun k hk => k.pred (Finset.mem_filter.1 hk).2.1) ?_ ?_ ?_
              · intro k hk
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
                have hpred : (t :: ts)[k] = ts[k.pred hk.1] := by
                  cases k using Fin.cases with
                  | zero => exact absurd rfl hk.1
                  | succ j => rfl
                rw [← hpred]; exact hk.2
              · intro k₁ h1 k₂ h2 heq
                exact Fin.pred_inj.1 heq
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact ⟨j.succ, Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.succ_ne_zero j, hj⟩, rfl⟩
          rw [hbij]; by_cases ht : t.2.1 = c <;> simp [ht, beq_iff_eq]; omega
      exact hgen (circVisits E f)
    rw [hcount_eq]
    unfold circVisits
    rw [List.map_append, List.count_append]
    -- Part A: interior visits count `≤ |{a | .inr a ∈ circArcs f ∧ c ∈ freeCols}|`
    have hA : (((List.finRange L).flatMap fun i =>
        (arcStepData E ((net.circArcs f)[i])).intVisits).map fun t => t.2.1).count c ≤
        (Finset.univ.filter fun a : net.E_aux => .inr a ∈ net.circArcs f ∧ c ∈ (E.step a).freeCols).card := by
      have hsum_c : ∀ l : List (Fin L),
          ((l.flatMap fun i => (arcStepData E ((net.circArcs f)[i])).intVisits).map fun t => t.2.1).count c =
          (l.map fun i => (((arcStepData E ((net.circArcs f)[i])).intVisits).map fun t => t.2.1).count c).sum := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih => rw [List.flatMap_cons, List.map_append, List.count_append, List.map_cons, List.sum_cons, ih]
      rw [hsum_c]
      have hterm : ∀ i : Fin L,
          (((arcStepData E ((net.circArcs f)[i])).intVisits).map fun t => t.2.1).count c ≤
          if ∃ a : net.E_aux, (net.circArcs f)[i] = .inr a ∧ c ∈ (E.step a).freeCols then 1 else 0 := by
        intro i
        have hval := arcStepData_valid hD E ((net.circArcs f)[i])
        cases hi : (net.circArcs f)[i] with
        | inl e =>
          simp only [arcStepData]
          rcases e with ⟨⟨ae, b⟩, _⟩; cases ae <;> cases b <;> simp [oldStepData]
        | inr a =>
          simp only [hi, arcStepData] at hval ⊢
          cases hvs : (E.step a).intVisits with
          | nil => simp
          | cons t ts =>
            have hts : ts = [] := by
              have hlen := hval.hintVisits_len
              rw [hvs, List.length_cons] at hlen
              exact List.eq_nil_of_length_eq_zero (by omega)
            subst hts
            by_cases hc : t.2.1 = c
            · have hfc : c ∈ (E.step a).freeCols := hc ▸ hval.hint_col_free t (by rw [hvs]; exact List.mem_cons_self ..)
              rw [ite_eq_left ⟨a, rfl, hfc⟩]; simp [hc]
            · simp [hc]
      have hsum_le : ((List.finRange L).map fun i =>
            (((arcStepData E ((net.circArcs f)[i])).intVisits).map fun t => t.2.1).count c).sum ≤
          (Finset.univ.filter fun i : Fin L =>
            ∃ a : net.E_aux, (net.circArcs f)[i] = .inr a ∧ c ∈ (E.step a).freeCols).card := by
        have h1 : ∀ l : List (Fin L), l.Nodup →
            (l.map fun i => (((arcStepData E ((net.circArcs f)[i])).intVisits).map fun t => t.2.1).count c).sum ≤
            (l.toFinset.filter fun i : Fin L =>
              ∃ a : net.E_aux, (net.circArcs f)[i] = .inr a ∧ c ∈ (E.step a).freeCols).card := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons x xs ih =>
            intro hn
            rw [List.nodup_cons] at hn
            rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
            have hnot : x ∉ xs.toFinset.filter (fun i : Fin L =>
                ∃ a : net.E_aux, (net.circArcs f)[i] = .inr a ∧ c ∈ (E.step a).freeCols) :=
              fun h => hn.1 (List.mem_toFinset.1 (Finset.mem_filter.1 h).1)
            have htx := hterm x
            have hih := ih hn.2
            split_ifs at htx ⊢
            · rw [Finset.card_insert_of_notMem hnot]; omega
            · omega
        have := h1 (List.finRange L) (List.nodup_finRange L)
        simpa [List.toFinset_finRange] using this
      refine hsum_le.trans ?_
      refine Finset.card_le_card_of_injOn
        (fun i => if h : ∃ a : net.E_aux, (net.circArcs f)[i] = .inr a then Classical.choose h else
          Classical.choose (show ∃ a : net.E_aux, .inr a ∈ net.circArcs f by
            rcases circ_exists_aux_at_or_prev net f i with ⟨a, ha⟩ | ⟨a, ha⟩
            · exact ⟨a, ha ▸ List.getElem_mem i.isLt⟩
            · exact ⟨a, ha ▸ List.getElem_mem (Nat.mod_lt _ hL_pos)⟩)) ?_ ?_
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases hi with ⟨a, ha, hfc⟩
        have hex : ∃ a' : net.E_aux, (net.circArcs f)[i] = .inr a' := ⟨a, ha⟩
        rw [dite_eq_left hex]
        have hspec := Classical.choose_spec hex
        have haEq : Classical.choose hex = a := Sum.inr.inj (hspec.symm.trans ha)
        rw [haEq]; exact ⟨ha ▸ List.getElem_mem i.isLt, hfc⟩
      · intro i₁ h1 i₂ h2 heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with ⟨a₁, ha₁, _⟩; rcases h2 with ⟨a₂, ha₂, _⟩
        have hex1 : ∃ a' : net.E_aux, (net.circArcs f)[i₁] = .inr a' := ⟨a₁, ha₁⟩
        have hex2 : ∃ a' : net.E_aux, (net.circArcs f)[i₂] = .inr a' := ⟨a₂, ha₂⟩
        dsimp only at heq
        rw [dite_eq_left hex1, dite_eq_left hex2] at heq
        have h1' := Classical.choose_spec hex1
        have h2' := Classical.choose_spec hex2
        rw [heq] at h1'
        exact (List.nodup_iff_injective_getElem.1 (net.hcirc_nodup f)) (h1'.trans h2'.symm)
    -- Part B: boundary visits count `≤ |tail = col c| + |head = col c|`
    let stepB : Fin L → List (Fin inst.m × Fin inst.Q₀ × Fin inst.m) := fun i =>
      let prev : Fin L := ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩
      match vertRole ι_new (circArcTail net ((net.circArcs f)[i])),
            (arcStepData E ((net.circArcs f)[prev])).rightRow,
            (arcStepData E ((net.circArcs f)[i])).leftRow with
      | .col c', some y, some x => [(y, c', x)]
      | _, _, _ => []
    have hB : (((List.finRange L).flatMap stepB).map fun t => t.2.1).count c ≤
        (Finset.univ.filter fun a : net.E_aux => .inr a ∈ net.circArcs f ∧ vertRole ι_new (net.tailAux a) = .col c).card +
        (Finset.univ.filter fun a : net.E_aux => .inr a ∈ net.circArcs f ∧ vertRole ι_new (net.headAux a) = .col c).card := by
      have hcnt_le : (((List.finRange L).flatMap stepB).map fun t => t.2.1).count c ≤
          (Finset.univ.filter fun i : Fin L =>
            vertRole ι_new (circArcTail net ((net.circArcs f)[i])) = .col c).card := by
        have h1 : ∀ l : List (Fin L), l.Nodup →
            ((l.flatMap stepB).map fun t => t.2.1).count c ≤
            (l.toFinset.filter fun i : Fin L =>
              vertRole ι_new (circArcTail net ((net.circArcs f)[i])) = .col c).card := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons x xs ih =>
            intro hn
            rw [List.nodup_cons] at hn
            rw [List.flatMap_cons, List.map_append, List.count_append, List.toFinset_cons, Finset.filter_insert]
            have hnot : x ∉ xs.toFinset.filter (fun i : Fin L =>
                vertRole ι_new (circArcTail net ((net.circArcs f)[i])) = .col c) :=
              fun h => hn.1 (List.mem_toFinset.1 (Finset.mem_filter.1 h).1)
            have hih := ih hn.2
            have hx_le : ((stepB x).map fun t => t.2.1).count c ≤
                if vertRole ι_new (circArcTail net ((net.circArcs f)[x])) = .col c then 1 else 0 := by
              dsimp only [stepB]
              cases vertRole ι_new (circArcTail net ((net.circArcs f)[x]))
              · simp
              · simp
              · rename_i c'
                cases (arcStepData E ((net.circArcs f)[(⟨(x.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩ : Fin L)])).rightRow <;>
                  cases (arcStepData E ((net.circArcs f)[x])).leftRow <;> simp
                by_cases hcc : c' = c <;> simp [hcc]
            split_ifs at hx_le ⊢
            · rw [Finset.card_insert_of_notMem hnot]; omega
            · omega
        have := h1 (List.finRange L) (List.nodup_finRange L)
        simpa [List.toFinset_finRange] using this
      refine hcnt_le.trans ?_
      let I := Finset.univ.filter fun i : Fin L => vertRole ι_new (circArcTail net ((net.circArcs f)[i])) = .col c
      let I1 := I.filter fun i => ∃ a : net.E_aux, (net.circArcs f)[i] = .inr a
      let I2 := I.filter fun i => ¬ ∃ a : net.E_aux, (net.circArcs f)[i] = .inr a
      have hsplit : I.card = I1.card + I2.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1)]
        congr 1; ext i
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hi
          by_cases h' : ∃ a : net.E_aux, (net.circArcs f)[i] = .inr a
          · exact Or.inl ⟨hi, h'⟩
          · exact Or.inr ⟨hi, h'⟩
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      rw [hsplit]
      refine Nat.add_le_add ?_ ?_
      · -- `I1.card ≤ |tailAux = col c|`
        refine Finset.card_le_card_of_injOn
          (fun i => if h : ∃ a : net.E_aux, (net.circArcs f)[i] = .inr a then Classical.choose h else
            Classical.choose (show ∃ a : net.E_aux, .inr a ∈ net.circArcs f by
              rcases circ_exists_aux_at_or_prev net f i with ⟨a, ha⟩ | ⟨a, ha⟩
              · exact ⟨a, ha ▸ List.getElem_mem i.isLt⟩
              · exact ⟨a, ha ▸ List.getElem_mem (Nat.mod_lt _ hL_pos)⟩)) ?_ ?_
        · intro i hi
          simp only [Finset.mem_coe, I1, I, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rw [dite_eq_left hi.2]
          have hspec := Classical.choose_spec hi.2
          refine ⟨hspec ▸ List.getElem_mem i.isLt, ?_⟩
          have h1 := hi.1
          rw [hspec] at h1
          exact h1
        · intro i₁ h1 i₂ h2 heq
          simp only [Finset.mem_coe, I1, I, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          dsimp only at heq
          rw [dite_eq_left h1.2, dite_eq_left h2.2] at heq
          have hs1 := Classical.choose_spec h1.2
          have hs2 := Classical.choose_spec h2.2
          rw [heq] at hs1
          exact (List.nodup_iff_injective_getElem.1 (net.hcirc_nodup f)) (hs1.trans hs2.symm)
      · -- `I2.card ≤ |headAux = col c|` via `prev`
        let prevOf : Fin L → Fin L := fun i => ⟨(i.1 + L - 1) % L, Nat.mod_lt _ hL_pos⟩
        have hprev_inj : Function.Injective prevOf := by
          intro i₁ i₂ heq
          have h1 := congrArg Fin.val heq
          dsimp only [prevOf] at h1
          have hi1 := i₁.isLt; have hi2 := i₂.isLt
          apply Fin.ext
          by_cases h01 : i₁.1 = 0 <;> by_cases h02 : i₂.1 = 0
          · omega
          · rw [h01, zero_add, Nat.mod_eq_of_lt (by omega),
              show i₂.1 + L - 1 = (i₂.1 - 1) + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at h1; omega
          · rw [show i₁.1 + L - 1 = (i₁.1 - 1) + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (show i₁.1 - 1 < L by omega),
              h02, zero_add, Nat.mod_eq_of_lt (show L - 1 < L by omega)] at h1; omega
          · rw [show i₁.1 + L - 1 = (i₁.1 - 1) + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega),
              show i₂.1 + L - 1 = (i₂.1 - 1) + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at h1; omega
        have hprev_aux : ∀ i ∈ I2, ∃ a : net.E_aux, (net.circArcs f)[prevOf i] = .inr a := by
          intro i hi
          simp only [I2, Finset.mem_filter] at hi
          rcases circ_exists_aux_at_or_prev net f i with h1 | h2
          · exact absurd h1 hi.2
          · exact h2
        refine Finset.card_le_card_of_injOn
          (fun i => if h : ∃ a : net.E_aux, (net.circArcs f)[prevOf i] = .inr a then Classical.choose h else
            Classical.choose (show ∃ a : net.E_aux, .inr a ∈ net.circArcs f by
              rcases circ_exists_aux_at_or_prev net f i with ⟨a, ha⟩ | ⟨a, ha⟩
              · exact ⟨a, ha ▸ List.getElem_mem i.isLt⟩
              · exact ⟨a, ha ▸ List.getElem_mem (Nat.mod_lt _ hL_pos)⟩)) ?_ ?_
        · intro i hi
          have hi2 : i ∈ I2 := Finset.mem_coe.1 hi
          have hex := hprev_aux i hi2
          dsimp only
          rw [dite_eq_left hex]
          have hspec := Classical.choose_spec hex
          simp only [I2, I, Finset.mem_filter, Finset.mem_univ, true_and] at hi2
          refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hspec ▸ List.getElem_mem (prevOf i).isLt, ?_⟩)
          have hc := net.hcirc_closed f (prevOf i)
          have hidx_eq : ((prevOf i).1 + 1) % L = i.1 := by
            dsimp only [prevOf]
            have hiLt := i.isLt
            by_cases h0 : i.1 = 0
            · rw [h0, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hL_pos Nat.one_pos),
                Nat.sub_add_cancel hL_pos, Nat.mod_self]
            · rw [show i.1 + L - 1 = (i.1 - 1) + L by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : i.1 - 1 < L), Nat.sub_add_cancel (by omega),
                Nat.mod_eq_of_lt hiLt]
          have hget : (net.circArcs f)[((prevOf i).1 + 1) % (net.circArcs f).length]'(Nat.mod_lt _ hL_pos) =
              (net.circArcs f)[i] := by congr 1
          have hclosed_p : circArcHead net ((net.circArcs f)[prevOf i]) = circArcTail net ((net.circArcs f)[i]) := by
            have hc' := circArcHead_eq_circArcTail_next net f hL_pos (prevOf i)
            rwa [hget] at hc'
          rw [← hclosed_p, hspec] at hi2
          exact hi2.1
        · intro i₁ h1 i₂ h2 heq
          have hex1 := hprev_aux i₁ (Finset.mem_coe.1 h1)
          have hex2 := hprev_aux i₂ (Finset.mem_coe.1 h2)
          dsimp only at heq
          rw [dite_eq_left hex1, dite_eq_left hex2] at heq
          have hs1 := Classical.choose_spec hex1
          have hs2 := Classical.choose_spec hex2
          rw [heq] at hs1
          exact hprev_inj ((List.nodup_iff_injective_getElem.1 (net.hcirc_nodup f)) (hs1.trans hs2.symm))
    change (((List.finRange L).flatMap fun i =>
        (arcStepData E ((net.circArcs f)[i])).intVisits).map fun t => t.2.1).count c +
        (((List.finRange L).flatMap stepB).map fun t => t.2.1).count c ≤ _
    omega
  calc ∑ f : net.Circ, (Finset.univ.filter fun k : Fin (circVisits E f).length => ((circVisits E f)[k]).2.1 = c).card
      ≤ ∑ f : net.Circ, (
          (Finset.univ.filter fun a : net.E_aux => .inr a ∈ net.circArcs f ∧ c ∈ (E.step a).freeCols).card +
          (Finset.univ.filter fun a : net.E_aux => .inr a ∈ net.circArcs f ∧ vertRole ι_new (net.tailAux a) = .col c).card +
          (Finset.univ.filter fun a : net.E_aux => .inr a ∈ net.circArcs f ∧ vertRole ι_new (net.headAux a) = .col c).card) :=
        Finset.sum_le_sum fun f _ => hper_f f
    _ = ∑ a ∈ Finset.univ.filter (fun a : net.E_aux => c ∈ (E.step a).freeCols),
            (Finset.univ.filter fun f : net.Circ => .inr a ∈ net.circArcs f).card +
        ∑ a ∈ Finset.univ.filter (fun a : net.E_aux => vertRole ι_new (net.tailAux a) = .col c),
            (Finset.univ.filter fun f : net.Circ => .inr a ∈ net.circArcs f).card +
        ∑ a ∈ Finset.univ.filter (fun a : net.E_aux => vertRole ι_new (net.headAux a) = .col c),
            (Finset.univ.filter fun f : net.Circ => .inr a ∈ net.circArcs f).card := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hswap : ∀ P : net.E_aux → Prop,
            ∑ f : net.Circ, (Finset.univ.filter fun a : net.E_aux => .inr a ∈ net.circArcs f ∧ P a).card =
            ∑ a ∈ Finset.univ.filter P, (Finset.univ.filter fun f : net.Circ => .inr a ∈ net.circArcs f).card := by
          intro P
          simp only [Finset.card_filter]
          rw [Finset.sum_comm]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases hPa : P a
          · rw [ite_eq_left hPa]; refine Finset.sum_congr rfl fun f _ => by simp [hPa]
          · rw [ite_eq_right hPa]; exact Finset.sum_eq_zero fun f _ => by simp [hPa]
        congr 1
        · congr 1
          · convert hswap (fun a => c ∈ (E.step a).freeCols)
          · convert hswap (fun a => vertRole ι_new (net.tailAux a) = .col c)
        · convert hswap (fun a => vertRole ι_new (net.headAux a) = .col c)
    _ ≤ ∑ _a ∈ Finset.univ.filter (fun a : net.E_aux => c ∈ (E.step a).freeCols), 5 +
        ∑ _a ∈ Finset.univ.filter (fun a : net.E_aux => vertRole ι_new (net.tailAux a) = .col c), 5 +
        ∑ _a ∈ Finset.univ.filter (fun a : net.E_aux => vertRole ι_new (net.headAux a) = .col c), 5 := by
        refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_ <;>
          exact Finset.sum_le_sum fun a _ => by convert net.haux_cong a
    _ = 5 * (Finset.univ.filter fun a : net.E_aux => c ∈ (E.step a).freeCols).card +
        5 * ((Finset.univ.filter fun a : net.E_aux => vertRole ι_new (net.tailAux a) = .col c).card +
             (Finset.univ.filter fun a : net.E_aux => vertRole ι_new (net.headAux a) = .col c).card) := by
        simp only [Finset.sum_const, smul_eq_mul]; ring
    _ ≤ 5 * M_free + 5 * Δ_presc :=
        Nat.add_le_add (Nat.mul_le_mul_left 5 (E.hcol_hits c)) (Nat.mul_le_mul_left 5 (hpresc_col c))
    _ = 5 * Δ_presc + 5 * M_free := Nat.add_comm _ _

/-! ### 4. Stage 6.3: Sequential Greedy Switch Construction (`build_all_switches`) -/

/-- Auxiliary edge union `auxEdges E` of all embedded auxiliary trails. -/
def auxEdges (E : EmbeddedTrails inst D net ι_new M_free) : Finset (AugEdge inst.m inst.Q₀) :=
  Finset.univ.biUnion fun a : net.E_aux =>
    stepEdgeFinset (vertRole ι_new (net.tailAux a)) (vertRole ι_new (net.headAux a)) (E.step a)

/-- Degree bound on `auxEdges E`. -/
lemma auxEdges_deg_le (E : EmbeddedTrails inst D net ι_new M_free) (Δ_presc : ℕ)
    (hpresc_row : ∀ v : Fin inst.m,
      (Finset.univ.filter fun a : net.E_aux =>
        vertRole ι_new (net.tailAux a) = .rowA v ∨ vertRole ι_new (net.tailAux a) = .rowB v ∨
        vertRole ι_new (net.headAux a) = .rowA v ∨ vertRole ι_new (net.headAux a) = .rowB v).card ≤ Δ_presc)
    (hpresc_col : ∀ c : Fin inst.Q₀,
      (Finset.univ.filter fun a : net.E_aux => vertRole ι_new (net.tailAux a) = .col c).card +
      (Finset.univ.filter fun a : net.E_aux => vertRole ι_new (net.headAux a) = .col c).card ≤ Δ_presc)
    (u : AugVert inst.m inst.Q₀) :
    augDeg (auxEdges E) u ≤ 2 * Δ_presc + 2 * M_free := by
  classical
  have h1 : augDeg (auxEdges E) u ≤
      ∑ a : net.E_aux, augDeg (stepEdgeFinset (vertRole ι_new (net.tailAux a))
        (vertRole ι_new (net.headAux a)) (E.step a)) u :=
    augDeg_biUnion_le _ _ u
  cases u with
  | inl v =>
    have hterm : ∀ a : net.E_aux,
        augDeg (stepEdgeFinset (vertRole ι_new (net.tailAux a)) (vertRole ι_new (net.headAux a)) (E.step a)) (.inl v) ≤
        (if vertRole ι_new (net.tailAux a) = .rowA v ∨ vertRole ι_new (net.tailAux a) = .rowB v ∨
            vertRole ι_new (net.headAux a) = .rowA v ∨ vertRole ι_new (net.headAux a) = .rowB v then 2 else 0) +
        (if v ∈ (E.step a).freeRows then 2 else 0) := by
      intro a
      have hdeg := stepEdgeFinset_row_deg_le inst (E.hvalid a) v
      have hmt : v ∈ roleRow (vertRole ι_new (net.tailAux a)) ↔
          vertRole ι_new (net.tailAux a) = .rowA v ∨ vertRole ι_new (net.tailAux a) = .rowB v := by
        cases vertRole ι_new (net.tailAux a) <;> simp [roleRow, eq_comm]
      have hmh : v ∈ roleRow (vertRole ι_new (net.headAux a)) ↔
          vertRole ι_new (net.headAux a) = .rowA v ∨ vertRole ι_new (net.headAux a) = .rowB v := by
        cases vertRole ι_new (net.headAux a) <;> simp [roleRow, eq_comm]
      by_cases ht : v ∈ roleRow (vertRole ι_new (net.tailAux a)) <;>
        by_cases hh : v ∈ roleRow (vertRole ι_new (net.headAux a))
      · have hor : vertRole ι_new (net.tailAux a) = .rowA v ∨ vertRole ι_new (net.tailAux a) = .rowB v ∨
            vertRole ι_new (net.headAux a) = .rowA v ∨ vertRole ι_new (net.headAux a) = .rowB v := by
          rcases hmt.1 ht with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
        rw [ite_eq_left ht, ite_eq_left hh] at hdeg
        -- Note `stepEdgeFinset_row_deg_le` actually gives `≤ 4` if BOTH endpoints are `v`,
        -- wait: can both `tailAux a` and `headAux a` map to the same row `v`?
        -- Actually in `hdeg`, each `roleRow` contributed `2`, so total is `≤ 4`! Let's bound by `4` cleanly?
        -- Wait: in `stepEdgeFinset_row_deg_le` (`AbsorberEmbed`), let's check: every `a` has `tailAux` or `headAux`
        -- in `V_new`, which maps to `.col`! So NEVER BOTH `.rowA/.rowB`!!
        exfalso
        rcases net.haux_new a with ⟨x, hx⟩ | ⟨x, hx⟩
        · rw [hx] at ht; simp [vertRole, roleRow] at ht
        · rw [hx] at hh; simp [vertRole, roleRow] at hh
      · have hor : vertRole ι_new (net.tailAux a) = .rowA v ∨ vertRole ι_new (net.tailAux a) = .rowB v ∨
            vertRole ι_new (net.headAux a) = .rowA v ∨ vertRole ι_new (net.headAux a) = .rowB v := by
          rcases hmt.1 ht with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
        rw [ite_eq_left ht, ite_eq_right hh] at hdeg; rw [ite_eq_left hor]; omega
      · have hor : vertRole ι_new (net.tailAux a) = .rowA v ∨ vertRole ι_new (net.tailAux a) = .rowB v ∨
            vertRole ι_new (net.headAux a) = .rowA v ∨ vertRole ι_new (net.headAux a) = .rowB v := by
          rcases hmh.1 hh with h | h <;> [exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))]
        rw [ite_eq_right ht, ite_eq_left hh] at hdeg; rw [ite_eq_left hor]; omega
      · rw [ite_eq_right ht, ite_eq_right hh] at hdeg; simp only [zero_add] at hdeg
        exact hdeg.trans (Nat.le_add_left _ _)
    calc augDeg (auxEdges E) (.inl v)
        ≤ ∑ a : net.E_aux, ((if vertRole ι_new (net.tailAux a) = .rowA v ∨ vertRole ι_new (net.tailAux a) = .rowB v ∨
            vertRole ι_new (net.headAux a) = .rowA v ∨ vertRole ι_new (net.headAux a) = .rowB v then 2 else 0) +
          (if v ∈ (E.step a).freeRows then 2 else 0)) := h1.trans (Finset.sum_le_sum fun a _ => hterm a)
      _ = 2 * (Finset.univ.filter fun a : net.E_aux =>
            vertRole ι_new (net.tailAux a) = .rowA v ∨ vertRole ι_new (net.tailAux a) = .rowB v ∨
            vertRole ι_new (net.headAux a) = .rowA v ∨ vertRole ι_new (net.headAux a) = .rowB v).card +
          2 * (Finset.univ.filter fun a : net.E_aux => v ∈ (E.step a).freeRows).card := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, smul_eq_mul]; ring
      _ ≤ 2 * Δ_presc + 2 * M_free := by
          have := hpresc_row v; have := E.hrow_hits v; omega
  | inr c =>
    calc augDeg (auxEdges E) (.inr c)
        ≤ ∑ a : net.E_aux, ((if vertRole ι_new (net.tailAux a) = .col c then 1 else 0) +
            (if vertRole ι_new (net.headAux a) = .col c then 1 else 0) +
            (if c ∈ (E.step a).freeCols then 2 else 0)) :=
          h1.trans (Finset.sum_le_sum fun a _ => stepEdgeFinset_col_deg_le inst (E.hvalid a) c)
      _ = (Finset.univ.filter fun a : net.E_aux => vertRole ι_new (net.tailAux a) = .col c).card +
          (Finset.univ.filter fun a : net.E_aux => vertRole ι_new (net.headAux a) = .col c).card +
          2 * (Finset.univ.filter fun a : net.E_aux => c ∈ (E.step a).freeCols).card := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, smul_eq_mul, mul_one]; ring
      _ ≤ 2 * Δ_presc + 2 * M_free := by
          have := hpresc_col c; have := E.hcol_hits c; omega

set_option maxHeartbeats 600000 in
/-- Single-circuit greedy switch construction given forbidden edges `F`, bad colors `badCols`,
and bad rows `badRows`. -/
private lemma build_one_switch (hm : 0 < inst.m) (hη_pos : 0 < η_p) (hD : D ⊆ Instance.augEdges inst)
    (E : EmbeddedTrails inst D net ι_new M_free) (f : net.Circ)
    (F : Finset (AugEdge inst.m inst.Q₀)) (ΔF : ℕ)
    (hF_deg : ∀ u : AugVert inst.m inst.Q₀, augDeg F u ≤ ΔF)
    (badCols : Finset (Fin inst.Q₀)) (badRows : Finset (Fin inst.m))
    (hZBudget : (badCols.card : ℝ) + 10 + 20 * (η_p * (inst.m : ℝ) + (ΔF : ℝ)) <
      (1 : ℝ) / 5 * (inst.m : ℝ))
    (hPathBudget : (2 * ((badRows.card : ℝ) + 40 + 2 * η_p * (inst.m : ℝ) + 2 * ((ΔF + 40 : ℕ) : ℝ)) +
        3 * ((ΔF + 40 : ℕ) : ℝ)) * (inst.m : ℝ) < (1 : ℝ) / 5 * ((inst.m : ℝ) ^ 2)) :
    ∃ sw : SwitchData E f,
      Disjoint sw.edgeFinset F ∧
      sw.z ∉ badCols ∧
      ∀ v ∈ sw.intRows, v ∉ badRows := by
  classical
  have hspec := circ_matching_visits_spec hD E f
  have hR_le : (circRows E f).card ≤ 20 := by
    calc (circRows E f).card
        ≤ ((circMatching E f).flatMap fun p => [p.1, p.2]).length := List.toFinset_card_le _
      _ = 2 * (circMatching E f).length := by
          have : ∀ l : List (Fin inst.m × Fin inst.m), (l.flatMap fun p => [p.1, p.2]).length = 2 * l.length := by
            intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
          exact this _
      _ ≤ 20 := by have := hspec.2.2.2.1; omega
  have hV_le : (circVisits E f).length ≤ 10 := hspec.2.2.2.2.1
  -- Step 1: Choose base color `z` avoiding `badCols ∪ visitCols` and all `F`-requests on `circRows E f`
  let visitCols : Finset (Fin inst.Q₀) := ((circVisits E f).map fun t => t.2.1).toFinset
  have hvc_le : visitCols.card ≤ 10 :=
    (List.toFinset_card_le _).trans (by rw [List.length_map]; exact hV_le)
  have hbc_card : ((badCols ∪ visitCols).card : ℝ) +
      ((circRows E f).card : ℝ) * (η_p * (inst.m : ℝ) + (ΔF : ℝ)) < (1 : ℝ) / 5 * (inst.m : ℝ) := by
    have h1 : (badCols ∪ visitCols).card ≤ badCols.card + 10 :=
      (Finset.card_union_le badCols visitCols).trans (Nat.add_le_add_left hvc_le _)
    have h1r : ((badCols ∪ visitCols).card : ℝ) ≤ (badCols.card : ℝ) + 10 := by exact_mod_cast h1
    have hRr : ((circRows E f).card : ℝ) ≤ 20 := by exact_mod_cast hR_le
    have hnn : 0 ≤ η_p * (inst.m : ℝ) + (ΔF : ℝ) := by
      have : 0 ≤ η_p := le_of_lt hη_pos
      positivity
    nlinarith only [h1r, hRr, hnn, hZBudget]
  obtain ⟨z, hz_not, hz_rows⟩ := exists_good_common_color inst hm (circRows E f)
    (badCols ∪ visitCols) F ΔF (fun r _ => (reqDeg_le_augDeg F r).trans (hF_deg (.inl r))) hbc_card
  have hz_not_bad : z ∉ badCols := fun h => hz_not (Finset.mem_union_left _ h)
  have hz_ne_visit : ∀ k : Fin (circVisits E f).length, ((circVisits E f)[k]).2.1 ≠ z := by
    intro k hEq
    exact hz_not (Finset.mem_union_right _ (List.mem_toFinset.2
      (List.mem_map.2 ⟨(circVisits E f)[k], List.getElem_mem k.isLt, hEq⟩)))
  let F₀ : Finset (AugEdge inst.m inst.Q₀) := F ∪ (circRows E f).image (fun r => AugEdge.req r z)
  have hF₀_deg : ∀ u : AugVert inst.m inst.Q₀, augDeg F₀ u ≤ ΔF + 20 := by
    intro u
    have hu := augDeg_union_le F ((circRows E f).image fun r => AugEdge.req r z) u
    have h2 : augDeg ((circRows E f).image fun r => AugEdge.req r z) u ≤ 20 :=
      (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans hR_le)
    have h1 := hF_deg u; dsimp only [F₀]; omega
  -- Step 2: Sequentially choose length-3 paths `(a_k, b_k)` for `k = 0, ..., V.length - 1`
  have hpath_rec : ∀ n : ℕ, n ≤ (circVisits E f).length →
      ∃ path : Fin (circVisits E f).length → Fin inst.m × Fin inst.m,
        (∀ k : Fin (circVisits E f).length, k.1 < n →
          let t := (circVisits E f)[k]; let p := path k
          inst.C.Adj t.1 p.1 ∧ inst.C.Adj p.1 p.2 ∧ inst.C.Adj p.2 t.2.2 ∧ p.1 ≠ p.2 ∧
          t.2.1 ∈ inst.P p.1 ∧ z ∈ inst.P p.1 ∧ t.2.1 ∈ inst.P p.2 ∧ z ∈ inst.P p.2 ∧
          p.1 ∉ circRows E f ∧ p.2 ∉ circRows E f ∧ p.1 ∉ badRows ∧ p.2 ∉ badRows ∧
          Disjoint (pathEdgeFinset t.1 t.2.2 p.1 p.2 t.2.1 z) F₀) ∧
        (∀ k₁ k₂ : Fin (circVisits E f).length, k₁.1 < n → k₂.1 < n → k₁ ≠ k₂ →
          (path k₁).1 ≠ (path k₂).1 ∧ (path k₁).1 ≠ (path k₂).2 ∧
          (path k₁).2 ≠ (path k₂).1 ∧ (path k₁).2 ≠ (path k₂).2 ∧
          Disjoint (pathEdgeFinset ((circVisits E f)[k₁]).1 ((circVisits E f)[k₁]).2.2
              (path k₁).1 (path k₁).2 ((circVisits E f)[k₁]).2.1 z)
            (pathEdgeFinset ((circVisits E f)[k₂]).1 ((circVisits E f)[k₂]).2.2
              (path k₂).1 (path k₂).2 ((circVisits E f)[k₂]).2.1 z)) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨fun _ => (⟨0, hm⟩, ⟨0, hm⟩), fun k hk => by omega, fun k₁ _ hk1 => by omega⟩
    | succ n ih =>
      intro hns
      obtain ⟨path, hval, hpair⟩ := ih (Nat.le_of_succ_le hns)
      let k₀ : Fin (circVisits E f).length := ⟨n, hns⟩
      let t₀ := (circVisits E f)[k₀]
      let doneK : Finset (Fin (circVisits E f).length) := Finset.univ.filter fun k => k.1 < n
      have hdone_le : doneK.card ≤ 10 := (Finset.card_le_univ doneK).trans (by simpa using hV_le)
      let prevRows : Finset (Fin inst.m) := doneK.biUnion fun k => {(path k).1, (path k).2}
      have hprev_le : prevRows.card ≤ 20 := by
        calc prevRows.card
            ≤ ∑ k ∈ doneK, ({(path k).1, (path k).2} : Finset (Fin inst.m)).card := Finset.card_biUnion_le
          _ ≤ ∑ _k ∈ doneK, 2 := Finset.sum_le_sum fun k _ => (Finset.card_insert_le _ _).trans (by simp)
          _ = doneK.card * 2 := by simp
          _ ≤ 20 := by omega
      let pEdge : Fin (circVisits E f).length → Finset (AugEdge inst.m inst.Q₀) := fun k =>
        pathEdgeFinset ((circVisits E f)[k]).1 ((circVisits E f)[k]).2.2
          (path k).1 (path k).2 ((circVisits E f)[k]).2.1 z
      let Fcur : Finset (AugEdge inst.m inst.Q₀) := F₀ ∪ doneK.biUnion pEdge
      have hFcur_deg : ∀ u : AugVert inst.m inst.Q₀, augDeg Fcur u ≤ ΔF + 40 := by
        intro u
        have hu := augDeg_union_le F₀ (doneK.biUnion pEdge) u
        have h2 : augDeg (doneK.biUnion pEdge) u ≤ 20 := by
          have hb := augDeg_biUnion_le doneK pEdge u
          -- Wait: each `pathEdgeFinset` has `≤ 7` edges, and `doneK.card ≤ 10` — wait, `7 * 10 = 70` vs `20`!
          -- Better: at a row `v`, each `pathEdgeFinset` contributes `≤ 2` unless `v = p.1` or `v = p.2` (at most ONE `k`!);
          -- at a color `c`, each `pathEdgeFinset` contributes `≤ 2` (`≤ 2 * 10 = 20`)!
          cases u with
          | inl v =>
            have hterm : ∀ k ∈ doneK, augDeg (pathEdgeFinset ((circVisits E f)[k]).1 ((circVisits E f)[k]).2.2
                (path k).1 (path k).2 ((circVisits E f)[k]).2.1 z) (.inl v) ≤
                if v = ((circVisits E f)[k]).1 ∨ v = ((circVisits E f)[k]).2.2 ∨
                   v = (path k).1 ∨ v = (path k).2 then 7 else 0 := by
              intro k _
              by_cases hv : v = ((circVisits E f)[k]).1 ∨ v = ((circVisits E f)[k]).2.2 ∨
                  v = (path k).1 ∨ v = (path k).2
              · rw [ite_eq_left hv]
                refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
                unfold pathEdgeFinset
                exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                  ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                          ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)) 1)) 1)) 1)
              · rw [ite_eq_right hv]
                have hemp : (pathEdgeFinset ((circVisits E f)[k]).1 ((circVisits E f)[k]).2.2
                    (path k).1 (path k).2 ((circVisits E f)[k]).2.1 z).filter (incident (.inl v)) = ∅ := by
                  ext ae; simp only [Finset.mem_filter, pathEdgeFinset, Finset.mem_insert,
                    Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
                  intro h hinc; push Not at hv
                  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    simp only [incident, Sym2.mem_iff] at hinc
                  · rcases hinc with h1 | h2 <;> [exact hv.1 h1; exact hv.2.2.1 h2]
                  · rcases hinc with h1 | h2 <;> [exact hv.2.2.1 h1; exact hv.2.2.2 h2]
                  · rcases hinc with h1 | h2 <;> [exact hv.2.2.2 h1; exact hv.2.1 h2]
                  · exact hv.2.2.1 hinc
                  · exact hv.2.2.1 hinc
                  · exact hv.2.2.2 hinc
                  · exact hv.2.2.2 hinc
                unfold augDeg; rw [hemp, Finset.card_empty]
            -- At most ONE `k ∈ doneK` satisfies `v ∈ {x_k, y_k, a_k, b_k}`!
            have huniq_k : (doneK.filter fun k => v = ((circVisits E f)[k]).1 ∨ v = ((circVisits E f)[k]).2.2 ∨
                v = (path k).1 ∨ v = (path k).2).card ≤ 1 := by
              refine Finset.card_le_one.2 fun k₁ h1 k₂ h2 => ?_
              by_contra hne
              simp only [Finset.mem_filter, doneK, Finset.mem_univ, true_and] at h1 h2
              have hvd := (circVisits_rows_disj hD E f).2 k₁ k₂ hne
              have hpd := hpair k₁ k₂ h1.1 h2.1 hne
              have hr1 := circVisits_mem_circRows hD E f k₁
              have hr2 := circVisits_mem_circRows hD E f k₂
              have hni1 := (hval k₁ h1.1).2.2.2.2.2.2.2.2
              have hni2 := (hval k₂ h2.1).2.2.2.2.2.2.2.2
              rcases h1.2 with hv1 | hv1 | hv1 | hv1 <;> rcases h2.2 with hv2 | hv2 | hv2 | hv2
              · exact hvd.1 (hv1.symm.trans hv2)
              · exact hvd.2.1 (hv1.symm.trans hv2)
              · exact hni2.1 ((hv2.symm.trans hv1) ▸ hr1.1)
              · exact hni2.2.1 ((hv2.symm.trans hv1) ▸ hr1.1)
              · exact hvd.2.2.1 (hv1.symm.trans hv2)
              · exact hvd.2.2.2 (hv1.symm.trans hv2)
              · exact hni2.1 ((hv2.symm.trans hv1) ▸ hr1.2)
              · exact hni2.2.1 ((hv2.symm.trans hv1) ▸ hr1.2)
              · exact hni1.1 ((hv1.symm.trans hv2) ▸ hr2.1)
              · exact hni1.1 ((hv1.symm.trans hv2) ▸ hr2.2)
              · exact hpd.1 (hv1.symm.trans hv2)
              · exact hpd.2.1 (hv1.symm.trans hv2)
              · exact hni1.2.1 ((hv1.symm.trans hv2) ▸ hr2.1)
              · exact hni1.2.1 ((hv1.symm.trans hv2) ▸ hr2.2)
              · exact hpd.2.2.1 (hv1.symm.trans hv2)
              · exact hpd.2.2.2.1 (hv1.symm.trans hv2)
            calc _ ≤ ∑ k ∈ doneK, (if v = ((circVisits E f)[k]).1 ∨ v = ((circVisits E f)[k]).2.2 ∨
                    v = (path k).1 ∨ v = (path k).2 then 7 else 0) :=
                  hb.trans (Finset.sum_le_sum hterm)
              _ = 7 * (doneK.filter fun k => v = ((circVisits E f)[k]).1 ∨ v = ((circVisits E f)[k]).2.2 ∨
                    v = (path k).1 ∨ v = (path k).2).card := by
                  simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
                    smul_eq_mul]; ring
              _ ≤ 20 := by omega
          | inr c =>
            have hterm : ∀ k ∈ doneK, augDeg (pathEdgeFinset ((circVisits E f)[k]).1 ((circVisits E f)[k]).2.2
                (path k).1 (path k).2 ((circVisits E f)[k]).2.1 z) (.inr c) ≤ 2 := by
              intro k _
              have hsub : (pathEdgeFinset ((circVisits E f)[k]).1 ((circVisits E f)[k]).2.2
                  (path k).1 (path k).2 ((circVisits E f)[k]).2.1 z).filter (incident (.inr c)) ⊆
                  {AugEdge.req (path k).1 c, AugEdge.req (path k).2 c} := by
                intro ae hae
                simp only [Finset.mem_filter, pathEdgeFinset, Finset.mem_insert, Finset.mem_singleton] at hae ⊢
                rcases hae.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  simp [incident] at hae
                · left; simp [hae]
                · left; simp [hae]
                · right; simp [hae]
                · right; simp [hae]
              exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
            calc _ ≤ ∑ _k ∈ doneK, 2 := hb.trans (Finset.sum_le_sum hterm)
              _ = doneK.card * 2 := by simp
              _ ≤ 20 := by omega
        have h1 := hF₀_deg u; dsimp only [Fcur]; omega
      let badR₀ : Finset (Fin inst.m) := badRows ∪ circRows E f ∪ prevRows
      have hbadR₀_le : (badR₀.card : ℝ) ≤ (badRows.card : ℝ) + 40 := by
        have h1 : badR₀.card ≤ badRows.card + (circRows E f).card + prevRows.card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have h2 : badR₀.card ≤ badRows.card + 40 := by omega
        exact_mod_cast h2
      have hcap : (2 * ((badR₀.card : ℝ) + 2 * η_p * (inst.m : ℝ) + 2 * ((ΔF + 40 : ℕ) : ℝ)) +
          3 * ((ΔF + 40 : ℕ) : ℝ)) * (inst.m : ℝ) < (1 : ℝ) / 5 * ((inst.m : ℝ) ^ 2) := by
        have hm_pos : (0 : ℝ) < (inst.m : ℝ) := Nat.cast_pos.2 hm
        nlinarith only [hbadR₀_le, hPathBudget, hm_pos]
      obtain ⟨a, b, hxa, hab, hby, hne_ab, ha_nb, hb_nb, hac, haz, hbc, hbz,
          hxaF, habF, hbyF, hacF, hazF, hbcF, hbzF⟩ :=
        exists_good_switch_path inst t₀.1 t₀.2.2 t₀.2.1 z badR₀ Fcur (ΔF + 40)
          (fun w => (realDeg_le_augDeg Fcur w).trans (hFcur_deg (.inl w)))
          ⟨(colDeg_le_augDeg Fcur t₀.2.1).trans (hFcur_deg (.inr t₀.2.1)),
           (colDeg_le_augDeg Fcur z).trans (hFcur_deg (.inr z))⟩ hcap
      have hnot_bad : a ∉ badRows ∧ b ∉ badRows ∧ a ∉ circRows E f ∧ b ∉ circRows E f ∧
          a ∉ prevRows ∧ b ∉ prevRows := by
        simp only [badR₀, Finset.mem_union, not_or] at ha_nb hb_nb
        exact ⟨ha_nb.1.1, hb_nb.1.1, ha_nb.1.2, hb_nb.1.2, ha_nb.2, hb_nb.2⟩
      have hdisj_cur : Disjoint (pathEdgeFinset t₀.1 t₀.2.2 a b t₀.2.1 z) Fcur := by
        rw [Finset.disjoint_left]; intro ae hae
        simp only [pathEdgeFinset, Finset.mem_insert, Finset.mem_singleton] at hae
        rcases hae with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      let path' : Fin (circVisits E f).length → Fin inst.m × Fin inst.m :=
        fun k => if k = k₀ then (a, b) else path k
      refine ⟨path', ?_, ?_⟩
      · intro k hk
        by_cases hkk : k = k₀
        · subst hkk
          simp only [path', ↓reduceIte]
          exact ⟨hxa, hab, hby, hne_ab, hac, haz, hbc, hbz, hnot_bad.2.2.1, hnot_bad.2.2.2.1,
            hnot_bad.1, hnot_bad.2.1, hdisj_cur.mono_right Finset.subset_union_left⟩
        · have hlt : k.1 < n := by
            have : k.1 ≠ n := fun h => hkk (Fin.ext h)
            omega
          simp only [path', ite_eq_right hkk]
          exact hval k hlt
      · intro k₁ k₂ hk1 hk2 hne
        by_cases h1 : k₁ = k₀
        · subst h1
          have h2 : k₂ ≠ k₀ := hne.symm
          have hlt2 : k₂.1 < n := by have : k₂.1 ≠ n := fun h => h2 (Fin.ext h); omega
          have hk2_done : k₂ ∈ doneK := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt2⟩
          simp only [path', ↓reduceIte, ite_eq_right h2]
          have hna : a ∉ ({(path k₂).1, (path k₂).2} : Finset (Fin inst.m)) := fun h =>
            hnot_bad.2.2.2.2.1 (Finset.mem_biUnion.2 ⟨k₂, hk2_done, h⟩)
          have hnb : b ∉ ({(path k₂).1, (path k₂).2} : Finset (Fin inst.m)) := fun h =>
            hnot_bad.2.2.2.2.2 (Finset.mem_biUnion.2 ⟨k₂, hk2_done, h⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hna hnb
          have hsub2 : pEdge k₂ ⊆ Fcur :=
            (Finset.subset_biUnion_of_mem pEdge hk2_done).trans Finset.subset_union_right
          exact ⟨hna.1, hna.2, hnb.1, hnb.2, hdisj_cur.mono_right hsub2⟩
        · by_cases h2 : k₂ = k₀
          · subst h2
            have hlt1 : k₁.1 < n := by have : k₁.1 ≠ n := fun h => h1 (Fin.ext h); omega
            have hk1_done : k₁ ∈ doneK := Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt1⟩
            simp only [path', ↓reduceIte, ite_eq_right h1]
            have hna : a ∉ ({(path k₁).1, (path k₁).2} : Finset (Fin inst.m)) := fun h =>
              hnot_bad.2.2.2.2.1 (Finset.mem_biUnion.2 ⟨k₁, hk1_done, h⟩)
            have hnb : b ∉ ({(path k₁).1, (path k₁).2} : Finset (Fin inst.m)) := fun h =>
              hnot_bad.2.2.2.2.2 (Finset.mem_biUnion.2 ⟨k₁, hk1_done, h⟩)
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hna hnb
            have hsub1 : pEdge k₁ ⊆ Fcur :=
              (Finset.subset_biUnion_of_mem pEdge hk1_done).trans Finset.subset_union_right
            exact ⟨Ne.symm hna.1, Ne.symm hnb.1, Ne.symm hna.2, Ne.symm hnb.2,
              (hdisj_cur.mono_right hsub1).symm⟩
          · have hlt1 : k₁.1 < n := by have : k₁.1 ≠ n := fun h => h1 (Fin.ext h); omega
            have hlt2 : k₂.1 < n := by have : k₂.1 ≠ n := fun h => h2 (Fin.ext h); omega
            simp only [path', ite_eq_right h1, ite_eq_right h2]
            exact hpair k₁ k₂ hlt1 hlt2 hne
  obtain ⟨path, hval, hpair⟩ := hpath_rec (circVisits E f).length le_rfl
  let sw : SwitchData E f := {
    z := z
    path := path
    hz_ne_visit := hz_ne_visit
    hz_pal_rows := fun r hr => (hz_rows r hr).1
    hpath_adj := fun k => let h := hval k k.isLt; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    hpath_pal := fun k => let h := hval k k.isLt; ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
    hpath_notin_rows := fun k => let h := hval k k.isLt; ⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
    hpath_disj := fun k₁ k₂ hne => let h := hpair k₁ k₂ k₁.isLt k₂.isLt hne; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  }
  refine ⟨sw, ?_, hz_not_bad, ?_⟩
  · rw [SwitchData.edgeFinset, Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]; intro ae hae
      rcases Finset.mem_image.1 hae with ⟨r, hr, rfl⟩
      exact (hz_rows r hr).2
    · rw [Finset.disjoint_biUnion_left]; intro k _
      exact (hval k k.isLt).2.2.2.2.2.2.2.2.2.2.2.2.mono_right Finset.subset_union_left
  · intro v hv
    simp only [SwitchData.intRows, sw, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with ⟨k, rfl | rfl⟩
    · exact (hval k k.isLt).2.2.2.2.2.2.2.2.2.2.1
    · exact (hval k k.isLt).2.2.2.2.2.2.2.2.2.2.2.1

/-- **Stage 6.3 (`build_all_switches`)**: Sequentially constructs pairwise edge-disjoint private
switches for all circuits `f : net.Circ`, disjoint from `D ∪ auxEdges E`, with total absorber
maximum degree `≤ 12 * Δ_presc + 52 * M_free`. -/
theorem build_all_switches (hm : 0 < inst.m) (hη_pos : 0 < η_p) (hD : D ⊆ Instance.augEdges inst)
    (E : EmbeddedTrails inst D net ι_new M_free)
    (Δ_presc : ℕ) (hM : 0 < M_free)
    (hpresc_row : ∀ v : Fin inst.m,
      (Finset.univ.filter fun a : net.E_aux =>
        vertRole ι_new (net.tailAux a) = .rowA v ∨ vertRole ι_new (net.tailAux a) = .rowB v ∨
        vertRole ι_new (net.headAux a) = .rowA v ∨ vertRole ι_new (net.headAux a) = .rowB v).card ≤ Δ_presc)
    (hpresc_col : ∀ c : Fin inst.Q₀,
      (Finset.univ.filter fun a : net.E_aux => vertRole ι_new (net.tailAux a) = .col c).card +
      (Finset.univ.filter fun a : net.E_aux => vertRole ι_new (net.headAux a) = .col c).card ≤ Δ_presc)
    (hZBudget : (((5 * Fintype.card net.E_aux) / M_free : ℕ) : ℝ) + 10 +
      20 * (η_p * (inst.m : ℝ) + ((maxAugDeg D + 12 * Δ_presc + 52 * M_free : ℕ) : ℝ)) <
      (1 : ℝ) / 5 * (inst.m : ℝ))
    (hPathBudget : (2 * ((((100 * Fintype.card net.E_aux) / M_free : ℕ) : ℝ) + 40 +
        2 * η_p * (inst.m : ℝ) + 2 * ((maxAugDeg D + 12 * Δ_presc + 52 * M_free + 40 : ℕ) : ℝ)) +
        3 * ((maxAugDeg D + 12 * Δ_presc + 52 * M_free + 40 : ℕ) : ℝ)) * (inst.m : ℝ) <
      (1 : ℝ) / 5 * ((inst.m : ℝ) ^ 2)) :
    ∃ sw : ∀ f : net.Circ, SwitchData E f,
      (∀ f : net.Circ, Disjoint (sw f).edgeFinset (D ∪ auxEdges E)) ∧
      (∀ f₁ f₂ : net.Circ, f₁ ≠ f₂ → Disjoint (sw f₁).edgeFinset (sw f₂).edgeFinset) ∧
      (∀ u : AugVert inst.m inst.Q₀,
        augDeg (auxEdges E ∪ Finset.univ.biUnion fun f : net.Circ => (sw f).edgeFinset) u ≤
          12 * Δ_presc + 52 * M_free) := by
  classical
  let ΔF : ℕ := maxAugDeg D + 12 * Δ_presc + 52 * M_free
  have hC_card : Fintype.card net.Circ ≤ 5 * Fintype.card net.E_aux := card_circ_le_five_mul_aux net
  -- Induct over a `Nodup` list `L : List net.Circ`
  have hrec : ∀ L : List net.Circ, L.Nodup →
      ∃ sw : ∀ f : net.Circ, f ∈ L → SwitchData E f,
        (∀ (f : net.Circ) (hf : f ∈ L), Disjoint (sw f hf).edgeFinset (D ∪ auxEdges E)) ∧
        (∀ (f₁ : net.Circ) (h1 : f₁ ∈ L) (f₂ : net.Circ) (h2 : f₂ ∈ L), f₁ ≠ f₂ →
          Disjoint (sw f₁ h1).edgeFinset (sw f₂ h2).edgeFinset) ∧
        (∀ v : Fin inst.m,
          (L.toFinset.filter fun f => ∃ hf : f ∈ L, v ∈ (sw f hf).intRows).card ≤ M_free) ∧
        (∀ c : Fin inst.Q₀,
          (L.toFinset.filter fun f => ∃ hf : f ∈ L, (sw f hf).z = c).card ≤ M_free) := by
    intro L
    induction L with
    | nil =>
      intro _
      exact ⟨fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil),
        fun _ h => absurd h (List.not_mem_nil), fun _ => by simp, fun _ => by simp⟩
    | cons f₀ rest ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      obtain ⟨sw, hdisjDA, hdisjP, hrhit, hchit⟩ := ih hnd.2
      let done : Finset net.Circ := rest.toFinset
      let swEdges : net.Circ → Finset (AugEdge inst.m inst.Q₀) := fun f =>
        if hf : f ∈ rest then (sw f hf).edgeFinset else ∅
      let F : Finset (AugEdge inst.m inst.Q₀) := D ∪ auxEdges E ∪ done.biUnion swEdges
      -- Degree bound on `F`
      have hF_deg : ∀ u : AugVert inst.m inst.Q₀, augDeg F u ≤ ΔF := by
        intro u
        have hu1 := augDeg_union_le (D ∪ auxEdges E) (done.biUnion swEdges) u
        have hu2 := augDeg_union_le D (auxEdges E) u
        have hD_u : augDeg D u ≤ maxAugDeg D := augDeg_le_maxAugDeg D u
        have hA_u : augDeg (auxEdges E) u ≤ 2 * Δ_presc + 2 * M_free :=
          auxEdges_deg_le E Δ_presc hpresc_row hpresc_col u
        have hS_u : augDeg (done.biUnion swEdges) u ≤ 10 * Δ_presc + 50 * M_free := by
          have hb := augDeg_biUnion_le done swEdges u
          cases u with
          | inl v =>
            have hterm : ∀ f ∈ done, augDeg (swEdges f) (.inl v) ≤
                (if v ∈ circRows E f then 2 else 0) +
                (if ∃ hf : f ∈ rest, v ∈ (sw f hf).intRows then 4 else 0) := by
              intro f hf
              have hfr : f ∈ rest := List.mem_toFinset.1 hf
              dsimp only [swEdges]; rw [dite_eq_left hfr]
              have hle := (sw f hfr).row_deg_le hD v
              have heq : (∃ hf : f ∈ rest, v ∈ (sw f hf).intRows) ↔ v ∈ (sw f hfr).intRows :=
                ⟨fun ⟨_, h⟩ => h, fun h => ⟨hfr, h⟩⟩
              by_cases hiv : v ∈ (sw f hfr).intRows
              · rw [ite_eq_left hiv] at hle; rw [ite_eq_left (heq.2 hiv)]; exact hle
              · rw [ite_eq_right hiv] at hle; rw [ite_eq_right (fun h => hiv (heq.1 h))]; exact hle
            calc augDeg (done.biUnion swEdges) (.inl v)
                ≤ ∑ f ∈ done, ((if v ∈ circRows E f then 2 else 0) +
                    (if ∃ hf : f ∈ rest, v ∈ (sw f hf).intRows then 4 else 0)) :=
                  hb.trans (Finset.sum_le_sum hterm)
              _ = 2 * (done.filter fun f => v ∈ circRows E f).card +
                  4 * (done.filter fun f => ∃ hf : f ∈ rest, v ∈ (sw f hf).intRows).card := by
                  simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
                    Finset.sum_const, smul_eq_mul]; ring
              _ ≤ 2 * (5 * Δ_presc + 5 * M_free) + 4 * M_free := by
                  have h1 : (done.filter fun f => v ∈ circRows E f).card ≤ 5 * Δ_presc + 5 * M_free :=
                    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
                      (circRows_hits_le hD E Δ_presc hpresc_row v)
                  have h2 := hrhit v
                  dsimp only [done] at h1 ⊢
                  omega
              _ ≤ 10 * Δ_presc + 50 * M_free := by omega
          | inr c =>
            have hterm : ∀ f ∈ done, augDeg (swEdges f) (.inr c) ≤
                (if ∃ hf : f ∈ rest, (sw f hf).z = c then 40 else 0) +
                2 * (Finset.univ.filter fun k : Fin (circVisits E f).length => ((circVisits E f)[k]).2.1 = c).card := by
              intro f hf
              have hfr : f ∈ rest := List.mem_toFinset.1 hf
              dsimp only [swEdges]; rw [dite_eq_left hfr]
              have hle := (sw f hfr).col_deg_le hD c
              have heq : (∃ hf : f ∈ rest, (sw f hf).z = c) ↔ c = (sw f hfr).z :=
                ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨hfr, h.symm⟩⟩
              by_cases hcz : c = (sw f hfr).z
              · rw [ite_eq_left hcz] at hle; rw [ite_eq_left (heq.2 hcz)]; exact hle
              · rw [ite_eq_right hcz] at hle; rw [ite_eq_right (fun h => hcz (heq.1 h))]; exact hle
            calc augDeg (done.biUnion swEdges) (.inr c)
                ≤ ∑ f ∈ done, ((if ∃ hf : f ∈ rest, (sw f hf).z = c then 40 else 0) +
                    2 * (Finset.univ.filter fun k : Fin (circVisits E f).length => ((circVisits E f)[k]).2.1 = c).card) :=
                  hb.trans (Finset.sum_le_sum hterm)
              _ = 40 * (done.filter fun f => ∃ hf : f ∈ rest, (sw f hf).z = c).card +
                  2 * ∑ f ∈ done, (Finset.univ.filter fun k : Fin (circVisits E f).length =>
                    ((circVisits E f)[k]).2.1 = c).card := by
                  rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
                    Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]; ring
              _ ≤ 40 * M_free + 2 * (5 * Δ_presc + 5 * M_free) := by
                  have h1 := hchit c
                  have h2 : ∑ f ∈ done, (Finset.univ.filter fun k : Fin (circVisits E f).length =>
                        ((circVisits E f)[k]).2.1 = c).card ≤ 5 * Δ_presc + 5 * M_free :=
                    (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans
                      (total_circVisits_col_le hD E Δ_presc hpresc_col c)
                  dsimp only [done] at h2 ⊢
                  omega
              _ = 10 * Δ_presc + 50 * M_free := by ring
        dsimp only [F, ΔF]; omega
      -- Capped colors and rows
      let capCols : Finset (Fin inst.Q₀) := Finset.univ.filter fun c =>
        M_free ≤ (done.filter fun f => ∃ hf : f ∈ rest, (sw f hf).z = c).card
      let capRows : Finset (Fin inst.m) := Finset.univ.filter fun v =>
        M_free ≤ (done.filter fun f => ∃ hf : f ∈ rest, v ∈ (sw f hf).intRows).card
      have hcapCols_le : capCols.card ≤ (5 * Fintype.card net.E_aux) / M_free := by
        refine card_capped_le (fun c => (done.filter fun f => ∃ hf : f ∈ rest, (sw f hf).z = c).card)
          M_free (5 * Fintype.card net.E_aux) hM ?_
        calc ∑ c : Fin inst.Q₀, (done.filter fun f => ∃ hf : f ∈ rest, (sw f hf).z = c).card
            = ∑ f ∈ done, (Finset.univ.filter fun c : Fin inst.Q₀ => ∃ hf : f ∈ rest, (sw f hf).z = c).card := by
              simp only [Finset.card_filter]; exact Finset.sum_comm
          _ ≤ ∑ _f ∈ done, 1 := Finset.sum_le_sum fun f hf => by
              have hfr : f ∈ rest := List.mem_toFinset.1 hf
              have hEq : (Finset.univ.filter fun c : Fin inst.Q₀ => ∃ hf : f ∈ rest, (sw f hf).z = c) =
                  {(sw f hfr).z} := by
                ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨hfr, h.symm⟩⟩
              rw [hEq, Finset.card_singleton]
          _ = done.card := by simp
          _ ≤ Fintype.card net.Circ := Finset.card_le_univ done
          _ ≤ 5 * Fintype.card net.E_aux := hC_card
      have hcapRows_le : capRows.card ≤ (100 * Fintype.card net.E_aux) / M_free := by
        refine card_capped_le (fun v => (done.filter fun f => ∃ hf : f ∈ rest, v ∈ (sw f hf).intRows).card)
          M_free (100 * Fintype.card net.E_aux) hM ?_
        calc ∑ v : Fin inst.m, (done.filter fun f => ∃ hf : f ∈ rest, v ∈ (sw f hf).intRows).card
            = ∑ f ∈ done, (Finset.univ.filter fun v : Fin inst.m => ∃ hf : f ∈ rest, v ∈ (sw f hf).intRows).card := by
              simp only [Finset.card_filter]; exact Finset.sum_comm
          _ ≤ ∑ _f ∈ done, 20 := Finset.sum_le_sum fun f hf => by
              have hfr : f ∈ rest := List.mem_toFinset.1 hf
              have hEq : (Finset.univ.filter fun v : Fin inst.m => ∃ hf : f ∈ rest, v ∈ (sw f hf).intRows) =
                  (sw f hfr).intRows := by
                ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hfr, h⟩⟩
              rw [hEq]
              have hV_le := (circ_matching_visits_spec hD E f).2.2.2.2.1
              calc (sw f hfr).intRows.card
                  ≤ ∑ k : Fin (circVisits E f).length, ({((sw f hfr).path k).1, ((sw f hfr).path k).2} :
                      Finset (Fin inst.m)).card := Finset.card_biUnion_le
                _ ≤ ∑ _k : Fin (circVisits E f).length, 2 :=
                    Finset.sum_le_sum fun k _ => (Finset.card_insert_le _ _).trans (by simp)
                _ = (circVisits E f).length * 2 := by simp
                _ ≤ 20 := by omega
          _ = done.card * 20 := by simp
          _ ≤ (5 * Fintype.card net.E_aux) * 20 :=
              Nat.mul_le_mul_right 20 ((Finset.card_le_univ done).trans hC_card)
          _ = 100 * Fintype.card net.E_aux := by ring
      have hZB' : (capCols.card : ℝ) + 10 + 20 * (η_p * (inst.m : ℝ) + (ΔF : ℝ)) <
          (1 : ℝ) / 5 * (inst.m : ℝ) := by
        have hcast : (capCols.card : ℝ) ≤ (((5 * Fintype.card net.E_aux) / M_free : ℕ) : ℝ) := by
          exact_mod_cast hcapCols_le
        dsimp only [ΔF]; linarith
      have hPB' : (2 * ((capRows.card : ℝ) + 40 + 2 * η_p * (inst.m : ℝ) + 2 * ((ΔF + 40 : ℕ) : ℝ)) +
          3 * ((ΔF + 40 : ℕ) : ℝ)) * (inst.m : ℝ) < (1 : ℝ) / 5 * ((inst.m : ℝ) ^ 2) := by
        have hcast : (capRows.card : ℝ) ≤ (((100 * Fintype.card net.E_aux) / M_free : ℕ) : ℝ) := by
          exact_mod_cast hcapRows_le
        have hm_pos : (0 : ℝ) < (inst.m : ℝ) := Nat.cast_pos.2 hm
        dsimp only [ΔF]; nlinarith
      obtain ⟨sw₀, hsw₀_disj, hsw₀_z, hsw₀_rows⟩ :=
        build_one_switch hm hη_pos hD E f₀ F ΔF hF_deg capCols capRows hZB' hPB'
      let sw' : ∀ f : net.Circ, f ∈ f₀ :: rest → SwitchData E f := fun f hf =>
        if h : f = f₀ then h ▸ sw₀ else sw f ((List.mem_cons.1 hf).resolve_left h)
      refine ⟨sw', ?_, ?_, ?_, ?_⟩
      · intro f hf
        by_cases h : f = f₀
        · subst f; simp only [sw', ↓reduceDIte]
          exact hsw₀_disj.mono_right Finset.subset_union_left
        · simp only [sw', dite_eq_right h]; exact hdisjDA f _
      · intro f₁ h1 f₂ h2 hne
        by_cases hf1 : f₁ = f₀
        · subst f₁
          have hf2 : f₂ ≠ f₀ := hne.symm
          have hr2 : f₂ ∈ rest := (List.mem_cons.1 h2).resolve_left hf2
          simp only [sw', ↓reduceDIte, dite_eq_right hf2]
          have hsub : (sw f₂ hr2).edgeFinset ⊆ done.biUnion swEdges := by
            have hmem : f₂ ∈ done := List.mem_toFinset.2 hr2
            have heq : swEdges f₂ = (sw f₂ hr2).edgeFinset := dite_eq_left hr2
            rw [← heq]; exact Finset.subset_biUnion_of_mem swEdges hmem
          exact hsw₀_disj.mono_right (hsub.trans Finset.subset_union_right)
        · by_cases hf2 : f₂ = f₀
          · subst f₂
            have hr1 : f₁ ∈ rest := (List.mem_cons.1 h1).resolve_left hf1
            simp only [sw', ↓reduceDIte, dite_eq_right hf1]
            have hsub : (sw f₁ hr1).edgeFinset ⊆ done.biUnion swEdges := by
              have hmem : f₁ ∈ done := List.mem_toFinset.2 hr1
              have heq : swEdges f₁ = (sw f₁ hr1).edgeFinset := dite_eq_left hr1
              rw [← heq]; exact Finset.subset_biUnion_of_mem swEdges hmem
            exact (hsw₀_disj.mono_right (hsub.trans Finset.subset_union_right)).symm
          · simp only [sw', dite_eq_right hf1, dite_eq_right hf2]
            exact hdisjP f₁ _ f₂ _ hne
      · intro v
        have hEq : ((f₀ :: rest).toFinset.filter fun f => ∃ hf : f ∈ f₀ :: rest, v ∈ (sw' f hf).intRows) =
            (if v ∈ sw₀.intRows then {f₀} else ∅) ∪
            (done.filter fun f => ∃ hf : f ∈ rest, v ∈ (sw f hf).intRows) := by
          ext f
          simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert, Finset.mem_union, done]
          by_cases hf : f = f₀
          · subst f
            by_cases hv : v ∈ sw₀.intRows <;> simp [sw', hnd.1, hv]
          · simp only [sw', dite_eq_right hf, hf, false_or]
            by_cases hv : v ∈ sw₀.intRows <;> simp [hv, hf, List.mem_toFinset]
        rw [hEq]
        by_cases hv : v ∈ sw₀.intRows
        · rw [ite_eq_left hv]
          have hnot_cap : v ∉ capRows := hsw₀_rows v hv
          simp only [capRows, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot_cap
          have hu := Finset.card_union_le ({f₀} : Finset net.Circ)
            (done.filter fun f => ∃ hf : f ∈ rest, v ∈ (sw f hf).intRows)
          simp only [Finset.card_singleton] at hu
          omega
        · rw [ite_eq_right hv, Finset.empty_union]; exact hrhit v
      · intro c
        have hEq : ((f₀ :: rest).toFinset.filter fun f => ∃ hf : f ∈ f₀ :: rest, (sw' f hf).z = c) =
            (if sw₀.z = c then {f₀} else ∅) ∪
            (done.filter fun f => ∃ hf : f ∈ rest, (sw f hf).z = c) := by
          ext f
          simp only [List.toFinset_cons, Finset.mem_filter, Finset.mem_insert, Finset.mem_union, done]
          by_cases hf : f = f₀
          · subst f
            by_cases hc : sw₀.z = c <;> simp [sw', hnd.1, hc]
          · simp only [sw', dite_eq_right hf, hf, false_or]
            by_cases hc : sw₀.z = c <;> simp [hc, hf, List.mem_toFinset]
        rw [hEq]
        by_cases hc : sw₀.z = c
        · rw [ite_eq_left hc]
          have hnot_cap : c ∉ capCols := hc ▸ hsw₀_z
          simp only [capCols, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot_cap
          have hu := Finset.card_union_le ({f₀} : Finset net.Circ)
            (done.filter fun f => ∃ hf : f ∈ rest, (sw f hf).z = c)
          simp only [Finset.card_singleton] at hu
          omega
        · rw [ite_eq_right hc, Finset.empty_union]; exact hchit c
  obtain ⟨swL, hdisjDA, hdisjP, hrhit, hchit⟩ :=
    hrec (Finset.univ : Finset net.Circ).toList (Finset.nodup_toList _)
  have hmem_all : ∀ f : net.Circ, f ∈ (Finset.univ : Finset net.Circ).toList := fun f =>
    Finset.mem_toList.2 (Finset.mem_univ f)
  let sw : ∀ f : net.Circ, SwitchData E f := fun f => swL f (hmem_all f)
  have htoFin : (Finset.univ : Finset net.Circ).toList.toFinset = Finset.univ := by ext f; simp
  refine ⟨sw, fun f => hdisjDA f (hmem_all f), fun f₁ f₂ hne => hdisjP f₁ (hmem_all f₁) f₂ (hmem_all f₂) hne, ?_⟩
  intro u
  have hu := augDeg_union_le (auxEdges E) (Finset.univ.biUnion fun f : net.Circ => (sw f).edgeFinset) u
  have hA := auxEdges_deg_le E Δ_presc hpresc_row hpresc_col u
  have hS : augDeg (Finset.univ.biUnion fun f : net.Circ => (sw f).edgeFinset) u ≤
      10 * Δ_presc + 50 * M_free := by
    have hb := augDeg_biUnion_le (Finset.univ : Finset net.Circ) (fun f => (sw f).edgeFinset) u
    cases u with
    | inl v =>
      calc augDeg (Finset.univ.biUnion fun f : net.Circ => (sw f).edgeFinset) (.inl v)
          ≤ ∑ f : net.Circ, ((if v ∈ circRows E f then 2 else 0) + (if v ∈ (sw f).intRows then 4 else 0)) :=
            hb.trans (Finset.sum_le_sum fun f _ => (sw f).row_deg_le hD v)
        _ = 2 * (Finset.univ.filter fun f : net.Circ => v ∈ circRows E f).card +
            4 * (Finset.univ.filter fun f : net.Circ => v ∈ (sw f).intRows).card := by
            simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, smul_eq_mul]; ring
        _ ≤ 2 * (5 * Δ_presc + 5 * M_free) + 4 * M_free := by
            have h1 := circRows_hits_le hD E Δ_presc hpresc_row v
            have h2 : (Finset.univ.filter fun f : net.Circ => v ∈ (sw f).intRows).card ≤ M_free := by
              have hr := hrhit v; rw [htoFin] at hr
              have hEq : (Finset.univ.filter fun f : net.Circ => v ∈ (sw f).intRows) =
                  (Finset.univ.filter fun f : net.Circ => ∃ hf : f ∈ (Finset.univ : Finset net.Circ).toList,
                    v ∈ (swL f hf).intRows) := by
                ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sw]
                exact ⟨fun h => ⟨hmem_all f, h⟩, fun ⟨_, h⟩ => h⟩
              rw [hEq]; exact hr
            omega
        _ ≤ 10 * Δ_presc + 50 * M_free := by omega
    | inr c =>
      calc augDeg (Finset.univ.biUnion fun f : net.Circ => (sw f).edgeFinset) (.inr c)
          ≤ ∑ f : net.Circ, ((if c = (sw f).z then 40 else 0) +
              2 * (Finset.univ.filter fun k : Fin (circVisits E f).length => ((circVisits E f)[k]).2.1 = c).card) :=
            hb.trans (Finset.sum_le_sum fun f _ => (sw f).col_deg_le hD c)
        _ = 40 * (Finset.univ.filter fun f : net.Circ => c = (sw f).z).card +
            2 * ∑ f : net.Circ, (Finset.univ.filter fun k : Fin (circVisits E f).length =>
              ((circVisits E f)[k]).2.1 = c).card := by
            rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]; ring
        _ ≤ 40 * M_free + 2 * (5 * Δ_presc + 5 * M_free) := by
            have h1 : (Finset.univ.filter fun f : net.Circ => c = (sw f).z).card ≤ M_free := by
              have hc := hchit c; rw [htoFin] at hc
              have hEq : (Finset.univ.filter fun f : net.Circ => c = (sw f).z) =
                  (Finset.univ.filter fun f : net.Circ => ∃ hf : f ∈ (Finset.univ : Finset net.Circ).toList,
                    (swL f hf).z = c) := by
                ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sw]
                exact ⟨fun h => ⟨hmem_all f, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
              rw [hEq]; exact hc
            have h2 := total_circVisits_col_le hD E Δ_presc hpresc_col c
            omega
        _ = 10 * Δ_presc + 50 * M_free := by ring
  omega

/-! ### 5. Absorption Decomposition Assembly -/

/-- Helper: `stepEdgeFinset` of an old lifted arc `oldStepData (ae, b)` equals `{ae}`. -/
private lemma stepEdgeFinset_oldStepData_eq {m q : ℕ}
    {ι_new : Type} (f_new : ι_new ↪ Fin q) (a : AugEdge m q × Bool) :
    stepEdgeFinset (vertRole f_new (.inl (liftTail a))) (vertRole f_new (.inl (liftHead a)))
      (oldStepData a) = {a.1} := by
  rcases a with ⟨ae, b⟩
  cases ae with
  | real e =>
    cases b <;> ext x <;>
      simp [stepEdgeFinset, stepEdgeList, oldStepData, liftTail, liftHead, vertRole,
        sym2OrderedPair_eq_self, Sym2.eq_swap]
  | req v c =>
    cases b <;> ext x <;>
      simp [stepEdgeFinset, stepEdgeList, oldStepData, liftTail, liftHead, vertRole]

/-- Helper: union of pairwise-disjoint decompositions is a decomposition of the union. -/
private lemma decomposes_biUnion {η_p : ℝ} (inst : OrdinaryPaletteInstance η_p)
    {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (𝒯 : ι → Finset (AugTriangle inst.m inst.Q₀))
    (E : ι → Finset (AugEdge inst.m inst.Q₀))
    (hdec : ∀ i ∈ S, Instance.Decomposes inst (𝒯 i) (E i))
    (hdisj : ∀ i₁ ∈ S, ∀ i₂ ∈ S, i₁ ≠ i₂ → Disjoint (E i₁) (E i₂)) :
    Instance.Decomposes inst (S.biUnion 𝒯) (S.biUnion E) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simp, by simp, by simp⟩
  | @insert i₀ s hi₀ ih =>
    rw [Finset.biUnion_insert, Finset.biUnion_insert]
    have hdec₀ := hdec i₀ (Finset.mem_insert_self i₀ s)
    have hdec_s := ih (fun i hi => hdec i (Finset.mem_insert_of_mem hi))
      (fun i₁ h1 i₂ h2 hne => hdisj i₁ (Finset.mem_insert_of_mem h1) i₂ (Finset.mem_insert_of_mem h2) hne)
    have hdisj₀ : Disjoint (E i₀) (s.biUnion E) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hdisj i₀ (Finset.mem_insert_self i₀ s) i (Finset.mem_insert_of_mem hi) (fun h => hi₀ (h ▸ hi))
    exact Instance.Decomposes.union inst hdec₀ hdec_s hdisj₀

/-- Given `E : EmbeddedTrails` and private disjoint switches `sw`, `R := auxEdges E ∪ ⋃ sw`
absorbs EVERY balanced `J ⊆ D`. -/
private theorem absorber_decomposes_union (hD : D ⊆ Instance.augEdges inst)
    (E : EmbeddedTrails inst D net ι_new M_free)
    (sw : ∀ f : net.Circ, SwitchData E f)
    (hsw_disj_DA : ∀ f : net.Circ, Disjoint (sw f).edgeFinset (D ∪ auxEdges E))
    (hsw_disj_pair : ∀ f₁ f₂ : net.Circ, f₁ ≠ f₂ → Disjoint (sw f₁).edgeFinset (sw f₂).edgeFinset)
    (J : Finset (AugEdge inst.m inst.Q₀)) (hJD : J ⊆ D) (hbal : IsBalanced J) :
    Instance.HasDecomposition inst
      ((auxEdges E ∪ Finset.univ.biUnion fun f : net.Circ => (sw f).edgeFinset) ∪ J) := by
  classical
  have hnd : ∀ e, AugEdge.real e ∈ D → ¬ e.IsDiag := fun e he =>
    Instance.not_isDiag_of_mem_augEdges inst (hD he)
  -- 1. Balanced lift `S ⊆ D × Bool`
  obtain ⟨S, hSD, hS_iff, hS_out, hS_bal⟩ := exists_balanced_lift D hnd J hJD hbal
  let E_old := {p : AugEdge inst.m inst.Q₀ × Bool // p.1 ∈ D}
  let S_old : Finset E_old := Finset.univ.filter fun e => e.1 ∈ S
  have hS_old_bal : ∀ u : FormalOldVert inst.m inst.Q₀,
      (S_old.filter fun e => liftTail e.1 = u).card =
      (S_old.filter fun e => liftHead e.1 = u).card := by
    intro u
    have h1 : (S_old.filter fun e => liftTail e.1 = u).card =
        (S.filter fun p => liftTail p = u).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; simp only [S_old, Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact Finset.mem_filter.2 he
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro p hp; simp only [Finset.mem_filter] at hp
        have hpD : p.1 ∈ D := (Finset.mem_product.1 (hSD hp.1)).1
        exact ⟨⟨p, hpD⟩, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.1⟩, hp.2⟩, rfl⟩
    have h2 : (S_old.filter fun e => liftHead e.1 = u).card =
        (S.filter fun p => liftHead p = u).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; simp only [S_old, Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact Finset.mem_filter.2 he
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro p hp; simp only [Finset.mem_filter] at hp
        have hpD : p.1 ∈ D := (Finset.mem_product.1 (hSD hp.1)).1
        exact ⟨⟨p, hpD⟩, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.1⟩, hp.2⟩, rfl⟩
    rw [h1, h2]; exact hS_bal u
  -- 2. Universal circuit partition `Sel ⊆ net.Circ`
  obtain ⟨Sel, hSel_aux, hSel_old⟩ := net.hpartition S_old hS_old_bal
  have hSel_aux' : ∀ a : net.E_aux, (Sel.filter fun f => .inr a ∈ net.circArcs f).card = 1 :=
    fun a => by convert hSel_aux a
  have hSel_old' : ∀ e : E_old, (Sel.filter fun f => .inl e ∈ net.circArcs f).card =
      if e ∈ S_old then 1 else 0 :=
    fun e => by convert hSel_old e
  -- 3. Physical circuits in `Sel` are pairwise disjoint and have union `auxEdges E ∪ J`
  have hcirc_sub_DA : ∀ f ∈ Sel, circPhysEdges E f ⊆ D ∪ auxEdges E := by
    intro f _ ae hae
    simp only [circPhysEdges, Finset.mem_biUnion, List.mem_toFinset] at hae
    rcases hae with ⟨ea, _, hstep⟩
    cases ea with
    | inl e =>
      simp only [circArcTail, circArcHead, arcStepData, stepEdgeFinset_oldStepData_eq,
        Finset.mem_singleton] at hstep
      exact Finset.mem_union_left _ (hstep ▸ e.2)
    | inr a =>
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ a, hstep⟩)
  have hSel_disj_circ : ∀ f₁ ∈ Sel, ∀ f₂ ∈ Sel, f₁ ≠ f₂ →
      Disjoint (circPhysEdges E f₁) (circPhysEdges E f₂) := by
    intro f₁ h1 f₂ h2 hne
    rw [Finset.disjoint_left]; intro ae ha1 ha2
    simp only [circPhysEdges, Finset.mem_biUnion, List.mem_toFinset] at ha1 ha2
    rcases ha1 with ⟨ea₁, hea₁, hs₁⟩; rcases ha2 with ⟨ea₂, hea₂, hs₂⟩
    cases ea₁ with
    | inl e₁ =>
      simp only [circArcTail, circArcHead, arcStepData, stepEdgeFinset_oldStepData_eq,
        Finset.mem_singleton] at hs₁
      subst hs₁
      cases ea₂ with
      | inl e₂ =>
        simp only [circArcTail, circArcHead, arcStepData, stepEdgeFinset_oldStepData_eq,
          Finset.mem_singleton] at hs₂
        have he1_S : e₁ ∈ S_old := by
          have hc := hSel_old' e₁
          by_contra hnot
          rw [ite_eq_right hnot] at hc
          have hmem : f₁ ∈ Sel.filter (fun f => .inl e₁ ∈ net.circArcs f) :=
            Finset.mem_filter.2 ⟨h1, hea₁⟩
          have hpos : 0 < (Sel.filter fun f => .inl e₁ ∈ net.circArcs f).card :=
            Finset.card_pos.2 ⟨f₁, hmem⟩
          omega
        have he2_S : e₂ ∈ S_old := by
          have hc := hSel_old' e₂
          by_contra hnot
          rw [ite_eq_right hnot] at hc
          have hmem : f₂ ∈ Sel.filter (fun f => .inl e₂ ∈ net.circArcs f) :=
            Finset.mem_filter.2 ⟨h2, hea₂⟩
          have hpos : 0 < (Sel.filter fun f => .inl e₂ ∈ net.circArcs f).card :=
            Finset.card_pos.2 ⟨f₂, hmem⟩
          omega
        have heq_e : e₁ = e₂ := by
          apply Subtype.ext
          rcases e₁ with ⟨⟨ae₁, b₁⟩, hD1⟩; rcases e₂ with ⟨⟨ae₂, b₂⟩, hD2⟩
          dsimp at hs₂; subst hs₂
          simp only [S_old, Finset.mem_filter, Finset.mem_univ, true_and] at he1_S he2_S
          have hJ1 : ae₁ ∈ J := by
            by_contra hnj
            have hout := hS_out ae₁ hD1 hnj
            cases b₁ <;> [exact hout.1 he1_S; exact hout.2 he1_S]
          have hor := (hS_iff ae₁ hD1).2 hJ1
          have hb : b₁ = b₂ := by
            cases b₁ <;> cases b₂
            · rfl
            · rcases hor with ⟨_, hnt⟩ | ⟨hnf, _⟩ <;> [exact absurd he2_S hnt; exact absurd he1_S hnf]
            · rcases hor with ⟨_, hnt⟩ | ⟨hnf, _⟩ <;> [exact absurd he1_S hnt; exact absurd he2_S hnf]
            · rfl
          rw [hb]
        subst heq_e
        have hc := hSel_old' e₁
        rw [ite_eq_left he1_S] at hc
        have hpair : {f₁, f₂} ⊆ Sel.filter fun f => .inl e₁ ∈ net.circArcs f := by
          intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
          rcases hf with rfl | rfl
          · exact Finset.mem_filter.2 ⟨h1, hea₁⟩
          · exact Finset.mem_filter.2 ⟨h2, hea₂⟩
        have h2le := Finset.card_le_card hpair
        rw [Finset.card_pair hne] at h2le; omega
      | inr a₂ =>
        exact Finset.disjoint_left.1 (E.hdisj_D a₂) hs₂ e₁.2
    | inr a₁ =>
      cases ea₂ with
      | inl e₂ =>
        simp only [circArcTail, circArcHead, arcStepData, stepEdgeFinset_oldStepData_eq,
          Finset.mem_singleton] at hs₂
        exact Finset.disjoint_left.1 (E.hdisj_D a₁) hs₁ (hs₂ ▸ e₂.2)
      | inr a₂ =>
        by_cases ha : a₁ = a₂
        · subst ha
          have hc := hSel_aux' a₁
          have hpair : {f₁, f₂} ⊆ Sel.filter fun f => .inr a₁ ∈ net.circArcs f := by
            intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
            rcases hf with rfl | rfl
            · exact Finset.mem_filter.2 ⟨h1, hea₁⟩
            · exact Finset.mem_filter.2 ⟨h2, hea₂⟩
          have h2le := Finset.card_le_card hpair
          rw [Finset.card_pair hne] at h2le; omega
        · exact Finset.disjoint_left.1 (E.hdisj_pair a₁ a₂ ha) hs₁ hs₂
  have hSel_union : Sel.biUnion (circPhysEdges E) = auxEdges E ∪ J := by
    ext ae
    simp only [Finset.mem_biUnion, circPhysEdges, List.mem_toFinset, Finset.mem_union, auxEdges,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, hfSel, ea, hea, hstep⟩
      cases ea with
      | inl e =>
        simp only [circArcTail, circArcHead, arcStepData, stepEdgeFinset_oldStepData_eq,
          Finset.mem_singleton] at hstep
        subst hstep
        right
        have heS : e ∈ S_old := by
          have hc := hSel_old' e
          by_contra hnot
          rw [ite_eq_right hnot] at hc
          have hpos : 0 < (Sel.filter fun f' => .inl e ∈ net.circArcs f').card :=
            Finset.card_pos.2 ⟨f, Finset.mem_filter.2 ⟨hfSel, hea⟩⟩
          omega
        simp only [S_old, Finset.mem_filter, Finset.mem_univ, true_and] at heS
        by_contra hnj
        have hout := hS_out e.1.1 e.2 hnj
        rcases e with ⟨⟨ae, b⟩, _⟩; cases b <;> [exact hout.1 heS; exact hout.2 heS]
      | inr a => left; exact ⟨a, hstep⟩
    · rintro (⟨a, hstep⟩ | hJ)
      · have hpos : 0 < (Sel.filter fun f => .inr a ∈ net.circArcs f).card := by rw [hSel_aux' a]; omega
        obtain ⟨f, hf⟩ := Finset.card_pos.1 hpos
        simp only [Finset.mem_filter] at hf
        exact ⟨f, hf.1, .inr a, hf.2, hstep⟩
      · have hD_ae : ae ∈ D := hJD hJ
        have hor := (hS_iff ae hD_ae).2 hJ
        have hex_b : ∃ b : Bool, (ae, b) ∈ S := by
          rcases hor with ⟨hf, _⟩ | ⟨_, ht⟩ <;> [exact ⟨false, hf⟩; exact ⟨true, ht⟩]
        obtain ⟨b, hbS⟩ := hex_b
        let e : E_old := ⟨(ae, b), hD_ae⟩
        have heS : e ∈ S_old := Finset.mem_filter.2 ⟨Finset.mem_univ _, hbS⟩
        have hpos : 0 < (Sel.filter fun f => .inl e ∈ net.circArcs f).card := by
          rw [hSel_old' e, ite_eq_left heS]; omega
        obtain ⟨f, hf⟩ := Finset.card_pos.1 hpos
        simp only [Finset.mem_filter] at hf
        refine ⟨f, hf.1, .inl e, hf.2, ?_⟩
        simp only [circArcTail, circArcHead, arcStepData, stepEdgeFinset_oldStepData_eq,
          Finset.mem_singleton]
        rfl
  -- 4. Combine State-1 (for `f ∈ Sel`) and State-0 (for `f ∉ Sel`) across `Finset.univ : Finset net.Circ`
  let 𝒯 : net.Circ → Finset (AugTriangle inst.m inst.Q₀) :=
    fun f => if f ∈ Sel then (sw f).state1Tris else (sw f).state0Tris
  let Eset : net.Circ → Finset (AugEdge inst.m inst.Q₀) :=
    fun f => if f ∈ Sel then (sw f).edgeFinset ∪ circPhysEdges E f else (sw f).edgeFinset
  have hdec_all : Instance.Decomposes inst (Finset.univ.biUnion 𝒯) (Finset.univ.biUnion Eset) := by
    refine decomposes_biUnion inst Finset.univ 𝒯 Eset ?_ ?_
    · intro f _
      by_cases hf : f ∈ Sel
      · simp only [𝒯, Eset, ite_eq_left hf]; exact (sw f).state1_decomposes hD
      · simp only [𝒯, Eset, ite_eq_right hf]; exact (sw f).state0_decomposes hD
    · intro f₁ _ f₂ _ hne
      by_cases h1 : f₁ ∈ Sel <;> by_cases h2 : f₂ ∈ Sel
      · simp only [Eset, ite_eq_left h1, ite_eq_left h2]
        rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        exact ⟨⟨hsw_disj_pair f₁ f₂ hne, (hsw_disj_DA f₁).mono_right (hcirc_sub_DA f₂ h2)⟩,
          ⟨((hsw_disj_DA f₂).mono_right (hcirc_sub_DA f₁ h1)).symm, hSel_disj_circ f₁ h1 f₂ h2 hne⟩⟩
      · simp only [Eset, ite_eq_left h1, ite_eq_right h2]
        rw [Finset.disjoint_union_left]
        exact ⟨hsw_disj_pair f₁ f₂ hne, ((hsw_disj_DA f₂).mono_right (hcirc_sub_DA f₁ h1)).symm⟩
      · simp only [Eset, ite_eq_right h1, ite_eq_left h2]
        rw [Finset.disjoint_union_right]
        exact ⟨hsw_disj_pair f₁ f₂ hne, (hsw_disj_DA f₁).mono_right (hcirc_sub_DA f₂ h2)⟩
      · simp only [Eset, ite_eq_right h1, ite_eq_right h2]
        exact hsw_disj_pair f₁ f₂ hne
  have hEset_eq : Finset.univ.biUnion Eset =
      (auxEdges E ∪ Finset.univ.biUnion fun f : net.Circ => (sw f).edgeFinset) ∪ J := by
    ext ae
    have hmem_sel : ae ∈ Sel.biUnion (circPhysEdges E) ↔ ae ∈ auxEdges E ∪ J := by rw [hSel_union]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Eset, Finset.mem_union] at hmem_sel ⊢
    constructor
    · rintro ⟨f, hf⟩
      by_cases hS : f ∈ Sel
      · rw [ite_eq_left hS, Finset.mem_union] at hf
        rcases hf with hsw | hcirc
        · left; right; exact ⟨f, hsw⟩
        · rcases hmem_sel.1 ⟨f, hS, hcirc⟩ with hA | hJ
          · left; left; exact hA
          · right; exact hJ
      · rw [ite_eq_right hS] at hf
        left; right; exact ⟨f, hf⟩
    · rintro ((hA | ⟨f, hsw⟩) | hJ)
      · obtain ⟨f, hfS, hcirc⟩ := hmem_sel.2 (Or.inl hA)
        exact ⟨f, by rw [ite_eq_left hfS]; exact Finset.mem_union_right _ hcirc⟩
      · refine ⟨f, ?_⟩
        by_cases hfS : f ∈ Sel
        · rw [ite_eq_left hfS]; exact Finset.mem_union_left _ hsw
        · rw [ite_eq_right hfS]; exact hsw
      · obtain ⟨f, hfS, hcirc⟩ := hmem_sel.2 (Or.inr hJ)
        exact ⟨f, by rw [ite_eq_left hfS]; exact Finset.mem_union_right _ hcirc⟩
  rw [hEset_eq] at hdec_all
  exact ⟨Finset.univ.biUnion 𝒯, hdec_all⟩

end SwitchGadget

/-! ### 6. Main Exported Theorem: Proposition 5.1 (`exists_universal_absorber`) -/

set_option maxHeartbeats 800000 in
/-- **Proposition 5.1 (Universal Absorber for `D`)**:
For any `0 < a < 1/4` and `C > 0`, there exist `η₁ > 0` and `m₁ : ℕ` such that for every
`OrdinaryPaletteInstance η_p` (`0 < η_p ≤ η₁`, `m₁ ≤ inst.m`) and every `D ⊆ augEdges inst`
with `maxAugDeg D ≤ C * m^(1 - a)`, there exists a disjoint universal absorber `R ⊆ augEdges inst`
with `maxAugDeg R ≤ 100 * m^(1 - a / 8)` that absorbs every balanced `J ⊆ D`. -/
theorem exists_universal_absorber (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 4)
    (C : ℝ) (_hC : 0 < C) :
    ∃ η₁ : ℝ, 0 < η₁ ∧
    ∃ m₁ : ℕ,
      ∀ {η_p : ℝ}, 0 < η_p → η_p ≤ η₁ →
      ∀ (inst : OrdinaryPaletteInstance η_p),
        m₁ ≤ inst.m →
        ∀ (D : Finset (AugEdge inst.m inst.Q₀)),
          D ⊆ Instance.augEdges inst →
          (maxAugDeg D : ℝ) ≤ C * (inst.m : ℝ) ^ (1 - a) →
          ∃ R : Finset (AugEdge inst.m inst.Q₀),
            R ⊆ Instance.augEdges inst ∧
            Disjoint R D ∧
            (maxAugDeg R : ℝ) ≤ 100 * (inst.m : ℝ) ^ (1 - a / 8) ∧
            (∀ J : Finset (AugEdge inst.m inst.Q₀),
              J ⊆ D → IsBalanced J → Instance.HasDecomposition inst (R ∪ J)) := by
  classical
  -- Fix `η₁ = 1 / 200` and gather finite asymptotic thresholds depending ONLY on `(a, C)`
  let K : ℝ := max 1 C
  have hK1 : 1 ≤ K := le_max_left 1 C
  have hKC : C ≤ K := le_max_right 1 C
  have hK_pos : 0 < K := by linarith
  have ha8 : 0 < a / 8 := by linarith
  have ha16 : 0 < a / 16 := by linarith
  have ha4 : 0 < a / 4 := by linarith
  have ha2 : 0 < a / 2 := by linarith
  have h1a2 : 0 < 1 - a / 2 := by linarith
  have h1a8 : 0 < 1 - a / 8 := by linarith
  obtain ⟨m_b1, hm_b1⟩ := exists_nat_le_rpow (4 : ℝ) h1a2
  obtain ⟨m_m1, hm_m1⟩ := exists_nat_le_rpow (4 : ℝ) h1a8
  obtain ⟨m_vnew, hm_vnew⟩ := exists_nat_le_rpow (5 * (400 * K)) ha2
  -- Thresholds so `2 * log (100 * K * m) + 1 ≤ m ^ (a / 16)`:
  -- Since `log (100 K m) = log (100 K) + log m`, and `log m ≤ m^(a/32) / (a/32)`,
  -- take `m^(a/32) ≥ max (2 * log(100 K) + 1) (2 / (a/32))` and `m^(a/32) ≥ 2`!
  have ha32 : 0 < a / 32 := by linarith
  obtain ⟨m_log1, hm_log1⟩ := exists_nat_le_rpow (max 2 (2 * Real.log (100 * K) + 1 + 64 / a)) ha32
  obtain ⟨m_log2, hm_log2⟩ := exists_nat_le_rpow (2 : ℝ) ha32
  -- Threshold so `12 * Δ_presc ≤ 48 * m^(1 - a/8)`:
  -- `Δ_presc ≤ 20000 * K * m^(1 - 3a/8)`, so need `20000 * K ≤ 4 * m^(a/4)` i.e. `5000 * K ≤ m^(a/4)`
  obtain ⟨m_presc, hm_presc⟩ := exists_nat_le_rpow (5000 * K) ha4
  -- Thresholds for greedy budgets (Stage 6.2 & Stage 6.3):
  -- `|E_aux| ≤ 50000 * K * m^(2 - 7a/8)`, `M_free ≥ (1/2) m^(1 - a/8)`, so
  -- `|E_aux| / M_free ≤ 100000 * K * m^(1 - 3a/4)`!
  -- Need `100000000 * K * m^(1 - a/8) < (1/100) * m`, i.e., `10^10 * K ≤ m^(a/8)`!
  obtain ⟨m_bud, hm_bud⟩ := exists_nat_le_rpow ((10 : ℝ) ^ 11 * K) ha8
  let m₁ : ℕ := max (max (max 10 m_b1) (max m_m1 m_vnew))
    (max (max m_log1 m_log2) (max m_presc m_bud))
  refine ⟨1 / 200, by norm_num, m₁, fun {η_p} hη_pos hη_le inst hm D hD hdegD => ?_⟩
  simp only [m₁, max_le_iff] at hm
  rcases hm with ⟨⟨⟨hm10, hm_b1'⟩, hm_m1', hm_vnew'⟩, ⟨hm_log1', hm_log2'⟩, hm_presc', hm_bud'⟩
  have hm_pos : 0 < inst.m := by omega
  have hm_rpos : (0 : ℝ) < (inst.m : ℝ) := Nat.cast_pos.2 hm_pos
  have hm_ge1 : (1 : ℝ) ≤ (inst.m : ℝ) := by exact_mod_cast hm_pos
  have hnd : ∀ e, AugEdge.real e ∈ D → ¬ e.IsDiag := fun e he =>
    Instance.not_isDiag_of_mem_augEdges inst (hD he)
  -- Helper: `2 * log (100 * K * m) + 1 ≤ m ^ (a / 16)`
  have hlog_bound : ∀ n : ℕ, 2 ≤ n → (n : ℝ) ≤ 100 * K * (inst.m : ℝ) →
      (Nat.clog 2 n : ℝ) ≤ (inst.m : ℝ) ^ (a / 16) := by
    intro n hn2 hn_le
    have h1 := clog_two_le_two_log_add_one hn2
    have h2 : Real.log (n : ℝ) ≤ Real.log (100 * K * (inst.m : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hn_le
    have h3 : Real.log (100 * K * (inst.m : ℝ)) = Real.log (100 * K) + Real.log (inst.m : ℝ) :=
      Real.log_mul (by positivity) hm_rpos.ne'
    have h4 : Real.log (inst.m : ℝ) ≤ (inst.m : ℝ) ^ (a / 32) / (a / 32) :=
      log_le_rpow_div hm_rpos ha32
    have h5 : (inst.m : ℝ) ^ (a / 32) / (a / 32) = (32 / a) * (inst.m : ℝ) ^ (a / 32) := by
      field_simp [ha0.ne']
    have h6 : 2 * Real.log (100 * K) + 1 + 64 / a ≤ (inst.m : ℝ) ^ (a / 32) :=
      (le_max_right _ _).trans (hm_log1 inst.m hm_log1')
    have h7 : (2 : ℝ) ≤ (inst.m : ℝ) ^ (a / 32) := hm_log2 inst.m hm_log2'
    have h8 : (1 : ℝ) ≤ (inst.m : ℝ) ^ (a / 32) := by linarith
    have hpow : (inst.m : ℝ) ^ (a / 32) * (inst.m : ℝ) ^ (a / 32) = (inst.m : ℝ) ^ (a / 16) := by
      rw [← Real.rpow_add hm_rpos]; congr 1; ring
    have hlogK_nn : 0 ≤ Real.log (100 * K) := Real.log_nonneg (by nlinarith only [hK1])
    have h232 : 2 * ((32 / a) * (inst.m : ℝ) ^ (a / 32)) = (64 / a) * (inst.m : ℝ) ^ (a / 32) := by ring
    have hlin : 2 * Real.log (100 * K) + 1 + (64 / a) * (inst.m : ℝ) ^ (a / 32) ≤
        (2 * Real.log (100 * K) + 1 + 64 / a) * (inst.m : ℝ) ^ (a / 32) := by
      nlinarith only [hlogK_nn, h8]
    have hmul : (2 * Real.log (100 * K) + 1 + 64 / a) * (inst.m : ℝ) ^ (a / 32) ≤
        (inst.m : ℝ) ^ (a / 32) * (inst.m : ℝ) ^ (a / 32) :=
      mul_le_mul_of_nonneg_right h6 (by positivity)
    linarith
  -- Step 1: Set up `V_old`, `E_old`, `Δold`
  let V_old := FormalOldVert inst.m inst.Q₀
  let E_old := {p : AugEdge inst.m inst.Q₀ × Bool // p.1 ∈ D}
  let tailOld : E_old → V_old := fun p => liftTail p.1
  let headOld : E_old → V_old := fun p => liftHead p.1
  let Δold : ℕ := 2 * maxAugDeg D
  have hQ_le : (inst.Q₀ : ℝ) ≤ 2 * (inst.m : ℝ) := by
    have := Instance.Q₀_le inst hm_pos; nlinarith only [this, hη_le, hm_rpos]
  have hQ_le_nat : inst.Q₀ ≤ 2 * inst.m := by exact_mod_cast hQ_le
  have hVold_le : Fintype.card V_old ≤ 4 * inst.m := by
    rw [card_formalOldVert]; omega
  have hΔout : ∀ u : V_old, (Finset.univ.filter fun e : E_old => tailOld e = u).card ≤ Δold := by
    intro u
    have hbij : (Finset.univ.filter fun e : E_old => tailOld e = u).card =
        ((D ×ˢ (Finset.univ : Finset Bool)).filter fun a => liftTail a = u).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and, tailOld] at he
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨e.2, Finset.mem_univ _⟩, he⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro a ha; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at ha
        exact ⟨⟨a, ha.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha.2⟩, rfl⟩
    rw [hbij]
    have htot := lift_total_deg_le D u
    have haug := augDeg_le_maxAugDeg D (projectOld u)
    dsimp only [Δold]; omega
  have hΔin : ∀ u : V_old, (Finset.univ.filter fun e : E_old => headOld e = u).card ≤ Δold := by
    intro u
    have hbij : (Finset.univ.filter fun e : E_old => headOld e = u).card =
        ((D ×ˢ (Finset.univ : Finset Bool)).filter fun a => liftHead a = u).card := by
      refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
      · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and, headOld] at he
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨e.2, Finset.mem_univ _⟩, he⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro a ha; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at ha
        exact ⟨⟨a, ha.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha.2⟩, rfl⟩
    rw [hbij]
    have htot := lift_total_deg_le D u
    have haug := augDeg_le_maxAugDeg D (projectOld u)
    dsimp only [Δold]; omega
  have hEold_le : Fintype.card E_old ≤ 4 * inst.m * Δold := by
    have hpart : Fintype.card E_old =
        ∑ u : V_old, (Finset.univ.filter fun e : E_old => tailOld e = u).card := by
      simp only [Finset.card_filter]; rw [Finset.sum_comm]
      have h1 : ∀ e : E_old, ∑ u : V_old, (if tailOld e = u then 1 else 0) = 1 := fun e => by
        rw [Finset.sum_eq_single (tailOld e)]
        · simp
        · intro u _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp [h1]
    rw [hpart]
    calc ∑ u : V_old, (Finset.univ.filter fun e : E_old => tailOld e = u).card
        ≤ ∑ _u : V_old, Δold := Finset.sum_le_sum fun u _ => hΔout u
      _ = Fintype.card V_old * Δold := by simp
      _ ≤ 4 * inst.m * Δold := Nat.mul_le_mul_right Δold hVold_le
  -- Step 2: Choose `hB, hU, hR` via `Nat.clog 2`
  let B_tgt : ℕ := max 2 ⌊(inst.m : ℝ) ^ (1 - a / 2)⌋₊
  let hB : ℕ := Nat.clog 2 B_tgt
  have hBtgt_ge2 : 2 ≤ B_tgt := le_max_left 2 _
  have hhB : 1 ≤ hB := by
    have h1 := Nat.le_pow_clog (b := 2) (by norm_num) B_tgt
    by_contra h0; have hz : Nat.clog 2 B_tgt = 0 := by dsimp only [hB] at h0; omega
    rw [hz] at h1; omega
  have h2hB_ge : (1 : ℝ) / 2 * (inst.m : ℝ) ^ (1 - a / 2) ≤ ((2 ^ hB : ℕ) : ℝ) := by
    have h1 : (B_tgt : ℝ) ≤ ((2 ^ hB : ℕ) : ℝ) := by exact_mod_cast Nat.le_pow_clog (b := 2) (by norm_num) B_tgt
    have h2 : (inst.m : ℝ) ^ (1 - a / 2) - 1 ≤ (⌊(inst.m : ℝ) ^ (1 - a / 2)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one ((inst.m : ℝ) ^ (1 - a / 2)); linarith
    have h3 : (⌊(inst.m : ℝ) ^ (1 - a / 2)⌋₊ : ℝ) ≤ (B_tgt : ℝ) := by exact_mod_cast le_max_right 2 _
    have h4 : (4 : ℝ) ≤ (inst.m : ℝ) ^ (1 - a / 2) := hm_b1 inst.m hm_b1'
    linarith
  have h2hB_le : ((2 ^ hB : ℕ) : ℝ) ≤ 2 * (inst.m : ℝ) ^ (1 - a / 2) := by
    have h1 : 2 ^ hB ≤ 2 * B_tgt := pow_clog_two_le hBtgt_ge2
    have h1r : ((2 ^ hB : ℕ) : ℝ) ≤ 2 * (B_tgt : ℝ) := by exact_mod_cast h1
    have h4 : (4 : ℝ) ≤ (inst.m : ℝ) ^ (1 - a / 2) := hm_b1 inst.m hm_b1'
    have hBt_le : (B_tgt : ℝ) ≤ (inst.m : ℝ) ^ (1 - a / 2) := by
      have hfl : (⌊(inst.m : ℝ) ^ (1 - a / 2)⌋₊ : ℝ) ≤ (inst.m : ℝ) ^ (1 - a / 2) :=
        Nat.floor_le (by positivity)
      rcases max_cases 2 ⌊(inst.m : ℝ) ^ (1 - a / 2)⌋₊ with ⟨heq, _⟩ | ⟨heq, _⟩
      · dsimp only [B_tgt]; rw [heq]; push_cast; linarith
      · dsimp only [B_tgt]; rw [heq]; exact hfl
    linarith
  have hU_le_real : (Δold : ℝ) ≤ 2 * K * (inst.m : ℝ) ^ (1 - a) := by
    have hcast : (Δold : ℝ) = 2 * (maxAugDeg D : ℝ) := by dsimp [Δold]; push_cast; ring
    have hpow_nn : 0 ≤ (inst.m : ℝ) ^ (1 - a) := by positivity
    nlinarith only [hcast, hdegD, hKC, hpow_nn]
  let U_tgt : ℕ := max 2 Δold
  let hU : ℕ := Nat.clog 2 U_tgt
  have hUtgt_ge2 : 2 ≤ U_tgt := le_max_left 2 _
  have hhU : 1 ≤ hU := by
    have h1 := Nat.le_pow_clog (b := 2) (by norm_num) U_tgt
    by_contra h0; have hz : Nat.clog 2 U_tgt = 0 := by dsimp only [hU] at h0; omega
    rw [hz] at h1; omega
  have hΔU : Δold ≤ 2 ^ hU := (le_max_right 2 Δold).trans (Nat.le_pow_clog (b := 2) (by norm_num) U_tgt)
  have h2hU_le : ((2 ^ hU : ℕ) : ℝ) ≤ 8 * K * (inst.m : ℝ) ^ (1 - a) := by
    have h1 : ((2 ^ hU : ℕ) : ℝ) ≤ 2 * (U_tgt : ℝ) := by exact_mod_cast pow_clog_two_le hUtgt_ge2
    have hpow1 : (1 : ℝ) ≤ (inst.m : ℝ) ^ (1 - a) := Real.one_le_rpow hm_ge1 (by linarith)
    have hUt_le : (U_tgt : ℝ) ≤ 4 * K * (inst.m : ℝ) ^ (1 - a) := by
      rcases max_cases 2 Δold with ⟨heq, _⟩ | ⟨heq, _⟩
      · dsimp only [U_tgt]; rw [heq]; push_cast; nlinarith only [hK1, hpow1]
      · dsimp only [U_tgt]; rw [heq]; nlinarith only [hU_le_real, hK_pos, hpow1]
    linarith
  have hbuck_sz_le : ((Fintype.card V_old / 2 ^ hB + 1 : ℕ) : ℝ) ≤ 9 * (inst.m : ℝ) ^ (a / 2) := by
    have hdiv_le : ((Fintype.card V_old / 2 ^ hB : ℕ) : ℝ) ≤ (Fintype.card V_old : ℝ) / ((2 ^ hB : ℕ) : ℝ) :=
      Nat.cast_div_le
    have hVcast : (Fintype.card V_old : ℝ) ≤ 4 * (inst.m : ℝ) := by exact_mod_cast hVold_le
    have h2pos : (0 : ℝ) < (1 : ℝ) / 2 * (inst.m : ℝ) ^ (1 - a / 2) := by positivity
    have hquot : (Fintype.card V_old : ℝ) / ((2 ^ hB : ℕ) : ℝ) ≤ 8 * (inst.m : ℝ) ^ (a / 2) := by
      calc (Fintype.card V_old : ℝ) / ((2 ^ hB : ℕ) : ℝ)
          ≤ (4 * (inst.m : ℝ)) / ((1 : ℝ) / 2 * (inst.m : ℝ) ^ (1 - a / 2)) :=
            div_le_div₀ (by positivity) hVcast h2pos h2hB_ge
        _ = 8 * ((inst.m : ℝ) * ((inst.m : ℝ) ^ (1 - a / 2))⁻¹) := by field_simp; ring
        _ = 8 * (inst.m : ℝ) ^ (a / 2) := by
            congr 1
            rw [← Real.rpow_neg hm_rpos.le]
            conv_lhs => lhs; rw [← Real.rpow_one (inst.m : ℝ)]
            rw [← Real.rpow_add hm_rpos]; congr 1; ring
    have hge1 : (1 : ℝ) ≤ (inst.m : ℝ) ^ (a / 2) := Real.one_le_rpow hm_ge1 ha2.le
    push_cast; linarith
  let R_tgt : ℕ := max 2 ((Fintype.card V_old / 2 ^ hB + 1) * Δold)
  let hR : ℕ := Nat.clog 2 R_tgt
  have hRtgt_ge2 : 2 ≤ R_tgt := le_max_left 2 _
  have hhR : 1 ≤ hR := by
    have h1 := Nat.le_pow_clog (b := 2) (by norm_num) R_tgt
    by_contra h0; have hz : Nat.clog 2 R_tgt = 0 := by dsimp only [hR] at h0; omega
    rw [hz] at h1; omega
  have hΔR : (Fintype.card V_old / 2 ^ hB + 1) * Δold ≤ 2 ^ hR :=
    (le_max_right 2 _).trans (Nat.le_pow_clog (b := 2) (by norm_num) R_tgt)
  have hRtgt_le : (R_tgt : ℝ) ≤ 20 * K * (inst.m : ℝ) ^ (1 - a / 2) := by
    have hprod : (((Fintype.card V_old / 2 ^ hB + 1) * Δold : ℕ) : ℝ) ≤
        18 * K * (inst.m : ℝ) ^ (1 - a / 2) := by
      have hpow : (inst.m : ℝ) ^ (a / 2) * (inst.m : ℝ) ^ (1 - a) = (inst.m : ℝ) ^ (1 - a / 2) := by
        rw [← Real.rpow_add hm_rpos]; congr 1; ring
      push_cast
      calc ((Fintype.card V_old / 2 ^ hB : ℕ) + 1 : ℝ) * (Δold : ℝ)
          ≤ (9 * (inst.m : ℝ) ^ (a / 2)) * (2 * K * (inst.m : ℝ) ^ (1 - a)) :=
            mul_le_mul (by push_cast at hbuck_sz_le; exact hbuck_sz_le) hU_le_real (Nat.cast_nonneg _) (by positivity)
        _ = 18 * K * ((inst.m : ℝ) ^ (a / 2) * (inst.m : ℝ) ^ (1 - a)) := by ring
        _ = 18 * K * (inst.m : ℝ) ^ (1 - a / 2) := by rw [hpow]
    have hpow1 : (1 : ℝ) ≤ (inst.m : ℝ) ^ (1 - a / 2) := Real.one_le_rpow hm_ge1 h1a2.le
    rcases max_cases 2 ((Fintype.card V_old / 2 ^ hB + 1) * Δold) with ⟨heq, _⟩ | ⟨heq, _⟩
    · dsimp only [R_tgt]; rw [heq]; push_cast; nlinarith only [hK1, hpow1]
    · dsimp only [R_tgt]; rw [heq]; nlinarith only [hprod, hK_pos, hpow1]
  have h2hR_le : ((2 ^ hR : ℕ) : ℝ) ≤ 40 * K * (inst.m : ℝ) ^ (1 - a / 2) := by
    have h1 : ((2 ^ hR : ℕ) : ℝ) ≤ 2 * (R_tgt : ℝ) := by exact_mod_cast pow_clog_two_le hRtgt_ge2
    linarith
  -- Bound `hB, hU, hR ≤ m ^ (a / 16)`
  have hhB_le : (hB : ℝ) ≤ (inst.m : ℝ) ^ (a / 16) := by
    refine hlog_bound B_tgt hBtgt_ge2 ?_
    have h1 : (inst.m : ℝ) ^ (1 - a / 2) ≤ (inst.m : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hm_ge1 (show 1 - a / 2 ≤ 1 by linarith)
    have h2 : (B_tgt : ℝ) ≤ (inst.m : ℝ) ^ (1 - a / 2) := by
      have h4 : (4 : ℝ) ≤ (inst.m : ℝ) ^ (1 - a / 2) := hm_b1 inst.m hm_b1'
      have hfl : (⌊(inst.m : ℝ) ^ (1 - a / 2)⌋₊ : ℝ) ≤ (inst.m : ℝ) ^ (1 - a / 2) := Nat.floor_le (by positivity)
      rcases max_cases 2 ⌊(inst.m : ℝ) ^ (1 - a / 2)⌋₊ with ⟨heq, _⟩ | ⟨heq, _⟩
      · dsimp only [B_tgt]; rw [heq]; push_cast; linarith
      · dsimp only [B_tgt]; rw [heq]; exact hfl
    nlinarith only [h1, h2, hK1, hm_rpos]
  have hhU_le : (hU : ℝ) ≤ (inst.m : ℝ) ^ (a / 16) := by
    refine hlog_bound U_tgt hUtgt_ge2 ?_
    have h1 : (inst.m : ℝ) ^ (1 - a) ≤ (inst.m : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hm_ge1 (show 1 - a ≤ 1 by linarith)
    have hpow1 : (1 : ℝ) ≤ (inst.m : ℝ) ^ (1 - a) := Real.one_le_rpow hm_ge1 (by linarith)
    rcases max_cases 2 Δold with ⟨heq, _⟩ | ⟨heq, _⟩
    · dsimp only [U_tgt]; rw [heq]; push_cast; nlinarith only [hK1, hm_ge1]
    · dsimp only [U_tgt]; rw [heq]; nlinarith only [hU_le_real, h1, hK_pos]
  have hhR_le : (hR : ℝ) ≤ (inst.m : ℝ) ^ (a / 16) := by
    refine hlog_bound R_tgt hRtgt_ge2 ?_
    have h1 : (inst.m : ℝ) ^ (1 - a / 2) ≤ (inst.m : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hm_ge1 (show 1 - a / 2 ≤ 1 by linarith)
    nlinarith only [hRtgt_le, h1, hK_pos]
  -- Step 3: Build circuit network via Lemma 5.3 (`build_circuit_network`)
  obtain ⟨net, hVnew_card, hEaux_le, hdeg_old, hdeg_new⟩ :=
    build_circuit_network tailOld headOld (fun e => liftTail_ne_liftHead e.1)
      hB hR hU hhB hhR hhU Δold hΔout hΔin hΔU hΔR
  -- Inject `net.V_new ↪ Fin inst.Q₀`
  have hVnew_le_Q : Fintype.card net.V_new ≤ inst.Q₀ := by
    have hQ_ge : (1 : ℝ) / 5 * (inst.m : ℝ) ≤ (inst.Q₀ : ℝ) := Instance.Q₀_ge inst hm_pos
    have h1 : (Fintype.card net.V_new : ℝ) ≤ 400 * K * (inst.m : ℝ) ^ (1 - a / 2) := by
      have hpow_pos : (0 : ℝ) < (inst.m : ℝ) ^ (1 - a / 2) := Real.rpow_pos_of_pos hm_rpos (1 - a / 2)
      have hcast : (Fintype.card net.V_new : ℝ) = ((2 ^ hB : ℕ) : ℝ) + 6 * ((2 ^ hR : ℕ) : ℝ) := by
        rw [hVnew_card]; simp
      rw [hcast]; nlinarith only [h2hB_le, h2hR_le, hK1, hpow_pos]
    have h2 : 5 * (400 * K) ≤ (inst.m : ℝ) ^ (a / 2) := hm_vnew inst.m hm_vnew'
    have hpow : (inst.m : ℝ) ^ (a / 2) * (inst.m : ℝ) ^ (1 - a / 2) = (inst.m : ℝ) := by
      rw [← Real.rpow_add hm_rpos]; norm_num
    have h3 : (Fintype.card net.V_new : ℝ) ≤ (1 : ℝ) / 5 * (inst.m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hm_rpos.le (1 - a / 2))
      rw [hpow] at hmul; linarith
    exact_mod_cast h3.trans hQ_ge
  let ι_new : net.V_new ↪ Fin inst.Q₀ :=
    (Fintype.equivFin net.V_new).toEmbedding.trans (Fin.castLEEmb hVnew_le_Q)
  -- Step 4: Set `M_free = ⌊m^(1 - a/8)⌋₊` and `Δ_presc`
  let M_free : ℕ := ⌊(inst.m : ℝ) ^ (1 - a / 8)⌋₊
  have hM_ge : (1 : ℝ) / 2 * (inst.m : ℝ) ^ (1 - a / 8) ≤ (M_free : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((inst.m : ℝ) ^ (1 - a / 8))
    have h4 : (4 : ℝ) ≤ (inst.m : ℝ) ^ (1 - a / 8) := hm_m1 inst.m hm_m1'
    dsimp only [M_free]; linarith
  have hM_le : (M_free : ℝ) ≤ (inst.m : ℝ) ^ (1 - a / 8) := Nat.floor_le (by positivity)
  have hM_pos : 0 < M_free := by
    have h4 : (4 : ℝ) ≤ (inst.m : ℝ) ^ (1 - a / 8) := hm_m1 inst.m hm_m1'
    have : (1 : ℝ) < (M_free : ℝ) := by linarith
    exact_mod_cast (by linarith : (0 : ℝ) < (M_free : ℝ))
  let oldBound : ℕ := 4 * Δold + 4 * hU * 2 ^ hU
  let newBound : ℕ := 8 * 2 ^ hR + 4 * (Fintype.card V_old / 2 ^ hB + 1) * hU * 2 ^ hU +
    24 * (2 * hB * (2 + 2 * (hR + 2))) * (2 ^ hB + 2 ^ hR)
  let Δ_presc : ℕ := max (2 * oldBound) (oldBound + newBound)
  -- Verify `hpresc_row` and `hpresc_col`
  have hpresc_row : ∀ v : Fin inst.m,
      (Finset.univ.filter fun a : net.E_aux =>
        vertRole ι_new (net.tailAux a) = .rowA v ∨ vertRole ι_new (net.tailAux a) = .rowB v ∨
        vertRole ι_new (net.headAux a) = .rowA v ∨ vertRole ι_new (net.headAux a) = .rowB v).card ≤ Δ_presc := by
    intro v
    have hsub : (Finset.univ.filter fun a : net.E_aux =>
        vertRole ι_new (net.tailAux a) = .rowA v ∨ vertRole ι_new (net.tailAux a) = .rowB v ∨
        vertRole ι_new (net.headAux a) = .rowA v ∨ vertRole ι_new (net.headAux a) = .rowB v) ⊆
        (Finset.univ.filter fun a : net.E_aux => net.tailAux a = .inl (.rowA v)) ∪
        (Finset.univ.filter fun a : net.E_aux => net.headAux a = .inl (.rowA v)) ∪
        (Finset.univ.filter fun a : net.E_aux => net.tailAux a = .inl (.rowB v)) ∪
        (Finset.univ.filter fun a : net.E_aux => net.headAux a = .inl (.rowB v)) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ha ⊢
      have hA : ∀ x : V_old ⊕ net.V_new, vertRole ι_new x = .rowA v → x = .inl (.rowA v) := by
        rintro (u | x) hx
        · cases u <;> simp [vertRole] at hx ⊢; rw [hx]
        · simp [vertRole] at hx
      have hB : ∀ x : V_old ⊕ net.V_new, vertRole ι_new x = .rowB v → x = .inl (.rowB v) := by
        rintro (u | x) hx
        · cases u <;> simp [vertRole] at hx ⊢; rw [hx]
        · simp [vertRole] at hx
      rcases ha with h1 | h2 | h3 | h4
      · left; left; left; exact hA _ h1
      · left; right; exact hB _ h2
      · left; left; right; exact hA _ h3
      · right; exact hB _ h4
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      (((Finset.univ.filter fun a : net.E_aux => net.tailAux a = .inl (.rowA v)) ∪
        (Finset.univ.filter fun a : net.E_aux => net.headAux a = .inl (.rowA v))) ∪
       (Finset.univ.filter fun a : net.E_aux => net.tailAux a = .inl (.rowB v)))
      (Finset.univ.filter fun a : net.E_aux => net.headAux a = .inl (.rowB v))
    have h3 := Finset.card_union_le
      ((Finset.univ.filter fun a : net.E_aux => net.tailAux a = .inl (.rowA v)) ∪
       (Finset.univ.filter fun a : net.E_aux => net.headAux a = .inl (.rowA v)))
      (Finset.univ.filter fun a : net.E_aux => net.tailAux a = .inl (.rowB v))
    have h4 := Finset.card_union_le
      (Finset.univ.filter fun a : net.E_aux => net.tailAux a = .inl (.rowA v))
      (Finset.univ.filter fun a : net.E_aux => net.headAux a = .inl (.rowA v))
    have hoA : (Finset.univ.filter fun a : net.E_aux => net.tailAux a = .inl (.rowA v)).card +
        (Finset.univ.filter fun a : net.E_aux => net.headAux a = .inl (.rowA v)).card ≤ oldBound := by
      convert hdeg_old (.rowA v)
    have hoB : (Finset.univ.filter fun a : net.E_aux => net.tailAux a = .inl (.rowB v)).card +
        (Finset.univ.filter fun a : net.E_aux => net.headAux a = .inl (.rowB v)).card ≤ oldBound := by
      convert hdeg_old (.rowB v)
    have hle_max : 2 * oldBound ≤ Δ_presc := le_max_left _ _
    omega
  have hpresc_col : ∀ c : Fin inst.Q₀,
      (Finset.univ.filter fun a : net.E_aux => vertRole ι_new (net.tailAux a) = .col c).card +
      (Finset.univ.filter fun a : net.E_aux => vertRole ι_new (net.headAux a) = .col c).card ≤ Δ_presc := by
    intro c
    have hchar : ∀ x : V_old ⊕ net.V_new, vertRole ι_new x = .col c ↔
        x = .inl (.col c) ∨ ∃ y : net.V_new, x = .inr y ∧ ι_new y = c := by
      rintro (u | y)
      · cases u <;> simp [vertRole]
        exact ⟨fun h => congrArg FormalOldVert.col h, fun h => by injection h⟩
      · simp [vertRole]
    have hoC : (Finset.univ.filter fun a : net.E_aux => net.tailAux a = .inl (.col c)).card +
        (Finset.univ.filter fun a : net.E_aux => net.headAux a = .inl (.col c)).card ≤ oldBound := by
      convert hdeg_old (.col c)
    by_cases hex : ∃ y : net.V_new, ι_new y = c
    · obtain ⟨y₀, hy₀⟩ := hex
      have huniq : ∀ y : net.V_new, ι_new y = c → y = y₀ := fun y hy => ι_new.injective (hy.trans hy₀.symm)
      have ht_sub : (Finset.univ.filter fun a : net.E_aux => vertRole ι_new (net.tailAux a) = .col c) ⊆
          (Finset.univ.filter fun a : net.E_aux => net.tailAux a = .inl (.col c)) ∪
          (Finset.univ.filter fun a : net.E_aux => net.tailAux a = .inr y₀) := by
        intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hchar] at ha ⊢
        rcases ha with h1 | ⟨y, hy1, hy2⟩
        · left; exact h1
        · right; exact hy1.trans (congrArg Sum.inr (huniq y hy2))
      have hh_sub : (Finset.univ.filter fun a : net.E_aux => vertRole ι_new (net.headAux a) = .col c) ⊆
          (Finset.univ.filter fun a : net.E_aux => net.headAux a = .inl (.col c)) ∪
          (Finset.univ.filter fun a : net.E_aux => net.headAux a = .inr y₀) := by
        intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hchar] at ha ⊢
        rcases ha with h1 | ⟨y, hy1, hy2⟩
        · left; exact h1
        · right; exact hy1.trans (congrArg Sum.inr (huniq y hy2))
      have hnY : (Finset.univ.filter fun a : net.E_aux => net.tailAux a = .inr y₀).card +
          (Finset.univ.filter fun a : net.E_aux => net.headAux a = .inr y₀).card ≤ newBound := by
        convert hdeg_new y₀
      have h1 := (Finset.card_le_card ht_sub).trans (Finset.card_union_le _ _)
      have h2 := (Finset.card_le_card hh_sub).trans (Finset.card_union_le _ _)
      have hle_max : oldBound + newBound ≤ Δ_presc := le_max_right _ _
      omega
    · have ht_sub : (Finset.univ.filter fun a : net.E_aux => vertRole ι_new (net.tailAux a) = .col c) ⊆
          Finset.univ.filter fun a : net.E_aux => net.tailAux a = .inl (.col c) := by
        intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hchar] at ha ⊢
        rcases ha with h1 | ⟨y, _, hy2⟩ <;> [exact h1; exact absurd ⟨y, hy2⟩ hex]
      have hh_sub : (Finset.univ.filter fun a : net.E_aux => vertRole ι_new (net.headAux a) = .col c) ⊆
          Finset.univ.filter fun a : net.E_aux => net.headAux a = .inl (.col c) := by
        intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hchar] at ha ⊢
        rcases ha with h1 | ⟨y, _, hy2⟩ <;> [exact h1; exact absurd ⟨y, hy2⟩ hex]
      have h1 := Finset.card_le_card ht_sub
      have h2 := Finset.card_le_card hh_sub
      have hle_max : oldBound + newBound ≤ Δ_presc := le_max_right _ _
      omega
  -- Step 5: Quantitative power bounds on `Δ_presc`, `|E_aux|`, and `|E_aux| / M_free`
  have hlog_prod : (2 * (hB : ℝ) * (2 + 2 * ((hR : ℝ) + 2))) ≤ 16 * (inst.m : ℝ) ^ (a / 8) := by
    have hB1 : (1 : ℝ) ≤ (hB : ℝ) := by exact_mod_cast hhB
    have hR1 : (1 : ℝ) ≤ (hR : ℝ) := by exact_mod_cast hhR
    have hpow : (inst.m : ℝ) ^ (a / 16) * (inst.m : ℝ) ^ (a / 16) = (inst.m : ℝ) ^ (a / 8) := by
      rw [← Real.rpow_add hm_rpos]; congr 1; ring
    have h1 : 2 + 2 * ((hR : ℝ) + 2) ≤ 8 * (hR : ℝ) := by linarith
    have h2 : 2 * (hB : ℝ) * (2 + 2 * ((hR : ℝ) + 2)) ≤ 16 * ((hB : ℝ) * (hR : ℝ)) := by
      nlinarith only [h1, hB1]
    have h3 : (hB : ℝ) * (hR : ℝ) ≤ (inst.m : ℝ) ^ (a / 16) * (inst.m : ℝ) ^ (a / 16) :=
      mul_le_mul hhB_le hhR_le (by positivity) (by positivity)
    rw [hpow] at h3; linarith
  have hΔpresc_le : (Δ_presc : ℝ) ≤ 20000 * K * (inst.m : ℝ) ^ (1 - 3 * a / 8) := by
    have hpow_1a_a16 : (inst.m : ℝ) ^ (a / 16) * (inst.m : ℝ) ^ (1 - a) ≤ (inst.m : ℝ) ^ (1 - 3 * a / 8) := by
      rw [← Real.rpow_add hm_rpos]
      exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
    have hpow_1a : (inst.m : ℝ) ^ (1 - a) ≤ (inst.m : ℝ) ^ (1 - 3 * a / 8) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
    have hpow_1a2 : (inst.m : ℝ) ^ (1 - a / 2) ≤ (inst.m : ℝ) ^ (1 - 3 * a / 8) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
    have hpow_a2_a16_1a : (inst.m : ℝ) ^ (a / 2) * (inst.m : ℝ) ^ (a / 16) * (inst.m : ℝ) ^ (1 - a) ≤
        (inst.m : ℝ) ^ (1 - 3 * a / 8) := by
      rw [← Real.rpow_add hm_rpos, ← Real.rpow_add hm_rpos]
      exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
    have hpow_a8_1a2 : (inst.m : ℝ) ^ (a / 8) * (inst.m : ℝ) ^ (1 - a / 2) = (inst.m : ℝ) ^ (1 - 3 * a / 8) := by
      rw [← Real.rpow_add hm_rpos]; congr 1; ring
    have hold_r : (oldBound : ℝ) ≤ 40 * K * (inst.m : ℝ) ^ (1 - 3 * a / 8) := by
      have hcast_old : (oldBound : ℝ) = 4 * (Δold : ℝ) + 4 * (hU : ℝ) * ((2 ^ hU : ℕ) : ℝ) := by
        dsimp only [oldBound]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      rw [hcast_old]
      have h1 : (hU : ℝ) * ((2 ^ hU : ℕ) : ℝ) ≤ (inst.m : ℝ) ^ (a / 16) * (8 * K * (inst.m : ℝ) ^ (1 - a)) :=
        mul_le_mul hhU_le h2hU_le (by positivity) (by positivity)
      have h2 : (inst.m : ℝ) ^ (a / 16) * (8 * K * (inst.m : ℝ) ^ (1 - a)) ≤
          8 * K * (inst.m : ℝ) ^ (1 - 3 * a / 8) := by
        calc _ = 8 * K * ((inst.m : ℝ) ^ (a / 16) * (inst.m : ℝ) ^ (1 - a)) := by ring
          _ ≤ 8 * K * (inst.m : ℝ) ^ (1 - 3 * a / 8) := mul_le_mul_of_nonneg_left hpow_1a_a16 (by positivity)
      have h3 : 4 * (Δold : ℝ) ≤ 8 * K * (inst.m : ℝ) ^ (1 - 3 * a / 8) := by
        have := mul_le_mul_of_nonneg_left hpow_1a (show 0 ≤ 8 * K by positivity)
        linarith only [hU_le_real, this]
      have h1' : 4 * (hU : ℝ) * ((2 ^ hU : ℕ) : ℝ) = 4 * ((hU : ℝ) * ((2 ^ hU : ℕ) : ℝ)) := by ring
      linarith only [h1, h1', h2, h3]
    have hnew_r : (newBound : ℝ) ≤ 19000 * K * (inst.m : ℝ) ^ (1 - 3 * a / 8) := by
      have hcast_new : (newBound : ℝ) =
          8 * ((2 ^ hR : ℕ) : ℝ) +
          4 * ((Fintype.card V_old / 2 ^ hB : ℕ) + 1 : ℝ) * (hU : ℝ) * ((2 ^ hU : ℕ) : ℝ) +
          24 * (2 * (hB : ℝ) * (2 + 2 * ((hR : ℝ) + 2))) * (((2 ^ hB : ℕ) : ℝ) + ((2 ^ hR : ℕ) : ℝ)) := by
        dsimp only [newBound]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [hcast_new]
      have ht1 : 8 * ((2 ^ hR : ℕ) : ℝ) ≤ 320 * K * (inst.m : ℝ) ^ (1 - 3 * a / 8) := by
        have := mul_le_mul_of_nonneg_left hpow_1a2 (show 0 ≤ 320 * K by positivity); linarith
      have ht2 : 4 * ((Fintype.card V_old / 2 ^ hB : ℕ) + 1 : ℝ) * (hU : ℝ) * ((2 ^ hU : ℕ) : ℝ) ≤
          288 * K * (inst.m : ℝ) ^ (1 - 3 * a / 8) := by
        have h1 : ((Fintype.card V_old / 2 ^ hB : ℕ) + 1 : ℝ) * (hU : ℝ) ≤
            (9 * (inst.m : ℝ) ^ (a / 2)) * (inst.m : ℝ) ^ (a / 16) :=
          mul_le_mul (by push_cast at hbuck_sz_le; exact hbuck_sz_le) hhU_le (by positivity) (by positivity)
        have h2 : ((Fintype.card V_old / 2 ^ hB : ℕ) + 1 : ℝ) * (hU : ℝ) * ((2 ^ hU : ℕ) : ℝ) ≤
            ((9 * (inst.m : ℝ) ^ (a / 2)) * (inst.m : ℝ) ^ (a / 16)) * (8 * K * (inst.m : ℝ) ^ (1 - a)) :=
          mul_le_mul h1 h2hU_le (by positivity) (by positivity)
        have h3 : ((9 * (inst.m : ℝ) ^ (a / 2)) * (inst.m : ℝ) ^ (a / 16)) * (8 * K * (inst.m : ℝ) ^ (1 - a)) =
            72 * K * ((inst.m : ℝ) ^ (a / 2) * (inst.m : ℝ) ^ (a / 16) * (inst.m : ℝ) ^ (1 - a)) := by ring
        have h4 := mul_le_mul_of_nonneg_left hpow_a2_a16_1a (show 0 ≤ 72 * K by positivity)
        linarith
      have ht3 : 24 * (2 * (hB : ℝ) * (2 + 2 * ((hR : ℝ) + 2))) * (((2 ^ hB : ℕ) : ℝ) + ((2 ^ hR : ℕ) : ℝ)) ≤
          17000 * K * (inst.m : ℝ) ^ (1 - 3 * a / 8) := by
        have hsum : ((2 ^ hB : ℕ) : ℝ) + ((2 ^ hR : ℕ) : ℝ) ≤ 42 * K * (inst.m : ℝ) ^ (1 - a / 2) := by
          have hpow_pos := Real.rpow_pos_of_pos hm_rpos (1 - a / 2)
          nlinarith only [h2hB_le, h2hR_le, hK1, hpow_pos]
        have hmul := mul_le_mul hlog_prod hsum (by positivity) (by positivity)
        have heq : 16 * (inst.m : ℝ) ^ (a / 8) * (42 * K * (inst.m : ℝ) ^ (1 - a / 2)) =
            672 * K * ((inst.m : ℝ) ^ (a / 8) * (inst.m : ℝ) ^ (1 - a / 2)) := by ring
        rw [heq, hpow_a8_1a2] at hmul
        have hpow_pos := Real.rpow_pos_of_pos hm_rpos (1 - 3 * a / 8)
        nlinarith only [hmul, hK_pos, hpow_pos]
      have hX_nn : 0 ≤ K * (inst.m : ℝ) ^ (1 - 3 * a / 8) := by positivity
      linarith only [ht1, ht2, ht3, hX_nn]
    rcases max_cases (2 * oldBound) (oldBound + newBound) with ⟨heq, _⟩ | ⟨heq, _⟩
    · dsimp only [Δ_presc]; rw [heq]; push_cast; linarith
    · dsimp only [Δ_presc]; rw [heq]; push_cast; linarith
  have h12presc_le : 12 * (Δ_presc : ℝ) ≤ 48 * (inst.m : ℝ) ^ (1 - a / 8) := by
    have h1 := hm_presc inst.m hm_presc'
    have hpow : (inst.m : ℝ) ^ (a / 4) * (inst.m : ℝ) ^ (1 - 3 * a / 8) = (inst.m : ℝ) ^ (1 - a / 8) := by
      rw [← Real.rpow_add hm_rpos]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hm_rpos.le (1 - 3 * a / 8))
    rw [hpow] at hmul; linarith
  have hEaux_real : (Fintype.card net.E_aux : ℝ) ≤ 50000 * K * (inst.m : ℝ) ^ (2 - 7 * a / 8) := by
    have hcast : (Fintype.card net.E_aux : ℝ) ≤
        8 * (Fintype.card E_old : ℝ) +
        4 * (Fintype.card V_old : ℝ) * (hU : ℝ) * ((2 ^ hU : ℕ) : ℝ) +
        24 * (2 * (hB : ℝ) * (2 + 2 * ((hR : ℝ) + 2))) * ((2 ^ hB : ℕ) : ℝ) * ((2 ^ hR : ℕ) : ℝ) := by
      exact_mod_cast hEaux_le
    have hpow1 : (inst.m : ℝ) * (inst.m : ℝ) ^ (1 - a) ≤ (inst.m : ℝ) ^ (2 - 7 * a / 8) := by
      conv_lhs => lhs; rw [← Real.rpow_one (inst.m : ℝ)]
      rw [← Real.rpow_add hm_rpos]
      exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
    have hpow2 : (inst.m : ℝ) * (inst.m : ℝ) ^ (a / 16) * (inst.m : ℝ) ^ (1 - a) ≤ (inst.m : ℝ) ^ (2 - 7 * a / 8) := by
      conv_lhs => lhs; lhs; rw [← Real.rpow_one (inst.m : ℝ)]
      rw [← Real.rpow_add hm_rpos, ← Real.rpow_add hm_rpos]
      exact Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
    have hpow3 : (inst.m : ℝ) ^ (a / 8) * (inst.m : ℝ) ^ (1 - a / 2) * (inst.m : ℝ) ^ (1 - a / 2) =
        (inst.m : ℝ) ^ (2 - 7 * a / 8) := by
      rw [← Real.rpow_add hm_rpos, ← Real.rpow_add hm_rpos]; congr 1; ring
    have ht1 : 8 * (Fintype.card E_old : ℝ) ≤ 64 * K * (inst.m : ℝ) ^ (2 - 7 * a / 8) := by
      have hEo : (Fintype.card E_old : ℝ) ≤ 4 * (inst.m : ℝ) * (Δold : ℝ) := by exact_mod_cast hEold_le
      have h1 : 4 * (inst.m : ℝ) * (Δold : ℝ) ≤ 4 * (inst.m : ℝ) * (2 * K * (inst.m : ℝ) ^ (1 - a)) :=
        mul_le_mul_of_nonneg_left hU_le_real (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hpow1 (show 0 ≤ 64 * K by positivity)
      linarith
    have ht2 : 4 * (Fintype.card V_old : ℝ) * (hU : ℝ) * ((2 ^ hU : ℕ) : ℝ) ≤
        128 * K * (inst.m : ℝ) ^ (2 - 7 * a / 8) := by
      have hVo : (Fintype.card V_old : ℝ) ≤ 4 * (inst.m : ℝ) := by exact_mod_cast hVold_le
      have h1 : (Fintype.card V_old : ℝ) * (hU : ℝ) ≤ (4 * (inst.m : ℝ)) * (inst.m : ℝ) ^ (a / 16) :=
        mul_le_mul hVo hhU_le (by positivity) (by positivity)
      have h2 : (Fintype.card V_old : ℝ) * (hU : ℝ) * ((2 ^ hU : ℕ) : ℝ) ≤
          ((4 * (inst.m : ℝ)) * (inst.m : ℝ) ^ (a / 16)) * (8 * K * (inst.m : ℝ) ^ (1 - a)) :=
        mul_le_mul h1 h2hU_le (by positivity) (by positivity)
      have h3 := mul_le_mul_of_nonneg_left hpow2 (show 0 ≤ 128 * K by positivity)
      linarith
    have ht3 : 24 * (2 * (hB : ℝ) * (2 + 2 * ((hR : ℝ) + 2))) * ((2 ^ hB : ℕ) : ℝ) * ((2 ^ hR : ℕ) : ℝ) ≤
        40000 * K * (inst.m : ℝ) ^ (2 - 7 * a / 8) := by
      have h1 : (2 * (hB : ℝ) * (2 + 2 * ((hR : ℝ) + 2))) * ((2 ^ hB : ℕ) : ℝ) ≤
          (16 * (inst.m : ℝ) ^ (a / 8)) * (2 * (inst.m : ℝ) ^ (1 - a / 2)) :=
        mul_le_mul hlog_prod h2hB_le (by positivity) (by positivity)
      have h2 : (2 * (hB : ℝ) * (2 + 2 * ((hR : ℝ) + 2))) * ((2 ^ hB : ℕ) : ℝ) * ((2 ^ hR : ℕ) : ℝ) ≤
          ((16 * (inst.m : ℝ) ^ (a / 8)) * (2 * (inst.m : ℝ) ^ (1 - a / 2))) * (40 * K * (inst.m : ℝ) ^ (1 - a / 2)) :=
        mul_le_mul h1 h2hR_le (by positivity) (by positivity)
      have heq : ((16 * (inst.m : ℝ) ^ (a / 8)) * (2 * (inst.m : ℝ) ^ (1 - a / 2))) * (40 * K * (inst.m : ℝ) ^ (1 - a / 2)) =
          1280 * K * ((inst.m : ℝ) ^ (a / 8) * (inst.m : ℝ) ^ (1 - a / 2) * (inst.m : ℝ) ^ (1 - a / 2)) := by ring
      rw [heq, hpow3] at h2
      have hpow_pos := Real.rpow_pos_of_pos hm_rpos (2 - 7 * a / 8)
      nlinarith only [h2, hK_pos, hpow_pos]
    linarith
  -- Master sublinear bound: `K * m^(1 - a/8) ≤ 10^(-11) * m`
  have hsublin : K * (inst.m : ℝ) ^ (1 - a / 8) ≤ (inst.m : ℝ) / ((10 : ℝ) ^ 11) := by
    have h1 : (10 : ℝ) ^ 11 * K ≤ (inst.m : ℝ) ^ (a / 8) := hm_bud inst.m hm_bud'
    have hpow : (inst.m : ℝ) ^ (a / 8) * (inst.m : ℝ) ^ (1 - a / 8) = (inst.m : ℝ) := by
      rw [← Real.rpow_add hm_rpos]; norm_num
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hm_rpos.le (1 - a / 8))
    rw [hpow] at hmul
    rw [le_div_iff₀ (by positivity)]; linarith
  have h1a8_le : (inst.m : ℝ) ^ (1 - a / 8) ≤ (inst.m : ℝ) / ((10 : ℝ) ^ 11) := by
    have : (inst.m : ℝ) ^ (1 - a / 8) ≤ K * (inst.m : ℝ) ^ (1 - a / 8) :=
      le_mul_of_one_le_left (by positivity) hK1
    exact this.trans hsublin
  have hD_sublin : (maxAugDeg D : ℝ) ≤ (inst.m : ℝ) / ((10 : ℝ) ^ 11) := by
    have h1 : (inst.m : ℝ) ^ (1 - a) ≤ (inst.m : ℝ) ^ (1 - a / 8) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
    have h2 : (maxAugDeg D : ℝ) ≤ K * (inst.m : ℝ) ^ (1 - a / 8) :=
      hdegD.trans (mul_le_mul hKC h1 (by positivity) hK_pos.le)
    exact h2.trans hsublin
  have hratio_le : ∀ c : ℕ, (((c * Fintype.card net.E_aux) / M_free : ℕ) : ℝ) ≤
      (c : ℝ) * 100000 * ((inst.m : ℝ) / ((10 : ℝ) ^ 11)) := by
    intro c
    have h1 : (((c * Fintype.card net.E_aux) / M_free : ℕ) : ℝ) ≤
        ((c * Fintype.card net.E_aux : ℕ) : ℝ) / (M_free : ℝ) := Nat.cast_div_le
    have hnum : ((c * Fintype.card net.E_aux : ℕ) : ℝ) ≤ (c : ℝ) * (50000 * K * (inst.m : ℝ) ^ (2 - 7 * a / 8)) := by
      push_cast; exact mul_le_mul_of_nonneg_left hEaux_real (Nat.cast_nonneg c)
    have hden_pos : (0 : ℝ) < (1 : ℝ) / 2 * (inst.m : ℝ) ^ (1 - a / 8) := by positivity
    have hquot : ((c * Fintype.card net.E_aux : ℕ) : ℝ) / (M_free : ℝ) ≤
        (c : ℝ) * 100000 * K * (inst.m : ℝ) ^ (1 - 3 * a / 4) := by
      calc _ ≤ ((c : ℝ) * (50000 * K * (inst.m : ℝ) ^ (2 - 7 * a / 8))) / ((1 : ℝ) / 2 * (inst.m : ℝ) ^ (1 - a / 8)) :=
            div_le_div₀ (by positivity) hnum hden_pos hM_ge
        _ = (c : ℝ) * 100000 * K * ((inst.m : ℝ) ^ (2 - 7 * a / 8) * ((inst.m : ℝ) ^ (1 - a / 8))⁻¹) := by
            field_simp; ring
        _ = (c : ℝ) * 100000 * K * (inst.m : ℝ) ^ (1 - 3 * a / 4) := by
            congr 1; rw [← Real.rpow_neg hm_rpos.le, ← Real.rpow_add hm_rpos]; congr 1; ring
    have hpow_le : (inst.m : ℝ) ^ (1 - 3 * a / 4) ≤ (inst.m : ℝ) ^ (1 - a / 8) :=
      Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
    have hKmul : K * (inst.m : ℝ) ^ (1 - 3 * a / 4) ≤ (inst.m : ℝ) / ((10 : ℝ) ^ 11) :=
      (mul_le_mul_of_nonneg_left hpow_le hK_pos.le).trans hsublin
    have hfinal : (c : ℝ) * 100000 * (K * (inst.m : ℝ) ^ (1 - 3 * a / 4)) ≤
        (c : ℝ) * 100000 * ((inst.m : ℝ) / ((10 : ℝ) ^ 11)) :=
      mul_le_mul_of_nonneg_left hKmul (by positivity)
    linarith
  have hconst_le : (1 : ℝ) ≤ (inst.m : ℝ) / 10 := by
    have : (10 : ℝ) ≤ (inst.m : ℝ) := by exact_mod_cast hm10
    linarith
  have hconst_tiny : (1 : ℝ) ≤ (inst.m : ℝ) / 10 := hconst_le
  -- Actually `1 ≤ m^(1 - a/8) ≤ m / 10^11`!
  have h1_tiny : (1 : ℝ) ≤ (inst.m : ℝ) / ((10 : ℝ) ^ 11) :=
    (Real.one_le_rpow hm_ge1 h1a8.le).trans h1a8_le
  -- Step 6: Run Stage 6.2 (`embed_all_trails`)
  have hηm : η_p * (inst.m : ℝ) ≤ (1 : ℝ) / 200 * (inst.m : ℝ) :=
    mul_le_mul_of_nonneg_right hη_le hm_rpos.le
  have hRowBudget62 : η_p * (inst.m : ℝ) +
      (((89 + (3 * Fintype.card net.E_aux) / M_free +
         2 * (maxAugDeg D + 2 * Δ_presc + 2 * M_free) : ℕ) : ℝ)) <
      (1 : ℝ) / 5 * (inst.m : ℝ) := by
    push_cast
    have hr3 := hratio_le 3
    linarith only [hηm, hr3, hD_sublin, h12presc_le, hM_le, h1a8_le, h1_tiny, hm_rpos]
  have hColBudget62 : (((Fintype.card net.E_aux / M_free +
      (maxAugDeg D + 2 * Δ_presc + 2 * M_free) : ℕ) : ℝ)) <
      (1 : ℝ) / 5 * (inst.m : ℝ) := by
    push_cast
    have hr1 : ((Fintype.card net.E_aux / M_free : ℕ) : ℝ) ≤ 100000 * ((inst.m : ℝ) / ((10 : ℝ) ^ 11)) := by
      simpa using hratio_le 1
    linarith only [hr1, hD_sublin, h12presc_le, hM_le, h1a8_le, hm_rpos]
  obtain ⟨E⟩ := embed_all_trails inst hm_pos D hD net ι_new Δ_presc M_free hM_pos
    hpresc_row hpresc_col hRowBudget62 hColBudget62
  -- Step 7: Run Stage 6.3 (`build_all_switches`)
  have hZBudget63 : (((5 * Fintype.card net.E_aux) / M_free : ℕ) : ℝ) + 10 +
      20 * (η_p * (inst.m : ℝ) + ((maxAugDeg D + 12 * Δ_presc + 52 * M_free : ℕ) : ℝ)) <
      (1 : ℝ) / 5 * (inst.m : ℝ) := by
    push_cast
    have hr5 := hratio_le 5
    linarith only [hηm, hr5, hD_sublin, h12presc_le, hM_le, h1a8_le, h1_tiny, hm_rpos]
  have hPathBudget63 : (2 * ((((100 * Fintype.card net.E_aux) / M_free : ℕ) : ℝ) + 40 +
      2 * η_p * (inst.m : ℝ) + 2 * ((maxAugDeg D + 12 * Δ_presc + 52 * M_free + 40 : ℕ) : ℝ)) +
      3 * ((maxAugDeg D + 12 * Δ_presc + 52 * M_free + 40 : ℕ) : ℝ)) * (inst.m : ℝ) <
      (1 : ℝ) / 5 * ((inst.m : ℝ) ^ 2) := by
    have hinner : 2 * ((((100 * Fintype.card net.E_aux) / M_free : ℕ) : ℝ) + 40 +
        2 * η_p * (inst.m : ℝ) + 2 * ((maxAugDeg D + 12 * Δ_presc + 52 * M_free + 40 : ℕ) : ℝ)) +
        3 * ((maxAugDeg D + 12 * Δ_presc + 52 * M_free + 40 : ℕ) : ℝ) < (1 : ℝ) / 5 * (inst.m : ℝ) := by
      push_cast
      have hr100 := hratio_le 100
      linarith only [hηm, hr100, hD_sublin, h12presc_le, hM_le, h1a8_le, h1_tiny, hm_rpos]
    have hmul := mul_lt_mul_of_pos_right hinner hm_rpos
    linarith only [hmul]
  obtain ⟨sw, hsw_disj_DA, hsw_disj_pair, hR_deg⟩ :=
    build_all_switches hm_pos hη_pos hD E Δ_presc hM_pos hpresc_row hpresc_col hZBudget63 hPathBudget63
  -- Step 8: Package `R := auxEdges E ∪ ⋃ sw`
  let R : Finset (AugEdge inst.m inst.Q₀) :=
    auxEdges E ∪ Finset.univ.biUnion fun f : net.Circ => (sw f).edgeFinset
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · -- `R ⊆ Instance.augEdges inst`
    refine Finset.union_subset ?_ (Finset.biUnion_subset.2 fun f _ => (sw f).edgeFinset_sub_augEdges)
    exact Finset.biUnion_subset.2 fun a _ => stepEdgeFinset_subset_augEdges inst (E.hvalid a)
  · -- `Disjoint R D`
    rw [Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · unfold auxEdges
      rw [Finset.disjoint_biUnion_left]; intro a _; exact E.hdisj_D a
    · rw [Finset.disjoint_biUnion_left]; intro f _; exact (hsw_disj_DA f).mono_right Finset.subset_union_left
  · -- `(maxAugDeg R : ℝ) ≤ 100 * m^(1 - a / 8)`
    have hmax_le : maxAugDeg R ≤ 12 * Δ_presc + 52 * M_free :=
      Finset.sup_le fun u _ => hR_deg u
    have hcast : (maxAugDeg R : ℝ) ≤ 12 * (Δ_presc : ℝ) + 52 * (M_free : ℝ) := by exact_mod_cast hmax_le
    linarith
  · -- Universal absorption of every balanced `J ⊆ D`
    exact fun J hJD hbal => absorber_decomposes_union hD E sw hsw_disj_DA hsw_disj_pair J hJD hbal

end TCC4.M6
