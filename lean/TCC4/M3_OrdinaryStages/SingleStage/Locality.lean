module

public import TCC4.M3_OrdinaryStages.SingleStage.Expectations

@[expose] public section

/-!
# Single-Stage Coordinate Locality, Bipartite Variance Bound & Sampled-Graph Tails

Provides the shared geometric and probabilistic foundation consumed by `Tails.lean`
and `LLL.lean`:
1. `coordNode`, `localCoordBall`, `localNibbleBall`, and polynomial cardinality bounds.
2. `sampAdjIn V_inner ω` restricted sampled-graph adjacency, symmetry, containment, and
   ball-size bound `(Δ_s + 1)^r`.
3. `DependsOn` theorems for `nibbleColor`, `nibbleColorDel` (both on `S` and on `S \ {w}`),
   `provArrivals`, `nextI_aux`, `overflowErased`, `prefixErased`, and `nextF_ord`.
4. The `L¹ × L^∞` bipartite squared-sum lemma `sum_sq_bipartite_le`.
5. The four sampled-graph / menu-hit Chernoff tail bounds (`≤ exp(-(log q)^10)`) and
   the deterministic bound `nontiny_blocks_card_le` (`≤ (log q)^2`).
-/

namespace TCC4.M3

open scoped BigOperators
open TCC4 TCC4.SpecGate TCC4.ProbTools

noncomputable section

/-! ### 1. Bipartite `L¹ × L^∞` Squared-Sum Helper -/

/-- For any bipartite relation `R : ι → κ → Prop` with bounded right-degree `≤ M_out`,
bounded left-degree `≤ M_in`, and weights `wt u ∈ [0, 1]` summing to `≤ W`:
`∑_{i ∈ S} (∑_{u ∈ U, R i u} wt u)^2 ≤ M_out * M_in * W`. -/
lemma sum_sq_bipartite_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (U : Finset κ) (R : ι → κ → Prop) [∀ i u, Decidable (R i u)]
    (wt : κ → ℝ) (hwt0 : ∀ u ∈ U, 0 ≤ wt u) (hwt1 : ∀ u ∈ U, wt u ≤ 1)
    {M_out M_in W : ℝ}
    (hMout : ∀ i ∈ S, ((U.filter fun u => R i u).card : ℝ) ≤ M_out)
    (hMin : ∀ u ∈ U, ((S.filter fun i => R i u).card : ℝ) ≤ M_in)
    (hW : ∑ u ∈ U, wt u ≤ W) (hMout0 : 0 ≤ M_out) (hMin0 : 0 ≤ M_in) :
    ∑ i ∈ S, (∑ u ∈ U.filter (fun u => R i u), wt u) ^ 2 ≤ M_out * M_in * W := by
  have hsq : ∀ i ∈ S,
      (∑ u ∈ U.filter (fun u => R i u), wt u) ^ 2 ≤
        M_out * ∑ u ∈ U.filter (fun u => R i u), wt u := by
    intro i hi
    have hnn : 0 ≤ ∑ u ∈ U.filter (fun u => R i u), wt u :=
      Finset.sum_nonneg fun u hu => hwt0 u (Finset.mem_filter.1 hu).1
    have hle_card : ∑ u ∈ U.filter (fun u => R i u), wt u ≤
        ((U.filter fun u => R i u).card : ℝ) := by
      calc
        ∑ u ∈ U.filter (fun u => R i u), wt u ≤ ∑ _u ∈ U.filter (fun u => R i u), (1 : ℝ) :=
          Finset.sum_le_sum fun u hu => hwt1 u (Finset.mem_filter.1 hu).1
        _ = ((U.filter fun u => R i u).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hle_M : ∑ u ∈ U.filter (fun u => R i u), wt u ≤ M_out := hle_card.trans (hMout i hi)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hle_M hnn
  have hswap :
      (∑ i ∈ S, ∑ u ∈ U.filter (fun u => R i u), wt u) =
      ∑ u ∈ U, wt u * ((S.filter fun i => R i u).card : ℝ) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : R i u <;> simp [h]
  calc
    ∑ i ∈ S, (∑ u ∈ U.filter (fun u => R i u), wt u) ^ 2
        ≤ ∑ i ∈ S, M_out * ∑ u ∈ U.filter (fun u => R i u), wt u := Finset.sum_le_sum hsq
    _ = M_out * ∑ i ∈ S, ∑ u ∈ U.filter (fun u => R i u), wt u := (Finset.mul_sum _ _ _).symm
    _ = M_out * ∑ u ∈ U, wt u * ((S.filter fun i => R i u).card : ℝ) := by rw [hswap]
    _ ≤ M_out * ∑ u ∈ U, wt u * M_in := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu => ?_) hMout0
      exact mul_le_mul_of_nonneg_left (hMin u hu) (hwt0 u hu)
    _ = M_out * (M_in * ∑ u ∈ U, wt u) := by rw [← Finset.sum_mul, mul_comm (∑ u ∈ U, wt u) M_in]
    _ ≤ M_out * (M_in * W) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hMin0) hMout0
    _ = M_out * M_in * W := by ring

namespace StageCtx

variable {p : TCC4Params} (ctx : StageCtx p)

/-! ### 2. Coordinate-to-`LocalNode` Projection and Ball Cardinality Bounds -/

/-- Map each `StageCoord` (`stageDat.V ⊕ s.Head`) to its host node in `LocalNode s`. -/
def coordNode : ctx.StageCoord → LocalNode ctx.s
  | .inl u => .inl u.1.1
  | .inr (.inl w) => .inl w
  | .inr (.inr (u, _)) => .inl u.1

/-- Map a head `h : s.Head` to its host node in `LocalNode s`. -/
def headNode : ctx.s.Head → LocalNode ctx.s
  | .inl w => .inl w
  | .inr (u, _) => .inl u.1

/-- Map a site `x : s.Site` to its host node in `LocalNode s`. -/
def siteNode : ctx.s.Site → LocalNode ctx.s
  | .inl v => .inl v.1
  | .inr e => .inr e

open Classical in
/-- All `StageCoord`s whose host node lies in `RelBall (LocalAdj s) R anchor`. -/
def localCoordBall (anchor : LocalNode ctx.s) (R : ℕ) : Finset ctx.StageCoord :=
  Finset.univ.filter fun c => ctx.coordNode c ∈ RelBall (LocalAdj ctx.s) R anchor

open Classical in
/-- All Stage-`j` nibble vertices whose host node lies in `RelBall (LocalAdj s) R anchor`. -/
def localNibbleBall (anchor : LocalNode ctx.s) (R : ℕ) : Finset ctx.stageDat.V :=
  Finset.univ.filter fun v => (.inl v.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) R anchor

lemma localCoordBall_mono (anchor : LocalNode ctx.s) {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) :
    ctx.localCoordBall anchor R₁ ⊆ ctx.localCoordBall anchor R₂ := by
  classical
  intro c hc
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
    relBall_mono (LocalAdj ctx.s) h anchor (Finset.mem_filter.1 hc).2⟩

lemma localNibbleBall_mono (anchor : LocalNode ctx.s) {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) :
    ctx.localNibbleBall anchor R₁ ⊆ ctx.localNibbleBall anchor R₂ := by
  classical
  intro v hv
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
    relBall_mono (LocalAdj ctx.s) h anchor (Finset.mem_filter.1 hv).2⟩

lemma localNodeBall_card_le (anchor : LocalNode ctx.s) (R : ℕ) :
    (RelBall (LocalAdj ctx.s) R anchor).card ≤ (localMaxDeg ctx.s + 1) ^ R :=
  relBall_card_le (LocalAdj ctx.s) anchor (localMaxDeg ctx.s) R fun u _ => LocalAdj_deg_le ctx.s u

lemma localNibbleBall_card_le (anchor : LocalNode ctx.s) (R : ℕ) :
    (ctx.localNibbleBall anchor R).card ≤ (localMaxDeg ctx.s + 1) ^ R := by
  classical
  have hinj : Function.Injective (fun v : ctx.stageDat.V => (Sum.inl v.1.1 : LocalNode ctx.s)) := by
    intro v₁ v₂ h
    injection h with h1
    exact Subtype.ext (Subtype.ext h1)
  have hsub : (ctx.localNibbleBall anchor R).image (fun v : ctx.stageDat.V => (Sum.inl v.1.1 : LocalNode ctx.s)) ⊆
      RelBall (LocalAdj ctx.s) R anchor := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨v, hv, rfl⟩
    exact (Finset.mem_filter.1 hv).2
  calc
    (ctx.localNibbleBall anchor R).card
        = ((ctx.localNibbleBall anchor R).image (fun v : ctx.stageDat.V => (Sum.inl v.1.1 : LocalNode ctx.s))).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (RelBall (LocalAdj ctx.s) R anchor).card := Finset.card_le_card hsub
    _ ≤ (localMaxDeg ctx.s + 1) ^ R := ctx.localNodeBall_card_le anchor R

lemma coordNode_fiber_card_le (node : LocalNode ctx.s) :
    (Finset.univ.filter fun c : ctx.StageCoord => ctx.coordNode c = node).card ≤ ctx.s.q + 2 := by
  classical
  cases node with
  | inr e =>
    have hempty : (Finset.univ.filter fun c : ctx.StageCoord => ctx.coordNode c = .inr e) = ∅ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rcases c with u | (w | ⟨u, col⟩) <;> simp [coordNode]
    rw [hempty, Finset.card_empty]
    omega
  | inl w =>
    let S1 := Finset.univ.filter fun c : ctx.StageCoord => ∃ u : ctx.stageDat.V, c = .inl u ∧ u.1.1 = w
    let S2 := ({Sum.inr (Sum.inl w)} : Finset ctx.StageCoord)
    let S3 := Finset.univ.filter fun c : ctx.StageCoord =>
      ∃ u : {v : Fin ctx.s.N // v ∈ ctx.s.S}, ∃ col : Fin (p.mainN ctx.s.q),
        c = .inr (.inr (u, col)) ∧ u.1 = w
    have hsub : (Finset.univ.filter fun c : ctx.StageCoord => ctx.coordNode c = .inl w) ⊆
        S1 ∪ S2 ∪ S3 := by
      intro c hc
      have heq : ctx.coordNode c = .inl w := (Finset.mem_filter.1 hc).2
      rcases c with u | (w' | ⟨u, col⟩)
      · simp only [coordNode, Sum.inl.injEq] at heq
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, u, rfl, heq⟩))
      · simp only [coordNode, Sum.inl.injEq] at heq
        subst heq
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
      · simp only [coordNode, Sum.inl.injEq] at heq
        exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, u, col, rfl, heq⟩)
    have hc1 : S1.card ≤ 1 := by
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      obtain ⟨u₁, rfl, h1⟩ := (Finset.mem_filter.1 ha).2
      obtain ⟨u₂, rfl, h2⟩ := (Finset.mem_filter.1 hb).2
      have hu : u₁ = u₂ := Subtype.ext (Subtype.ext (h1.trans h2.symm))
      rw [hu]
    have hc2 : S2.card = 1 := Finset.card_singleton _
    have hc3 : S3.card ≤ ctx.s.q := by
      by_cases hwS : w ∈ ctx.s.S
      · have hsub3 : S3 ⊆ (Finset.univ : Finset (Fin (p.mainN ctx.s.q))).image
            (fun col => Sum.inr (Sum.inr (⟨w, hwS⟩, col))) := by
          intro c hc
          obtain ⟨u, col, rfl, huw⟩ := (Finset.mem_filter.1 hc).2
          have hu_eq : u = ⟨w, hwS⟩ := Subtype.ext huw
          rw [hu_eq]
          exact Finset.mem_image.2 ⟨col, Finset.mem_univ _, rfl⟩
        calc
          S3.card ≤ ((Finset.univ : Finset (Fin (p.mainN ctx.s.q))).image _).card :=
            Finset.card_le_card hsub3
          _ ≤ (Finset.univ : Finset (Fin (p.mainN ctx.s.q))).card := Finset.card_image_le
          _ = p.mainN ctx.s.q := Fintype.card_fin _
          _ ≤ ctx.s.q := Nat.sub_le _ _
      · have hempty3 : S3 = ∅ := by
          ext c; simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨u, _, _, huw⟩
          exact hwS (huw ▸ u.2)
        rw [hempty3, Finset.card_empty]
        exact Nat.zero_le _
    calc
      (Finset.univ.filter fun c : ctx.StageCoord => ctx.coordNode c = .inl w).card
          ≤ (S1 ∪ S2 ∪ S3).card := Finset.card_le_card hsub
      _ ≤ (S1 ∪ S2).card + S3.card := Finset.card_union_le _ _
      _ ≤ S1.card + S2.card + S3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ ctx.s.q + 2 := by omega

lemma localCoordBall_card_le (anchor : LocalNode ctx.s) (R : ℕ) :
    (ctx.localCoordBall anchor R).card ≤ (ctx.s.q + 2) * (localMaxDeg ctx.s + 1) ^ R := by
  classical
  have hsub : ctx.localCoordBall anchor R ⊆
      (RelBall (LocalAdj ctx.s) R anchor).biUnion fun node =>
        Finset.univ.filter fun c : ctx.StageCoord => ctx.coordNode c = node := by
    intro c hc
    exact Finset.mem_biUnion.2 ⟨ctx.coordNode c, (Finset.mem_filter.1 hc).2,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  calc
    (ctx.localCoordBall anchor R).card
        ≤ ∑ node ∈ RelBall (LocalAdj ctx.s) R anchor,
            (Finset.univ.filter fun c : ctx.StageCoord => ctx.coordNode c = node).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _node ∈ RelBall (LocalAdj ctx.s) R anchor, (ctx.s.q + 2) :=
      Finset.sum_le_sum fun node _ => ctx.coordNode_fiber_card_le node
    _ = (RelBall (LocalAdj ctx.s) R anchor).card * (ctx.s.q + 2) := by
      rw [Finset.sum_const, smul_eq_mul]
    _ = (ctx.s.q + 2) * (RelBall (LocalAdj ctx.s) R anchor).card := mul_comm _ _
    _ ≤ (ctx.s.q + 2) * (localMaxDeg ctx.s + 1) ^ R :=
      Nat.mul_le_mul_left _ (ctx.localNodeBall_card_le anchor R)

/-! ### 3. Graph Reachability Bridges (`G₀ → LocalAdj`, `targetHead`, `blockWeight`, `sampAdjIn`) -/

lemma relBall_G0_to_LocalAdj (r : ℕ) {u v : ctx.stageDat.V}
    (hv : v ∈ RelBall ctx.stageDat.G₀.Adj r u) :
    (.inl v.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) r (.inl u.1.1) := by
  induction r generalizing v with
  | zero =>
    have heq : v = u := Finset.mem_singleton.1 hv
    subst heq; exact mem_relBall_self _ 0 _
  | succ k ih =>
    classical
    unfold RelBall at hv
    rcases Finset.mem_union.1 hv with h1 | h2
    · exact relBall_mono (LocalAdj ctx.s) (Nat.le_succ k) _ (ih h1)
    · rcases Finset.mem_biUnion.1 h2 with ⟨x, hx, hxv⟩
      have hadj : ctx.s.H.Adj (.inl x.1) (.inl v.1) := (Finset.mem_filter.1 hxv).2
      have hloc : LocalAdj ctx.s (.inl x.1.1) (.inl v.1.1) :=
        Or.inr (Or.inl ⟨x.1.2, v.1.2, hadj⟩)
      exact relBall_step (ih hx) hloc

lemma targetHead_dist_le_one (u : {v : Fin ctx.s.N // v ∈ ctx.s.S}) (c : Fin (p.mainN ctx.s.q)) :
    ctx.headNode (ctx.s.targetHead u c) ∈ RelBall (LocalAdj ctx.s) 1 (.inl u.1) := by
  cases htar : ctx.s.targetHead u c with
  | inl w =>
    have hadj : ctx.s.G.Adj u.1 w := targetHead_adj_of_inl ctx.s htar
    exact relBall_step (R := LocalAdj ctx.s) (mem_relBall_self (LocalAdj ctx.s) 0 (Sum.inl u.1)) (Or.inl hadj)
  | inr vc =>
    unfold SiteSetup.targetHead at htar
    cases hrh : ctx.s.realHead u.1 (Fin.castLE (Nat.sub_le ctx.s.q _) c) with
    | some w => rw [hrh] at htar; simp at htar
    | none =>
      rw [hrh] at htar
      injection htar with hvc
      subst hvc
      exact mem_relBall_self (LocalAdj ctx.s) 1 (Sum.inl u.1)

lemma blockWeight_pos_dist_le_two {i : Fin ctx.s.numBlocks} {rep : Fin ctx.s.N}
    (hrep : rep ∈ ctx.s.blockVerts i) {u : {v : Fin ctx.s.N // v ∈ ctx.s.S}}
    (hpos : 0 < ctx.s.blockWeight i (.inl u)) :
    (.inl u.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 2 (.inl rep) := by
  obtain ⟨u₀, hu₀, w, hw, hadj⟩ := ctx.s.hweight_support i (.inl u) hpos
  have hu_eq : u₀ = u.1 := Finset.mem_singleton.1 hu₀
  subst hu_eq
  have hw_step : (.inl w : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 1 (.inl rep) := by
    have hloc : LocalAdj ctx.s (Sum.inl rep) (Sum.inl w) :=
      Or.inr (Or.inr ⟨i, hrep, hw⟩)
    exact relBall_step (R := LocalAdj ctx.s) (mem_relBall_self (LocalAdj ctx.s) 0 (Sum.inl rep)) hloc
  have hloc2 : LocalAdj ctx.s (Sum.inl w) (Sum.inl u.1) := Or.inl hadj.symm
  exact relBall_step (R := LocalAdj ctx.s) hw_step hloc2

lemma blockWeight_pos_pair_dist_le_three {i : Fin ctx.s.numBlocks}
    {u v : {x : Fin ctx.s.N // x ∈ ctx.s.S}}
    (hu : 0 < ctx.s.blockWeight i (.inl u)) (hv : 0 < ctx.s.blockWeight i (.inl v)) :
    (.inl v.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 3 (.inl u.1) := by
  obtain ⟨u₀, hu₀, w₁, hw₁, hadj₁⟩ := ctx.s.hweight_support i (.inl u) hu
  have hu_eq : u₀ = u.1 := Finset.mem_singleton.1 hu₀
  subst hu_eq
  have h1 : (Sum.inl w₁ : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 1 (Sum.inl u.1) :=
    relBall_step (R := LocalAdj ctx.s) (mem_relBall_self (LocalAdj ctx.s) 0 (Sum.inl u.1)) (Or.inl hadj₁)
  have h2 : (Sum.inl v.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 2 (Sum.inl w₁) :=
    ctx.blockWeight_pos_dist_le_two hw₁ hv
  have h3 := relBall_trans (R := LocalAdj ctx.s) h1 h2
  exact relBall_mono (LocalAdj ctx.s) (by omega) _ h3

/-- Restricted sampled-graph adjacency inside `V_inner ⊆ stageDat.V`. -/
def sampAdjIn (V_inner : Finset ctx.stageDat.V)
    (ω : ∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) (a b : ctx.stageDat.V) : Prop :=
  a ∈ V_inner ∧ b ∈ V_inner ∧ ctx.stageDat.sampAdj ω a b

lemma sampAdjIn_symm (V_inner : Finset ctx.stageDat.V)
    (ω : ∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) (a b : ctx.stageDat.V)
    (h : ctx.sampAdjIn V_inner ω a b) : ctx.sampAdjIn V_inner ω b a :=
  ⟨h.2.1, h.1, ctx.stageDat.sampAdj_symm ω a b h.2.2⟩

lemma relBall_sampAdj_to_G0 (ω : ∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) (r : ℕ)
    {a b : ctx.stageDat.V} (hb : b ∈ RelBall (ctx.stageDat.sampAdj ω) r a) :
    b ∈ RelBall ctx.stageDat.G₀.Adj r a := by
  induction r generalizing b with
  | zero => exact hb
  | succ k ih =>
    classical
    unfold RelBall at hb
    rcases Finset.mem_union.1 hb with h1 | h2
    · exact relBall_mono ctx.stageDat.G₀.Adj (Nat.le_succ k) a (ih h1)
    · rcases Finset.mem_biUnion.1 h2 with ⟨x, hx, hxb⟩
      exact relBall_step (ih hx) (Finset.mem_filter.1 hxb).2.1

lemma relBall_sampAdj_to_sampAdjIn (V_inner : Finset ctx.stageDat.V)
    (ω : ∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) {a : ctx.stageDat.V}
    (r : ℕ) (hcont : RelBall ctx.stageDat.G₀.Adj r a ⊆ V_inner)
    {b : ctx.stageDat.V} (hb : b ∈ RelBall (ctx.stageDat.sampAdj ω) r a) :
    b ∈ RelBall (ctx.sampAdjIn V_inner ω) r a := by
  induction r generalizing b with
  | zero => exact hb
  | succ k ih =>
    classical
    unfold RelBall at hb
    have hcont_k : RelBall ctx.stageDat.G₀.Adj k a ⊆ V_inner :=
      (relBall_mono ctx.stageDat.G₀.Adj (Nat.le_succ k) a).trans hcont
    rcases Finset.mem_union.1 hb with h1 | h2
    · exact relBall_mono (ctx.sampAdjIn V_inner ω) (Nat.le_succ k) a (ih hcont_k h1)
    · rcases Finset.mem_biUnion.1 h2 with ⟨x, hx, hxb⟩
      have hsamp : ctx.stageDat.sampAdj ω x b := (Finset.mem_filter.1 hxb).2
      have hxG : x ∈ RelBall ctx.stageDat.G₀.Adj k a := ctx.relBall_sampAdj_to_G0 ω k hx
      have hbG : b ∈ RelBall ctx.stageDat.G₀.Adj (k + 1) a := relBall_step hxG hsamp.1
      exact relBall_step (ih hcont_k hx) ⟨hcont_k hxG, hcont hbG, hsamp⟩

open Classical in
lemma sampAdjIn_ball_card_le (V_inner : Finset ctx.stageDat.V)
    (ω : ∀ u : ctx.stageDat.V, ctx.stageDat.VInput u) (Δ : ℕ)
    (hdeg : ∀ v ∈ V_inner, (Finset.univ.filter fun u : ctx.stageDat.V => ctx.stageDat.sampAdj ω v u).card ≤ Δ)
    (w : ctx.stageDat.V) (r : ℕ) :
    (RelBall (ctx.sampAdjIn V_inner ω) r w).card ≤ (Δ + 1) ^ r := by
  classical
  refine relBall_card_le (ctx.sampAdjIn V_inner ω) w Δ r fun u _ => ?_
  by_cases hu : u ∈ V_inner
  · have hsub : (Finset.univ.filter fun v : ctx.stageDat.V => ctx.sampAdjIn V_inner ω u v) ⊆
        Finset.univ.filter fun v : ctx.stageDat.V => ctx.stageDat.sampAdj ω u v := by
      intro v hv
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2.2.2⟩
    exact (Finset.card_le_card hsub).trans (hdeg u hu)
  · have hempty : (Finset.univ.filter fun v : ctx.stageDat.V => ctx.sampAdjIn V_inner ω u v) = ∅ := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; exact hu h.1
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-! ### 4. Coordinate `DependsOn` Theorems for Stage-`j` Transition Maps -/

/-- `nibbleColorDel w ω v` depends only on `S \ {w}` whenever `RelBall G₀ J v ⊆ S`. -/
lemma nibbleColorDel_dependsOn_erase (w v : ctx.stageDat.V) (S : Finset ctx.stageDat.V)
    (hball : RelBall ctx.stageDat.G₀.Adj (nibbleJ p) v ⊆ S)
    (ω₁ ω₂ : ∀ u : ctx.stageDat.V, ctx.stageDat.VInput u)
    (h : ∀ u ∈ S, u ≠ w → ω₁ u = ω₂ u) :
    ctx.stageDat.nibbleColorDel w ω₁ v = ctx.stageDat.nibbleColorDel w ω₂ v := by
  classical
  let ω' : ∀ u : ctx.stageDat.V, ctx.stageDat.VInput u :=
    fun u => if h : u = w then h ▸ ω₂ w else ω₁ u
  have h1 : ctx.stageDat.nibbleColorDel w ω₁ v = ctx.stageDat.nibbleColorDel w ω' v :=
    ctx.stageDat.nibbleColorDel_indep w v ω₁ ω' fun u hu => by simp [ω', hu]
  have h2 : ctx.stageDat.nibbleColorDel w ω' v = ctx.stageDat.nibbleColorDel w ω₂ v := by
    refine ctx.stageDat.nibbleColorGen_dependsOn_ball (fun u => decide (u ≠ w)) v ω' ω₂ fun u hu => ?_
    by_cases huw : u = w
    · subst huw; simp [ω']
    · simp only [ω', huw, dite_false]
      exact h u (hball hu) huw
  exact h1.trans h2

lemma nibbleColor_dependsOn_localNibbleBall (u : ctx.stageDat.V) :
    ProbTools.DependsOn (fun ω => ctx.stageDat.nibbleColor ω u)
      (ctx.localNibbleBall (.inl u.1.1) (nibbleJ p)) := by
  classical
  refine dependsOn_mono (ctx.stageDat.nibbleColorGen_dependsOn_ball (fun _ => true) u) ?_
  intro v hv
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ctx.relBall_G0_to_LocalAdj (nibbleJ p) hv⟩

lemma nibbleColor_dependsOn_localCoordBall (u : ctx.stageDat.V) :
    ProbTools.DependsOn (fun z : ctx.StageSample => ctx.stageDat.nibbleColor (ctx.nibOf z) u)
      (ctx.localCoordBall (.inl u.1.1) (nibbleJ p)) := by
  classical
  intro z₁ z₂ hz
  refine ctx.nibbleColor_dependsOn_localNibbleBall u (ctx.nibOf z₁) (ctx.nibOf z₂) fun v hv => ?_
  have hmem : (Sum.inl v : ctx.StageCoord) ∈ ctx.localCoordBall (.inl u.1.1) (nibbleJ p) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2⟩
  exact hz (.inl v) hmem

lemma provArrivals_dependsOn_localCoordBall (w : Fin ctx.s.N) :
    ProbTools.DependsOn (fun z : ctx.StageSample => ctx.provArrivals (ctx.nibOf z) w)
      (ctx.localCoordBall (.inl w) (nibbleJ p + 1)) := by
  classical
  intro z₁ z₂ hz
  unfold provArrivals
  apply congrArg Finset.card
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hadj : ctx.s.G.Adj u.1.1 w
  · have hu_step : (Sum.inl u.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 1 (Sum.inl w) :=
      relBall_step (R := LocalAdj ctx.s) (mem_relBall_self (LocalAdj ctx.s) 0 (Sum.inl w)) (Or.inl hadj.symm)
    have hcol : ctx.stageDat.nibbleColor (ctx.nibOf z₁) u = ctx.stageDat.nibbleColor (ctx.nibOf z₂) u := by
      refine ctx.nibbleColor_dependsOn_localCoordBall u z₁ z₂ fun c hc => ?_
      refine hz c (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      have htrans := relBall_trans (R := LocalAdj ctx.s) hu_step (Finset.mem_filter.1 hc).2
      exact relBall_mono (LocalAdj ctx.s) (by omega) _ htrans
    rw [hcol]
  · have hno : ∀ f : ctx.stageDat.V → Option (Fin (p.mainN ctx.s.q)),
        ¬ ∃ c, f u = some c ∧ ctx.s.targetHead u.1 c = .inl w := by
      rintro f ⟨c, _, htar⟩
      exact hadj (targetHead_adj_of_inl ctx.s htar)
    have h1 := hno (ctx.stageDat.nibbleColor (ctx.nibOf z₁))
    have h2 := hno (ctx.stageDat.nibbleColor (ctx.nibOf z₂))
    exact iff_of_false h1 h2

lemma nextI_aux_dependsOn_localCoordBall (h : ctx.s.Head) :
    ProbTools.DependsOn (fun z : ctx.StageSample => ctx.nextI_aux z h)
      (ctx.localCoordBall (ctx.headNode h) (nibbleJ p + 1)) := by
  classical
  intro z₁ z₂ hz
  unfold nextI_aux
  cases h with
  | inl w =>
    have hprov : ctx.provArrivals (ctx.nibOf z₁) w = ctx.provArrivals (ctx.nibOf z₂) w :=
      ctx.provArrivals_dependsOn_localCoordBall w z₁ z₂ hz
    have hcoin : ctx.headCoinOf z₁ (.inl w) = ctx.headCoinOf z₂ (.inl w) := by
      have hmem : (Sum.inr (.inl w) : ctx.StageCoord) ∈ ctx.localCoordBall (.inl w) (nibbleJ p + 1) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_relBall_self _ _ _⟩
      exact hz (.inr (.inl w)) hmem
    simp only [hprov, hcoin]
  | inr vc =>
    have hcoin : ctx.headCoinOf z₁ (.inr vc) = ctx.headCoinOf z₂ (.inr vc) := by
      have hmem : (Sum.inr (.inr vc) : ctx.StageCoord) ∈ ctx.localCoordBall (.inl vc.1.1) (nibbleJ p + 1) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_relBall_self _ _ _⟩
      exact hz (.inr (.inr vc)) hmem
    simp only [hcoin]

lemma overflowErased_dependsOn_localNibbleBall (u : ctx.stageDat.V) :
    EventDependsOn {ω | ctx.overflowErasedOf (ctx.stageDat.nibbleColor ω) u}
      (ctx.localNibbleBall (.inl u.1.1) (nibbleJ p + 2)) := by
  classical
  intro ω₁ ω₂ hω
  have hcol_u : ctx.stageDat.nibbleColor ω₁ u = ctx.stageDat.nibbleColor ω₂ u :=
    ctx.nibbleColor_dependsOn_localNibbleBall u ω₁ ω₂ fun v hv =>
      hω v (ctx.localNibbleBall_mono (.inl u.1.1) (by omega) hv)
  have hprov_w : ∀ w : Fin ctx.s.N, ctx.s.G.Adj u.1.1 w →
      (Finset.univ.filter fun u' : ctx.stageDat.V =>
        ∃ c' : Fin (p.mainN ctx.s.q), ctx.stageDat.nibbleColor ω₁ u' = some c' ∧
          ctx.s.targetHead u'.1 c' = .inl w).card =
      (Finset.univ.filter fun u' : ctx.stageDat.V =>
        ∃ c' : Fin (p.mainN ctx.s.q), ctx.stageDat.nibbleColor ω₂ u' = some c' ∧
          ctx.s.targetHead u'.1 c' = .inl w).card := by
    intro w hadj_uw
    congr 1; ext u'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hadj_u'w : ctx.s.G.Adj u'.1.1 w
    · have hw_step : (.inl w : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 1 (.inl u.1.1) :=
        relBall_step (R := LocalAdj ctx.s) (mem_relBall_self (LocalAdj ctx.s) 0 (Sum.inl u.1.1)) (Or.inl hadj_uw)
      have hu'_step : (.inl u'.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 2 (.inl u.1.1) :=
        relBall_step (R := LocalAdj ctx.s) hw_step (Or.inl hadj_u'w.symm)
      have hcol_u' : ctx.stageDat.nibbleColor ω₁ u' = ctx.stageDat.nibbleColor ω₂ u' := by
        refine ctx.nibbleColor_dependsOn_localNibbleBall u' ω₁ ω₂ fun v hv => ?_
        refine hω v (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        have htrans := relBall_trans hu'_step (Finset.mem_filter.1 hv).2
        rwa [Nat.add_comm] at htrans
      rw [hcol_u']
    · have hno : ∀ f : ctx.stageDat.V → Option (Fin (p.mainN ctx.s.q)),
          ¬ ∃ c', f u' = some c' ∧ ctx.s.targetHead u'.1 c' = .inl w := by
        rintro f ⟨c', _, htar⟩
        exact hadj_u'w (targetHead_adj_of_inl ctx.s htar)
      simp [hno]
  simp only [Set.mem_ofPred_eq, overflowErasedOf]
  constructor
  · rintro ⟨c, hcu, w, htar, hov⟩
    refine ⟨c, hcol_u ▸ hcu, w, htar, ?_⟩
    rwa [← hprov_w w (targetHead_adj_of_inl ctx.s htar)]
  · rintro ⟨c, hcu, w, htar, hov⟩
    refine ⟨c, hcol_u.symm ▸ hcu, w, htar, ?_⟩
    rwa [hprov_w w (targetHead_adj_of_inl ctx.s htar)]

lemma prefixErased_dependsOn_localNibbleBall (u : ctx.stageDat.V) :
    EventDependsOn {ω | ctx.prefixErasedOf (ctx.stageDat.nibbleColor ω) u}
      (ctx.localNibbleBall (.inl u.1.1) (nibbleJ p + 3)) := by
  classical
  intro ω₁ ω₂ hω
  have hlog_pos : 0 < Real.log (ctx.s.q : ℝ) := Real.log_pos (by
    have : (3 : ℝ) ≤ (ctx.s.q : ℝ) := by exact_mod_cast ctx.hlarge.hq_ge3
    linarith)
  have hcol_u : ctx.stageDat.nibbleColor ω₁ u = ctx.stageDat.nibbleColor ω₂ u :=
    ctx.nibbleColor_dependsOn_localNibbleBall u ω₁ ω₂ fun v hv =>
      hω v (ctx.localNibbleBall_mono (.inl u.1.1) (by omega) hv)
  have hpref_eq : ∀ (i : Fin ctx.s.numBlocks) (c : Fin (p.mainN ctx.s.q)),
      ctx.nontinyWeight i u.1 →
      ctx.prefSumOf (ctx.stageDat.nibbleColor ω₁) i c u =
        ctx.prefSumOf (ctx.stageDat.nibbleColor ω₂) i c u := by
    intro i c hnt_u
    have hu_pos : 0 < ctx.s.blockWeight i (.inl u.1) := lt_trans (by positivity) hnt_u.2.1
    unfold prefSumOf
    congr 1; ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hnt_v : ctx.nontinyWeight i v.1
    · have hv_pos : 0 < ctx.s.blockWeight i (.inl v.1) := lt_trans (by positivity) hnt_v.2.1
      have hv_step : (.inl v.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 3 (.inl u.1.1) :=
        ctx.blockWeight_pos_pair_dist_le_three hu_pos hv_pos
      have hcol_v : ctx.stageDat.nibbleColor ω₁ v = ctx.stageDat.nibbleColor ω₂ v := by
        refine ctx.nibbleColor_dependsOn_localNibbleBall v ω₁ ω₂ fun x hx => ?_
        refine hω x (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        have htrans := relBall_trans hv_step (Finset.mem_filter.1 hx).2
        rwa [Nat.add_comm] at htrans
      rw [hcol_v]
    · simp [hnt_v]
  simp only [Set.mem_ofPred_eq, prefixErasedOf]
  constructor
  · rintro ⟨c, hcu, i, hnt, hgt⟩
    exact ⟨c, hcol_u ▸ hcu, i, hnt, hpref_eq i c hnt ▸ hgt⟩
  · rintro ⟨c, hcu, i, hnt, hgt⟩
    exact ⟨c, hcol_u.symm ▸ hcu, i, hnt, (hpref_eq i c hnt).symm ▸ hgt⟩

lemma retainedOf_dependsOn_localNibbleBall (u : ctx.stageDat.V) :
    ProbTools.DependsOn (fun ω => ctx.retainedOf (ctx.stageDat.nibbleColor ω) u)
      (ctx.localNibbleBall (.inl u.1.1) (nibbleJ p + 3)) := by
  classical
  intro ω₁ ω₂ hω
  have hcol_u : ctx.stageDat.nibbleColor ω₁ u = ctx.stageDat.nibbleColor ω₂ u :=
    ctx.nibbleColor_dependsOn_localNibbleBall u ω₁ ω₂ fun v hv =>
      hω v (ctx.localNibbleBall_mono (.inl u.1.1) (by omega) hv)
  have hov : ctx.overflowErasedOf (ctx.stageDat.nibbleColor ω₁) u ↔
      ctx.overflowErasedOf (ctx.stageDat.nibbleColor ω₂) u :=
    ctx.overflowErased_dependsOn_localNibbleBall u ω₁ ω₂ fun v hv =>
      hω v (ctx.localNibbleBall_mono (.inl u.1.1) (by omega) hv)
  have hpr : ctx.prefixErasedOf (ctx.stageDat.nibbleColor ω₁) u ↔
      ctx.prefixErasedOf (ctx.stageDat.nibbleColor ω₂) u :=
    ctx.prefixErased_dependsOn_localNibbleBall u ω₁ ω₂ hω
  unfold retainedOf
  simp only [hov, hpr, hcol_u]

lemma nextF_ord_dependsOn_localCoordBall (u : ctx.stageDat.V) :
    ProbTools.DependsOn (fun z : ctx.StageSample => ctx.nextF_ord z u.1)
      (ctx.localCoordBall (.inl u.1.1) (nibbleJ p + 3)) := by
  classical
  intro z₁ z₂ hz
  unfold nextF_ord
  simp only [u.2, dite_true, Subtype.eta]
  refine ctx.retainedOf_dependsOn_localNibbleBall u (ctx.nibOf z₁) (ctx.nibOf z₂) fun v hv => ?_
  exact hz (.inl v) (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hv).2⟩)

/-! ### 5. Sampled-Graph & Menu-Hit Chernoff Tail Bounds (`≤ exp(-(log q)^10)`) -/

/-- Sampled-graph degree cap `Δ_s = ⌊(log q)^10⌋`. -/
def sampDelta (q : ℕ) : ℕ := Nat.floor ((Real.log (q : ℝ)) ^ 10)

open Classical in
lemma nontiny_blocks_card_le (u : {v : Fin ctx.s.N // v ∈ ctx.s.S}) :
    ((Finset.univ.filter fun i : Fin ctx.s.numBlocks => ctx.nontinyWeight i u).card : ℝ) ≤
      (Real.log (ctx.s.q : ℝ)) ^ 2 := by
  classical
  have hlog_pos : 0 < Real.log (ctx.s.q : ℝ) := Real.log_pos (by
    have : (3 : ℝ) ≤ (ctx.s.q : ℝ) := by exact_mod_cast ctx.hlarge.hq_ge3
    linarith)
  have hsq_pos : 0 < (Real.log (ctx.s.q : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
  let Iu := Finset.univ.filter fun i : Fin ctx.s.numBlocks => ctx.nontinyWeight i u
  have hsum_lo : (Iu.card : ℝ) * ((Real.log (ctx.s.q : ℝ)) ^ 2)⁻¹ ≤
      ∑ i ∈ Iu, ctx.s.blockWeight i (.inl u) := by
    calc
      (Iu.card : ℝ) * ((Real.log (ctx.s.q : ℝ)) ^ 2)⁻¹
          = ∑ _i ∈ Iu, ((Real.log (ctx.s.q : ℝ)) ^ 2)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Iu, ctx.s.blockWeight i (.inl u) :=
        Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2.2.1.le
  have hsum_hi : ∑ i ∈ Iu, ctx.s.blockWeight i (.inl u) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Iu) fun i _ _ =>
      ctx.s.hweight_nonneg i _).trans (ctx.s.hweight_sum_blocks (.inl u))
  have hmul := mul_le_mul_of_nonneg_right (hsum_lo.trans hsum_hi) hsq_pos.le
  rw [mul_assoc, inv_mul_cancel₀ hsq_pos.ne', mul_one, one_mul] at hmul
  exact hmul

/-- Helper: if `e * M / b ≤ exp (-1)` and `0 < b`, then `(e * M / b)^b ≤ exp (-b)`. -/
lemma chernoff_rpow_le_exp_neg {M b : ℝ} (hM0 : 0 ≤ M) (hb : 0 < b)
    (hratio : Real.exp 1 * M / b ≤ Real.exp (-1)) :
    (Real.exp 1 * M / b) ^ b ≤ Real.exp (-b) := by
  have h1 : (Real.exp 1 * M / b) ^ b ≤ (Real.exp (-1)) ^ b :=
    Real.rpow_le_rpow (by positivity) hratio hb.le
  rw [← Real.exp_mul] at h1
  simpa using h1

lemma nibbleH_le_two_log_cube : (nibbleH ctx.s.q : ℝ) ≤ 2 * (Real.log (ctx.s.q : ℝ)) ^ 3 := by
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (ctx.s.q : ℝ) := by
    have hq_r : Real.exp 1 ≤ (ctx.s.q : ℝ) := by
      have h1 := exp_1_lt_272
      have h2 : (3 : ℝ) ≤ (ctx.s.q : ℝ) := by exact_mod_cast ctx.hlarge.hq_ge3
      linarith
    have := Real.log_le_log (Real.exp_pos 1) hq_r
    rwa [Real.log_exp] at this
  have hceil : (nibbleH ctx.s.q : ℝ) < (Real.log (ctx.s.q : ℝ)) ^ 3 + 1 := by
    unfold nibbleH; exact Nat.ceil_lt_add_one (by positivity)
  have h1 : (1 : ℝ) ≤ (Real.log (ctx.s.q : ℝ)) ^ 3 := one_le_pow₀ hlog_ge1
  linarith

open Classical in
/-- Sampled-graph degree tail: for `log q ≥ 5`, `Pr(sampDeg ω v > Δ_s) ≤ exp(-(log q)^10)`. -/
lemma prob_badSampDeg_le (v : ctx.stageDat.V)
    (hlog5 : (5 : ℝ) ≤ Real.log (ctx.s.q : ℝ)) :
    ctx.stageDat.nibbleDist.probOf
        {ω | sampDelta ctx.s.q < (Finset.univ.filter fun u : ctx.stageDat.V =>
          ctx.stageDat.sampAdj ω v u).card} ≤
      Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by
  classical
  let b : ℝ := (Real.log (ctx.s.q : ℝ)) ^ 10
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hsub :
      {ω | sampDelta ctx.s.q < (Finset.univ.filter fun u : ctx.stageDat.V =>
        ctx.stageDat.sampAdj ω v u).card} ⊆
      {ω | b ≤ ((Finset.univ.filter fun u : ctx.stageDat.V =>
        ctx.stageDat.sampAdj ω v u).card : ℝ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hfl : b < (sampDelta ctx.s.q : ℝ) + 1 := Nat.lt_floor_add_one b
    have hle : (sampDelta ctx.s.q : ℝ) + 1 ≤ ((Finset.univ.filter fun u : ctx.stageDat.V =>
        ctx.stageDat.sampAdj ω v u).card : ℝ) := by exact_mod_cast hω
    linarith
  have htail := ctx.stageDat.sampDeg_rpow_tail v hb_pos
  have hh := ctx.nibbleH_le_two_log_cube
  have hh_sq : (nibbleH ctx.s.q : ℝ) ^ 2 ≤ 4 * (Real.log (ctx.s.q : ℝ)) ^ 6 := by nlinarith
  have he_lt : Real.exp 1 < 3 := by linarith [exp_1_lt_272]
  have hlog4 : (36 : ℝ) ≤ (Real.log (ctx.s.q : ℝ)) ^ 4 := by
    have : (5 : ℝ) ^ 4 ≤ (Real.log (ctx.s.q : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hlog5 4
    linarith
  have hratio : Real.exp 1 * (nibbleH ctx.s.q : ℝ) ^ 2 / b ≤ Real.exp (-1) := by
    rw [Real.exp_neg, div_le_iff₀ hb_pos, mul_comm (Real.exp 1)⁻¹ b, le_mul_inv_iff₀ (Real.exp_pos 1)]
    have h1 : Real.exp 1 * (nibbleH ctx.s.q : ℝ) ^ 2 * Real.exp 1 ≤
        36 * (Real.log (ctx.s.q : ℝ)) ^ 6 := by
      have hsq_e : Real.exp 1 * Real.exp 1 ≤ 9 := by nlinarith [Real.exp_pos 1]
      have h2 : Real.exp 1 * (nibbleH ctx.s.q : ℝ) ^ 2 * Real.exp 1 =
          (Real.exp 1 * Real.exp 1) * (nibbleH ctx.s.q : ℝ) ^ 2 := by ring
      rw [h2]
      have hmul := mul_le_mul hsq_e hh_sq (sq_nonneg _) (by norm_num)
      linarith
    have h2 : 36 * (Real.log (ctx.s.q : ℝ)) ^ 6 ≤ b := by
      dsimp [b]
      have : (Real.log (ctx.s.q : ℝ)) ^ 10 = (Real.log (ctx.s.q : ℝ)) ^ 4 * (Real.log (ctx.s.q : ℝ)) ^ 6 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hlog4 (by positivity)
    linarith
  exact (ctx.stageDat.nibbleDist.probOf_mono hsub).trans <|
    htail.trans (chernoff_rpow_le_exp_neg (sq_nonneg _) hb_pos hratio)

open Classical in
/-- Real-head prospective menu degree tail: `Pr(|{u ∈ alignedInc w : ∃ c ∈ menu u, targetHead u c = .inl w}| > Δ_s) ≤ exp(-(log q)^10)`. -/
lemma prob_badRealHeadDeg_le (w : Fin ctx.s.N)
    (hlog5 : (5 : ℝ) ≤ Real.log (ctx.s.q : ℝ)) :
    ctx.stageDat.nibbleDist.probOf
        {ω | sampDelta ctx.s.q < (Finset.univ.filter fun u : ctx.stageDat.V =>
          ∃ c ∈ ctx.stageDat.menuOf ω u, ctx.s.targetHead u.1 c = .inl w).card} ≤
      Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by
  let b : ℝ := (Real.log (ctx.s.q : ℝ)) ^ 10
  have hb_pos : 0 < b := by dsimp [b]; positivity
  -- Pick the unique color `col u` targeting `.inl w` for each `u ∈ alignedInc w`.
  let col : ctx.stageDat.V → Fin (p.mainN ctx.s.q) := fun u =>
    if h : ∃ c ∈ ctx.Qj, ctx.s.targetHead u.1 c = .inl w then Classical.choose h
    else ⟨0, by
      have : 0 < ctx.mj := ctx.mj_pos
      have : ctx.mj ≤ p.mainN ctx.s.q := by
        unfold mj binSize colorBin
        exact (Finset.card_filter_le _ _).trans (by simp)
      omega⟩
  have hsub :
      {ω | sampDelta ctx.s.q < (Finset.univ.filter fun u : ctx.stageDat.V =>
        ∃ c ∈ ctx.stageDat.menuOf ω u, ctx.s.targetHead u.1 c = .inl w).card} ⊆
      {ω | b ≤ ∑ u ∈ ctx.alignedInc w, if col u ∈ ctx.stageDat.menuOf ω u then (1 : ℝ) else 0} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hfl : b < (sampDelta ctx.s.q : ℝ) + 1 := Nat.lt_floor_add_one b
    have hle_nat : (Finset.univ.filter fun u : ctx.stageDat.V =>
        ∃ c ∈ ctx.stageDat.menuOf ω u, ctx.s.targetHead u.1 c = .inl w).card ≤
        ((ctx.alignedInc w).filter fun u => col u ∈ ctx.stageDat.menuOf ω u).card := by
      refine Finset.card_le_card fun u hu => ?_
      obtain ⟨c, hc_menu, htar⟩ := (Finset.mem_filter.1 hu).2
      have hc_fr : c ∈ ctx.frozenLists u := (ω u).1.1.2.1 hc_menu
      have hcQ : c ∈ ctx.Qj :=
        (Finset.mem_inter.1 (Finset.mem_filter.1 (ctx.frozenLists_subset_allowed u hc_fr)).1).2
      have hex : ∃ c' ∈ ctx.Qj, ctx.s.targetHead u.1 c' = .inl w := ⟨c, hcQ, htar⟩
      have hcol_eq : col u = c := by
        have hspec := Classical.choose_spec hex
        have hcol_def : col u = Classical.choose hex := by simp [col, hex]
        rw [hcol_def]
        exact targetHead_unique_color_real ctx.s hspec.2 htar
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hex⟩, ?_⟩
      rwa [hcol_eq]
    have hsum_eq : (∑ u ∈ ctx.alignedInc w, if col u ∈ ctx.stageDat.menuOf ω u then (1 : ℝ) else 0) =
        (((ctx.alignedInc w).filter fun u => col u ∈ ctx.stageDat.menuOf ω u).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    rw [hsum_eq]
    have hle_r : (sampDelta ctx.s.q : ℝ) + 1 ≤
        (((ctx.alignedInc w).filter fun u => col u ∈ ctx.stageDat.menuOf ω u).card : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le hω hle_nat)
    linarith
  have hW : ∑ u ∈ (ctx.alignedInc w).filter (fun u => col u ∈ ctx.stageDat.lists u), (1 : ℝ) ≤
      (ctx.mj : ℝ) / (p.B : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset _ _))).trans
      (ctx.alignedInc_card_le_mj_div_B w)
  have hB_pos : (0 : ℝ) < (p.B : ℝ) := Nat.cast_pos.2 p.B_pos
  have htail := ctx.stageDat.menu_hit_single_rpow_tail (ctx.alignedInc w) col (fun _ => 1)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) hW (by positivity) hb_pos
  have hL_ge : (32 : ℝ) / 100 * (ctx.mj : ℝ) ≤ (ctx.Lj : ℝ) := ctx.Lj_ge_032_mj
  have hL_pos : (0 : ℝ) < (ctx.Lj : ℝ) := Nat.cast_pos.2 ctx.Lj_pos
  have hm_pos : (0 : ℝ) < (ctx.mj : ℝ) := Nat.cast_pos.2 ctx.mj_pos
  have hM_le : (ctx.mj : ℝ) / (p.B : ℝ) * ((nibbleH ctx.s.q : ℝ) / (ctx.Lj : ℝ)) ≤
      8 * (Real.log (ctx.s.q : ℝ)) ^ 3 := by
    have hB_ge1 : (1 : ℝ) ≤ (p.B : ℝ) := by exact_mod_cast p.B_pos
    have hfrac : (ctx.mj : ℝ) / (ctx.Lj : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hL_pos]; linarith
    have hh := ctx.nibbleH_le_two_log_cube
    have h1 : (ctx.mj : ℝ) / (p.B : ℝ) * ((nibbleH ctx.s.q : ℝ) / (ctx.Lj : ℝ)) ≤
        (ctx.mj : ℝ) / (ctx.Lj : ℝ) * (nibbleH ctx.s.q : ℝ) := by
      have hdiv : (ctx.mj : ℝ) / (p.B : ℝ) ≤ (ctx.mj : ℝ) := div_le_self hm_pos.le hB_ge1
      have hEq : (ctx.mj : ℝ) / (ctx.Lj : ℝ) * (nibbleH ctx.s.q : ℝ) =
          (ctx.mj : ℝ) * ((nibbleH ctx.s.q : ℝ) / (ctx.Lj : ℝ)) := by ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_right hdiv (by positivity)
    have h2 : (ctx.mj : ℝ) / (ctx.Lj : ℝ) * (nibbleH ctx.s.q : ℝ) ≤ 4 * (2 * (Real.log (ctx.s.q : ℝ)) ^ 3) :=
      mul_le_mul hfrac hh (Nat.cast_nonneg _) (by norm_num)
    linarith
  have hratio : Real.exp 1 * ((ctx.mj : ℝ) / (p.B : ℝ) * ((nibbleH ctx.s.q : ℝ) / (ctx.Lj : ℝ))) / b ≤
      Real.exp (-1) := by
    rw [Real.exp_neg, div_le_iff₀ hb_pos, mul_comm (Real.exp 1)⁻¹ b, le_mul_inv_iff₀ (Real.exp_pos 1)]
    have he_sq : Real.exp 1 * Real.exp 1 ≤ 9 := by
      have : Real.exp 1 < 3 := by linarith [exp_1_lt_272]
      nlinarith [Real.exp_pos 1]
    have hlog7 : (72 : ℝ) ≤ (Real.log (ctx.s.q : ℝ)) ^ 7 := by
      have : (5 : ℝ) ^ 7 ≤ (Real.log (ctx.s.q : ℝ)) ^ 7 := pow_le_pow_left₀ (by norm_num) hlog5 7
      linarith
    have h1 : Real.exp 1 * ((ctx.mj : ℝ) / (p.B : ℝ) * ((nibbleH ctx.s.q : ℝ) / (ctx.Lj : ℝ))) * Real.exp 1 ≤
        72 * (Real.log (ctx.s.q : ℝ)) ^ 3 := by
      have hre : Real.exp 1 * ((ctx.mj : ℝ) / (p.B : ℝ) * ((nibbleH ctx.s.q : ℝ) / (ctx.Lj : ℝ))) * Real.exp 1 =
          (Real.exp 1 * Real.exp 1) * ((ctx.mj : ℝ) / (p.B : ℝ) * ((nibbleH ctx.s.q : ℝ) / (ctx.Lj : ℝ))) := by ring
      rw [hre]
      have := mul_le_mul he_sq hM_le (by positivity) (by norm_num)
      linarith
    have h2 : 72 * (Real.log (ctx.s.q : ℝ)) ^ 3 ≤ b := by
      dsimp [b]
      have : (Real.log (ctx.s.q : ℝ)) ^ 10 = (Real.log (ctx.s.q : ℝ)) ^ 7 * (Real.log (ctx.s.q : ℝ)) ^ 3 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hlog7 (by positivity)
    linarith
  exact (ctx.stageDat.nibbleDist.probOf_mono hsub).trans <|
    htail.trans (chernoff_rpow_le_exp_neg (by positivity) hb_pos hratio)

open Classical in
/-- Small-cut nontiny `(i, c)` prospective menu degree tail: `≤ exp(-(log q)^10)`. -/
lemma prob_badNontinyBlockDeg_le (i : Fin ctx.s.numBlocks)
    (hi : ctx.s.cutRatio i < TCC4Params.κ) (c : Fin (p.mainN ctx.s.q))
    (hlogK : max 5 (160 * p.K + 1) ≤ Real.log (ctx.s.q : ℝ)) :
    ctx.stageDat.nibbleDist.probOf
        {ω | sampDelta ctx.s.q < (Finset.univ.filter fun u : ctx.stageDat.V =>
          ctx.nontinyWeight i u.1 ∧ c ∈ ctx.stageDat.menuOf ω u).card} ≤
      Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by
  let b : ℝ := (Real.log (ctx.s.q : ℝ)) ^ 10
  have hlog5 : (5 : ℝ) ≤ Real.log (ctx.s.q : ℝ) := (le_max_left _ _).trans hlogK
  have hlog_pos : 0 < Real.log (ctx.s.q : ℝ) := by linarith
  have hb_pos : 0 < b := by dsimp [b]; positivity
  let Snt : Finset ctx.stageDat.V := Finset.univ.filter fun u => ctx.nontinyWeight i u.1
  have hsub :
      {ω | sampDelta ctx.s.q < (Finset.univ.filter fun u : ctx.stageDat.V =>
        ctx.nontinyWeight i u.1 ∧ c ∈ ctx.stageDat.menuOf ω u).card} ⊆
      {ω | b ≤ ∑ u ∈ Snt, if c ∈ ctx.stageDat.menuOf ω u then (1 : ℝ) else 0} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hfl : b < (sampDelta ctx.s.q : ℝ) + 1 := Nat.lt_floor_add_one b
    have hsum_eq : (∑ u ∈ Snt, if c ∈ ctx.stageDat.menuOf ω u then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun u : ctx.stageDat.V =>
          ctx.nontinyWeight i u.1 ∧ c ∈ ctx.stageDat.menuOf ω u).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      rw [← Finset.sum_filter]
      have hEq : (Snt.filter fun u => c ∈ ctx.stageDat.menuOf ω u) =
          Finset.univ.filter fun u : ctx.stageDat.V =>
            ctx.nontinyWeight i u.1 ∧ c ∈ ctx.stageDat.menuOf ω u := by
        ext u; simp [Snt]
      rw [Finset.sum_filter, ← Finset.sum_filter, hEq, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [← Nat.cast_sum, ← Finset.card_filter]
    rw [hsum_eq]
    have hle_r : (sampDelta ctx.s.q : ℝ) + 1 ≤
        ((Finset.univ.filter fun u : ctx.stageDat.V =>
          ctx.nontinyWeight i u.1 ∧ c ∈ ctx.stageDat.menuOf ω u).card : ℝ) := by exact_mod_cast hω
    linarith
  -- Bound `Snt.card ≤ 2 * p.K * m_j * (log q)^2`.
  have hSnt_le : (Snt.card : ℝ) ≤ 2 * p.K * (ctx.mj : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ 2 := by
    have hsum_lo : (Snt.card : ℝ) * ((Real.log (ctx.s.q : ℝ)) ^ 2)⁻¹ ≤
        ∑ u ∈ Snt, ctx.s.blockWeight i (.inl u.1) := by
      calc
        (Snt.card : ℝ) * ((Real.log (ctx.s.q : ℝ)) ^ 2)⁻¹
            = ∑ _u ∈ Snt, ((Real.log (ctx.s.q : ℝ)) ^ 2)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ Snt, ctx.s.blockWeight i (.inl u.1) :=
          Finset.sum_le_sum fun u hu => (Finset.mem_filter.1 hu).2.2.1.le
    have hsub_st : Snt.image (fun u : ctx.stageDat.V => u.1) ⊆
        Finset.univ.filter (fun u : {v : Fin ctx.s.N // v ∈ ctx.s.S} => ctx.st.ordStage u = ctx.jFin) := by
      intro u hu
      rcases Finset.mem_image.1 hu with ⟨u', _, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 u'.2).2⟩
    have hstage := ctx.st.hblock_stage_weight i ctx.jFin
    have hnotκ : ¬ (TCC4Params.κ ≤ ctx.s.cutRatio i) := not_le.2 hi
    simp only [hnotκ, ite_false] at hstage
    have hsum_hi : ∑ u ∈ Snt, ctx.s.blockWeight i (.inl u.1) ≤ 2 * p.K * (ctx.mj : ℝ) := by
      have hD := Dstar_le_1001 p
      have hKm_nn : 0 ≤ p.K * (ctx.mj : ℝ) := mul_nonneg p.K_pos.le (Nat.cast_nonneg _)
      calc
        ∑ u ∈ Snt, ctx.s.blockWeight i (.inl u.1)
            = ∑ u ∈ Snt.image (fun u : ctx.stageDat.V => u.1), ctx.s.blockWeight i (.inl u) :=
          (Finset.sum_image (g := fun u : ctx.stageDat.V => u.1)
            (f := fun u => ctx.s.blockWeight i (.inl u)) (fun _ _ _ _ h => Subtype.ext h)).symm
        _ ≤ (101 : ℝ) / 100 * p.Dstar * p.K * (ctx.mj : ℝ) :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_st fun _ _ _ => ctx.s.hweight_nonneg i _).trans hstage
        _ ≤ 2 * p.K * (ctx.mj : ℝ) := by nlinarith
    have hsq_pos : 0 < (Real.log (ctx.s.q : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
    have hmul := mul_le_mul_of_nonneg_right (hsum_lo.trans hsum_hi) hsq_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hsq_pos.ne', mul_one] at hmul
    exact hmul
  let W : ℝ := 2 * p.K * (ctx.mj : ℝ) * (Real.log (ctx.s.q : ℝ)) ^ 2
  have hW_nn : 0 ≤ W := by dsimp [W]; have := p.K_pos; positivity
  have hW : ∑ _u ∈ Snt.filter (fun u => c ∈ ctx.stageDat.lists u), (1 : ℝ) ≤ W := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact (Nat.cast_le.2 (Finset.card_le_card (Finset.filter_subset _ _))).trans hSnt_le
  have htail := ctx.stageDat.menu_hit_single_rpow_tail Snt (fun _ => c) (fun _ => 1)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) hW hW_nn hb_pos
  have hL_pos : (0 : ℝ) < (ctx.Lj : ℝ) := Nat.cast_pos.2 ctx.Lj_pos
  have hM_le : W * ((nibbleH ctx.s.q : ℝ) / (ctx.Lj : ℝ)) ≤
      16 * p.K * (Real.log (ctx.s.q : ℝ)) ^ 5 := by
    have hfrac : (ctx.mj : ℝ) / (ctx.Lj : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hL_pos]; linarith [ctx.Lj_ge_032_mj]
    have hh := ctx.nibbleH_le_two_log_cube
    have hEq : W * ((nibbleH ctx.s.q : ℝ) / (ctx.Lj : ℝ)) =
        (2 * p.K * (Real.log (ctx.s.q : ℝ)) ^ 2) * ((ctx.mj : ℝ) / (ctx.Lj : ℝ) * (nibbleH ctx.s.q : ℝ)) := by
      dsimp [W]; ring
    rw [hEq]
    have h1 : (ctx.mj : ℝ) / (ctx.Lj : ℝ) * (nibbleH ctx.s.q : ℝ) ≤ 8 * (Real.log (ctx.s.q : ℝ)) ^ 3 := by
      have := mul_le_mul hfrac hh (Nat.cast_nonneg _) (by norm_num)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * p.K * (Real.log (ctx.s.q : ℝ)) ^ 2 by
      have := p.K_pos; positivity)
    linarith
  have hratio : Real.exp 1 * (W * ((nibbleH ctx.s.q : ℝ) / (ctx.Lj : ℝ))) / b ≤ Real.exp (-1) := by
    rw [Real.exp_neg, div_le_iff₀ hb_pos, mul_comm (Real.exp 1)⁻¹ b, le_mul_inv_iff₀ (Real.exp_pos 1)]
    have he_sq : Real.exp 1 * Real.exp 1 ≤ 9 := by
      have : Real.exp 1 < 3 := by linarith [exp_1_lt_272]
      nlinarith [Real.exp_pos 1]
    have h1 : Real.exp 1 * (W * ((nibbleH ctx.s.q : ℝ) / (ctx.Lj : ℝ))) * Real.exp 1 ≤
        144 * p.K * (Real.log (ctx.s.q : ℝ)) ^ 5 := by
      have hre : Real.exp 1 * (W * ((nibbleH ctx.s.q : ℝ) / (ctx.Lj : ℝ))) * Real.exp 1 =
          (Real.exp 1 * Real.exp 1) * (W * ((nibbleH ctx.s.q : ℝ) / (ctx.Lj : ℝ))) := by ring
      rw [hre]
      have := mul_le_mul he_sq hM_le (by positivity) (by norm_num)
      linarith
    have hlog_geK : 144 * p.K ≤ (Real.log (ctx.s.q : ℝ)) ^ 5 := by
      have hK1 : 160 * p.K + 1 ≤ Real.log (ctx.s.q : ℝ) := (le_max_right _ _).trans hlogK
      have hpow : Real.log (ctx.s.q : ℝ) ≤ (Real.log (ctx.s.q : ℝ)) ^ 5 := by
        have h1' : (1 : ℝ) ≤ (Real.log (ctx.s.q : ℝ)) ^ 4 := by
          have : (5 : ℝ) ^ 4 ≤ (Real.log (ctx.s.q : ℝ)) ^ 4 := pow_le_pow_left₀ (by norm_num) hlog5 4
          linarith
        nlinarith
      have := p.K_pos
      linarith
    have h2 : 144 * p.K * (Real.log (ctx.s.q : ℝ)) ^ 5 ≤ b := by
      dsimp [b]
      have : (Real.log (ctx.s.q : ℝ)) ^ 10 = (Real.log (ctx.s.q : ℝ)) ^ 5 * (Real.log (ctx.s.q : ℝ)) ^ 5 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hlog_geK (by positivity)
    linarith
  exact (ctx.stageDat.nibbleDist.probOf_mono hsub).trans <|
    htail.trans (chernoff_rpow_le_exp_neg (by positivity) hb_pos hratio)

open Classical in
/-- Large-cut prospective menu column mass tail (`Pr(∑_{u : c ∈ menu u} w_i(u) > (log q)^10) ≤ exp(-(log q)^10)`). -/
lemma prob_badProspLargeCol_le (i : Fin ctx.s.numBlocks)
    (hi : TCC4Params.κ ≤ ctx.s.cutRatio i) (c : Fin (p.mainN ctx.s.q))
    (hlogK : max 5 (160 * p.K + 1) ≤ Real.log (ctx.s.q : ℝ)) :
    ctx.stageDat.nibbleDist.probOf
        {ω | (Real.log (ctx.s.q : ℝ)) ^ 10 <
          ∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V => c ∈ ctx.stageDat.menuOf ω u),
            ctx.s.blockWeight i (.inl u.1)} ≤
      Real.exp (- (Real.log (ctx.s.q : ℝ)) ^ 10) := by
  let b : ℝ := (Real.log (ctx.s.q : ℝ)) ^ 10
  have hlog5 : (5 : ℝ) ≤ Real.log (ctx.s.q : ℝ) := (le_max_left _ _).trans hlogK
  have hlog_pos : 0 < Real.log (ctx.s.q : ℝ) := by linarith
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hw0 : ∀ u : ctx.stageDat.V, 0 ≤ ctx.s.blockWeight i (.inl u.1) := fun u => ctx.s.hweight_nonneg i _
  have hw1 : ∀ u : ctx.stageDat.V, ctx.s.blockWeight i (.inl u.1) ≤ 1 := fun u => by
    have hle : ctx.s.blockWeight i (.inl u.1) ≤ ∑ i' : Fin ctx.s.numBlocks, ctx.s.blockWeight i' (.inl u.1) :=
      Finset.single_le_sum (fun i' _ => ctx.s.hweight_nonneg i' _) (Finset.mem_univ i)
    exact hle.trans (ctx.s.hweight_sum_blocks (.inl u.1))
  have hsub :
      {ω | b < ∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V => c ∈ ctx.stageDat.menuOf ω u),
          ctx.s.blockWeight i (.inl u.1)} ⊆
      {ω | b ≤ ∑ u : ctx.stageDat.V, if c ∈ ctx.stageDat.menuOf ω u then ctx.s.blockWeight i (.inl u.1) else 0} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [Finset.sum_filter] at hω
    exact hω.le
  -- Bound `∑_{u : V_j} w_i(u) ≤ 2 * p.K * m_j`.
  have hW : ∑ u ∈ (Finset.univ : Finset ctx.stageDat.V).filter (fun u => c ∈ ctx.stageDat.lists u),
        ctx.s.blockWeight i (.inl u.1) ≤ 2 * p.K * (ctx.mj : ℝ) := by
    have hsub_st : (Finset.univ : Finset ctx.stageDat.V).image (fun u : ctx.stageDat.V => u.1) ⊆
        Finset.univ.filter (fun u : {v : Fin ctx.s.N // v ∈ ctx.s.S} => ctx.st.ordStage u = ctx.jFin) := by
      intro u hu
      rcases Finset.mem_image.1 hu with ⟨u', _, rfl⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 u'.2).2⟩
    have hstage := ctx.st.hblock_stage_weight i ctx.jFin
    simp only [hi, ite_true] at hstage
    have hD := Dstar_le_1001 p
    have hcut := ctx.s.hcut_le i
    have hcut_nn := ctx.s.hcut_nonneg i
    have hm_nn : 0 ≤ (ctx.mj : ℝ) := Nat.cast_nonneg _
    calc
      ∑ u ∈ (Finset.univ : Finset ctx.stageDat.V).filter (fun u => c ∈ ctx.stageDat.lists u),
          ctx.s.blockWeight i (.inl u.1)
          ≤ ∑ u : ctx.stageDat.V, ctx.s.blockWeight i (.inl u.1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u _ _ => hw0 u
      _ = ∑ u ∈ (Finset.univ : Finset ctx.stageDat.V).image (fun u : ctx.stageDat.V => u.1),
            ctx.s.blockWeight i (.inl u) :=
        (Finset.sum_image (g := fun u : ctx.stageDat.V => u.1)
          (f := fun u => ctx.s.blockWeight i (.inl u)) (fun _ _ _ _ h => Subtype.ext h)).symm
      _ ≤ (101 : ℝ) / 100 * p.Dstar * ctx.s.cutRatio i * (ctx.mj : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_st fun _ _ _ => ctx.s.hweight_nonneg i _).trans hstage
      _ ≤ 2 * p.K * (ctx.mj : ℝ) := by
        have h1 : (101 : ℝ) / 100 * p.Dstar ≤ 2 := by linarith
        have h2 : (101 : ℝ) / 100 * p.Dstar * ctx.s.cutRatio i ≤ 2 * p.K :=
          mul_le_mul h1 hcut hcut_nn (by norm_num)
        exact mul_le_mul_of_nonneg_right h2 hm_nn
  let W : ℝ := 2 * p.K * (ctx.mj : ℝ)
  have hW_nn : 0 ≤ W := by dsimp [W]; have := p.K_pos; positivity
  have htail := ctx.stageDat.menu_hit_single_rpow_tail Finset.univ (fun _ => c)
    (fun u => ctx.s.blockWeight i (.inl u.1)) (fun u _ => hw0 u) (fun u _ => hw1 u) hW hW_nn hb_pos
  have hL_pos : (0 : ℝ) < (ctx.Lj : ℝ) := Nat.cast_pos.2 ctx.Lj_pos
  have hM_le : W * ((nibbleH ctx.s.q : ℝ) / (ctx.Lj : ℝ)) ≤ 16 * p.K * (Real.log (ctx.s.q : ℝ)) ^ 3 := by
    have hfrac : (ctx.mj : ℝ) / (ctx.Lj : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hL_pos]; linarith [ctx.Lj_ge_032_mj]
    have hh := ctx.nibbleH_le_two_log_cube
    have hEq : W * ((nibbleH ctx.s.q : ℝ) / (ctx.Lj : ℝ)) =
        (2 * p.K) * ((ctx.mj : ℝ) / (ctx.Lj : ℝ) * (nibbleH ctx.s.q : ℝ)) := by
      dsimp [W]; ring
    rw [hEq]
    have h1 : (ctx.mj : ℝ) / (ctx.Lj : ℝ) * (nibbleH ctx.s.q : ℝ) ≤ 8 * (Real.log (ctx.s.q : ℝ)) ^ 3 := by
      have := mul_le_mul hfrac hh (Nat.cast_nonneg _) (by norm_num)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * p.K by linarith [p.K_pos])
    linarith
  have hratio : Real.exp 1 * (W * ((nibbleH ctx.s.q : ℝ) / (ctx.Lj : ℝ))) / b ≤ Real.exp (-1) := by
    rw [Real.exp_neg, div_le_iff₀ hb_pos, mul_comm (Real.exp 1)⁻¹ b, le_mul_inv_iff₀ (Real.exp_pos 1)]
    have he_sq : Real.exp 1 * Real.exp 1 ≤ 9 := by
      have : Real.exp 1 < 3 := by linarith [exp_1_lt_272]
      nlinarith [Real.exp_pos 1]
    have h1 : Real.exp 1 * (W * ((nibbleH ctx.s.q : ℝ) / (ctx.Lj : ℝ))) * Real.exp 1 ≤
        144 * p.K * (Real.log (ctx.s.q : ℝ)) ^ 3 := by
      have hre : Real.exp 1 * (W * ((nibbleH ctx.s.q : ℝ) / (ctx.Lj : ℝ))) * Real.exp 1 =
          (Real.exp 1 * Real.exp 1) * (W * ((nibbleH ctx.s.q : ℝ) / (ctx.Lj : ℝ))) := by ring
      rw [hre]
      have := mul_le_mul he_sq hM_le (by positivity) (by norm_num)
      linarith
    have hlog_geK : 144 * p.K ≤ (Real.log (ctx.s.q : ℝ)) ^ 7 := by
      have hK1 : 160 * p.K + 1 ≤ Real.log (ctx.s.q : ℝ) := (le_max_right _ _).trans hlogK
      have hpow : Real.log (ctx.s.q : ℝ) ≤ (Real.log (ctx.s.q : ℝ)) ^ 7 := by
        have h1' : (1 : ℝ) ≤ (Real.log (ctx.s.q : ℝ)) ^ 6 := by
          have : (5 : ℝ) ^ 6 ≤ (Real.log (ctx.s.q : ℝ)) ^ 6 := pow_le_pow_left₀ (by norm_num) hlog5 6
          linarith
        nlinarith
      have := p.K_pos
      linarith
    have h2 : 144 * p.K * (Real.log (ctx.s.q : ℝ)) ^ 3 ≤ b := by
      dsimp [b]
      have : (Real.log (ctx.s.q : ℝ)) ^ 10 = (Real.log (ctx.s.q : ℝ)) ^ 7 * (Real.log (ctx.s.q : ℝ)) ^ 3 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hlog_geK (by positivity)
    linarith
  exact (ctx.stageDat.nibbleDist.probOf_mono hsub).trans <|
    htail.trans (chernoff_rpow_le_exp_neg (by positivity) hb_pos hratio)

end StageCtx

end

end TCC4.M3
