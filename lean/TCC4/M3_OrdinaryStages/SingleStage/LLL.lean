module

public import TCC4.M3_OrdinaryStages.SingleStage.Tails

@[expose] public section

/-!
# Stage-`j` Symmetric Lovász Local Lemma (`SingleStage/LLL`)

Assembles the nine Stage-`j` bad-event families over `ctx.StageCoord`, verifies:
1. `stageBadEvent_dependsOn`: every bad event depends only on
   `localCoordBall (badAnchor idx) (nibbleJ p + 5)`.
2. `stageBadEvent_prob_le`: every bad event has probability `≤ 1 / q^(2 * nibbleJ p + 13)`.
3. `stageBad_dep_deg_le`: the dependency graph has maximum degree
   `D_dep ≤ (8 * p.B + 10) * (degCoef p)^(2 * J + 10) * q^(2 * J + 11)` (independent of
   `N`, `numBlocks`, and `numEarly`).
4. `m3_advance`: applies `prodDist_symmetric_lll_exp` to construct
   `Nonempty (OrdinaryStageState ctx.s (ctx.j + 1))`.
-/

namespace TCC4.M3

open scoped BigOperators
open TCC4 TCC4.SpecGate TCC4.ProbTools

noncomputable section

local instance : Fintype {l : ℕ // 1 ≤ l ∧ l ≤ 2} :=
  Fintype.subtype (Finset.Icc 1 2) (fun _ => Finset.mem_Icc)

namespace StageCtx

variable {p : TCC4Params} (ctx : StageCtx p)

/-! ### 1. Bad-Event Index Type, Anchor, Support, and Event Predicate -/

/-- Index type over all nine Stage-`j` bad-event families (filtering block events to nonempty
blocks so each has a unique vertex representative via `hblocks_disj`). -/
abbrev StageBadIdx : Type :=
  ({x : Fin ctx.s.N // x ∈ ctx.s.S} × {k : Fin p.B // ctx.j + 1 ≤ k.1} ×
      Fin 2 × {l : ℕ // 1 ≤ l ∧ l ≤ 2}) ⊕
  ({x : Fin ctx.s.N // x ∈ ctx.s.S} × {k : Fin p.B // ctx.j + 1 ≤ k.1} ×
      Fin (p.mainN ctx.s.q) × Fin 2 × {l : ℕ // 1 ≤ l ∧ l ≤ 2}) ⊕
  ctx.s.Site ⊕
  Fin ctx.s.N ⊕
  {i : Fin ctx.s.numBlocks // (ctx.s.blockVerts i).Nonempty} ⊕
  ({i : Fin ctx.s.numBlocks // (ctx.s.blockVerts i).Nonempty ∧ ctx.s.cutRatio i < TCC4Params.κ} ×
      {c : Fin (p.mainN ctx.s.q) // c ∈ ctx.Qj}) ⊕
  ({i : Fin ctx.s.numBlocks // (ctx.s.blockVerts i).Nonempty ∧ TCC4Params.κ ≤ ctx.s.cutRatio i} ×
      {c : Fin (p.mainN ctx.s.q) // c ∈ ctx.Qj}) ⊕
  {i : Fin ctx.s.numBlocks // (ctx.s.blockVerts i).Nonempty ∧ TCC4Params.κ ≤ ctx.s.cutRatio i} ⊕
  {i : Fin ctx.s.numBlocks // (ctx.s.blockVerts i).Nonempty}

open Classical in
instance instFintypeStageBadIdx : Fintype ctx.StageBadIdx := by
  unfold StageBadIdx
  infer_instance

/-- Canonical representative vertex in a nonempty block `i`. -/
def blockRep {i : Fin ctx.s.numBlocks} (hi : (ctx.s.blockVerts i).Nonempty) : Fin ctx.s.N :=
  Classical.choose hi

lemma blockRep_mem {i : Fin ctx.s.numBlocks} (hi : (ctx.s.blockVerts i).Nonempty) :
    ctx.blockRep hi ∈ ctx.s.blockVerts i :=
  Classical.choose_spec hi

lemma blockRep_inj {i₁ i₂ : Fin ctx.s.numBlocks}
    (h₁ : (ctx.s.blockVerts i₁).Nonempty) (h₂ : (ctx.s.blockVerts i₂).Nonempty)
    (heq : ctx.blockRep h₁ = ctx.blockRep h₂) : i₁ = i₂ := by
  by_contra hne
  have hdisj := ctx.s.hblocks_disj hne
  exact Finset.disjoint_left.1 hdisj (ctx.blockRep_mem h₁) (by rw [heq]; exact ctx.blockRep_mem h₂)

/-- Anchor node in `LocalNode s` for each bad event index. -/
def badAnchor : ctx.StageBadIdx → LocalNode ctx.s
  | .inl x => .inl x.1.1
  | .inr (.inl x) => .inl x.1.1
  | .inr (.inr (.inl x)) => ctx.siteNode x
  | .inr (.inr (.inr (.inl w))) => .inl w
  | .inr (.inr (.inr (.inr (.inl i)))) => .inl (ctx.blockRep i.2)
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => .inl (ctx.blockRep x.1.2.1)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) => .inl (ctx.blockRep x.1.2.1)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))) => .inl (ctx.blockRep i.2.1)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr i))))))) => .inl (ctx.blockRep i.2)

open Classical in
/-- Uniform `LocalAdj`-radius `nibbleJ p + 5` coordinate support for every Stage-`j` bad event. -/
def badSupp (idx : ctx.StageBadIdx) : Finset ctx.StageCoord :=
  ctx.localCoordBall (ctx.badAnchor idx) (nibbleJ p + 5)

open Classical in
/-- Helper `W_k(v)` head finset. -/
def headSetW (v : {x : Fin ctx.s.N // x ∈ ctx.s.S}) (k : Fin p.B) : Finset ctx.s.Head :=
  (ctx.st.L_rem v ∩ colorBin p ctx.s.q k).image fun c => ctx.s.targetHead v c

open Classical in
/-- Helper `U_{k, c}(v)` head finset. -/
def headSetU (v : {x : Fin ctx.s.N // x ∈ ctx.s.S}) (k : Fin p.B) (c : Fin (p.mainN ctx.s.q)) :
    Finset ctx.s.Head :=
  (Finset.univ.filter fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
    ctx.s.Ho.Adj v u ∧ u ∈ ctx.st.V_rem ∧ ctx.st.ordStage u = k).image fun u => ctx.s.targetHead u c

open Classical in
/-- The bad event `stageBadEvent idx ⊆ ctx.StageSample`. -/
def stageBadEvent : ctx.StageBadIdx → Set ctx.StageSample
  | .inl (v, k, b', l) =>
      let nb := (ctx.headSetW v k.1).filter fun h => ctx.st.cap h = b'
      let N' : ctx.StageSample → ℝ := fun z => ((nb.filter fun h => l.1 ≤ ctx.nextI_aux z h).card : ℝ)
      {z | (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) < |N' z - ctx.stageDist.expect N'|}
  | .inr (.inl (v, k, c, b', l)) =>
      let nb := (ctx.headSetU v k.1 c).filter fun h => ctx.st.cap h = b'
      let N' : ctx.StageSample → ℝ := fun z => ((nb.filter fun h => l.1 ≤ ctx.nextI_aux z h).card : ℝ)
      {z | (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) < |N' z - ctx.stageDist.expect N'|}
  | .inr (.inr (.inl x)) =>
      let Vk : Finset ctx.stageDat.V := Finset.univ.filter fun u => ctx.s.H.Adj x (.inl u.1)
      {z | (7 : ℝ) / 1000 * p.η * (∑ _u ∈ Vk, (1 : ℝ)) + (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) <
        ∑ _u ∈ Vk.filter (fun u => ctx.nextF_ord z u.1 = none), (1 : ℝ)}
  | .inr (.inr (.inr (.inl w))) =>
      let Vk : Finset ctx.stageDat.V := Finset.univ.filter fun u =>
        ∃ c : Fin ctx.s.q, p.mainN ctx.s.q ≤ c.1 ∧ ctx.s.realHead u.1.1 c = some w
      {z | (7 : ℝ) / 1000 * p.η * (∑ _u ∈ Vk, (1 : ℝ)) + (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) <
        ∑ _u ∈ Vk.filter (fun u => ctx.nextF_ord z u.1 = none), (1 : ℝ)}
  | .inr (.inr (.inr (.inr (.inl i)))) =>
      let Vk : Finset ctx.stageDat.V := Finset.univ.filter fun u => 0 < ctx.s.blockWeight i.1 (.inl u.1)
      {z | (7 : ℝ) / 1000 * p.η * (∑ u ∈ Vk, ctx.s.blockWeight i.1 (.inl u.1)) +
          (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) <
        ∑ u ∈ Vk.filter (fun u => ctx.nextF_ord z u.1 = none), ctx.s.blockWeight i.1 (.inl u.1)}
  | .inr (.inr (.inr (.inr (.inr (.inl (i, c)))))) =>
      {z | TCC4Params.b <
        ∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V =>
            ctx.stageDat.nibbleColor (ctx.nibOf z) u = some c.1 ∧
              ctx.s.blockWeight i.1 (.inl u.1) ≤ ((Real.log (ctx.s.q : ℝ)) ^ 2)⁻¹),
          ctx.s.blockWeight i.1 (.inl u.1)}
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, c))))))) =>
      {z | (Real.log (ctx.s.q : ℝ)) ^ 10 <
        ∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V => c.1 ∈ ctx.stageDat.menuOf (ctx.nibOf z) u),
          ctx.s.blockWeight i.1 (.inl u.1)}
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))) =>
      {z | ctx.stageDat.nibbleDist.expect (ctx.prodInc i.1) + (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) <
        ctx.prodInc i.1 (ctx.nibOf z)}
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr i))))))) =>
      let E_cut_j : ℕ :=
        ∑ u ∈ Finset.univ.filter (fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} => ctx.st.ordStage u = ctx.jFin),
          (ctx.Qj.filter fun c => ∃ w ∈ ctx.s.blockVerts i.1, ctx.s.targetHead u c = .inl w).card
      {z | (4 : ℝ) / 3 * ((p.hstar : ℝ) * (E_cut_j : ℝ) / (ctx.mj : ℝ)) +
          p.ζ * (ctx.s.q : ℝ) / (4 * ((1 + 2 * p.B : ℕ) : ℝ)) <
        ctx.cutInc i.1 (ctx.nibOf z)}

/-! ### 2. Geometric Distance & Size Helpers for `headSetW` / `headSetU` -/

lemma headSetW_dist (v : {x : Fin ctx.s.N // x ∈ ctx.s.S}) (k : Fin p.B) :
    ∀ h ∈ ctx.headSetW v k, ctx.headNode h ∈ RelBall (LocalAdj ctx.s) 2 (Sum.inl v.1) := by
  classical
  intro h hh
  rcases Finset.mem_image.1 hh with ⟨c, _, rfl⟩
  exact relBall_mono (LocalAdj ctx.s) (by decide : 1 ≤ 2) _ (ctx.targetHead_dist_le_one v c)

lemma headSetW_card_le (v : {x : Fin ctx.s.N // x ∈ ctx.s.S}) (k : Fin p.B) :
    ((ctx.headSetW v k).card : ℝ) ≤ 2 * (ctx.s.q : ℝ) := by
  classical
  have h1 : (ctx.headSetW v k).card ≤ ctx.s.q := calc
    _ ≤ (ctx.st.L_rem v ∩ colorBin p ctx.s.q k).card := Finset.card_image_le
    _ ≤ (colorBin p ctx.s.q k).card := Finset.card_le_card Finset.inter_subset_right
    _ ≤ ctx.s.q := binSize_le_q p ctx.s.q k
  have h2 : ((ctx.headSetW v k).card : ℝ) ≤ (ctx.s.q : ℝ) := Nat.cast_le.2 h1
  exact h2.trans (by linarith only [show 0 ≤ (ctx.s.q : ℝ) from Nat.cast_nonneg _])

lemma headSetU_dist (v : {x : Fin ctx.s.N // x ∈ ctx.s.S}) (k : Fin p.B) (c : Fin (p.mainN ctx.s.q)) :
    ∀ h ∈ ctx.headSetU v k c, ctx.headNode h ∈ RelBall (LocalAdj ctx.s) 2 (Sum.inl v.1) := by
  classical
  intro h hh
  rcases Finset.mem_image.1 hh with ⟨u, hu, rfl⟩
  have hadj : ctx.s.H.Adj (.inl v) (.inl u) := (Finset.mem_filter.1 hu).2.1
  have h1 : (Sum.inl u.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 1 (Sum.inl v.1) :=
    relBall_step (R := LocalAdj ctx.s) (r := 0) (w := .inl u.1)
      (mem_relBall_self (LocalAdj ctx.s) 0 (Sum.inl v.1))
      (Or.inr (Or.inl ⟨v.2, u.2, hadj⟩))
  have h2 := ctx.targetHead_dist_le_one u c
  exact relBall_trans (R := LocalAdj ctx.s) (r₁ := 1) (r₂ := 1) h1 h2

lemma headSetU_card_le (v : {x : Fin ctx.s.N // x ∈ ctx.s.S}) (k : Fin p.B) (c : Fin (p.mainN ctx.s.q)) :
    ((ctx.headSetU v k c).card : ℝ) ≤ 2 * (ctx.s.q : ℝ) := by
  classical
  have hsub : ((Finset.univ.filter fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
      ctx.s.Ho.Adj v u ∧ u ∈ ctx.st.V_rem ∧ ctx.st.ordStage u = k).image Sum.inl) ⊆
      Finset.univ.filter fun y : ctx.s.Site => ctx.s.H.Adj (.inl v) y := by
    intro y hy; rcases Finset.mem_image.1 hy with ⟨u, hu, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hu).2.1⟩
  have hdeg_eq : (Finset.univ.filter fun y : ctx.s.Site => ctx.s.H.Adj (.inl v) y).card =
      @SimpleGraph.degree _ ctx.s.H (.inl v) (by classical infer_instance) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
  have hd_le_q : ctx.s.d ≤ ctx.s.q := by have := ctx.s.hq_lo; omega
  have h1 : (ctx.headSetU v k c).card ≤ ctx.s.q := by
    calc
      _ ≤ (Finset.univ.filter fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
          ctx.s.Ho.Adj v u ∧ u ∈ ctx.st.V_rem ∧ ctx.st.ordStage u = k).card := Finset.card_image_le
      _ ≤ (Finset.univ.filter fun y : ctx.s.Site => ctx.s.H.Adj (.inl v) y).card := by
        rw [← Finset.card_image_of_injective _ (Sum.inl_injective (β := Fin ctx.s.numEarly))]
        exact Finset.card_le_card hsub
      _ ≤ ctx.s.d := hdeg_eq.le.trans (ctx.s.hH_deg_ord v)
      _ ≤ ctx.s.q := hd_le_q
  have h2 : ((ctx.headSetU v k c).card : ℝ) ≤ (ctx.s.q : ℝ) := Nat.cast_le.2 h1
  exact h2.trans (by linarith only [show 0 ≤ (ctx.s.q : ℝ) from Nat.cast_nonneg _])

/-! ### 3. Verification of `EventDependsOn`, Failure Probability, and Dependency Degree -/

private lemma localCoordBall_subset_of_near {a b : LocalNode ctx.s} {r s t : ℕ}
    (hab : b ∈ RelBall (LocalAdj ctx.s) r a) (hst : r + s ≤ t) :
    ctx.localCoordBall b s ⊆ ctx.localCoordBall a t := by
  classical
  intro c hc
  have hbc : ctx.coordNode c ∈ RelBall (LocalAdj ctx.s) s b := (Finset.mem_filter.1 hc).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
    relBall_mono (LocalAdj ctx.s) hst a (relBall_trans (R := LocalAdj ctx.s) hab hbc)⟩

lemma stageBadEvent_dependsOn (idx : ctx.StageBadIdx) :
    EventDependsOn (ctx.stageBadEvent idx) (ctx.badSupp idx) := by
  classical
  have hheads : ∀ (anchor : LocalNode ctx.s) (Hset : Finset ctx.s.Head) (b' : Fin 2) (l : ℕ),
      (∀ h ∈ Hset, ctx.headNode h ∈ RelBall (LocalAdj ctx.s) 2 anchor) →
      let nb := Hset.filter fun h => ctx.st.cap h = b'
      let N' : ctx.StageSample → ℝ := fun z => ((nb.filter fun h => l ≤ ctx.nextI_aux z h).card : ℝ)
      EventDependsOn {z | (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) < |N' z - ctx.stageDist.expect N'|}
        (ctx.localCoordBall anchor (nibbleJ p + 5)) := by
    intro anchor Hset b' l hdist nb N' z₁ z₂ hz
    have hEq : N' z₁ = N' z₂ := by
      dsimp only [N']
      apply congrArg Nat.cast; apply congrArg Finset.card; ext h
      simp only [Finset.mem_filter]
      refine and_congr_right fun hh => ?_
      have haux : ctx.nextI_aux z₁ h = ctx.nextI_aux z₂ h := by
        refine ctx.nextI_aux_dependsOn_localCoordBall h z₁ z₂ fun c hc => hz c ?_
        exact ctx.localCoordBall_subset_of_near (hdist h (Finset.mem_filter.1 hh).1)
          (by omega : 2 + (nibbleJ p + 1) ≤ nibbleJ p + 5) hc
      rw [haux]
    simp only [Set.mem_ofPred_eq, hEq]
  have hunfin : ∀ (anchor : LocalNode ctx.s) (Vk : Finset ctx.stageDat.V) (wt : ctx.stageDat.V → ℝ),
      (∀ u ∈ Vk, (Sum.inl u.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 2 anchor) →
      EventDependsOn
        {z | (7 : ℝ) / 1000 * p.η * (∑ u ∈ Vk, wt u) + (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) <
          ∑ u ∈ Vk.filter (fun u => ctx.nextF_ord z u.1 = none), wt u}
        (ctx.localCoordBall anchor (nibbleJ p + 5)) := by
    intro anchor Vk wt hdist z₁ z₂ hz
    have hEq : (∑ u ∈ Vk.filter (fun u => ctx.nextF_ord z₁ u.1 = none), wt u) =
        ∑ u ∈ Vk.filter (fun u => ctx.nextF_ord z₂ u.1 = none), wt u := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hf : ctx.nextF_ord z₁ u.1 = ctx.nextF_ord z₂ u.1 := by
        refine ctx.nextF_ord_dependsOn_localCoordBall u z₁ z₂ fun c hc => hz c ?_
        exact ctx.localCoordBall_subset_of_near (hdist u hu)
          (by omega : 2 + (nibbleJ p + 3) ≤ nibbleJ p + 5) hc
      rw [hf]
    simp only [Set.mem_ofPred_eq, hEq]
  rcases idx with ⟨v, k, b', l⟩ | ⟨v, k, c, b', l⟩ | x | w | i | ⟨i, c⟩ | ⟨i, c⟩ | i | i
  · exact hheads (.inl v.1) (ctx.headSetW v k.1) b' l.1 (ctx.headSetW_dist v k.1)
  · exact hheads (.inl v.1) (ctx.headSetU v k.1 c) b' l.1 (ctx.headSetU_dist v k.1 c)
  · refine hunfin (ctx.siteNode x)
      (Finset.univ.filter fun u : ctx.stageDat.V => ctx.s.H.Adj x (.inl u.1))
      (fun _ => 1) fun u hu => ?_
    have hadj : ctx.s.H.Adj x (.inl u.1) := (Finset.mem_filter.1 hu).2
    have hloc : LocalAdj ctx.s (ctx.siteNode x) (Sum.inl u.1.1) := by
      cases x with
      | inl v => exact Or.inr (Or.inl ⟨v.2, u.1.2, hadj⟩)
      | inr e => exact Or.inr ⟨u.1.2, hadj⟩
    exact relBall_mono (LocalAdj ctx.s) (by decide : 1 ≤ 2) _
      (relBall_step (R := LocalAdj ctx.s) (mem_relBall_self (LocalAdj ctx.s) 0 (ctx.siteNode x)) hloc)
  · refine hunfin (.inl w) (Finset.univ.filter fun u : ctx.stageDat.V =>
      ∃ c : Fin ctx.s.q, p.mainN ctx.s.q ≤ c.1 ∧ ctx.s.realHead u.1.1 c = some w)
      (fun _ => 1) fun u hu => ?_
    obtain ⟨c, _, hrh⟩ := (Finset.mem_filter.1 hu).2
    have hadj : ctx.s.G.Adj u.1.1 w := (realHead_spec ctx.s hrh).1
    exact relBall_mono (LocalAdj ctx.s) (by decide : 1 ≤ 2) _
      (relBall_step (R := LocalAdj ctx.s) (r := 0) (w := .inl u.1.1) (mem_relBall_self (LocalAdj ctx.s) 0 (Sum.inl w)) (Or.inl hadj.symm))
  · exact hunfin (.inl (ctx.blockRep i.2))
      (Finset.univ.filter fun u : ctx.stageDat.V => 0 < ctx.s.blockWeight i.1 (.inl u.1))
      (fun u => ctx.s.blockWeight i.1 (.inl u.1))
      (fun _ hu => ctx.blockWeight_pos_dist_le_two (ctx.blockRep_mem i.2) (Finset.mem_filter.1 hu).2)
  · intro z₁ z₂ hz
    have hEq :
        (∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V =>
            ctx.stageDat.nibbleColor (ctx.nibOf z₁) u = some c.1 ∧
              ctx.s.blockWeight i.1 (.inl u.1) ≤ ((Real.log (ctx.s.q : ℝ)) ^ 2)⁻¹),
          ctx.s.blockWeight i.1 (.inl u.1)) =
        (∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V =>
            ctx.stageDat.nibbleColor (ctx.nibOf z₂) u = some c.1 ∧
              ctx.s.blockWeight i.1 (.inl u.1) ≤ ((Real.log (ctx.s.q : ℝ)) ^ 2)⁻¹),
          ctx.s.blockWeight i.1 (.inl u.1)) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hw0 : ctx.s.blockWeight i.1 (.inl u.1) = 0
      · simp [hw0]
      · have hpos : 0 < ctx.s.blockWeight i.1 (.inl u.1) :=
          lt_of_le_of_ne (ctx.s.hweight_nonneg i.1 _) (Ne.symm hw0)
        have hcol : ctx.stageDat.nibbleColor (ctx.nibOf z₁) u = ctx.stageDat.nibbleColor (ctx.nibOf z₂) u := by
          refine ctx.nibbleColor_dependsOn_localCoordBall u z₁ z₂ fun coord hc => hz coord ?_
          exact ctx.localCoordBall_subset_of_near
            (ctx.blockWeight_pos_dist_le_two (ctx.blockRep_mem i.2.1) hpos)
            (by omega : 2 + nibbleJ p ≤ nibbleJ p + 5) hc
        rw [hcol]
    simp only [stageBadEvent, Set.mem_ofPred_eq, hEq]
  · intro z₁ z₂ hz
    have hEq :
        (∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V => c.1 ∈ ctx.stageDat.menuOf (ctx.nibOf z₁) u),
          ctx.s.blockWeight i.1 (.inl u.1)) =
        (∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V => c.1 ∈ ctx.stageDat.menuOf (ctx.nibOf z₂) u),
          ctx.s.blockWeight i.1 (.inl u.1)) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hw0 : ctx.s.blockWeight i.1 (.inl u.1) = 0
      · simp [hw0]
      · have hpos : 0 < ctx.s.blockWeight i.1 (.inl u.1) :=
          lt_of_le_of_ne (ctx.s.hweight_nonneg i.1 _) (Ne.symm hw0)
        have hmem : (Sum.inl u : ctx.StageCoord) ∈
            ctx.localCoordBall (.inl (ctx.blockRep i.2.1)) (nibbleJ p + 5) := Finset.mem_filter.2 ⟨Finset.mem_univ _,
          relBall_mono (LocalAdj ctx.s) (by omega : 2 ≤ nibbleJ p + 5) _
            (ctx.blockWeight_pos_dist_le_two (ctx.blockRep_mem i.2.1) hpos)⟩
        have hueq : ctx.nibOf z₁ u = ctx.nibOf z₂ u := hz (.inl u) hmem
        unfold FrozenListData.menuOf; rw [hueq]
    simp only [stageBadEvent, Set.mem_ofPred_eq, hEq]
  · intro z₁ z₂ hz
    have hcol : ∀ u : ctx.stageDat.V, 0 < ctx.s.blockWeight i.1 (.inl u.1) →
        ctx.stageDat.nibbleColor (ctx.nibOf z₁) u = ctx.stageDat.nibbleColor (ctx.nibOf z₂) u := by
      intro u hpos
      refine ctx.nibbleColor_dependsOn_localCoordBall u z₁ z₂ fun coord hc => hz coord ?_
      exact ctx.localCoordBall_subset_of_near
        (ctx.blockWeight_pos_dist_le_two (ctx.blockRep_mem i.2.1) hpos)
        (by omega : 2 + nibbleJ p ≤ nibbleJ p + 5) hc
    have hEq : ctx.prodInc i.1 (ctx.nibOf z₁) = ctx.prodInc i.1 (ctx.nibOf z₂) := by
      unfold prodInc
      congr 1
      · refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : ctx.s.blockWeight i.1 (.inl u.1) = 0
        · simp [hu]
        · have hu_pos := lt_of_le_of_ne (ctx.s.hweight_nonneg i.1 _) (Ne.symm hu)
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : ctx.s.blockWeight i.1 (.inl v.1) = 0
          · simp [hv]
          · rw [hcol u hu_pos, hcol v (lt_of_le_of_ne (ctx.s.hweight_nonneg i.1 _) (Ne.symm hv))]
      · congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : ctx.s.blockWeight i.1 (.inl u.1) = 0
        · simp [hu]
        · rw [hcol u (lt_of_le_of_ne (ctx.s.hweight_nonneg i.1 _) (Ne.symm hu))]
    simp only [stageBadEvent, Set.mem_ofPred_eq, hEq]
  · intro z₁ z₂ hz
    have hEq : ctx.cutInc i.1 (ctx.nibOf z₁) = ctx.cutInc i.1 (ctx.nibOf z₂) := by
      unfold cutInc
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun c _ => ?_
      unfold cutSendInd
      by_cases hex : ∃ w ∈ ctx.s.blockVerts i.1, ctx.s.targetHead u.1 c = .inl w
      · obtain ⟨w, hw, htar⟩ := hex
        have hw_step : (Sum.inl w : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 1 (Sum.inl (ctx.blockRep i.2)) :=
          relBall_step (R := LocalAdj ctx.s) (r := 0) (w := .inl w)
            (mem_relBall_self (LocalAdj ctx.s) 0 (Sum.inl (ctx.blockRep i.2)))
            (Or.inr (Or.inr ⟨i.1, ctx.blockRep_mem i.2, hw⟩))
        have hu_step : (Sum.inl u.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 2 (Sum.inl (ctx.blockRep i.2)) :=
          relBall_step (R := LocalAdj ctx.s) (r := 1) (w := .inl u.1.1) hw_step
            (Or.inl (targetHead_adj_of_inl ctx.s htar).symm)
        have hcol : ctx.stageDat.nibbleColor (ctx.nibOf z₁) u = ctx.stageDat.nibbleColor (ctx.nibOf z₂) u := by
          refine ctx.nibbleColor_dependsOn_localCoordBall u z₁ z₂ fun coord hc => hz coord ?_
          exact ctx.localCoordBall_subset_of_near hu_step
            (by omega : 2 + nibbleJ p ≤ nibbleJ p + 5) hc
        rw [hcol]
      · simp [hex]
    simp only [stageBadEvent, Set.mem_ofPred_eq, hEq]

lemma stageBadEvent_prob_le (hexp : ExpJointTailStmt) {Cp : ℝ} (hCp : 0 < Cp)
    (hConcAt : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
        {α : ι → Type} [∀ i, Fintype (α i)]
        (ν : ∀ i, FinDist (α i))
        (S : Finset ι)
        (Y : (∀ i, α i) → ℝ)
        (Ydel : {i // i ∈ S} → (∀ i, α i) → ℝ)
        (G : Set (∀ i, α i))
        {A M t : ℝ},
        ProbTools.DependsOn Y S →
        EventDependsOn G S →
        (∀ i : {i // i ∈ S}, ProbTools.DependsOn (Ydel i) S) →
        (∀ (i : {i // i ∈ S}) (ω₁ ω₂ : ∀ j, α j),
          (∀ j ∈ S, j ≠ i.1 → ω₁ j = ω₂ j) → Ydel i ω₁ = Ydel i ω₂) →
        0 ≤ A → 0 ≤ M → 0 < t →
        (∀ ω ∈ G, ∑ i : {i // i ∈ S}, (Y ω - Ydel i ω) ^ 2 ≤ A) →
        (∀ ω, ∑ i : {i // i ∈ S}, (Y ω - Ydel i ω) ^ 2 ≤ M) →
        (prodDist ν).probOf {ω | t < |Y ω - (prodDist ν).expect Y|} ≤
          Cp * (A ^ (2 ^ concMom p) + M ^ (2 ^ concMom p) * (prodDist ν).probOf Gᶜ) /
            t ^ (2 ^ (concMom p + 1)))
    (ht : TailLargeD p Cp ctx.s.d ctx.s.q) (idx : ctx.StageBadIdx) :
    ctx.stageDist.probOf (ctx.stageBadEvent idx) ≤ 1 / (ctx.s.q : ℝ) ^ (tailExp p) := by
  classical
  have hq_nn : (0 : ℝ) ≤ (ctx.s.q : ℝ) := Nat.cast_nonneg _
  rcases idx with ⟨v, k, b', l⟩ | ⟨v, k, c, b', l⟩ | x | w | i | ⟨i, c⟩ | ⟨i, c⟩ | i | i
  · exact ctx.prob_bad_tails_le hCp hConcAt ht (.inl v.1) (ctx.headSetW v k.1)
      (ctx.headSetW_dist v k.1) (ctx.headSetW_card_le v k.1) b' l.1
  · exact ctx.prob_bad_tails_le hCp hConcAt ht (.inl v.1) (ctx.headSetU v k.1 c)
      (ctx.headSetU_dist v k.1 c) (ctx.headSetU_card_le v k.1 c) b' l.1
  · let Vk : Finset ctx.stageDat.V := Finset.univ.filter fun u => ctx.s.H.Adj x (.inl u.1)
    have hdist : ∀ u ∈ Vk, (Sum.inl u.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 2 (ctx.siteNode x) := by
      intro u hu
      have hadj : ctx.s.H.Adj x (.inl u.1) := (Finset.mem_filter.1 hu).2
      have hloc : LocalAdj ctx.s (ctx.siteNode x) (Sum.inl u.1.1) := by
        cases x with
        | inl v => exact Or.inr (Or.inl ⟨v.2, u.1.2, hadj⟩)
        | inr e => exact Or.inr ⟨u.1.2, hadj⟩
      exact relBall_mono (LocalAdj ctx.s) (by decide : 1 ≤ 2) _
        (relBall_step (R := LocalAdj ctx.s) (mem_relBall_self (LocalAdj ctx.s) 0 (ctx.siteNode x)) hloc)
    have hsum : ∑ _u ∈ Vk, (1 : ℝ) ≤ weightCoef p * (ctx.s.q : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hinj : Function.Injective (fun u : ctx.stageDat.V => (Sum.inl u.1 : ctx.s.Site)) :=
        fun _ _ h => Subtype.ext (Sum.inl.inj h)
      have hsub : Vk.image (fun u : ctx.stageDat.V => (Sum.inl u.1 : ctx.s.Site)) ⊆
          Finset.univ.filter fun y : ctx.s.Site => ctx.s.H.Adj x y := by
        intro y hy; rcases Finset.mem_image.1 hy with ⟨u, hu, rfl⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hu).2⟩
      have hdeg_eq : (Finset.univ.filter fun y : ctx.s.Site => ctx.s.H.Adj x y).card =
          @SimpleGraph.degree _ ctx.s.H x (by classical infer_instance) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
      have hcard_le : Vk.card ≤ @SimpleGraph.degree _ ctx.s.H x (by classical infer_instance) :=
        ((Finset.card_image_of_injective _ hinj).symm.le.trans (Finset.card_le_card hsub)).trans hdeg_eq.le
      have hdeg (y : ctx.s.Site) :
          (@SimpleGraph.degree _ ctx.s.H y (by classical infer_instance) : ℝ) ≤ weightCoef p * (ctx.s.q : ℝ) := by
        cases y with
        | inl v =>
          have hq : @SimpleGraph.degree _ ctx.s.H (.inl v) (by classical infer_instance) ≤ ctx.s.q :=
            (ctx.s.hH_deg_ord v).trans (by have := ctx.s.hq_lo; omega)
          exact (Nat.cast_le.2 hq).trans (le_mul_of_one_le_left hq_nn
            ((by norm_num : (1 : ℝ) ≤ 2).trans (weightCoef_ge_two p)))
        | inr e =>
          have hDW : p.D_e ≤ weightCoef p :=
            (by linarith : p.D_e ≤ p.D_e + 2).trans (le_max_left _ _)
          exact (ctx.s.hH_deg_early e).trans (mul_le_mul_of_nonneg_right hDW hq_nn)
      exact (Nat.cast_le.2 hcard_le).trans (hdeg x)
    exact ctx.prob_bad_unfin_weighted_le hexp hCp hConcAt ht (ctx.siteNode x) Vk hdist
      (fun _ => 1) (fun _ _ => by norm_num) (fun _ _ => by norm_num) hsum
  · let Vk : Finset ctx.stageDat.V := Finset.univ.filter fun u =>
      ∃ c : Fin ctx.s.q, p.mainN ctx.s.q ≤ c.1 ∧ ctx.s.realHead u.1.1 c = some w
    have hdist : ∀ u ∈ Vk, (Sum.inl u.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 2 (Sum.inl w) := by
      intro u hu
      obtain ⟨c, _, hrh⟩ := (Finset.mem_filter.1 hu).2
      exact relBall_mono (LocalAdj ctx.s) (by decide : 1 ≤ 2) _
        (relBall_step (R := LocalAdj ctx.s) (r := 0) (w := .inl u.1.1) (mem_relBall_self (LocalAdj ctx.s) 0 (Sum.inl w))
          (Or.inl (realHead_spec ctx.s hrh).1.symm))
    have hsum : ∑ _u ∈ Vk, (1 : ℝ) ≤ weightCoef p * (ctx.s.q : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hinj : Function.Injective (fun u : ctx.stageDat.V => u.1.1) :=
        fun _ _ h => Subtype.ext (Subtype.ext h)
      have hsub : Vk.image (fun u : ctx.stageDat.V => u.1.1) ⊆
          Finset.univ.filter fun v : Fin ctx.s.N => ctx.s.G.Adj w v := by
        intro v hv; rcases Finset.mem_image.1 hv with ⟨u, hu, rfl⟩
        obtain ⟨c, _, hrh⟩ := (Finset.mem_filter.1 hu).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (realHead_spec ctx.s hrh).1.symm⟩
      have hdeg_eq : (Finset.univ.filter fun v : Fin ctx.s.N => ctx.s.G.Adj w v).card =
          @SimpleGraph.degree _ ctx.s.G w (by classical infer_instance) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
      have h1 : Vk.card ≤ ctx.s.q :=
        ((Finset.card_image_of_injective _ hinj).symm.le.trans (Finset.card_le_card hsub)).trans <|
          (hdeg_eq.le.trans (ctx.s.hreg w).le).trans (by have := ctx.s.hq_lo; omega)
      have h2 : (Vk.card : ℝ) ≤ (ctx.s.q : ℝ) := Nat.cast_le.2 h1
      exact h2.trans (le_mul_of_one_le_left hq_nn ((by norm_num : (1 : ℝ) ≤ 2).trans (weightCoef_ge_two p)))
    exact ctx.prob_bad_unfin_weighted_le hexp hCp hConcAt ht (.inl w) Vk hdist
      (fun _ => 1) (fun _ _ => by norm_num) (fun _ _ => by norm_num) hsum
  · let Vk : Finset ctx.stageDat.V := Finset.univ.filter fun u => 0 < ctx.s.blockWeight i.1 (.inl u.1)
    have hdist : ∀ u ∈ Vk, (Sum.inl u.1.1 : LocalNode ctx.s) ∈ RelBall (LocalAdj ctx.s) 2 (Sum.inl (ctx.blockRep i.2)) :=
      fun u hu => ctx.blockWeight_pos_dist_le_two (ctx.blockRep_mem i.2) (Finset.mem_filter.1 hu).2
    have hwt0 : ∀ u ∈ Vk, 0 ≤ ctx.s.blockWeight i.1 (.inl u.1) := fun u _ => ctx.s.hweight_nonneg i.1 _
    have hwt1 : ∀ u ∈ Vk, ctx.s.blockWeight i.1 (.inl u.1) ≤ 1 := fun u _ =>
      (Finset.single_le_sum (fun i' _ => ctx.s.hweight_nonneg i' _) (Finset.mem_univ i.1)).trans
        (ctx.s.hweight_sum_blocks (.inl u.1))
    have hsum : ∑ u ∈ Vk, ctx.s.blockWeight i.1 (.inl u.1) ≤ weightCoef p * (ctx.s.q : ℝ) := by
      have hinj : Function.Injective (fun u : ctx.stageDat.V => (Sum.inl u.1 : ctx.s.Site)) :=
        fun _ _ h => Subtype.ext (Sum.inl.inj h)
      calc
        ∑ u ∈ Vk, ctx.s.blockWeight i.1 (.inl u.1)
            = ∑ x ∈ Vk.image (fun u : ctx.stageDat.V => (Sum.inl u.1 : ctx.s.Site)), ctx.s.blockWeight i.1 x :=
          (Finset.sum_image (g := fun u : ctx.stageDat.V => (Sum.inl u.1 : ctx.s.Site))
            (f := fun x => ctx.s.blockWeight i.1 x) (fun _ _ _ _ h => hinj h)).symm
        _ ≤ ∑ x : ctx.s.Site, ctx.s.blockWeight i.1 x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => ctx.s.hweight_nonneg i.1 _
        _ ≤ ctx.s.cutRatio i.1 * (ctx.s.q : ℝ) := ctx.s.hweight_sum_sites i.1
        _ ≤ weightCoef p * (ctx.s.q : ℝ) :=
          mul_le_mul_of_nonneg_right ((ctx.s.hcut_le i.1).trans
            ((by linarith : p.K ≤ p.K + 2).trans (le_max_right (p.D_e + 2) (p.K + 2)))) hq_nn
    exact ctx.prob_bad_unfin_weighted_le hexp hCp hConcAt ht (.inl (ctx.blockRep i.2)) Vk hdist
      (fun u => ctx.s.blockWeight i.1 (.inl u.1)) hwt0 hwt1 hsum
  · exact ctx.prob_bad_small_tiny_le hexp ht i.1 i.2.2 c.1
  · exact ctx.prob_bad_large_col_le ht i.1 i.2.2 c.1
  · exact ctx.prob_bad_large_prod_le hCp hConcAt ht i.1 i.2.2 (ctx.blockRep_mem i.2.1)
  · exact ctx.prob_bad_cut_traffic_le hexp ht i.1

open Classical in
private lemma fiber_sum_le {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ]
    (f : α ⊕ β → γ) (y : γ) {m n : ℕ}
    (hl : (Finset.univ.filter fun a : α => f (.inl a) = y).card ≤ m)
    (hr : (Finset.univ.filter fun b : β => f (.inr b) = y).card ≤ n) :
    (Finset.univ.filter fun x => f x = y).card ≤ m + n := by
  simpa only [Finset.card_filter, Fintype.sum_sum_type] using Nat.add_le_add hl hr

open Classical in
private lemma fiber_prod_le {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ]
    (f : α → γ) (hf : Function.Injective f) (y : γ) :
    (Finset.univ.filter fun x : α × β => f x.1 = y).card ≤ Fintype.card β := by
  rw [← Finset.card_univ (α := β)]
  refine Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _) ?_
  intro a ha b hb heq
  exact Prod.ext (hf ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)) heq

open Classical in
private lemma fiber_single_le {α γ : Type} [Fintype α] [DecidableEq γ] (f : α → γ)
    (hf : Function.Injective f) (y : γ) :
    (Finset.univ.filter fun x => f x = y).card ≤ 1 :=
  Finset.card_le_one.2 fun _ ha _ hb =>
    hf ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)

open Classical in
/-- At most `(8 * p.B + 10) * s.q` Stage-`j` bad events share any single anchor node. -/
lemma badAnchor_fiber_card_le (node : LocalNode ctx.s) :
    (Finset.univ.filter fun idx : ctx.StageBadIdx => ctx.badAnchor idx = node).card ≤
      (8 * p.B + 10) * ctx.s.q := by
  let vertex := fun v : {x : Fin ctx.s.N // x ∈ ctx.s.S} => (Sum.inl v.1 : LocalNode ctx.s)
  have hv : Function.Injective vertex := fun _ _ h => Subtype.ext (Sum.inl.inj h)
  have hsite : Function.Injective ctx.siteNode := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · exact False.elim (Sum.inl_ne_inr h)
    · exact False.elim (Sum.inr_ne_inl h)
    · exact congrArg Sum.inr (Sum.inr.inj h)
  let block := fun i : {i : Fin ctx.s.numBlocks // (ctx.s.blockVerts i).Nonempty} =>
    (Sum.inl (ctx.blockRep i.2) : LocalNode ctx.s)
  have hb : Function.Injective block := fun a b h =>
    Subtype.ext (ctx.blockRep_inj a.2 b.2 (Sum.inl.inj h))
  let cutBlock := fun (P : Fin ctx.s.numBlocks → Prop)
      (i : {i : Fin ctx.s.numBlocks // (ctx.s.blockVerts i).Nonempty ∧ P i}) =>
    (Sum.inl (ctx.blockRep i.2.1) : LocalNode ctx.s)
  have hcb (P : Fin ctx.s.numBlocks → Prop) : Function.Injective (cutBlock P) :=
    fun a b h => Subtype.ext (ctx.blockRep_inj a.2.1 b.2.1 (Sum.inl.inj h))
  have hl : Fintype.card {l : ℕ // 1 ≤ l ∧ l ≤ 2} = 2 := by
    exact (Fintype.card_of_subtype (Finset.Icc 1 2) (fun _ => Finset.mem_Icc)).trans (by decide)
  have hk : Fintype.card {k : Fin p.B // ctx.j + 1 ≤ k.1} ≤ p.B :=
    (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
  have hm : p.mainN ctx.s.q ≤ ctx.s.q := Nat.sub_le _ _
  have hQ : Fintype.card {c : Fin (p.mainN ctx.s.q) // c ∈ ctx.Qj} ≤ ctx.s.q :=
    (Fintype.card_coe ctx.Qj).le.trans (binSize_le_q p ctx.s.q ctx.jFin)
  have hW : Fintype.card ({k : Fin p.B // ctx.j + 1 ≤ k.1} × Fin 2 × {l : ℕ // 1 ≤ l ∧ l ≤ 2}) ≤
      4 * p.B := by
    calc
      _ = Fintype.card {k : Fin p.B // ctx.j + 1 ≤ k.1} * (2 * 2) := by
        simp only [Fintype.card_prod, Fintype.card_fin, hl]
      _ ≤ p.B * 4 := Nat.mul_le_mul_right 4 hk
      _ = 4 * p.B := Nat.mul_comm _ _
  have hU : Fintype.card ({k : Fin p.B // ctx.j + 1 ≤ k.1} × Fin (p.mainN ctx.s.q) ×
      Fin 2 × {l : ℕ // 1 ≤ l ∧ l ≤ 2}) ≤ 4 * p.B * ctx.s.q := by
    calc
      _ = Fintype.card {k : Fin p.B // ctx.j + 1 ≤ k.1} * (p.mainN ctx.s.q * 4) := by
        simp only [Fintype.card_prod, Fintype.card_fin, hl]
      _ ≤ p.B * (ctx.s.q * 4) := Nat.mul_le_mul hk (Nat.mul_le_mul_right 4 hm)
      _ = _ := by ring
  refine le_trans (b := 4 * p.B + (4 * p.B * ctx.s.q + (1 + (1 + (1 +
      (ctx.s.q + (ctx.s.q + (1 + 1)))))))) ?_ ?_
  · refine fiber_sum_le ctx.badAnchor node ?_ ?_
    · exact (fiber_prod_le vertex hv node).trans hW
    apply fiber_sum_le
    · exact (fiber_prod_le vertex hv node).trans hU
    apply fiber_sum_le
    · exact fiber_single_le ctx.siteNode hsite node
    apply fiber_sum_le
    · exact fiber_single_le _ Sum.inl_injective node
    apply fiber_sum_le
    · exact fiber_single_le block hb node
    apply fiber_sum_le
    · exact (fiber_prod_le _ (hcb (fun i => ctx.s.cutRatio i < TCC4Params.κ)) node).trans hQ
    apply fiber_sum_le
    · exact (fiber_prod_le _ (hcb (fun i => TCC4Params.κ ≤ ctx.s.cutRatio i)) node).trans hQ
    apply fiber_sum_le
    · exact fiber_single_le _ (hcb (fun i => TCC4Params.κ ≤ ctx.s.cutRatio i)) node
    · exact fiber_single_le block hb node
  · have hq : 1 ≤ ctx.s.q := (by decide : 1 ≤ 3).trans ctx.hlarge.hq_ge3
    have hB : 4 * p.B ≤ 4 * p.B * ctx.s.q := by
      simpa using Nat.mul_le_mul_left (4 * p.B) hq
    linarith only [hB, hq]

/-- Uniform LLL dependency degree bound (independent of `N`, `numBlocks`, `numEarly`). -/
def lllDepBound (p : TCC4Params) (q : ℕ) : ℕ :=
  (8 * p.B + 10) * (degCoef p) ^ (2 * nibbleJ p + 10) * q ^ (2 * nibbleJ p + 11)

open Classical in
lemma stageBad_dep_deg_le (idx : ctx.StageBadIdx) :
    (Finset.univ.filter fun j : ctx.StageBadIdx => j ≠ idx ∧ ¬ Disjoint (ctx.badSupp idx) (ctx.badSupp j)).card ≤
      lllDepBound p ctx.s.q := by
  let R : ℕ := nibbleJ p + 5
  have hsub : (Finset.univ.filter fun j : ctx.StageBadIdx => j ≠ idx ∧ ¬ Disjoint (ctx.badSupp idx) (ctx.badSupp j)) ⊆
      (RelBall (LocalAdj ctx.s) (2 * R) (ctx.badAnchor idx)).biUnion fun node =>
        Finset.univ.filter fun j : ctx.StageBadIdx => ctx.badAnchor j = node := by
    intro j hj
    have hnd : ¬ Disjoint (ctx.badSupp idx) (ctx.badSupp j) := (Finset.mem_filter.1 hj).2.2
    rcases Finset.not_disjoint_iff.1 hnd with ⟨c, hc1, hc2⟩
    have h1 : ctx.coordNode c ∈ RelBall (LocalAdj ctx.s) R (ctx.badAnchor idx) := (Finset.mem_filter.1 hc1).2
    have h2 : ctx.coordNode c ∈ RelBall (LocalAdj ctx.s) R (ctx.badAnchor j) := (Finset.mem_filter.1 hc2).2
    have h2s : ctx.badAnchor j ∈ RelBall (LocalAdj ctx.s) R (ctx.coordNode c) :=
      relBall_symm (LocalAdj_symm ctx.s) R h2
    have htr : ctx.badAnchor j ∈ RelBall (LocalAdj ctx.s) (2 * R) (ctx.badAnchor idx) := by
      rw [two_mul]
      exact relBall_trans (R := LocalAdj ctx.s) (r₁ := R) (r₂ := R) h1 h2s
    exact Finset.mem_biUnion.2 ⟨ctx.badAnchor j, htr, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  have hball : (RelBall (LocalAdj ctx.s) (2 * R) (ctx.badAnchor idx)).card ≤
      (degCoef p) ^ (2 * R) * ctx.s.q ^ (2 * R) := by
    have h1 := (ctx.localNodeBall_card_le (ctx.badAnchor idx) (2 * R)).trans
      (Nat.pow_le_pow_left (localMaxDeg_add_one_le ctx.s) _)
    rwa [Nat.mul_pow] at h1
  calc
    (Finset.univ.filter fun j : ctx.StageBadIdx => j ≠ idx ∧ ¬ Disjoint (ctx.badSupp idx) (ctx.badSupp j)).card
        ≤ ∑ node ∈ RelBall (LocalAdj ctx.s) (2 * R) (ctx.badAnchor idx),
            (Finset.univ.filter fun j : ctx.StageBadIdx => ctx.badAnchor j = node).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _node ∈ RelBall (LocalAdj ctx.s) (2 * R) (ctx.badAnchor idx), ((8 * p.B + 10) * ctx.s.q) :=
      Finset.sum_le_sum fun node _ => ctx.badAnchor_fiber_card_le node
    _ = (RelBall (LocalAdj ctx.s) (2 * R) (ctx.badAnchor idx)).card * ((8 * p.B + 10) * ctx.s.q) := by
      rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ((degCoef p) ^ (2 * R) * ctx.s.q ^ (2 * R)) * ((8 * p.B + 10) * ctx.s.q) :=
      Nat.mul_le_mul_right _ hball
    _ = lllDepBound p ctx.s.q := by
      unfold lllDepBound
      change ((degCoef p) ^ (2 * (nibbleJ p + 5)) * ctx.s.q ^ (2 * (nibbleJ p + 5))) * _ = _
      rw [show 2 * (nibbleJ p + 5) = 2 * nibbleJ p + 10 by omega,
        show 2 * nibbleJ p + 11 = (2 * nibbleJ p + 10) + 1 by omega, pow_succ ctx.s.q (2 * nibbleJ p + 10)]
      ring

/-! ### 4. Constructing `OrdinaryStageState ctx.s (ctx.j + 1)` from the LLL Witness -/

open Classical in
private lemma previous_blank_filter (z : ctx.StageSample) {k : Fin p.B} (hk : k.1 < ctx.j)
    (S : Finset {v : Fin ctx.s.N // v ∈ ctx.s.S}) (hs : ∀ u ∈ S, ctx.st.ordStage u = k) :
    S.filter (fun u => ctx.nextF_ord z u = none) = S.filter (fun u => ctx.st.f_ord u = none) :=
  Finset.filter_congr fun u hu => by rw [ctx.nextF_ord_eq_prev_of_stage_lt z hk (hs u hu)]

open Classical in
private lemma active_sum_filter (P : {v : Fin ctx.s.N // v ∈ ctx.s.S} → Prop)
    (wt : {v : Fin ctx.s.N // v ∈ ctx.s.S} → ℝ) [DecidablePred P]
    {d : DecidablePred (fun u : ctx.stageDat.V => P u.1)} :
    (∑ u ∈ @Finset.filter _ _ d Finset.univ, wt u.1) =
      ∑ u ∈ ctx.Vj.filter P, wt u := by
  refine Finset.sum_bij (fun u _ => u.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  · intro u hu
    exact Finset.mem_filter.2 ⟨u.2, (Finset.mem_filter.1 hu).2⟩
  · intro u hu
    obtain ⟨huV, huP⟩ := Finset.mem_filter.1 hu
    exact ⟨⟨u, huV⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, huP⟩, rfl⟩

open Classical in
private lemma active_blank_count (z : ctx.StageSample) (P : {v : Fin ctx.s.N // v ∈ ctx.s.S} → Prop)
    [DecidablePred P]
    (h : (∑ _u ∈ (Finset.univ.filter (fun u : ctx.stageDat.V => P u.1)).filter
            (fun u => ctx.nextF_ord z u.1 = none), (1 : ℝ)) ≤
          7 / 1000 * p.η * (∑ _u ∈ Finset.univ.filter (fun u : ctx.stageDat.V => P u.1), (1 : ℝ)) +
            (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ)) :
    (((ctx.Vj.filter P).filter (fun u => ctx.nextF_ord z u = none)).card : ℝ) ≤
      7 / 1000 * p.η * ((ctx.Vj.filter P).card : ℝ) + (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) := by
  rw [Finset.filter_filter] at h ⊢
  rw [ctx.active_sum_filter (fun u => P u ∧ ctx.nextF_ord z u = none) (fun _ => 1),
    ctx.active_sum_filter P (fun _ => 1)] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  convert h

private lemma ordWeight_of_empty {i : Fin ctx.s.numBlocks} (hi : ctx.s.blockVerts i = ∅)
    (u : {v : Fin ctx.s.N // v ∈ ctx.s.S}) : ctx.s.blockWeight i (.inl u) = 0 := by
  refine le_antisymm ?_ (ctx.s.hweight_nonneg i _)
  apply le_of_not_gt
  intro hp
  obtain ⟨_, _, w, hw, _⟩ := ctx.s.hweight_support i (.inl u) hp
  exact Finset.notMem_empty w (hi ▸ hw)

private lemma stage_log_pos : 0 < Real.log (ctx.s.q : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (by have := ctx.hlarge.hq_ge3; omega : 1 < ctx.s.q)

open Classical in
/-- Assemble `OrdinaryStageState ctx.s (ctx.j + 1)` from a sample `z` avoiding every `stageBadEvent`. -/
def buildNextState (z : ctx.StageSample) (hgood : ∀ idx : ctx.StageBadIdx, z ∉ ctx.stageBadEvent idx) :
    OrdinaryStageState ctx.s (ctx.j + 1) where
  hj_le := ctx.hj
  ordStage := ctx.st.ordStage
  earlyStage := ctx.st.earlyStage
  cap := ctx.st.cap
  V_rem := ctx.st.V_rem
  L_rem := ctx.st.L_rem
  f_pilot := ctx.st.f_pilot
  pilotBlanks := ctx.st.pilotBlanks
  hpilot_proper := ctx.st.hpilot_proper
  hpilot_dom := ctx.st.hpilot_dom
  hpilot_blanks_sub := ctx.st.hpilot_blanks_sub
  hpilot_blanks_cover := ctx.st.hpilot_blanks_cover
  hL_rem_def := ctx.st.hL_rem_def
  hlist_credit := ctx.st.hlist_credit
  hdeg_credit := ctx.st.hdeg_credit
  haligned_head := ctx.st.haligned_head
  hreserve_flags := ctx.st.hreserve_flags
  hearly_stage_deg := ctx.st.hearly_stage_deg
  hblock_stage_weight := ctx.st.hblock_stage_weight
  hpilot_bin_mass := ctx.st.hpilot_bin_mass
  hcut_layout_E := ctx.st.hcut_layout_E
  hhead_types_W := ctx.st.hhead_types_W
  hhead_types_U := ctx.st.hhead_types_U
  hpilot_blank_deg := ctx.st.hpilot_blank_deg
  hpilot_blank_res_head := ctx.st.hpilot_blank_res_head
  hpilot_blank_block := ctx.st.hpilot_blank_block
  f_ord := ctx.nextF_ord z
  I_aux := ctx.nextI_aux z
  hf_proper := ctx.nextF_ord_proper z
  hf_extends_pilot := ctx.nextF_ord_extends_pilot z
  hf_dom := ctx.nextF_ord_dom z
  hload_le_aux := ctx.next_load_le_aux z
  haux_le_cap := ctx.nextI_aux_le_cap z
  htails_W := fun v k hk b' l hl1 hl2 => by
    exact ctx.next_tails_of_conc z (ctx.headSetW v k) b' hl1 hl2
      (fun l' hl1' hl2' => ctx.st.htails_W v k (by omega) b' l' hl1' hl2')
      (not_lt.1 (hgood (.inl (v, ⟨k, hk⟩, b', ⟨l, hl1, by omega⟩))))
  htails_U := fun v k hk c b' l hl1 hl2 => by
    exact ctx.next_tails_of_conc z (ctx.headSetU v k c) b' hl1 hl2
      (fun l' hl1' hl2' => ctx.st.htails_U v k (by omega) c b' l' hl1' hl2')
      (not_lt.1 (hgood (.inr (.inl (v, ⟨k, hk⟩, c, b', ⟨l, hl1, by omega⟩)))))
  hord_unfin_deg := fun x k hk => by
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hlt | heq
    · intro Vk
      rw [ctx.previous_blank_filter z hlt Vk (fun _ hu => (Finset.mem_filter.1 hu).2.2.2)]
      exact ctx.st.hord_unfin_deg x k hlt
    · have hk_eq : k = ctx.jFin := Fin.ext heq
      subst k
      intro Vk
      let P := fun u : {v : Fin ctx.s.N // v ∈ ctx.s.S} => ctx.s.H.Adj x (.inl u)
      have hV : Vk = ctx.Vj.filter P := by
        ext u
        simp [Vk, Vj, P]; tauto
      rw [hV]
      apply ctx.active_blank_count z P
      have hx := hgood (.inr (.inr (.inl x)))
      simp only [stageBadEvent, Set.mem_ofPred_eq, not_lt] at hx
      convert hx
  hord_unfin_res_head := fun w k hk => by
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hlt | heq
    · intro Vk
      rw [ctx.previous_blank_filter z hlt Vk (fun _ hu => (Finset.mem_filter.1 hu).2.2.1)]
      exact ctx.st.hord_unfin_res_head w k hlt
    · have hk_eq : k = ctx.jFin := Fin.ext heq
      subst k
      intro Vk
      let P := fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} =>
        ∃ c : Fin ctx.s.q, p.mainN ctx.s.q ≤ c.1 ∧ ctx.s.realHead u.1 c = some w
      have hV : Vk = ctx.Vj.filter P := by
        ext u
        simp [Vk, Vj, P]; tauto
      rw [hV]
      apply ctx.active_blank_count z P
      have hw := hgood (.inr (.inr (.inr (.inl w))))
      simp only [stageBadEvent, Set.mem_ofPred_eq, not_lt] at hw
      convert hw
  hord_unfin_block := fun i k hk => by
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hlt | heq
    · intro Vk
      rw [ctx.previous_blank_filter z hlt Vk (fun _ hu => (Finset.mem_filter.1 hu).2.2)]
      exact ctx.st.hord_unfin_block i k hlt
    · have hk_eq : k = ctx.jFin := Fin.ext heq
      subst k
      intro Vk
      have hV : Vk = ctx.Vj := by ext u; simp [Vk, Vj]
      rw [hV]
      rcases (ctx.s.blockVerts i).eq_empty_or_nonempty with hemp | hne
      · have hlog := ctx.stage_log_pos
        simp [ctx.ordWeight_of_empty hemp]; positivity
      · let wt := fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} => ctx.s.blockWeight i (.inl u)
        let blank := fun u : {x : Fin ctx.s.N // x ∈ ctx.s.S} => ctx.nextF_ord z u = none
        have hpos (S : Finset ctx.stageDat.V) :
            (∑ u ∈ S.filter (fun u => 0 < wt u.1), wt u.1) = ∑ u ∈ S, wt u.1 := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hn => ?_
          exact le_antisymm (le_of_not_gt (fun hp => hn (Finset.mem_filter.2 ⟨hu, hp⟩)))
            (ctx.s.hweight_nonneg i _)
        have hbad :
            (∑ u ∈ (Finset.univ.filter (fun u : ctx.stageDat.V => 0 < wt u.1)).filter
                (fun u => blank u.1), wt u.1) ≤
              7 / 1000 * p.η * (∑ u ∈ Finset.univ.filter (fun u : ctx.stageDat.V => 0 < wt u.1), wt u.1) +
                (ctx.s.q : ℝ) / Real.log (ctx.s.q : ℝ) :=
          not_lt.1 (hgood (.inr (.inr (.inr (.inr (.inl ⟨i, hne⟩))))))
        rw [Finset.filter_comm, hpos (Finset.univ.filter fun u : ctx.stageDat.V => blank u.1),
          hpos Finset.univ, ctx.active_sum_filter blank wt,
          Finset.sum_coe_sort ctx.Vj wt] at hbad
        convert hbad
  hsmall_pilot_light := ctx.st.hsmall_pilot_light
  hsmall_ord_light := fun i hi c => by
    refine ctx.next_small_ord_light_of_tiny z i hi c fun hcQ => ?_
    rcases (ctx.s.blockVerts i).eq_empty_or_nonempty with hemp | hne
    · simp [ctx.ordWeight_of_empty hemp, TCC4Params.b]; norm_num
    · exact not_lt.1 (hgood (.inr (.inr (.inr (.inr (.inr (.inl (⟨i, hne, hi⟩, ⟨c, hcQ⟩))))))))
  hpilot_large_col_mass := ctx.st.hpilot_large_col_mass
  hlarge_col_mass := fun i hi c => by
    refine ctx.next_large_col_mass_of_prosp z i hi c fun hcQ => ?_
    rcases (ctx.s.blockVerts i).eq_empty_or_nonempty with hemp | hne
    · simp [ctx.ordWeight_of_empty hemp]; positivity
    · exact not_lt.1 (hgood (.inr (.inr (.inr (.inr (.inr (.inr (.inl (⟨i, hne, hi⟩, ⟨c, hcQ⟩)))))))))
  hlarge_prod := fun i hi => by
    rcases (ctx.s.blockVerts i).eq_empty_or_nonempty with hemp | hne
    · intro X P
      have hlog := ctx.stage_log_pos
      simp [X, P, ctx.ordWeight_of_empty hemp]; positivity
    · exact ctx.next_large_prod_of_conc z i hi
        (not_lt.1 (hgood (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, hne, hi⟩))))))))))
  hcut_traffic := fun i => by
    rcases (ctx.s.blockVerts i).eq_empty_or_nonempty with hemp | hne
    · intro E_cut
      rw [hemp, Finset.sum_empty, Nat.cast_zero]
      have hsum : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin p.B => k.1 < ctx.j + 1),
          (p.hstar : ℝ) * (E_cut k : ℝ) / (binSize p ctx.s.q k : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hγ : 0 ≤ TCC4Params.γ := by norm_num [TCC4Params.γ]
      have hD := p.Dstar_pos
      have hK := p.K_pos
      have hζ := p.hζ_pos
      positivity
    · exact ctx.next_cut_traffic_of_bound z i
        (not_lt.1 (hgood (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨i, hne⟩))))))))))

end StageCtx

/-- Main Stage-`j → j + 1` advancement theorem realizing `TCC4.M3Stmt`. -/
theorem m3_advance : TCC4.M3Stmt := by
  classical
  intro hConc hexp p
  obtain ⟨Cp, hCp, hConcAt⟩ := local_concentration_tail_on_support hConc (concMom p)
  obtain ⟨d₁, hd₁⟩ := exists_tailLargeD p hCp
  let Clll : ℕ := 3 * ((8 * p.B + 10) * (degCoef p) ^ (2 * nibbleJ p + 10) + 1) + 10
  refine ⟨max d₁ Clll, fun s hd j hj st => ?_⟩
  have ht : TailLargeD p Cp s.d s.q := hd₁ s ((le_max_left d₁ Clll).trans hd)
  let ctx : StageCtx p := ⟨s, j, hj, st, ht.hstage⟩
  have hq_ge : Clll ≤ s.q := ((le_max_right d₁ Clll).trans hd).trans (by have := s.hq_lo; omega)
  have hq_pos : (0 : ℝ) < (s.q : ℝ) := by exact_mod_cast (by have := ht.hstage.hq_ge3; omega : 0 < s.q)
  have hlll : Real.exp 1 * (1 / (s.q : ℝ) ^ (tailExp p)) * ((StageCtx.lllDepBound p s.q : ℝ) + 1) ≤ 1 := by
    have he_lt3 : Real.exp 1 < 3 := by linarith [exp_1_lt_272]
    have hq_ge1 : (1 : ℝ) ≤ (s.q : ℝ) := by exact_mod_cast (by have := ht.hstage.hq_ge3; omega : 1 ≤ s.q)
    have hdep_le : (StageCtx.lllDepBound p s.q : ℝ) + 1 ≤
        ((8 * p.B + 10 : ℝ) * (degCoef p : ℝ) ^ (2 * nibbleJ p + 10) + 1) *
          (s.q : ℝ) ^ (2 * nibbleJ p + 11) := by
      have hcast : (StageCtx.lllDepBound p s.q : ℝ) =
          (8 * p.B + 10 : ℝ) * (degCoef p : ℝ) ^ (2 * nibbleJ p + 10) *
            (s.q : ℝ) ^ (2 * nibbleJ p + 11) := by
        simp [StageCtx.lllDepBound]
      have h1 : (1 : ℝ) ≤ (s.q : ℝ) ^ (2 * nibbleJ p + 11) := one_le_pow₀ hq_ge1
      linarith
    have hq_C : 3 * ((8 * p.B + 10 : ℝ) * (degCoef p : ℝ) ^ (2 * nibbleJ p + 10) + 1) ≤ (s.q : ℝ) ^ 2 := by
      have h1 : 3 * ((8 * p.B + 10 : ℝ) * (degCoef p : ℝ) ^ (2 * nibbleJ p + 10) + 1) ≤ (s.q : ℝ) := by
        have hnat : 3 * ((8 * p.B + 10) * (degCoef p) ^ (2 * nibbleJ p + 10) + 1) ≤ s.q :=
          (Nat.le_add_right _ 10).trans hq_ge
        exact_mod_cast hnat
      exact h1.trans (by simpa [sq] using le_mul_of_one_le_right hq_pos.le hq_ge1)
    have hpow : (s.q : ℝ) ^ (tailExp p) = (s.q : ℝ) ^ 2 * (s.q : ℝ) ^ (2 * nibbleJ p + 11) := by
      unfold tailExp; rw [show 2 * nibbleJ p + 13 = 2 + (2 * nibbleJ p + 11) by omega, pow_add]
    have hnum : Real.exp 1 * ((StageCtx.lllDepBound p s.q : ℝ) + 1) ≤ (s.q : ℝ) ^ (tailExp p) := by
      calc
        Real.exp 1 * ((StageCtx.lllDepBound p s.q : ℝ) + 1)
            ≤ 3 * (((8 * p.B + 10 : ℝ) * (degCoef p : ℝ) ^ (2 * nibbleJ p + 10) + 1) *
                (s.q : ℝ) ^ (2 * nibbleJ p + 11)) :=
          mul_le_mul he_lt3.le hdep_le (by positivity) (by norm_num)
        _ = (3 * ((8 * p.B + 10 : ℝ) * (degCoef p : ℝ) ^ (2 * nibbleJ p + 10) + 1)) *
              (s.q : ℝ) ^ (2 * nibbleJ p + 11) := by ring
        _ ≤ (s.q : ℝ) ^ 2 * (s.q : ℝ) ^ (2 * nibbleJ p + 11) :=
          mul_le_mul_of_nonneg_right hq_C (by positivity)
        _ = (s.q : ℝ) ^ (tailExp p) := hpow.symm
    have hrew : Real.exp 1 * (1 / (s.q : ℝ) ^ (tailExp p)) * ((StageCtx.lllDepBound p s.q : ℝ) + 1) =
        Real.exp 1 * ((StageCtx.lllDepBound p s.q : ℝ) + 1) / (s.q : ℝ) ^ (tailExp p) := by ring
    rw [hrew, div_le_one (pow_pos hq_pos _)]
    exact hnum
  have hres := prodDist_symmetric_lll_exp (ι := ctx.StageBadIdx) (κ := ctx.StageCoord) (α := ctx.StageVal)
    (p := 1 / (s.q : ℝ) ^ tailExp p) (d := StageCtx.lllDepBound p s.q)
    ctx.stageCoordDist ctx.stageBadEvent ctx.badSupp
    (fun idx => ctx.stageBadEvent_dependsOn idx)
    (fun idx => ctx.stageBadEvent_prob_le hexp hCp hConcAt ht idx)
    (fun idx => by
      refine le_trans (le_of_eq (congrArg Finset.card ?_)) (ctx.stageBad_dep_deg_le idx)
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    hlll
  exact ⟨ctx.buildNextState hres.2.choose hres.2.choose_spec⟩

end

end TCC4.M3
