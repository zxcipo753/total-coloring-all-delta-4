module

public import TCC4.M3_OrdinaryStages.FrozenListNibble.OnlineModel
public import TCC4.M3_OrdinaryStages.ClockEnclosure
public import TCC4.M3_OrdinaryStages.DiscreteThreshold
public import TCC4.ProbTools.Concentration

@[expose] public section

/-!
# Frozen-List Nibble (Lemma 5.2): Vacancy, Marginal, Joint & Sampled-Graph Bounds

Completes Lemma 5.2 from `OnlineModel`:
1. Conditional shortage (`≤ √h / l_t`), collision (`≤ d₀ / l_t`), vacancy, and marginal (`≤ 1 / h`)
   bounds under `GoodLayoutAt lay v`.
2. Bad-layout Chernoff tail `Pr(¬ GoodLayoutAt lay v | lay v = lv) ≤ h * T * exp(-c_α * h)`.
3. Unconditional Lemma 5.2 theorems on `dat.nibbleDist`:
   - `nibble_vacancy_bound` (and asymptotic `< 0.003 * η` for `q ≥ q₀(p)`),
   - `nibble_marginal_bound`: `Pr(nibbleColor v = some c) ≤ (1 + h² T exp(-c_α h)) / L`,
   - `nibble_joint_bound`: `Pr(∀ v ∈ S, nibbleColor v = some (col v)) ≤ (log(2/α) / L)^|S|`.
4. Sampled-graph and prospective menu-hit Chernoff tails (`menu_disjoint_sum_rpow_tail`,
   `menu_hit_single_rpow_tail`, `sampDeg_rpow_tail`, `relBall_card_le`) for Stage-`j` concentration.
-/

namespace TCC4.M3

open scoped BigOperators
open TCC4 TCC4.ProbTools

noncomputable section

/-! ### 1. Finite-Space Cauchy–Schwarz & Graph-Ball Cardinality -/

lemma expect_abs_sq_le_expect_sq {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (Z : Ω → ℝ) :
    (μ.expect (fun ω => |Z ω|)) ^ 2 ≤ μ.expect (fun ω => (Z ω) ^ 2) := by
  let m : ℝ := μ.expect (fun ω => |Z ω|)
  have hnn : 0 ≤ μ.expect (fun ω => (|Z ω| - m) ^ 2) :=
    μ.expect_nonneg fun ω => sq_nonneg _
  have hexp : (fun ω => (|Z ω| - m) ^ 2) =
      fun ω => (Z ω) ^ 2 - 2 * m * |Z ω| + m ^ 2 := by
    ext ω; rw [sub_sq, sq_abs]; ring
  rw [hexp, μ.expect_add, μ.expect_sub, μ.expect_const_mul, μ.expect_const] at hnn
  dsimp only [m] at hnn
  linarith

lemma expect_abs_le_sqrt_expect_sq {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (Z : Ω → ℝ) :
    μ.expect (fun ω => |Z ω|) ≤ Real.sqrt (μ.expect (fun ω => (Z ω) ^ 2)) := by
  have h1 := expect_abs_sq_le_expect_sq μ Z
  have hnn : 0 ≤ μ.expect (fun ω => |Z ω|) := μ.expect_nonneg fun ω => abs_nonneg _
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt h1

/-- Single-coordinate Fubini identity for event probabilities under `prodDist`. -/
lemma prodDist_probOf_split_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (d : ∀ i, FinDist (α i)) (i₀ : ι) (E : Set (∀ i, α i)) :
    (prodDist d).probOf E =
      ∑ a : α i₀, (d i₀).prob a *
        (prodDist (fun i : {i // i ≠ i₀} => d i.1)).probOf {y | insertCoord i₀ a y ∈ E} := by
  rw [← FinDist.expect_ind, prodDist_expect_split_one d i₀]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [← FinDist.expect_ind]
  refine Finset.sum_congr rfl fun y _ => ?_
  classical
  by_cases h : insertCoord i₀ a y ∈ E <;> simp [FinDist.ind, h]

open Classical in
/-- If every vertex in `RelBall R r w` has `R`-degree at most `Δ`, then `|RelBall R r w| ≤ (Δ + 1)^r`. -/
lemma relBall_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (w : V) (Δ : ℕ) :
    ∀ r : ℕ,
      (∀ u ∈ RelBall R r w, (Finset.univ.filter fun v : V => R u v).card ≤ Δ) →
      (RelBall R r w).card ≤ (Δ + 1) ^ r
  | 0, _ => by
      classical
      have h0 : RelBall R 0 w = {w} := rfl
      rw [h0, Finset.card_singleton, pow_zero]
  | r + 1, hdeg => by
      classical
      have hsub : RelBall R (r + 1) w ⊆
          (RelBall R r w).biUnion (fun u => insert u (Finset.univ.filter fun v : V => R u v)) := by
        intro v hv
        have hstep : RelBall R (r + 1) w =
            RelBall R r w ∪ (RelBall R r w).biUnion (fun u => Finset.univ.filter fun x : V => R u x) := rfl
        rw [hstep, Finset.mem_union, Finset.mem_biUnion] at hv
        rw [Finset.mem_biUnion]
        rcases hv with hv0 | ⟨u, hu, hvu⟩
        · exact ⟨v, hv0, Finset.mem_insert_self v _⟩
        · exact ⟨u, hu, Finset.mem_insert_of_mem hvu⟩
      have hprev : ∀ u ∈ RelBall R r w, (Finset.univ.filter fun v : V => R u v).card ≤ Δ :=
        fun u hu => hdeg u (relBall_mono R (Nat.le_succ r) w hu)
      calc
        (RelBall R (r + 1) w).card
            ≤ ((RelBall R r w).biUnion (fun u => insert u (Finset.univ.filter fun v : V => R u v))).card :=
          Finset.card_le_card hsub
        _ ≤ ∑ u ∈ RelBall R r w, (insert u (Finset.univ.filter fun v : V => R u v)).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ RelBall R r w, (Δ + 1) := by
          refine Finset.sum_le_sum fun u hu => ?_
          exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hprev u hu) 1)
        _ = (RelBall R r w).card * (Δ + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (Δ + 1) ^ r * (Δ + 1) := Nat.mul_le_mul_right _ (relBall_card_le R w Δ r hprev)
        _ = (Δ + 1) ^ (r + 1) := (pow_succ _ _).symm

/-- Decay rate constant `c_α = ((α / 8)^2 / (2 + α / 8)) * δ > 0` for Lemma 5.2 bad-layout tails. -/
def nibbleBadRate (p : TCC4Params) : ℝ :=
  ((p.α / 8) ^ 2 / (2 + p.α / 8)) * nibbleDelta p

lemma nibbleBadRate_pos (p : TCC4Params) : 0 < nibbleBadRate p := by
  unfold nibbleBadRate
  have hα := p.α_pos
  have hδ := nibbleDelta_pos p
  positivity

namespace FrozenListData

variable {p : TCC4Params} {q D L : ℕ} (dat : FrozenListData p q D L)

/-! ### 2. Conditional Online Shortage, Collision, Vacancy & Marginal Bounds -/

/-- Under `GoodLayoutAt lay v` and `(lay v).2.1 < J`, the conditional shortage probability is at most
`√h / l_{time v}`. -/
theorem online_shortage_le {lay : dat.Layout} {v : dat.V} (hgood : dat.GoodLayoutAt lay v)
    (hlt : (lay v).2.1 < nibbleJ p) :
    dat.onlineFlatDist.probOf
        {onl | dat.propChoice (dat.joinLO lay onl) ⟨(lay v).2.1, hlt⟩ v = none} ≤
      Real.sqrt (nibbleH q : ℝ) / nibbleL p q (lay v).2.1 := by
  classical
  let t : ℕ := (lay v).2.1
  let tFin : Fin (nibbleJ p) := ⟨t, hlt⟩
  let S : Finset dat.OnlineCoord := dat.pastCoords lay t
  let onl₀ : ∀ idx : dat.OnlineCoord, dat.OnlineVal idx :=
    fun idx => Classical.choice (FinDist.nonempty (dat.onlineCoordDist idx))
  let y₀ : (idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1 := fun idx => onl₀ idx.1
  have hL_pos : 0 < nibbleL p q t :=
    lt_of_lt_of_le (by norm_num) (nibbleL_lower_and_bounds dat.hlargeQ t hlt.le).2.2.1
  have hprob_le_exp :
      dat.onlineFlatDist.probOf {onl | dat.propChoice (dat.joinLO lay onl) tFin v = none} ≤
        dat.onlineFlatDist.expect (fun onl =>
          |((dat.liveSet (dat.joinLO lay onl) t v).card : ℝ) - nibbleL p q t| / nibbleL p q t) := by
    rw [show dat.onlineFlatDist = prodDist dat.onlineCoordDist from rfl,
      prodDist_probOf_fubini (S := S), prodDist_expect_fubini (S := S)]
    refine Finset.sum_le_sum fun x _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (FinDist.nonneg _ _)
    let νRest := fun idx : {idx : dat.OnlineCoord // idx ∉ S} => dat.onlineCoordDist idx.1
    let liveAt : Finset dat.Q := dat.liveSet (dat.joinLO lay (combine S x y₀)) t v
    have hlive_const : ∀ y : (idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1,
        dat.liveSet (dat.joinLO lay (combine S x y)) t v = liveAt := fun y =>
      dat.liveSet_dependsOn_pastCoords lay t v _ _ fun idx hidx => by
        have hidx' : idx ∈ S := hidx
        simp [combine, hidx']
    have hexp_const :
        (prodDist νRest).expect (fun y =>
          |((dat.liveSet (dat.joinLO lay (combine S x y)) t v).card : ℝ) - nibbleL p q t| / nibbleL p q t) =
        |(liveAt.card : ℝ) - nibbleL p q t| / nibbleL p q t := by
      have hf : (fun y => |((dat.liveSet (dat.joinLO lay (combine S x y)) t v).card : ℝ) - nibbleL p q t| /
          nibbleL p q t) = fun _ => |(liveAt.card : ℝ) - nibbleL p q t| / nibbleL p q t := by
        ext y; rw [hlive_const y]
      rw [hf, FinDist.expect_const]
    rw [hexp_const]
    let idxV : {idx : dat.OnlineCoord // idx ∉ S} := ⟨.inl v, by simp [S, pastCoords, t]⟩
    let E0 : Set (dat.OnlineVal idxV.1) :=
      {val | dat.propFromLive (fun _ => true)
        (dat.joinLO lay (insertCoord (.inl v) val (fun c' => onl₀ c'.1))) tFin v liveAt = none}
    have hEqV :
        {y : (idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1 |
          combine S x y ∈ {onl | dat.propChoice (dat.joinLO lay onl) tFin v = none}} =
        {y | y idxV ∈ E0} := by
      ext y
      simp only [Set.mem_ofPred_eq, E0]
      unfold propChoice propChoiceGen
      rw [show dat.liveSetGen (fun _ => true) (dat.joinLO lay (combine S x y)) t v = liveAt from hlive_const y]
      have hp_eq := dat.propFromLive_joinLO_dependsOn lay tFin v liveAt
        (combine S x y) (insertCoord (.inl v) (y idxV) (fun c' => onl₀ c'.1))
        (fun coord hc => by rw [Finset.mem_singleton.1 hc]; simp [combine, idxV.2, insertCoord, idxV])
      dsimp only at hp_eq
      rw [hp_eq]
    change (prodDist νRest).probOf _ ≤ _
    rw [hEqV, prodDist_probOf_coord νRest idxV]
    have hsub : liveAt ⊆ (lay v).1.1 := dat.liveSetGen_subset_menu _ (dat.joinLO lay (combine S x y₀)) t v
    change (dat.onlineCoordDist (.inl v)).probOf _ ≤ _
    rw [dat.propFromLive_coord_prob_none rfl hsub onl₀]
    have hmax_pos : 0 < max (liveAt.card : ℝ) (nibbleL p q t) := lt_of_lt_of_le hL_pos (le_max_right _ _)
    by_cases hle : (liveAt.card : ℝ) ≤ nibbleL p q t
    · rw [max_eq_right hle, one_sub_div hL_pos.ne']
      refine div_le_div_of_nonneg_right ?_ hL_pos.le
      have hneg : (liveAt.card : ℝ) - nibbleL p q t ≤ 0 := sub_nonpos.2 hle
      rw [abs_of_nonpos hneg]
      linarith
    · push Not at hle
      rw [max_eq_left hle.le, div_self (lt_trans hL_pos hle).ne', sub_self]
      exact div_nonneg (abs_nonneg _) hL_pos.le
  have hvar := (dat.liveSet_mean_and_var hgood hlt.le le_rfl).2
  have hcs := expect_abs_le_sqrt_expect_sq dat.onlineFlatDist
    (fun onl => ((dat.liveSet (dat.joinLO lay onl) t v).card : ℝ) - nibbleL p q t)
  calc
    dat.onlineFlatDist.probOf {onl | dat.propChoice (dat.joinLO lay onl) tFin v = none}
        ≤ dat.onlineFlatDist.expect (fun onl =>
            |((dat.liveSet (dat.joinLO lay onl) t v).card : ℝ) - nibbleL p q t| / nibbleL p q t) :=
      hprob_le_exp
    _ = dat.onlineFlatDist.expect (fun onl =>
          |((dat.liveSet (dat.joinLO lay onl) t v).card : ℝ) - nibbleL p q t|) / nibbleL p q t := by
      simp_rw [div_eq_mul_inv]
      exact dat.onlineFlatDist.expect_mul_const _ _
    _ ≤ Real.sqrt (dat.onlineFlatDist.expect (fun onl =>
          (((dat.liveSet (dat.joinLO lay onl) t v).card : ℝ) - nibbleL p q t) ^ 2)) / nibbleL p q t :=
      div_le_div_of_nonneg_right hcs hL_pos.le
    _ ≤ Real.sqrt (nibbleH q : ℝ) / nibbleL p q t :=
      div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hvar) hL_pos.le

/-- Under `GoodLayoutAt lay v` and `(lay v).2.1 < J`, the conditional same-interval collision
probability at `v` is at most `d₀ / l_{time v}`. -/
theorem online_collision_le {lay : dat.Layout} {v : dat.V} (hgood : dat.GoodLayoutAt lay v)
    (hlt : (lay v).2.1 < nibbleJ p) :
    dat.onlineFlatDist.probOf
        {onl | ∃ c : dat.Q,
          dat.propChoice (dat.joinLO lay onl) ⟨(lay v).2.1, hlt⟩ v = some c ∧
          ∃ u : dat.V, dat.G₀.Adj v u ∧
            dat.propChoice (dat.joinLO lay onl) ⟨(lay v).2.1, hlt⟩ u = some c} ≤
      (nibbleD0 p q : ℝ) / nibbleL p q (lay v).2.1 := by
  classical
  let t : ℕ := (lay v).2.1
  let tFin : Fin (nibbleJ p) := ⟨t, hlt⟩
  let S : Finset dat.OnlineCoord := dat.pastCoords lay t
  let onl₀ : ∀ idx : dat.OnlineCoord, dat.OnlineVal idx :=
    fun idx => Classical.choice (FinDist.nonempty (dat.onlineCoordDist idx))
  let y₀ : (idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1 := fun idx => onl₀ idx.1
  have hL_pos : 0 < nibbleL p q t :=
    lt_of_lt_of_le (by norm_num) (nibbleL_lower_and_bounds dat.hlargeQ t hlt.le).2.2.1
  rw [show dat.onlineFlatDist = prodDist dat.onlineCoordDist from rfl,
    prodDist_probOf_fubini (S := S)]
  have hstep : ∀ x : (i : {i // i ∈ S}) → dat.OnlineVal i.1,
      (prodDist (fun i : {i // i ∉ S} => dat.onlineCoordDist i.1)).probOf
        {y | combine S x y ∈
          {onl | ∃ c : dat.Q, dat.propChoice (dat.joinLO lay onl) tFin v = some c ∧
            ∃ u : dat.V, dat.G₀.Adj v u ∧ dat.propChoice (dat.joinLO lay onl) tFin u = some c}} ≤
        (nibbleD0 p q : ℝ) / nibbleL p q t := by
    intro x
    let νRest := fun idx : {idx : dat.OnlineCoord // idx ∉ S} => dat.onlineCoordDist idx.1
    let liveAt : dat.V → Finset dat.Q := fun u => dat.liveSet (dat.joinLO lay (combine S x y₀)) t u
    have hlive_const : ∀ y u, dat.liveSet (dat.joinLO lay (combine S x y)) t u = liveAt u :=
      fun y u => dat.liveSet_dependsOn_pastCoords lay t u _ _ fun idx hidx => by
        have hidx' : idx ∈ S := hidx
        simp [combine, hidx']
    let nbAt : dat.Q → Finset dat.V := fun c =>
      Finset.univ.filter fun u : dat.V => dat.G₀.Adj v u ∧ (lay u).2.1 = t ∧ c ∈ liveAt u
    let EvPair : dat.Q → dat.V → Set ((idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1) := fun c u =>
      {y | dat.propFromLive (fun _ => true) (dat.joinLO lay (combine S x y)) tFin v (liveAt v) = some c ∧
           dat.propFromLive (fun _ => true) (dat.joinLO lay (combine S x y)) tFin u (liveAt u) = some c}
    have hsub :
        {y : (idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1 |
          combine S x y ∈
            {onl | ∃ c : dat.Q, dat.propChoice (dat.joinLO lay onl) tFin v = some c ∧
              ∃ u : dat.V, dat.G₀.Adj v u ∧ dat.propChoice (dat.joinLO lay onl) tFin u = some c}} ⊆
        ⋃ c ∈ liveAt v, ⋃ u ∈ nbAt c, EvPair c u := by
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy
      rcases hy with ⟨c, hcv, u, huv, hcu⟩
      unfold propChoice propChoiceGen at hcv hcu
      rw [show dat.liveSetGen (fun _ => true) (dat.joinLO lay (combine S x y)) t v = liveAt v from hlive_const y v] at hcv
      rw [show dat.liveSetGen (fun _ => true) (dat.joinLO lay (combine S x y)) t u = liveAt u from hlive_const y u] at hcu
      have hmv := dat.propFromLive_mem hcv
      have hmu := dat.propFromLive_mem hcu
      simp only [Set.mem_iUnion, EvPair, Set.mem_ofPred_eq]
      refine ⟨c, hmv.2.2.1, u, ?_, hcv, hcu⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, huv, hmu.2.1, hmu.2.2.1⟩
    have hpair_prob : ∀ c ∈ liveAt v, ∀ u ∈ nbAt c,
        (prodDist νRest).probOf (EvPair c u) ≤
          (1 / max ((liveAt v).card : ℝ) (nibbleL p q t)) * (1 / nibbleL p q t) := by
      intro c hcv u hu
      have hadj : dat.G₀.Adj v u := (Finset.mem_filter.1 hu).2.1
      have htu : (lay u).2.1 = t := (Finset.mem_filter.1 hu).2.2.1
      have hcu : c ∈ liveAt u := (Finset.mem_filter.1 hu).2.2.2
      have hne_vu : v ≠ u := dat.G₀.ne_of_adj hadj
      let idxV : {idx : dat.OnlineCoord // idx ∉ S} := ⟨.inl v, by simp [S, pastCoords, t]⟩
      let idxU : {idx : dat.OnlineCoord // idx ∉ S} := ⟨.inl u, by simp [S, pastCoords, htu]⟩
      let EvV : Set ((idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1) :=
        {y | dat.propFromLive (fun _ => true) (dat.joinLO lay (combine S x y)) tFin v (liveAt v) = some c}
      let EvU : Set ((idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1) :=
        {y | dat.propFromLive (fun _ => true) (dat.joinLO lay (combine S x y)) tFin u (liveAt u) = some c}
      have hEqPair : EvPair c u = EvV ∩ EvU := rfl
      have hdepV : EventDependsOn EvV {idxV} := fun y₁ y₂ hy => by
        have h1 := hy idxV (Finset.mem_singleton_self _)
        have hcomb : combine S x y₁ (.inl v) = combine S x y₂ (.inl v) := by
          simp [combine, idxV.2, idxV, h1]
        have hp := dat.propFromLive_joinLO_dependsOn lay tFin v (liveAt v)
          (combine S x y₁) (combine S x y₂) (fun coord hc => by rw [Finset.mem_singleton.1 hc]; exact hcomb)
        dsimp only at hp
        simp [EvV, hp]
      have hdepU : EventDependsOn EvU {idxU} := fun y₁ y₂ hy => by
        have h1 := hy idxU (Finset.mem_singleton_self _)
        have hcomb : combine S x y₁ (.inl u) = combine S x y₂ (.inl u) := by
          simp [combine, idxU.2, idxU, h1]
        have hp := dat.propFromLive_joinLO_dependsOn lay tFin u (liveAt u)
          (combine S x y₁) (combine S x y₂) (fun coord hc => by rw [Finset.mem_singleton.1 hc]; exact hcomb)
        dsimp only at hp
        simp [EvU, hp]
      have hdisj : Disjoint ({idxV} : Finset _) {idxU} := by
        rw [Finset.disjoint_singleton]
        intro heq
        have hv := congrArg Subtype.val heq
        simp only [idxV, idxU, Sum.inl.injEq] at hv
        exact hne_vu hv
      rw [hEqPair, prodDist_probOf_inter_eq_mul_of_disjoint νRest hdepV hdepU hdisj]
      have hprobV : (prodDist νRest).probOf EvV = 1 / max ((liveAt v).card : ℝ) (nibbleL p q t) := by
        have hEqV : EvV = {y | y idxV ∈ {val | dat.propFromLive (fun _ => true)
            (dat.joinLO lay (insertCoord (.inl v) val (fun c' => onl₀ c'.1))) tFin v (liveAt v) = some c}} := by
          ext y; simp only [EvV, Set.mem_ofPred_eq]
          have hp := dat.propFromLive_joinLO_dependsOn lay tFin v (liveAt v)
            (combine S x y) (insertCoord (.inl v) (y idxV) (fun c' => onl₀ c'.1))
            (fun coord hc => by rw [Finset.mem_singleton.1 hc]; simp [combine, idxV.2, insertCoord, idxV])
          dsimp only at hp; rw [hp]
        rw [hEqV, prodDist_probOf_coord νRest idxV]
        exact dat.propFromLive_coord_prob_mem rfl (dat.liveSetGen_subset_menu _ _ _ _) hcv onl₀
      have hprobU : (prodDist νRest).probOf EvU = 1 / max ((liveAt u).card : ℝ) (nibbleL p q t) := by
        have hEqU : EvU = {y | y idxU ∈ {val | dat.propFromLive (fun _ => true)
            (dat.joinLO lay (insertCoord (.inl u) val (fun c' => onl₀ c'.1))) tFin u (liveAt u) = some c}} := by
          ext y; simp only [EvU, Set.mem_ofPred_eq]
          have hp := dat.propFromLive_joinLO_dependsOn lay tFin u (liveAt u)
            (combine S x y) (insertCoord (.inl u) (y idxU) (fun c' => onl₀ c'.1))
            (fun coord hc => by rw [Finset.mem_singleton.1 hc]; simp [combine, idxU.2, insertCoord, idxU])
          dsimp only at hp; rw [hp]
        rw [hEqU, prodDist_probOf_coord νRest idxU]
        exact dat.propFromLive_coord_prob_mem htu (dat.liveSetGen_subset_menu _ _ _ _) hcu onl₀
      rw [hprobV, hprobU]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div_of_nonneg_left zero_le_one hL_pos (le_max_right _ _)
    have hnb_card : ∀ c ∈ liveAt v, (nbAt c).card ≤ nibbleD0 p q := by
      intro c hcv
      have hcM : c ∈ (lay v).1.1 := dat.liveSetGen_subset_menu _ (dat.joinLO lay (combine S x y₀)) t v hcv
      have hsub_nb : nbAt c ⊆ Finset.univ.filter fun u : dat.V =>
          dat.G₀.Adj v u ∧ (lay u).2.1 = t ∧ c ∈ (lay u).1.1 := by
        intro u hu
        obtain ⟨hadj, htu, hcu⟩ := (Finset.mem_filter.1 hu).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj, htu,
          dat.liveSetGen_subset_menu _ (dat.joinLO lay (combine S x y₀)) t u hcu⟩
      exact (Finset.card_le_card hsub_nb).trans (hgood c hcM tFin)
    have hmax_pos : 0 < max ((liveAt v).card : ℝ) (nibbleL p q t) :=
      lt_of_lt_of_le hL_pos (le_max_right _ _)
    change (prodDist νRest).probOf _ ≤ _
    calc
      (prodDist νRest).probOf
          {y | combine S x y ∈
            {onl | ∃ c : dat.Q, dat.propChoice (dat.joinLO lay onl) tFin v = some c ∧
              ∃ u : dat.V, dat.G₀.Adj v u ∧ dat.propChoice (dat.joinLO lay onl) tFin u = some c}}
          ≤ (prodDist νRest).probOf (⋃ c ∈ liveAt v, ⋃ u ∈ nbAt c, EvPair c u) :=
        (prodDist νRest).probOf_mono hsub
      _ ≤ ∑ c ∈ liveAt v, (prodDist νRest).probOf (⋃ u ∈ nbAt c, EvPair c u) :=
        (prodDist νRest).probOf_biUnion_le _ _
      _ ≤ ∑ c ∈ liveAt v, ∑ u ∈ nbAt c, (prodDist νRest).probOf (EvPair c u) :=
        Finset.sum_le_sum fun c _ => (prodDist νRest).probOf_biUnion_le _ _
      _ ≤ ∑ c ∈ liveAt v, ∑ _u ∈ nbAt c,
            ((1 / max ((liveAt v).card : ℝ) (nibbleL p q t)) * (1 / nibbleL p q t)) :=
        Finset.sum_le_sum fun c hcv => Finset.sum_le_sum fun u hu => hpair_prob c hcv u hu
      _ = ∑ c ∈ liveAt v, ((nbAt c).card : ℝ) *
            ((1 / max ((liveAt v).card : ℝ) (nibbleL p q t)) * (1 / nibbleL p q t)) := by
        refine Finset.sum_congr rfl fun c _ => by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _c ∈ liveAt v, (nibbleD0 p q : ℝ) *
            ((1 / max ((liveAt v).card : ℝ) (nibbleL p q t)) * (1 / nibbleL p q t)) :=
        Finset.sum_le_sum fun c hcv =>
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hnb_card c hcv)) (by positivity)
      _ = ((liveAt v).card : ℝ) / max ((liveAt v).card : ℝ) (nibbleL p q t) *
            ((nibbleD0 p q : ℝ) / nibbleL p q t) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * ((nibbleD0 p q : ℝ) / nibbleL p q t) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (div_le_one hmax_pos).2 (le_max_left _ _)
      _ = (nibbleD0 p q : ℝ) / nibbleL p q t := one_mul _
  calc
    ∑ x : (i : {i // i ∈ S}) → dat.OnlineVal i.1,
        (prodDist (fun i : {i // i ∈ S} => dat.onlineCoordDist i.1)).prob x *
        (prodDist (fun i : {i // i ∉ S} => dat.onlineCoordDist i.1)).probOf
          {y | combine S x y ∈
            {onl | ∃ c : dat.Q, dat.propChoice (dat.joinLO lay onl) tFin v = some c ∧
              ∃ u : dat.V, dat.G₀.Adj v u ∧ dat.propChoice (dat.joinLO lay onl) tFin u = some c}}
        ≤ ∑ x : (i : {i // i ∈ S}) → dat.OnlineVal i.1,
            (prodDist (fun i : {i // i ∈ S} => dat.onlineCoordDist i.1)).prob x *
              ((nibbleD0 p q : ℝ) / nibbleL p q t) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hstep x) (FinDist.nonneg _ _)
    _ = (∑ x : (i : {i // i ∈ S}) → dat.OnlineVal i.1,
          (prodDist (fun i : {i // i ∈ S} => dat.onlineCoordDist i.1)).prob x) *
            ((nibbleD0 p q : ℝ) / nibbleL p q t) := (Finset.sum_mul _ _ _).symm
    _ = (nibbleD0 p q : ℝ) / nibbleL p q t := by rw [FinDist.sum_eq_one, one_mul]

/-- Under `GoodLayoutAt lay v` and `(lay v).2.1 < J`, the conditional vacancy probability is at most
`(√h + d₀) / l_{time v}`. -/
theorem online_vacancy_le {lay : dat.Layout} {v : dat.V} (hgood : dat.GoodLayoutAt lay v)
    (hlt : (lay v).2.1 < nibbleJ p) :
    dat.onlineFlatDist.probOf {onl | dat.nibbleColor (dat.joinLO lay onl) v = none} ≤
      Real.sqrt (nibbleH q : ℝ) / nibbleL p q (lay v).2.1 +
        (nibbleD0 p q : ℝ) / nibbleL p q (lay v).2.1 := by
  let tFin : Fin (nibbleJ p) := ⟨(lay v).2.1, hlt⟩
  have hsub :
      {onl | dat.nibbleColor (dat.joinLO lay onl) v = none} ⊆
      {onl | dat.propChoice (dat.joinLO lay onl) tFin v = none} ∪
      {onl | ∃ c : dat.Q, dat.propChoice (dat.joinLO lay onl) tFin v = some c ∧
        ∃ u : dat.V, dat.G₀.Adj v u ∧ dat.propChoice (dat.joinLO lay onl) tFin u = some c} := by
    intro onl honl
    simp only [Set.mem_ofPred_eq, Set.mem_union] at honl ⊢
    unfold nibbleColor nibbleColorGen at honl
    split_ifs at honl with hact
    · dsimp only at honl
      cases hp : dat.propChoice (dat.joinLO lay onl) tFin v with
      | none => exact Or.inl rfl
      | some c =>
        have hp' : dat.propChoiceGen (fun _ => true) (dat.joinLO lay onl)
            ⟨(dat.timeOf (dat.joinLO lay onl) v).1, hact.2⟩ v = some c := hp
        rw [hp'] at honl
        simp only at honl
        split_ifs at honl with hall
        push Not at hall
        rcases hall with ⟨u, huv, hpu⟩
        exact Or.inr ⟨c, rfl, u, huv, hpu⟩
    · exact absurd ⟨rfl, hlt⟩ hact
  exact ((dat.onlineFlatDist.probOf_mono hsub).trans (dat.onlineFlatDist.probOf_union_le _ _)).trans
    (add_le_add (dat.online_shortage_le hgood hlt) (dat.online_collision_le hgood hlt))

/-- Under `GoodLayoutAt lay v`, `(lay v).2.1 < J`, and `c ∈ (lay v).1.1`, the conditional marginal
probability of `nibbleColor v = some c` is at most `1 / h`. -/
theorem online_marginal_le {lay : dat.Layout} {v : dat.V} (hgood : dat.GoodLayoutAt lay v)
    (hlt : (lay v).2.1 < nibbleJ p) {c : dat.Q} (hc : c ∈ (lay v).1.1) :
    dat.onlineFlatDist.probOf {onl | dat.nibbleColor (dat.joinLO lay onl) v = some c} ≤
      1 / (nibbleH q : ℝ) := by
  classical
  let t : ℕ := (lay v).2.1
  let tFin : Fin (nibbleJ p) := ⟨t, hlt⟩
  let S : Finset dat.OnlineCoord := dat.pastCoords lay t
  let onl₀ : ∀ idx : dat.OnlineCoord, dat.OnlineVal idx :=
    fun idx => Classical.choice (FinDist.nonempty (dat.onlineCoordDist idx))
  let y₀ : (idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1 := fun idx => onl₀ idx.1
  have hL_pos : 0 < nibbleL p q t :=
    lt_of_lt_of_le (by norm_num) (nibbleL_lower_and_bounds dat.hlargeQ t hlt.le).2.2.1
  have hsub_prop :
      {onl | dat.nibbleColor (dat.joinLO lay onl) v = some c} ⊆
      {onl | dat.propChoice (dat.joinLO lay onl) tFin v = some c} := by
    intro onl honl
    simp only [Set.mem_ofPred_eq] at honl ⊢
    unfold nibbleColor nibbleColorGen at honl
    split_ifs at honl with hact
    dsimp only at honl
    cases hp : dat.propChoice (dat.joinLO lay onl) tFin v with
    | none =>
      have hp' : dat.propChoiceGen (fun _ => true) (dat.joinLO lay onl)
          ⟨(dat.timeOf (dat.joinLO lay onl) v).1, hact.2⟩ v = none := hp
      rw [hp'] at honl; simp at honl
    | some c' =>
      have hp' : dat.propChoiceGen (fun _ => true) (dat.joinLO lay onl)
          ⟨(dat.timeOf (dat.joinLO lay onl) v).1, hact.2⟩ v = some c' := hp
      rw [hp'] at honl
      simp only at honl
      split_ifs at honl with hall
      injection honl with hcc; subst hcc; rfl
  have hprop_le :
      dat.onlineFlatDist.probOf {onl | dat.propChoice (dat.joinLO lay onl) tFin v = some c} ≤
        (1 / nibbleL p q t) *
          dat.onlineFlatDist.probOf {onl | c ∈ dat.liveSet (dat.joinLO lay onl) t v} := by
    rw [show dat.onlineFlatDist = prodDist dat.onlineCoordDist from rfl,
      prodDist_probOf_fubini (S := S), prodDist_probOf_fubini (S := S), Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_assoc, mul_comm (1 / nibbleL p q t), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (FinDist.nonneg _ _)
    let νRest := fun idx : {idx : dat.OnlineCoord // idx ∉ S} => dat.onlineCoordDist idx.1
    let liveAt : Finset dat.Q := dat.liveSet (dat.joinLO lay (combine S x y₀)) t v
    have hlive_const : ∀ y : (idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1,
        dat.liveSet (dat.joinLO lay (combine S x y)) t v = liveAt := fun y =>
      dat.liveSet_dependsOn_pastCoords lay t v _ _ fun idx hidx => by
        have hidx' : idx ∈ S := hidx
        simp [combine, hidx']
    change (prodDist νRest).probOf
        {y | dat.propChoice (dat.joinLO lay (combine S x y)) tFin v = some c} ≤
      1 / nibbleL p q t * (prodDist νRest).probOf
        {y | c ∈ dat.liveSet (dat.joinLO lay (combine S x y)) t v}
    by_cases hcv : c ∈ liveAt
    · have hlive_one : (prodDist νRest).probOf
          {y | c ∈ dat.liveSet (dat.joinLO lay (combine S x y)) t v} = 1 := by
        have hEq : {y : (idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1 |
            c ∈ dat.liveSet (dat.joinLO lay (combine S x y)) t v} = Set.univ := by
          ext y; simp [hlive_const y, hcv]
        rw [hEq, FinDist.probOf_univ]
      rw [hlive_one, mul_one]
      let idxV : {idx : dat.OnlineCoord // idx ∉ S} := ⟨.inl v, by simp [S, pastCoords, t]⟩
      have hEqV :
          {y : (idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1 |
            dat.propChoice (dat.joinLO lay (combine S x y)) tFin v = some c} =
          {y | y idxV ∈ {val | dat.propFromLive (fun _ => true)
            (dat.joinLO lay (insertCoord (.inl v) val (fun c' => onl₀ c'.1))) tFin v liveAt = some c}} := by
        ext y; simp only [Set.mem_ofPred_eq]
        unfold propChoice propChoiceGen
        rw [show dat.liveSetGen (fun _ => true) (dat.joinLO lay (combine S x y)) t v = liveAt from hlive_const y]
        have hp := dat.propFromLive_joinLO_dependsOn lay tFin v liveAt
          (combine S x y) (insertCoord (.inl v) (y idxV) (fun c' => onl₀ c'.1))
          (fun coord hc' => by rw [Finset.mem_singleton.1 hc']; simp [combine, idxV.2, insertCoord, idxV])
        dsimp only at hp; rw [hp]
      rw [hEqV, prodDist_probOf_coord νRest idxV]
      change (dat.onlineCoordDist (.inl v)).probOf _ ≤ _
      rw [dat.propFromLive_coord_prob_mem rfl (dat.liveSetGen_subset_menu _ _ _ _) hcv onl₀]
      exact div_le_div_of_nonneg_left zero_le_one hL_pos (le_max_right _ _)
    · have hzero : (prodDist νRest).probOf
          {y | dat.propChoice (dat.joinLO lay (combine S x y)) tFin v = some c} = 0 := by
        have hempty :
            {y : (idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1 |
              dat.propChoice (dat.joinLO lay (combine S x y)) tFin v = some c} = ∅ := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hp
          unfold propChoice propChoiceGen at hp
          rw [show dat.liveSetGen (fun _ => true) (dat.joinLO lay (combine S x y)) t v = liveAt from hlive_const y] at hp
          exact hcv (dat.propFromLive_mem hp).2.2.1
        rw [hempty, FinDist.probOf_empty]
      rw [hzero]
      exact mul_nonneg (by positivity) (FinDist.probOf_nonneg _ _)
  calc
    dat.onlineFlatDist.probOf {onl | dat.nibbleColor (dat.joinLO lay onl) v = some c}
        ≤ dat.onlineFlatDist.probOf {onl | dat.propChoice (dat.joinLO lay onl) tFin v = some c} :=
      dat.onlineFlatDist.probOf_mono hsub_prop
    _ ≤ (1 / nibbleL p q t) *
          dat.onlineFlatDist.probOf {onl | c ∈ dat.liveSet (dat.joinLO lay onl) t v} := hprop_le
    _ = (1 / nibbleL p q t) * (nibbleL p q t / (nibbleH q : ℝ)) := by
      rw [dat.liveSet_prob_one hgood hlt.le le_rfl hc]
    _ = 1 / (nibbleH q : ℝ) := by field_simp [hL_pos.ne']

/-! ### 3. Bad-Layout Chernoff Tail (`¬ GoodLayoutAt lay v`) -/

/-- Conditional on `lay v = lv`, the bad-layout event `¬ GoodLayoutAt (insertCoord v lv layRest) v`
has probability at most `h * T * exp (- nibbleBadRate p * h)`. -/
theorem prob_not_goodLayoutAt_given (v : dat.V) (lv : dat.LayoutInput v) :
    (prodDist (fun u : {u : dat.V // u ≠ v} => dat.layoutDist u.1)).probOf
        {layRest | ¬ dat.GoodLayoutAt (insertCoord v lv layRest) v} ≤
      (nibbleH q : ℝ) * (nibbleT p : ℝ) * Real.exp (- nibbleBadRate p * (nibbleH q : ℝ)) := by
  classical
  let μRest := prodDist (fun u : {u : dat.V // u ≠ v} => dat.layoutDist u.1)
  let EvBad : dat.Q → Fin (nibbleJ p) → Set ((u : {u : dat.V // u ≠ v}) → dat.LayoutInput u.1) :=
    fun c i =>
      {layRest | nibbleD0 p q <
        (Finset.univ.filter fun u : dat.V =>
          dat.G₀.Adj v u ∧ (insertCoord v lv layRest u).2.1 = i.1 ∧
            c ∈ (insertCoord v lv layRest u).1.1).card}
  have hsub :
      {layRest | ¬ dat.GoodLayoutAt (insertCoord v lv layRest) v} ⊆
      ⋃ c ∈ lv.1.1, ⋃ i ∈ (Finset.univ : Finset (Fin (nibbleJ p))), EvBad c i := by
    intro layRest hbad
    simp only [Set.mem_ofPred_eq] at hbad
    unfold GoodLayoutAt at hbad
    have hlv_eq : insertCoord v lv layRest v = lv := by simp [insertCoord]
    rw [hlv_eq] at hbad
    push Not at hbad
    rcases hbad with ⟨c, hc, i, hgt⟩
    simp only [Set.mem_iUnion, EvBad, Set.mem_ofPred_eq]
    exact ⟨c, hc, i, Finset.mem_univ _, hgt⟩
  have hsingle : ∀ c ∈ lv.1.1, ∀ i : Fin (nibbleJ p),
      μRest.probOf (EvBad c i) ≤ Real.exp (- nibbleBadRate p * (nibbleH q : ℝ)) := by
    intro c hcM i
    let Nvc : Finset {u : dat.V // u ≠ v} :=
      Finset.univ.filter fun u => dat.G₀.Adj v u.1 ∧ c ∈ dat.lists u.1
    have hNvc_card : Nvc.card ≤ L := by
      have hbij : Nvc.card = (Finset.univ.filter fun u : dat.V => dat.G₀.Adj v u ∧ c ∈ dat.lists u).card := by
        refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
        · intro u hu
          obtain ⟨hadj, hcl⟩ := (Finset.mem_filter.1 hu).2
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj, hcl⟩
        · intro u₁ _ u₂ _ h; exact Subtype.ext h
        · intro u hu
          obtain ⟨hadj, hcl⟩ := (Finset.mem_filter.1 hu).2
          exact ⟨⟨u, (dat.G₀.ne_of_adj hadj).symm⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj, hcl⟩, rfl⟩
      rw [hbij]
      exact dat.hcol_deg v c (lv.1.2.1 hcM)
    let fCoord : (u : {u : dat.V // u ≠ v}) → dat.LayoutInput u.1 → ℝ := fun _ x =>
      if x.2.1 = i.1 ∧ c ∈ x.1.1 then 1 else 0
    let Xu : {u : dat.V // u ≠ v} → ((u : {u : dat.V // u ≠ v}) → dat.LayoutInput u.1) → ℝ :=
      fun u layRest => fCoord u (layRest u)
    have hind : MutuallyIndepVars μRest Nvc Xu :=
      MutuallyIndepVars.of_coords (fun u : {u : dat.V // u ≠ v} => dat.layoutDist u.1) Nvc fCoord
    have h0 : ∀ u ∈ Nvc, ∀ layRest, 0 ≤ Xu u layRest := fun u _ layRest => by
      dsimp [Xu, fCoord]; split_ifs <;> norm_num
    have h1 : ∀ u ∈ Nvc, ∀ layRest, Xu u layRest ≤ 1 := fun u _ layRest => by
      dsimp [Xu, fCoord]; split_ifs <;> norm_num
    have hexp_u : ∀ u ∈ Nvc, μRest.expect (Xu u) = ((nibbleH q : ℝ) / (L : ℝ)) * nibbleDelta p := by
      intro u hu
      have hcl : c ∈ dat.lists u.1 := (Finset.mem_filter.1 hu).2.2
      rw [show Xu u = fun layRest => fCoord u (layRest u) from rfl,
        prodDist_expect_coord (d := fun u' : {u' : dat.V // u' ≠ v} => dat.layoutDist u'.1) u (fCoord u)]
      let iT : Fin (nibbleT p) := ⟨i.1, lt_of_lt_of_le i.2 (nibbleJ_le_T p)⟩
      have hind_eq : fCoord u =
          FinDist.ind ({M : dat.MenuType u.1 | c ∈ M.1} ×ˢ {t : Fin (nibbleT p) | t = iT}) := by
        ext ⟨M, t⟩
        classical
        have hiff : (t.1 = i.1 ∧ c ∈ M.1) ↔ (c ∈ M.1 ∧ t = iT) := by
          constructor
          · rintro ⟨ht, hm⟩; exact ⟨hm, Fin.ext ht⟩
          · rintro ⟨hm, rfl⟩; exact ⟨rfl, hm⟩
        by_cases h : t.1 = i.1 ∧ c ∈ M.1
        · simp [fCoord, FinDist.ind, h, hiff.1 h, iT]
        · have h' : ¬ (c ∈ M.1 ∧ t = iT) := fun hc' => h (hiff.2 hc')
          simp [fCoord, FinDist.ind, h, h']
      rw [hind_eq, FinDist.expect_ind]
      unfold layoutDist
      rw [FinDist.prod_probOf_prod, dat.uniform_menu_mem_prob u.1 hcl, uniform_time_eq_prob iT]
    have hδ0 : 0 < nibbleDelta p := nibbleDelta_pos p
    have hsum_le : ∑ u ∈ Nvc, μRest.expect (Xu u) ≤ nibbleDelta p * (nibbleH q : ℝ) := by
      have hh_pos : 0 < nibbleH q := nibbleH_pos_of_large dat.hlargeQ
      have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le hh_pos dat.hh_le_L)
      calc
        ∑ u ∈ Nvc, μRest.expect (Xu u)
            = ∑ _u ∈ Nvc, (((nibbleH q : ℝ) / (L : ℝ)) * nibbleDelta p) :=
          Finset.sum_congr rfl hexp_u
        _ = (Nvc.card : ℝ) * (((nibbleH q : ℝ) / (L : ℝ)) * nibbleDelta p) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (L : ℝ) * (((nibbleH q : ℝ) / (L : ℝ)) * nibbleDelta p) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 hNvc_card) (by positivity)
        _ = nibbleDelta p * (nibbleH q : ℝ) := by field_simp [hL_pos.ne']
    have hcount_eq : ∀ layRest,
        ((Finset.univ.filter fun u : dat.V =>
          dat.G₀.Adj v u ∧ (insertCoord v lv layRest u).2.1 = i.1 ∧
            c ∈ (insertCoord v lv layRest u).1.1).card : ℝ) =
        ∑ u ∈ Nvc, Xu u layRest := by
      intro layRest
      have hbij :
          (Finset.univ.filter fun u : dat.V =>
            dat.G₀.Adj v u ∧ (insertCoord v lv layRest u).2.1 = i.1 ∧
              c ∈ (insertCoord v lv layRest u).1.1).card =
          (Nvc.filter fun u => (layRest u).2.1 = i.1 ∧ c ∈ (layRest u).1.1).card := by
        refine Finset.card_bij (fun u hu => ⟨u, (dat.G₀.ne_of_adj (Finset.mem_filter.1 hu).2.1).symm⟩) ?_ ?_ ?_
        · intro u hu
          obtain ⟨hadj, ht, hm⟩ := (Finset.mem_filter.1 hu).2
          have hne : u ≠ v := (dat.G₀.ne_of_adj hadj).symm
          have hins : insertCoord v lv layRest u = layRest ⟨u, hne⟩ := by simp [insertCoord, hne]
          rw [hins] at ht hm
          exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj, (layRest ⟨u, hne⟩).1.2.1 hm⟩,
            ht, hm⟩
        · intro u₁ _ u₂ _ h; exact congrArg Subtype.val h
        · intro u hu
          obtain ⟨hN, ht, hm⟩ := Finset.mem_filter.1 hu
          have hadj : dat.G₀.Adj v u.1 := (Finset.mem_filter.1 hN).2.1
          have hins : insertCoord v lv layRest u.1 = layRest u := by simp [insertCoord, u.2]
          refine ⟨u.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj, ?_, ?_⟩, Subtype.ext rfl⟩
          · rwa [hins]
          · rwa [hins]
      rw [hbij, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp [Xu, fCoord]; split_ifs <;> simp
    have hsub_ch : EvBad c i ⊆
        {layRest | (1 + p.α / 8) * (nibbleDelta p * (nibbleH q : ℝ)) ≤ ∑ u ∈ Nvc, Xu u layRest} := by
      intro layRest hlay
      simp only [EvBad, Set.mem_ofPred_eq] at hlay ⊢
      rw [← hcount_eq layRest]
      have hd0_le : (1 + p.α / 8) * (nibbleDelta p * (nibbleH q : ℝ)) ≤ (nibbleD0 p q : ℝ) := by
        unfold nibbleD0
        rw [← mul_assoc]
        exact Nat.le_ceil _
      have hgt : (nibbleD0 p q : ℝ) < ((Finset.univ.filter fun u : dat.V =>
          dat.G₀.Adj v u ∧ (insertCoord v lv layRest u).2.1 = i.1 ∧
            c ∈ (insertCoord v lv layRest u).1.1).card : ℝ) := by exact_mod_cast hlay
      linarith
    have hch := chernoff_upper_le μRest Nvc hind h0 h1
      (M := nibbleDelta p * (nibbleH q : ℝ)) (δ := p.α / 8)
      hsum_le (by positivity) (by have := p.α_pos; positivity)
    refine (μRest.probOf_mono hsub_ch).trans (hch.trans (Real.exp_le_exp.2 ?_))
    unfold nibbleBadRate
    ring_nf
    exact le_rfl
  calc
    μRest.probOf {layRest | ¬ dat.GoodLayoutAt (insertCoord v lv layRest) v}
        ≤ μRest.probOf (⋃ c ∈ lv.1.1, ⋃ i ∈ (Finset.univ : Finset (Fin (nibbleJ p))), EvBad c i) :=
      μRest.probOf_mono hsub
    _ ≤ ∑ c ∈ lv.1.1, μRest.probOf (⋃ i ∈ (Finset.univ : Finset (Fin (nibbleJ p))), EvBad c i) :=
      μRest.probOf_biUnion_le _ _
    _ ≤ ∑ c ∈ lv.1.1, ∑ i ∈ (Finset.univ : Finset (Fin (nibbleJ p))), μRest.probOf (EvBad c i) :=
      Finset.sum_le_sum fun c _ => μRest.probOf_biUnion_le _ _
    _ ≤ ∑ _c ∈ lv.1.1, ∑ _i ∈ (Finset.univ : Finset (Fin (nibbleJ p))),
          Real.exp (- nibbleBadRate p * (nibbleH q : ℝ)) :=
      Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun i _ => hsingle c hc i
    _ = (lv.1.1.card : ℝ) * (nibbleJ p : ℝ) * Real.exp (- nibbleBadRate p * (nibbleH q : ℝ)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ (nibbleH q : ℝ) * (nibbleT p : ℝ) * Real.exp (- nibbleBadRate p * (nibbleH q : ℝ)) := by
      rw [lv.1.2.2]
      have hJT : (nibbleJ p : ℝ) ≤ (nibbleT p : ℝ) := Nat.cast_le.2 (nibbleJ_le_T p)
      have hmul : (nibbleH q : ℝ) * (nibbleJ p : ℝ) ≤ (nibbleH q : ℝ) * (nibbleT p : ℝ) :=
        mul_le_mul_of_nonneg_left hJT (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le

/-! ### 4. Main Lemma 5.2 Theorems on `dat.nibbleDist` -/

/-- **Lemma 5.2 (Vacancy bound)**: explicit finite-`q` upper bound on `Pr(nibbleColor v = none)`. -/
theorem nibble_vacancy_bound (v : dat.V) :
    dat.nibbleDist.probOf {ω | dat.nibbleColor ω v = none} ≤
      p.α + nibbleDelta p +
        2 / (p.α * Real.sqrt (nibbleH q : ℝ)) +
        2 * (nibbleD0 p q : ℝ) / (p.α * (nibbleH q : ℝ)) +
        (nibbleH q : ℝ) * (nibbleT p : ℝ) * Real.exp (- nibbleBadRate p * (nibbleH q : ℝ)) := by
  classical
  have hα0 : 0 < p.α := p.α_pos
  have hh_pos : (0 : ℝ) < (nibbleH q : ℝ) := Nat.cast_pos.2 (nibbleH_pos_of_large dat.hlargeQ)
  have hsq_pos : 0 < Real.sqrt (nibbleH q : ℝ) := Real.sqrt_pos.2 hh_pos
  let cVac : ℝ :=
    2 / (p.α * Real.sqrt (nibbleH q : ℝ)) + 2 * (nibbleD0 p q : ℝ) / (p.α * (nibbleH q : ℝ))
  let cBad : ℝ :=
    (nibbleH q : ℝ) * (nibbleT p : ℝ) * Real.exp (- nibbleBadRate p * (nibbleH q : ℝ))
  have hpoint : ∀ lay : dat.Layout,
      dat.onlineFlatDist.probOf {onl | dat.nibbleColor (dat.joinLO lay onl) v = none} ≤
        (if nibbleJ p ≤ (lay v).2.1 then (1 : ℝ) else 0) +
        (if ¬ dat.GoodLayoutAt lay v then (1 : ℝ) else 0) + cVac := by
    intro lay
    by_cases hJ : nibbleJ p ≤ (lay v).2.1
    · simp only [hJ, ite_true]
      have h1 := dat.onlineFlatDist.probOf_le_one {onl | dat.nibbleColor (dat.joinLO lay onl) v = none}
      have h2 : 0 ≤ if ¬ dat.GoodLayoutAt lay v then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have h3 : 0 ≤ cVac := by dsimp [cVac]; positivity
      linarith
    · push Not at hJ
      by_cases hgood : dat.GoodLayoutAt lay v
      · simp only [not_le.2 hJ, ite_false, hgood, not_true_eq_false, zero_add]
        have hlo : p.α * (nibbleH q : ℝ) / 2 ≤ nibbleL p q (lay v).2.1 :=
          (nibbleL_lower_and_bounds dat.hlargeQ (lay v).2.1 hJ.le).2.1
        have hlo_pos : 0 < p.α * (nibbleH q : ℝ) / 2 := by positivity
        have h1 : Real.sqrt (nibbleH q : ℝ) / nibbleL p q (lay v).2.1 ≤
            2 / (p.α * Real.sqrt (nibbleH q : ℝ)) := by
          calc
            Real.sqrt (nibbleH q : ℝ) / nibbleL p q (lay v).2.1
                ≤ Real.sqrt (nibbleH q : ℝ) / (p.α * (nibbleH q : ℝ) / 2) :=
              div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hlo_pos hlo
            _ = 2 / (p.α * Real.sqrt (nibbleH q : ℝ)) := by
              have hsq : Real.sqrt (nibbleH q : ℝ) * Real.sqrt (nibbleH q : ℝ) = (nibbleH q : ℝ) :=
                Real.mul_self_sqrt hh_pos.le
              field_simp [hα0.ne', hh_pos.ne', hsq_pos.ne']
              linarith
        have h2 : (nibbleD0 p q : ℝ) / nibbleL p q (lay v).2.1 ≤
            2 * (nibbleD0 p q : ℝ) / (p.α * (nibbleH q : ℝ)) := by
          calc
            (nibbleD0 p q : ℝ) / nibbleL p q (lay v).2.1
                ≤ (nibbleD0 p q : ℝ) / (p.α * (nibbleH q : ℝ) / 2) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlo_pos hlo
            _ = 2 * (nibbleD0 p q : ℝ) / (p.α * (nibbleH q : ℝ)) := by
              field_simp [hα0.ne', hh_pos.ne']
        exact (dat.online_vacancy_le hgood hJ).trans (add_le_add h1 h2)
      · simp only [hgood, not_false_eq_true, ite_true]
        have h1 := dat.onlineFlatDist.probOf_le_one {onl | dat.nibbleColor (dat.joinLO lay onl) v = none}
        have h2 : 0 ≤ if nibbleJ p ≤ (lay v).2.1 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        have h3 : 0 ≤ cVac := by dsimp [cVac]; positivity
        linarith
  have hprob_unsched :
      dat.layoutProdDist.probOf {lay | nibbleJ p ≤ (lay v).2.1} ≤ p.α + nibbleDelta p := by
    unfold layoutProdDist
    rw [show {lay : dat.Layout | nibbleJ p ≤ (lay v).2.1} =
        {lay | lay v ∈ {lv : dat.LayoutInput v | lv.2 ∈ {t : Fin (nibbleT p) | nibbleJ p ≤ t.1}}} from rfl,
      prodDist_probOf_coord dat.layoutDist v]
    unfold layoutDist
    rw [FinDist.prod_probOf_snd]
    exact uniform_time_ge_J_prob
  have hprob_bad :
      dat.layoutProdDist.probOf {lay | ¬ dat.GoodLayoutAt lay v} ≤ cBad := by
    unfold layoutProdDist
    rw [prodDist_probOf_split_one (i₀ := v)]
    calc
      ∑ lv : dat.LayoutInput v, (dat.layoutDist v).prob lv *
          (prodDist (fun u : {u : dat.V // u ≠ v} => dat.layoutDist u.1)).probOf
            {layRest | insertCoord v lv layRest ∈ {lay | ¬ dat.GoodLayoutAt lay v}}
          ≤ ∑ lv : dat.LayoutInput v, (dat.layoutDist v).prob lv * cBad :=
        Finset.sum_le_sum fun lv _ =>
          mul_le_mul_of_nonneg_left (dat.prob_not_goodLayoutAt_given v lv) (FinDist.nonneg _ _)
      _ = (∑ lv : dat.LayoutInput v, (dat.layoutDist v).prob lv) * cBad := (Finset.sum_mul _ _ _).symm
      _ = cBad := by rw [FinDist.sum_eq_one, one_mul]
  rw [dat.nibbleDist_probOf_splitLO]
  calc
    ∑ lay : dat.Layout, dat.layoutProdDist.prob lay *
        dat.onlineFlatDist.probOf {onl | dat.joinLO lay onl ∈ {ω | dat.nibbleColor ω v = none}}
        ≤ ∑ lay : dat.Layout, dat.layoutProdDist.prob lay *
            ((if nibbleJ p ≤ (lay v).2.1 then (1 : ℝ) else 0) +
             (if ¬ dat.GoodLayoutAt lay v then (1 : ℝ) else 0) + cVac) :=
      Finset.sum_le_sum fun lay _ => mul_le_mul_of_nonneg_left (hpoint lay) (FinDist.nonneg _ _)
    _ = dat.layoutProdDist.expect (fun lay =>
          (if nibbleJ p ≤ (lay v).2.1 then (1 : ℝ) else 0) +
          (if ¬ dat.GoodLayoutAt lay v then (1 : ℝ) else 0) + cVac) := rfl
    _ = dat.layoutProdDist.probOf {lay | nibbleJ p ≤ (lay v).2.1} +
        dat.layoutProdDist.probOf {lay | ¬ dat.GoodLayoutAt lay v} + cVac := by
      rw [FinDist.expect_add, FinDist.expect_add, FinDist.expect_const]
      have h1 : dat.layoutProdDist.expect (fun lay => if nibbleJ p ≤ (lay v).2.1 then (1 : ℝ) else 0) =
          dat.layoutProdDist.probOf {lay | nibbleJ p ≤ (lay v).2.1} := by
        rw [← FinDist.expect_ind]; congr 1; ext lay
        by_cases h : nibbleJ p ≤ (lay v).2.1 <;> simp [FinDist.ind, h]
      have h2 : dat.layoutProdDist.expect (fun lay => if ¬ dat.GoodLayoutAt lay v then (1 : ℝ) else 0) =
          dat.layoutProdDist.probOf {lay | ¬ dat.GoodLayoutAt lay v} := by
        rw [← FinDist.expect_ind]; congr 1; ext lay
        by_cases h : ¬ dat.GoodLayoutAt lay v <;> simp [FinDist.ind, h]
      rw [h1, h2]
    _ ≤ (p.α + nibbleDelta p) + cBad + cVac := by linarith
    _ = p.α + nibbleDelta p +
          2 / (p.α * Real.sqrt (nibbleH q : ℝ)) +
          2 * (nibbleD0 p q : ℝ) / (p.α * (nibbleH q : ℝ)) +
          (nibbleH q : ℝ) * (nibbleT p : ℝ) * Real.exp (- nibbleBadRate p * (nibbleH q : ℝ)) := by
      dsimp [cVac, cBad]; ring

/-- **Lemma 5.2 (Marginal bound)**: for every `v : dat.V` and `c : dat.Q`,
`Pr(nibbleColor v = some c) ≤ (1 + h² T exp(-c_α h)) / L`. -/
theorem nibble_marginal_bound (v : dat.V) (c : dat.Q) :
    dat.nibbleDist.probOf {ω | dat.nibbleColor ω v = some c} ≤
      (1 + (nibbleH q : ℝ) ^ 2 * (nibbleT p : ℝ) * Real.exp (- nibbleBadRate p * (nibbleH q : ℝ))) /
        (L : ℝ) := by
  classical
  have hh_pos : (0 : ℝ) < (nibbleH q : ℝ) := Nat.cast_pos.2 (nibbleH_pos_of_large dat.hlargeQ)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (nibbleH_pos_of_large dat.hlargeQ) dat.hh_le_L)
  let cBad : ℝ :=
    (nibbleH q : ℝ) * (nibbleT p : ℝ) * Real.exp (- nibbleBadRate p * (nibbleH q : ℝ))
  by_cases hcl : c ∈ dat.lists v
  · rw [dat.nibbleDist_probOf_splitLO]
    change dat.layoutProdDist.expect
        (fun lay => dat.onlineFlatDist.probOf {onl | dat.nibbleColor (dat.joinLO lay onl) v = some c}) ≤ _
    unfold layoutProdDist
    rw [prodDist_expect_split_one (i₀ := v)]
    have hinner : ∀ lv : dat.LayoutInput v,
        (prodDist (fun u : {u : dat.V // u ≠ v} => dat.layoutDist u.1)).expect
          (fun layRest => dat.onlineFlatDist.probOf
            {onl | dat.nibbleColor (dat.joinLO (insertCoord v lv layRest) onl) v = some c}) ≤
          if c ∈ lv.1.1 then 1 / (nibbleH q : ℝ) + cBad else 0 := by
      intro lv
      let μRest := prodDist (fun u : {u : dat.V // u ≠ v} => dat.layoutDist u.1)
      by_cases hcm : c ∈ lv.1.1
      · simp only [hcm, ite_true]
        have hpt : ∀ layRest : (u : {u : dat.V // u ≠ v}) → dat.LayoutInput u.1,
            dat.onlineFlatDist.probOf
              {onl | dat.nibbleColor (dat.joinLO (insertCoord v lv layRest) onl) v = some c} ≤
              1 / (nibbleH q : ℝ) + if ¬ dat.GoodLayoutAt (insertCoord v lv layRest) v then 1 else 0 := by
          intro layRest
          by_cases hgood : dat.GoodLayoutAt (insertCoord v lv layRest) v
          · simp only [hgood, not_true_eq_false, ite_false, add_zero]
            by_cases hlt : (insertCoord v lv layRest v).2.1 < nibbleJ p
            · have hcm' : c ∈ (insertCoord v lv layRest v).1.1 := by simpa [insertCoord] using hcm
              exact dat.online_marginal_le hgood hlt hcm'
            · have hempty :
                  {onl | dat.nibbleColor (dat.joinLO (insertCoord v lv layRest) onl) v = some c} = ∅ := by
                ext onl; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                intro hc_eq
                unfold nibbleColor nibbleColorGen at hc_eq
                split_ifs at hc_eq with hact
                exact absurd hact.2 hlt
              rw [hempty, FinDist.probOf_empty]
              positivity
          · simp only [hgood, not_false_eq_true, ite_true]
            have h1 := dat.onlineFlatDist.probOf_le_one
              {onl | dat.nibbleColor (dat.joinLO (insertCoord v lv layRest) onl) v = some c}
            have h2 : 0 ≤ 1 / (nibbleH q : ℝ) := by positivity
            linarith
        calc
          μRest.expect (fun layRest => dat.onlineFlatDist.probOf
              {onl | dat.nibbleColor (dat.joinLO (insertCoord v lv layRest) onl) v = some c})
              ≤ μRest.expect (fun layRest =>
                  1 / (nibbleH q : ℝ) + if ¬ dat.GoodLayoutAt (insertCoord v lv layRest) v then 1 else 0) :=
            μRest.expect_mono hpt
          _ = 1 / (nibbleH q : ℝ) + μRest.probOf {layRest | ¬ dat.GoodLayoutAt (insertCoord v lv layRest) v} := by
            rw [μRest.expect_add, μRest.expect_const, ← FinDist.expect_ind]
            congr 1; congr 1; ext layRest
            by_cases h : ¬ dat.GoodLayoutAt (insertCoord v lv layRest) v <;> simp [FinDist.ind, h]
          _ ≤ 1 / (nibbleH q : ℝ) + cBad := by linarith [dat.prob_not_goodLayoutAt_given v lv]
      · simp only [hcm, ite_false]
        have hzero : ∀ layRest : (u : {u : dat.V // u ≠ v}) → dat.LayoutInput u.1,
            dat.onlineFlatDist.probOf
              {onl | dat.nibbleColor (dat.joinLO (insertCoord v lv layRest) onl) v = some c} = 0 := by
          intro layRest
          have hempty :
              {onl | dat.nibbleColor (dat.joinLO (insertCoord v lv layRest) onl) v = some c} = ∅ := by
            ext onl; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro hc_eq
            have hmem := (dat.nibbleColorGen_mem hc_eq).1
            have : c ∈ lv.1.1 := by simpa [menuOf, joinLO, insertCoord] using hmem
            exact hcm this
          rw [hempty, FinDist.probOf_empty]
        exact le_of_eq (by
          calc
            μRest.expect (fun layRest => dat.onlineFlatDist.probOf
                {onl | dat.nibbleColor (dat.joinLO (insertCoord v lv layRest) onl) v = some c})
                = μRest.expect (fun _ => (0 : ℝ)) := by simp_rw [hzero]
            _ = 0 := μRest.expect_const 0)
    calc
      ∑ lv : dat.LayoutInput v, (dat.layoutDist v).prob lv *
          (prodDist (fun u : {u : dat.V // u ≠ v} => dat.layoutDist u.1)).expect
            (fun layRest => dat.onlineFlatDist.probOf
              {onl | dat.nibbleColor (dat.joinLO (insertCoord v lv layRest) onl) v = some c})
          ≤ ∑ lv : dat.LayoutInput v, (dat.layoutDist v).prob lv *
              (if c ∈ lv.1.1 then 1 / (nibbleH q : ℝ) + cBad else 0) :=
        Finset.sum_le_sum fun lv _ => mul_le_mul_of_nonneg_left (hinner lv) (FinDist.nonneg _ _)
      _ = (dat.layoutDist v).probOf {lv | c ∈ lv.1.1} * (1 / (nibbleH q : ℝ) + cBad) := by
        have hEq : (fun lv : dat.LayoutInput v =>
            (dat.layoutDist v).prob lv * (if c ∈ lv.1.1 then 1 / (nibbleH q : ℝ) + cBad else 0)) =
            fun lv => ((dat.layoutDist v).prob lv * FinDist.ind {lv' : dat.LayoutInput v | c ∈ lv'.1.1} lv) *
              (1 / (nibbleH q : ℝ) + cBad) := by
          ext lv; by_cases h : c ∈ lv.1.1 <;> simp [FinDist.ind, h]
        rw [hEq, ← Finset.sum_mul, ← FinDist.expect_ind]
        rfl
      _ = ((nibbleH q : ℝ) / (L : ℝ)) * (1 / (nibbleH q : ℝ) + cBad) := by
        unfold layoutDist
        rw [show {lv : dat.LayoutInput v | c ∈ lv.1.1} =
            {lv | lv.1 ∈ {M : dat.MenuType v | c ∈ M.1}} from rfl,
          FinDist.prod_probOf_fst, dat.uniform_menu_mem_prob v hcl]
      _ = (1 + (nibbleH q : ℝ) ^ 2 * (nibbleT p : ℝ) * Real.exp (- nibbleBadRate p * (nibbleH q : ℝ))) /
            (L : ℝ) := by
        dsimp [cBad]; field_simp [hh_pos.ne', hL_pos.ne']
  · have hempty : {ω | dat.nibbleColor ω v = some c} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hc_eq
      exact hcl (dat.nibbleColorGen_mem hc_eq).2
    rw [hempty, FinDist.probOf_empty]
    positivity

/-- **Lemma 5.2 (Joint bound)**: for every subset `S : Finset dat.V` and color prescription
`col : dat.V → dat.Q`, `Pr(∀ v ∈ S, nibbleColor v = some (col v)) ≤ (log(2/α) / L)^|S|`. -/
theorem nibble_joint_bound (S : Finset dat.V) (col : dat.V → dat.Q) :
    dat.nibbleDist.probOf {ω | ∀ v ∈ S, dat.nibbleColor ω v = some (col v)} ≤
      (Real.log (2 / p.α) / (L : ℝ)) ^ S.card := by
  classical
  have hα0 : 0 < p.α := p.α_pos
  have hlog_nn : 0 ≤ Real.log (2 / p.α) :=
    Real.log_nonneg (by rw [one_le_div hα0]; linarith [α_lt_half p])
  have hh_pos : (0 : ℝ) < (nibbleH q : ℝ) := Nat.cast_pos.2 (nibbleH_pos_of_large dat.hlargeQ)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (nibbleH_pos_of_large dat.hlargeQ) dat.hh_le_L)
  by_cases hall_mem : ∀ v ∈ S, col v ∈ dat.lists v
  · let fCoord : (v : dat.V) → dat.LayoutInput v → ℝ := fun v lv =>
      if col v ∈ lv.1.1 ∧ lv.2.1 < nibbleJ p then 1 / nibbleL p q lv.2.1 else 0
    have hpt : ∀ lay : dat.Layout,
        dat.onlineFlatDist.probOf {onl | ∀ v ∈ S, dat.nibbleColor (dat.joinLO lay onl) v = some (col v)} ≤
          ∏ v ∈ S, fCoord v (lay v) := by
      intro lay
      by_cases hcond : ∀ v ∈ S, col v ∈ (lay v).1.1 ∧ (lay v).2.1 < nibbleJ p
      · have hprod_eq : ∏ v ∈ S, fCoord v (lay v) = ∏ v ∈ S, (1 / nibbleL p q (lay v).2.1) := by
          refine Finset.prod_congr rfl fun v hv => by simp [fCoord, hcond v hv]
        rw [hprod_eq]
        have hsub :
            {onl | ∀ v ∈ S, dat.nibbleColor (dat.joinLO lay onl) v = some (col v)} ⊆
            {onl | ∀ v ∈ S, ∀ hlt : (lay v).2.1 < nibbleJ p,
              dat.propChoice (dat.joinLO lay onl) ⟨(lay v).2.1, hlt⟩ v = some (col v)} := by
          intro onl honl v hv hlt
          have hcv := honl v hv
          unfold nibbleColor nibbleColorGen at hcv
          split_ifs at hcv with hact
          dsimp only at hcv
          cases hp : dat.propChoice (dat.joinLO lay onl) ⟨(lay v).2.1, hlt⟩ v with
          | none =>
            have hp' : dat.propChoiceGen (fun _ => true) (dat.joinLO lay onl)
                ⟨(dat.timeOf (dat.joinLO lay onl) v).1, hact.2⟩ v = none := hp
            rw [hp'] at hcv; simp at hcv
          | some c' =>
            have hp' : dat.propChoiceGen (fun _ => true) (dat.joinLO lay onl)
                ⟨(dat.timeOf (dat.joinLO lay onl) v).1, hact.2⟩ v = some c' := hp
            rw [hp'] at hcv
            simp only at hcv
            split_ifs at hcv with hall
            injection hcv with hcc; subst hcc; rfl
        exact (dat.onlineFlatDist.probOf_mono hsub).trans
          (dat.online_joint_prop_le lay S col fun v hv => (hcond v hv).2)
      · push Not at hcond
        rcases hcond with ⟨v₀, hv₀, hbad⟩
        have hempty :
            {onl | ∀ v ∈ S, dat.nibbleColor (dat.joinLO lay onl) v = some (col v)} = ∅ := by
          ext onl; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hall
          have hv_col := hall v₀ hv₀
          have hcm : col v₀ ∈ (lay v₀).1.1 := (dat.nibbleColorGen_mem hv_col).1
          have hlt := hbad hcm
          unfold nibbleColor nibbleColorGen at hv_col
          split_ifs at hv_col with hact
          exact not_lt.2 hlt hact.2
        rw [hempty, FinDist.probOf_empty]
        refine Finset.prod_nonneg fun v _ => ?_
        dsimp [fCoord]
        split_ifs with h
        · have hLp : 0 < nibbleL p q (lay v).2.1 :=
            lt_of_lt_of_le (by norm_num) (nibbleL_lower_and_bounds dat.hlargeQ _ h.2.le).2.2.1
          exact (one_div_pos.2 hLp).le
        · exact le_rfl
    have hexp_v : ∀ v ∈ S, (dat.layoutDist v).expect (fCoord v) ≤ Real.log (2 / p.α) / (L : ℝ) := by
      intro v hv
      have hcl : col v ∈ dat.lists v := hall_mem v hv
      unfold layoutDist
      rw [FinDist.prod_expect_fubini]
      have hinner : ∀ M : dat.MenuType v,
          (FinDist.uniform (Fin (nibbleT p))).expect (fun t => fCoord v (M, t)) =
            (if col v ∈ M.1 then (1 : ℝ) else 0) *
              (nibbleDelta p * ∑ i ∈ Finset.range (nibbleJ p), (1 / nibbleL p q i)) := by
        intro M
        by_cases hm : col v ∈ M.1
        · simp only [hm, ite_true, one_mul]
          unfold FinDist.expect FinDist.uniform
          have hcard : (Fintype.card (Fin (nibbleT p)) : ℝ)⁻¹ = nibbleDelta p := by
            simp [Fintype.card_fin, nibbleDelta]
          simp_rw [hcard]
          rw [← Finset.mul_sum]
          congr 1
          have hsplit :
              ∑ t : Fin (nibbleT p), fCoord v (M, t) =
              ∑ t ∈ Finset.univ.filter (fun t : Fin (nibbleT p) => t.1 < nibbleJ p), (1 / nibbleL p q t.1) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun t _ => ?_
            dsimp [fCoord]; simp [hm]
          rw [hsplit]
          refine Finset.sum_bij (fun t _ => t.1) ?_ ?_ ?_ ?_
          · intro t ht; exact Finset.mem_range.2 (Finset.mem_filter.1 ht).2
          · intro t₁ _ t₂ _ h; exact Fin.ext h
          · intro i hi
            have hiJ : i < nibbleJ p := Finset.mem_range.1 hi
            exact ⟨⟨i, lt_of_lt_of_le hiJ (nibbleJ_le_T p)⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hiJ⟩, rfl⟩
          · intro _ _; rfl
        · simp only [hm, ite_false, zero_mul]
          have hf0 : (fun t : Fin (nibbleT p) => fCoord v (M, t)) = fun _ => 0 := by
            ext t; simp [fCoord, hm]
          rw [hf0, FinDist.expect_const]
      simp_rw [hinner, ← mul_assoc, ← Finset.sum_mul]
      have hmenu :
          (∑ M : dat.MenuType v, (FinDist.uniform (dat.MenuType v)).prob M *
            if col v ∈ M.1 then (1 : ℝ) else 0) = (nibbleH q : ℝ) / (L : ℝ) := by
        rw [← dat.uniform_menu_mem_prob v hcl, ← FinDist.expect_ind]
        unfold FinDist.expect
        refine Finset.sum_congr rfl fun M _ => ?_
        by_cases h : col v ∈ M.1 <;> simp [FinDist.ind, h]
      rw [hmenu]
      have hriem := nibble_riemann_sum_le dat.hlargeQ
      have hmul_sum :
          (nibbleH q : ℝ) / (L : ℝ) * nibbleDelta p * ∑ i ∈ Finset.range (nibbleJ p), 1 / nibbleL p q i =
          (nibbleDelta p * ∑ i ∈ Finset.range (nibbleJ p), (nibbleH q : ℝ) / nibbleL p q i) / (L : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        have h1 : ∀ i, (nibbleH q : ℝ) / nibbleL p q i = (nibbleH q : ℝ) * (1 / nibbleL p q i) :=
          fun i => by ring
        simp_rw [h1, ← Finset.mul_sum]
        ring
      rw [hmul_sum]
      exact div_le_div_of_nonneg_right hriem hL_pos.le
    have hind : MutuallyIndepVars dat.layoutProdDist S (fun v lay => fCoord v (lay v)) :=
      MutuallyIndepVars.of_coords dat.layoutDist S fCoord
    rw [dat.nibbleDist_probOf_splitLO]
    calc
      ∑ lay : dat.Layout, dat.layoutProdDist.prob lay *
          dat.onlineFlatDist.probOf
            {onl | dat.joinLO lay onl ∈ {ω | ∀ v ∈ S, dat.nibbleColor ω v = some (col v)}}
          ≤ ∑ lay : dat.Layout, dat.layoutProdDist.prob lay * ∏ v ∈ S, fCoord v (lay v) :=
        Finset.sum_le_sum fun lay _ => mul_le_mul_of_nonneg_left (hpt lay) (FinDist.nonneg _ _)
      _ = dat.layoutProdDist.expect (fun lay => ∏ v ∈ S, fCoord v (lay v)) := rfl
      _ = ∏ v ∈ S, dat.layoutProdDist.expect (fun lay => fCoord v (lay v)) :=
        hind (fun _ x => x)
      _ = ∏ v ∈ S, (dat.layoutDist v).expect (fCoord v) :=
        Finset.prod_congr rfl fun v _ => prodDist_expect_coord dat.layoutDist v (fCoord v)
      _ ≤ ∏ _v ∈ S, (Real.log (2 / p.α) / (L : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun v _ => ?_) hexp_v
        refine FinDist.expect_nonneg _ fun lv => ?_
        dsimp [fCoord]
        split_ifs with h
        · have hLp : 0 < nibbleL p q lv.2.1 :=
            lt_of_lt_of_le (by norm_num) (nibbleL_lower_and_bounds dat.hlargeQ _ h.2.le).2.2.1
          exact (one_div_pos.2 hLp).le
        · exact le_rfl
      _ = (Real.log (2 / p.α) / (L : ℝ)) ^ S.card := by rw [Finset.prod_const]
  · push Not at hall_mem
    rcases hall_mem with ⟨v₀, hv₀, hnot⟩
    have hempty : {ω | ∀ v ∈ S, dat.nibbleColor ω v = some (col v)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hall
      exact hnot (dat.nibbleColorGen_mem (hall v₀ hv₀)).2
    rw [hempty, FinDist.probOf_empty]
    exact pow_nonneg (div_nonneg hlog_nn hL_pos.le) _

/-! ### 5. Sampled-Graph & Prospective Menu-Hit Chernoff Tails -/

/-- General weighted menu-hit upper tail on `dat.nibbleDist`:
for any `S : Finset dat.V`, per-vertex target sets `F : dat.V → Finset dat.Q`, weights `w u ∈ [0, 1]`,
mean upper bound `M ≥ 0`, and threshold `b > 0`,
`Pr(∑_{u ∈ S} w u * 1_{¬ Disjoint (F u) (menu u)} ≥ b) ≤ (e * M / b)^b`. -/
theorem menu_disjoint_sum_rpow_tail (S : Finset dat.V) (F : dat.V → Finset dat.Q)
    (w : dat.V → ℝ) (hw0 : ∀ u ∈ S, 0 ≤ w u) (hw1 : ∀ u ∈ S, w u ≤ 1)
    {M b : ℝ}
    (hM : ∑ u ∈ S, w u * (((F u ∩ dat.lists u).card : ℝ) * ((nibbleH q : ℝ) / (L : ℝ))) ≤ M)
    (hM0 : 0 ≤ M) (hb : 0 < b) :
    dat.nibbleDist.probOf
        {ω | b ≤ ∑ u ∈ S, if ¬ Disjoint (F u) (dat.menuOf ω u) then w u else 0} ≤
      (Real.exp 1 * M / b) ^ b := by
  classical
  let fCoord : (u : dat.V) → dat.VInput u → ℝ := fun u x =>
    if ¬ Disjoint (F u) x.1.1.1 then w u else 0
  let X : dat.V → (∀ u : dat.V, dat.VInput u) → ℝ := fun u ω => fCoord u (ω u)
  have hind : MutuallyIndepVars dat.nibbleDist S X :=
    MutuallyIndepVars.of_coords dat.vertexDist S fCoord
  have h0 : ∀ u ∈ S, ∀ ω, 0 ≤ X u ω := fun u hu ω => by
    by_cases h : Disjoint (F u) (ω u).1.1.1 <;> simp [X, fCoord, h, hw0 u hu]
  have h1 : ∀ u ∈ S, ∀ ω, X u ω ≤ 1 := fun u hu ω => by
    by_cases h : Disjoint (F u) (ω u).1.1.1 <;> simp [X, fCoord, h, hw1 u hu]
  have hexp_u : ∀ u ∈ S,
      dat.nibbleDist.expect (X u) ≤
        w u * (((F u ∩ dat.lists u).card : ℝ) * ((nibbleH q : ℝ) / (L : ℝ))) := by
    intro u hu
    unfold nibbleDist
    rw [show X u = fun ω => fCoord u (ω u) from rfl,
      prodDist_expect_coord dat.vertexDist u (fCoord u)]
    have hEq : (dat.vertexDist u).expect (fCoord u) =
        w u * (dat.vertexDist u).probOf {x | ¬ Disjoint (F u) x.1.1.1} := by
      have hf : fCoord u = fun x => w u * FinDist.ind {x' : dat.VInput u | ¬ Disjoint (F u) x'.1.1.1} x := by
        ext x; by_cases h : ¬ Disjoint (F u) x.1.1.1 <;> simp [fCoord, FinDist.ind, h]
      rw [hf, FinDist.expect_const_mul, FinDist.expect_ind]
    rw [hEq]
    refine mul_le_mul_of_nonneg_left ?_ (hw0 u hu)
    unfold vertexDist layoutDist
    rw [show {x : dat.VInput u | ¬ Disjoint (F u) x.1.1.1} =
        {x | x.1 ∈ {lv : dat.LayoutInput u | lv.1 ∈ {M : dat.MenuType u | ¬ Disjoint (F u) M.1}}} from rfl,
      FinDist.prod_probOf_fst, FinDist.prod_probOf_fst]
    have hsub : {M : dat.MenuType u | ¬ Disjoint (F u) M.1} ⊆
        ⋃ c ∈ F u ∩ dat.lists u, {M : dat.MenuType u | c ∈ M.1} := by
      intro M hMnd
      simp only [Set.mem_ofPred_eq, Finset.not_disjoint_iff] at hMnd
      rcases hMnd with ⟨c, hcF, hcM⟩
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨c, Finset.mem_inter.2 ⟨hcF, M.2.1 hcM⟩, hcM⟩
    calc
      (FinDist.uniform (dat.MenuType u)).probOf {M : dat.MenuType u | ¬ Disjoint (F u) M.1}
          ≤ (FinDist.uniform (dat.MenuType u)).probOf
              (⋃ c ∈ F u ∩ dat.lists u, {M : dat.MenuType u | c ∈ M.1}) :=
        FinDist.probOf_mono _ hsub
      _ ≤ ∑ c ∈ F u ∩ dat.lists u, (FinDist.uniform (dat.MenuType u)).probOf {M : dat.MenuType u | c ∈ M.1} :=
        FinDist.probOf_biUnion_le _ _ _
      _ = ∑ _c ∈ F u ∩ dat.lists u, ((nibbleH q : ℝ) / (L : ℝ)) :=
        Finset.sum_congr rfl fun c hc => dat.uniform_menu_mem_prob u (Finset.mem_inter.1 hc).2
      _ = ((F u ∩ dat.lists u).card : ℝ) * ((nibbleH q : ℝ) / (L : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hsum_M : ∑ u ∈ S, dat.nibbleDist.expect (X u) ≤ M :=
    (Finset.sum_le_sum hexp_u).trans hM
  exact chernoff_upper_rpow_le dat.nibbleDist S hind h0 h1 hsum_M hM0 hb

/-- Single-color-per-vertex specialization of `menu_disjoint_sum_rpow_tail`:
covers prospective large-cut column mass, real-head sampled degree, and nontiny block-name sampled degree. -/
theorem menu_hit_single_rpow_tail (S : Finset dat.V) (col : dat.V → dat.Q)
    (w : dat.V → ℝ) (hw0 : ∀ u ∈ S, 0 ≤ w u) (hw1 : ∀ u ∈ S, w u ≤ 1)
    {W b : ℝ} (hW : ∑ u ∈ S.filter (fun u => col u ∈ dat.lists u), w u ≤ W)
    (hW0 : 0 ≤ W) (hb : 0 < b) :
    dat.nibbleDist.probOf
        {ω | b ≤ ∑ u ∈ S, if col u ∈ dat.menuOf ω u then w u else 0} ≤
      (Real.exp 1 * (W * ((nibbleH q : ℝ) / (L : ℝ))) / b) ^ b := by
  classical
  have hM : ∑ u ∈ S, w u * ((({col u} ∩ dat.lists u).card : ℝ) * ((nibbleH q : ℝ) / (L : ℝ))) ≤
      W * ((nibbleH q : ℝ) / (L : ℝ)) := by
    have hrewrite :
        ∑ u ∈ S, w u * ((({col u} ∩ dat.lists u).card : ℝ) * ((nibbleH q : ℝ) / (L : ℝ))) =
        (∑ u ∈ S.filter (fun u => col u ∈ dat.lists u), w u) * ((nibbleH q : ℝ) / (L : ℝ)) := by
      rw [Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hc : col u ∈ dat.lists u
      · have h1 : ({col u} ∩ dat.lists u) = {col u} := by ext x; simp [hc]
        rw [h1]; simp [hc]
      · have h0 : ({col u} ∩ dat.lists u) = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, hx⟩; exact hc hx
        rw [h0]; simp [hc]
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_right hW (by positivity)
  have hEq :
      {ω | b ≤ ∑ u ∈ S, if col u ∈ dat.menuOf ω u then w u else 0} =
      {ω | b ≤ ∑ u ∈ S, if ¬ Disjoint ({col u} : Finset dat.Q) (dat.menuOf ω u) then w u else 0} := by
    ext ω; simp only [Set.mem_ofPred_eq, Finset.disjoint_singleton_left, not_not]
  rw [hEq]
  exact dat.menu_disjoint_sum_rpow_tail S (fun u => {col u}) w hw0 hw1 hM (by positivity) hb

open Classical in
/-- **Sampled-graph degree tail**: for every `v : dat.V` and `b > 0`,
`Pr(|{u : sampAdj ω v u}| ≥ b) ≤ (e * h² / b)^b` (independent of `D`!). -/
theorem sampDeg_rpow_tail (v : dat.V) {b : ℝ} (hb : 0 < b) :
    dat.nibbleDist.probOf
        {ω | b ≤ ((Finset.univ.filter fun u : dat.V => dat.sampAdj ω v u).card : ℝ)} ≤
      (Real.exp 1 * (nibbleH q : ℝ) ^ 2 / b) ^ b := by
  have hh_pos : 0 < nibbleH q := nibbleH_pos_of_large dat.hlargeQ
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le hh_pos dat.hh_le_L)
  unfold nibbleDist
  rw [prodDist_probOf_split_one (i₀ := v)]
  have hgiven : ∀ xv : dat.VInput v,
      (prodDist (fun u : {u : dat.V // u ≠ v} => dat.vertexDist u.1)).probOf
        {ωRest | insertCoord v xv ωRest ∈
          {ω | b ≤ ((Finset.univ.filter fun u : dat.V => dat.sampAdj ω v u).card : ℝ)}} ≤
        (Real.exp 1 * (nibbleH q : ℝ) ^ 2 / b) ^ b := by
    intro xv
    let μRest := prodDist (fun u : {u : dat.V // u ≠ v} => dat.vertexDist u.1)
    let Nv : Finset {u : dat.V // u ≠ v} := Finset.univ.filter fun u => dat.G₀.Adj v u.1
    let fCoord : (u : {u : dat.V // u ≠ v}) → dat.VInput u.1 → ℝ := fun _ xu =>
      if ¬ Disjoint xv.1.1.1 xu.1.1.1 then 1 else 0
    let X : {u : dat.V // u ≠ v} → ((u : {u : dat.V // u ≠ v}) → dat.VInput u.1) → ℝ :=
      fun u ωRest => fCoord u (ωRest u)
    have hind : MutuallyIndepVars μRest Nv X :=
      MutuallyIndepVars.of_coords (fun u : {u : dat.V // u ≠ v} => dat.vertexDist u.1) Nv fCoord
    have h0 : ∀ u ∈ Nv, ∀ ωRest, 0 ≤ X u ωRest := fun _ _ _ => by
      dsimp [X, fCoord]; split_ifs <;> norm_num
    have h1 : ∀ u ∈ Nv, ∀ ωRest, X u ωRest ≤ 1 := fun _ _ _ => by
      dsimp [X, fCoord]; split_ifs <;> norm_num
    have hexp_u : ∀ u ∈ Nv,
        μRest.expect (X u) ≤ ((xv.1.1.1 ∩ dat.lists u.1).card : ℝ) * ((nibbleH q : ℝ) / (L : ℝ)) := by
      intro u _
      rw [show X u = fun ωRest => fCoord u (ωRest u) from rfl,
        prodDist_expect_coord (d := fun u' : {u' : dat.V // u' ≠ v} => dat.vertexDist u'.1) u (fCoord u)]
      have hEq : (dat.vertexDist u.1).expect (fCoord u) =
          (dat.vertexDist u.1).probOf {xu | ¬ Disjoint xv.1.1.1 xu.1.1.1} := by
        rw [← FinDist.expect_ind]; congr 1; ext xu
        by_cases h : ¬ Disjoint xv.1.1.1 xu.1.1.1 <;> simp [fCoord, FinDist.ind, h]
      rw [hEq]
      unfold vertexDist layoutDist
      rw [show {xu : dat.VInput u.1 | ¬ Disjoint xv.1.1.1 xu.1.1.1} =
          {xu | xu.1 ∈ {lv : dat.LayoutInput u.1 | lv.1 ∈ {M : dat.MenuType u.1 | ¬ Disjoint xv.1.1.1 M.1}}} from rfl,
        FinDist.prod_probOf_fst, FinDist.prod_probOf_fst]
      have hsub : {M : dat.MenuType u.1 | ¬ Disjoint xv.1.1.1 M.1} ⊆
          ⋃ c ∈ xv.1.1.1 ∩ dat.lists u.1, {M : dat.MenuType u.1 | c ∈ M.1} := by
        intro M hMnd
        simp only [Set.mem_ofPred_eq, Finset.not_disjoint_iff] at hMnd
        rcases hMnd with ⟨c, hc1, hc2⟩
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨c, Finset.mem_inter.2 ⟨hc1, M.2.1 hc2⟩, hc2⟩
      calc
        (FinDist.uniform (dat.MenuType u.1)).probOf {M : dat.MenuType u.1 | ¬ Disjoint xv.1.1.1 M.1}
            ≤ (FinDist.uniform (dat.MenuType u.1)).probOf
                (⋃ c ∈ xv.1.1.1 ∩ dat.lists u.1, {M : dat.MenuType u.1 | c ∈ M.1}) :=
          FinDist.probOf_mono _ hsub
        _ ≤ ∑ c ∈ xv.1.1.1 ∩ dat.lists u.1,
              (FinDist.uniform (dat.MenuType u.1)).probOf {M : dat.MenuType u.1 | c ∈ M.1} :=
          FinDist.probOf_biUnion_le _ _ _
        _ = ∑ _c ∈ xv.1.1.1 ∩ dat.lists u.1, ((nibbleH q : ℝ) / (L : ℝ)) :=
          Finset.sum_congr rfl fun c hc => dat.uniform_menu_mem_prob u.1 (Finset.mem_inter.1 hc).2
        _ = ((xv.1.1.1 ∩ dat.lists u.1).card : ℝ) * ((nibbleH q : ℝ) / (L : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    have hsum_le : ∑ u ∈ Nv, μRest.expect (X u) ≤ (nibbleH q : ℝ) ^ 2 := by
      have hswap :
          ∑ u ∈ Nv, ((xv.1.1.1 ∩ dat.lists u.1).card : ℝ) =
          ∑ c ∈ xv.1.1.1, ((Nv.filter fun u => c ∈ dat.lists u.1).card : ℝ) := by
        have hnat :
            ∑ u ∈ Nv, (xv.1.1.1 ∩ dat.lists u.1).card =
            ∑ c ∈ xv.1.1.1, (Nv.filter fun u => c ∈ dat.lists u.1).card := by
          have h1 : ∀ u ∈ Nv, (xv.1.1.1 ∩ dat.lists u.1).card =
              ∑ c ∈ xv.1.1.1, if c ∈ dat.lists u.1 then 1 else 0 := fun u _ => by
            rw [← Finset.card_filter]
            refine congrArg Finset.card ?_
            ext c; simp
          have h2 : ∀ c ∈ xv.1.1.1, (Nv.filter fun u => c ∈ dat.lists u.1).card =
              ∑ u ∈ Nv, if c ∈ dat.lists u.1 then 1 else 0 := fun c _ => by
            rw [Finset.card_filter]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          exact Finset.sum_congr rfl fun c hc => (h2 c hc).symm
        exact_mod_cast hnat
      have hcol_le : ∀ c ∈ xv.1.1.1, (Nv.filter fun u => c ∈ dat.lists u.1).card ≤ L := by
        intro c hc
        have hbij :
            (Nv.filter fun u => c ∈ dat.lists u.1).card =
            (Finset.univ.filter fun u : dat.V => dat.G₀.Adj v u ∧ c ∈ dat.lists u).card := by
          refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
          · intro u hu
            obtain ⟨huN, hcl⟩ := Finset.mem_filter.1 hu
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 huN).2, hcl⟩
          · intro u₁ _ u₂ _ h; exact Subtype.ext h
          · intro u hu
            obtain ⟨hadj, hcl⟩ := (Finset.mem_filter.1 hu).2
            exact ⟨⟨u, (dat.G₀.ne_of_adj hadj).symm⟩,
              Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩, hcl⟩, rfl⟩
        rw [hbij]
        exact dat.hcol_deg v c (xv.1.1.2.1 hc)
      calc
        ∑ u ∈ Nv, μRest.expect (X u)
            ≤ ∑ u ∈ Nv, ((xv.1.1.1 ∩ dat.lists u.1).card : ℝ) * ((nibbleH q : ℝ) / (L : ℝ)) :=
          Finset.sum_le_sum hexp_u
        _ = (∑ u ∈ Nv, ((xv.1.1.1 ∩ dat.lists u.1).card : ℝ)) * ((nibbleH q : ℝ) / (L : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
        _ = (∑ c ∈ xv.1.1.1, ((Nv.filter fun u => c ∈ dat.lists u.1).card : ℝ)) *
              ((nibbleH q : ℝ) / (L : ℝ)) := by rw [hswap]
        _ ≤ (∑ _c ∈ xv.1.1.1, (L : ℝ)) * ((nibbleH q : ℝ) / (L : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum fun c hc => Nat.cast_le.2 (hcol_le c hc)) (by positivity)
        _ = ((xv.1.1.1.card : ℝ) * (L : ℝ)) * ((nibbleH q : ℝ) / (L : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ = (nibbleH q : ℝ) ^ 2 := by
          rw [xv.1.1.2.2]; field_simp [hL_pos.ne']
    have hcount_eq : ∀ ωRest : (u : {u : dat.V // u ≠ v}) → dat.VInput u.1,
        ((Finset.univ.filter fun u : dat.V => dat.sampAdj (insertCoord v xv ωRest) v u).card : ℝ) =
        ∑ u ∈ Nv, X u ωRest := by
      intro ωRest
      have hbij :
          (Finset.univ.filter fun u : dat.V => dat.sampAdj (insertCoord v xv ωRest) v u).card =
          (Nv.filter fun u => ¬ Disjoint xv.1.1.1 (ωRest u).1.1.1).card := by
        refine Finset.card_bij (fun u hu => ⟨u, (dat.G₀.ne_of_adj (Finset.mem_filter.1 hu).2.1).symm⟩) ?_ ?_ ?_
        · intro u hu
          obtain ⟨hadj, hnd⟩ := (Finset.mem_filter.1 hu).2
          have hne : u ≠ v := (dat.G₀.ne_of_adj hadj).symm
          have hmv : dat.menuOf (insertCoord v xv ωRest) v = xv.1.1.1 := by simp [menuOf, insertCoord]
          have hmu : dat.menuOf (insertCoord v xv ωRest) u = (ωRest ⟨u, hne⟩).1.1.1 := by
            simp [menuOf, insertCoord, hne]
          rw [hmv, hmu] at hnd
          exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj⟩, hnd⟩
        · intro u₁ _ u₂ _ h; exact congrArg Subtype.val h
        · intro u hu
          obtain ⟨huN, hnd⟩ := Finset.mem_filter.1 hu
          have hadj : dat.G₀.Adj v u.1 := (Finset.mem_filter.1 huN).2
          have hmv : dat.menuOf (insertCoord v xv ωRest) v = xv.1.1.1 := by simp [menuOf, insertCoord]
          have hmu : dat.menuOf (insertCoord v xv ωRest) u.1 = (ωRest u).1.1.1 := by
            simp [menuOf, insertCoord, u.2]
          refine ⟨u.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj, ?_⟩, Subtype.ext rfl⟩
          rwa [hmv, hmu]
      rw [hbij, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp [X, fCoord]; split_ifs <;> simp
    have hEq_ev :
        {ωRest | insertCoord v xv ωRest ∈
          {ω | b ≤ ((Finset.univ.filter fun u : dat.V => dat.sampAdj ω v u).card : ℝ)}} =
        {ωRest | b ≤ ∑ u ∈ Nv, X u ωRest} := by
      ext ωRest; simp only [Set.mem_ofPred_eq, hcount_eq ωRest]
    rw [hEq_ev]
    exact chernoff_upper_rpow_le μRest Nv hind h0 h1 hsum_le (sq_nonneg _) hb
  calc
    ∑ xv : dat.VInput v, (dat.vertexDist v).prob xv *
        (prodDist (fun u : {u : dat.V // u ≠ v} => dat.vertexDist u.1)).probOf
          {ωRest | insertCoord v xv ωRest ∈
            {ω | b ≤ ((Finset.univ.filter fun u : dat.V => dat.sampAdj ω v u).card : ℝ)}}
        ≤ ∑ xv : dat.VInput v, (dat.vertexDist v).prob xv *
            (Real.exp 1 * (nibbleH q : ℝ) ^ 2 / b) ^ b :=
      Finset.sum_le_sum fun xv _ => mul_le_mul_of_nonneg_left (hgiven xv) (FinDist.nonneg _ _)
    _ = (∑ xv : dat.VInput v, (dat.vertexDist v).prob xv) *
          (Real.exp 1 * (nibbleH q : ℝ) ^ 2 / b) ^ b := (Finset.sum_mul _ _ _).symm
    _ = (Real.exp 1 * (nibbleH q : ℝ) ^ 2 / b) ^ b := by rw [FinDist.sum_eq_one, one_mul]

end FrozenListData

/-! ### 6. Asymptotic Threshold `q₀(p, ε)` for Lemma 5.2 Vacancy & Marginal Error -/

/-- For every `p : TCC4Params` and every `ε > 0`, there exists `q₀ : ℕ` such that for all `q ≥ q₀`:
1. `NibbleLargeQ p q` holds;
2. the Lemma 5.2 vacancy upper bound is strictly `< 0.003 * p.η`;
3. the Lemma 5.2 marginal relative error `h² T exp(-c_α h) ≤ ε`. -/
theorem exists_nibble_large_q0 (p : TCC4Params) {ε : ℝ} (hε : 0 < ε) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
      NibbleLargeQ p q ∧
      p.α + nibbleDelta p +
        2 / (p.α * Real.sqrt (nibbleH q : ℝ)) +
        2 * (nibbleD0 p q : ℝ) / (p.α * (nibbleH q : ℝ)) +
        (nibbleH q : ℝ) * (nibbleT p : ℝ) * Real.exp (- nibbleBadRate p * (nibbleH q : ℝ)) <
          (3 : ℝ) / 1000 * p.η ∧
      (nibbleH q : ℝ) ^ 2 * (nibbleT p : ℝ) * Real.exp (- nibbleBadRate p * (nibbleH q : ℝ)) ≤ ε := by
  obtain ⟨q₁, hq₁⟩ := exists_nibbleLargeQ p
  have hα0 : 0 < p.α := p.α_pos
  have hδ0 : 0 < nibbleDelta p := nibbleDelta_pos p
  have hbudget := frozen_vacancy_budget p
  dsimp only at hbudget
  have hT_eq : (1 : ℝ) / (Nat.ceil (16 / p.α ^ 2) : ℝ) = nibbleDelta p := rfl
  rw [hT_eq] at hbudget
  let gap : ℝ := (3 : ℝ) / 1000 * p.η - (p.α + nibbleDelta p + 3 * nibbleDelta p / p.α)
  have hgap : 0 < gap := sub_pos.2 hbudget
  let η₁ : ℝ := min (gap / 4) ε
  have hη₁ : 0 < η₁ := lt_min (by positivity) hε
  -- For `q ≥ q₂`, `h ≥ max (2 / (p.α * (gap / 4)))²` and `2 / (p.α * h) ≤ (gap / 4)` and `h ≥ 3 / δ`
  -- Wait: `(1 + α / 8) * 2 = 2 + α / 4 < 3`, so `2 * d₀ / (α * h) ≤ 2 * (1 + α/8) * δ / α + 2 / (α * h)
  --   ≤ 3 * δ / α + 2 / (α * h)`.
  -- For `q ≥ q₃`, `(h² * T / η₁) * exp(- c_α * h) ≤ 1` using `exists_poly_mul_exp_neg_log_sq_le_one`.
  let cBad : ℝ := nibbleBadRate p
  have hcBad : 0 < cBad := nibbleBadRate_pos p
  have hT_pos : (0 : ℝ) < (nibbleT p : ℝ) := Nat.cast_pos.2 (nibbleT_pos p)
  obtain ⟨q₂, hq₂⟩ := exists_poly_mul_exp_neg_log_sq_le_one
    (a := cBad) (C := (4 * (nibbleT p : ℝ)) / η₁) hcBad (by positivity) 6
  let Hmin : ℝ := max (64 / (p.α ^ 2 * gap ^ 2) + 1) (8 / (p.α * gap) + 1)
  have hHmin_pos : 0 < Hmin := by positivity
  let q₃ : ℕ := Nat.ceil (Real.exp Hmin) + 10
  refine ⟨max (max q₁ q₂) (max q₃ 3), fun q hq => ?_⟩
  have hq1 : q₁ ≤ q := (le_max_left _ _).trans ((le_max_left _ _).trans hq)
  have hq2 : q₂ ≤ q := (le_max_right _ _).trans ((le_max_left _ _).trans hq)
  have hq3 : q₃ ≤ q := (le_max_left _ _).trans ((le_max_right _ _).trans hq)
  have hq_ge3 : 3 ≤ q := (le_max_right _ _).trans ((le_max_right _ _).trans hq)
  have hlarge : NibbleLargeQ p q := hq₁ q hq1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (q : ℝ) := by
    have hq_r : Real.exp 1 ≤ (q : ℝ) := by
      have h1 := exp_1_lt_272
      have h2 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge3
      linarith
    have := Real.log_le_log (Real.exp_pos 1) hq_r
    rwa [Real.log_exp] at this
  have hlog_ge_Hmin : Hmin ≤ Real.log (q : ℝ) := by
    have hq_exp : Real.exp Hmin ≤ (q : ℝ) := by
      have h1 : Real.exp Hmin ≤ (Nat.ceil (Real.exp Hmin) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp Hmin) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (Real.exp Hmin) ≤ q)
      linarith
    have := Real.log_le_log (Real.exp_pos Hmin) hq_exp
    rwa [Real.log_exp] at this
  have hh_ge_log3 : (Real.log (q : ℝ)) ^ 3 ≤ (nibbleH q : ℝ) := Nat.le_ceil _
  have hh_ge_log2 : (Real.log (q : ℝ)) ^ 2 ≤ (nibbleH q : ℝ) := by
    have h1 : (Real.log (q : ℝ)) ^ 2 ≤ (Real.log (q : ℝ)) ^ 3 := by nlinarith
    linarith
  have hh_ge_Hmin : Hmin ≤ (nibbleH q : ℝ) := by
    have h1 : Real.log (q : ℝ) ≤ (Real.log (q : ℝ)) ^ 3 := by nlinarith
    linarith
  have hh_pos : (0 : ℝ) < (nibbleH q : ℝ) := lt_of_lt_of_le hHmin_pos hh_ge_Hmin
  have hh_ge1 : (1 : ℝ) ≤ (nibbleH q : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Real.log (q : ℝ)) ^ 3 := by nlinarith
    linarith
  have hh_le_2log3 : (nibbleH q : ℝ) ≤ 2 * (Real.log (q : ℝ)) ^ 3 := by
    have hceil : (nibbleH q : ℝ) < (Real.log (q : ℝ)) ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : (1 : ℝ) ≤ (Real.log (q : ℝ)) ^ 3 := by nlinarith
    linarith
  have hlog_le_q : Real.log (q : ℝ) ≤ (q : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hq_pos]
  have hh_sq_le : (nibbleH q : ℝ) ^ 2 ≤ 4 * (q : ℝ) ^ 6 := by
    have h1 : (Real.log (q : ℝ)) ^ 3 ≤ (q : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hlog_le_q 3
    have h2 : (nibbleH q : ℝ) ≤ 2 * (q : ℝ) ^ 3 := by linarith
    nlinarith
  have hexp_tail :
      (nibbleH q : ℝ) ^ 2 * (nibbleT p : ℝ) * Real.exp (- cBad * (nibbleH q : ℝ)) ≤ η₁ := by
    have hq2_bound := hq₂ q hq2
    have hexp_le : Real.exp (- cBad * (nibbleH q : ℝ)) ≤ Real.exp (- cBad * (Real.log (q : ℝ)) ^ 2) :=
      Real.exp_le_exp.2 (by nlinarith)
    have hnum_le : (nibbleH q : ℝ) ^ 2 * (nibbleT p : ℝ) ≤ (4 * (nibbleT p : ℝ)) * (q : ℝ) ^ 6 := by
      have hT_nn : (0 : ℝ) ≤ (nibbleT p : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hprod_le :
        (nibbleH q : ℝ) ^ 2 * (nibbleT p : ℝ) * Real.exp (- cBad * (nibbleH q : ℝ)) ≤
          (4 * (nibbleT p : ℝ)) * (q : ℝ) ^ 6 * Real.exp (- cBad * (Real.log (q : ℝ)) ^ 2) :=
      mul_le_mul hnum_le hexp_le (Real.exp_pos _).le (by positivity)
    have hdiv_le :
        (4 * (nibbleT p : ℝ)) * (q : ℝ) ^ 6 * Real.exp (- cBad * (Real.log (q : ℝ)) ^ 2) ≤ η₁ := by
      have hmul := mul_le_mul_of_nonneg_right hq2_bound hη₁.le
      have hsimp : (4 * (nibbleT p : ℝ) / η₁ * (q : ℝ) ^ 6 * Real.exp (- cBad * (Real.log (q : ℝ)) ^ 2)) * η₁ =
          (4 * (nibbleT p : ℝ)) * (q : ℝ) ^ 6 * Real.exp (- cBad * (Real.log (q : ℝ)) ^ 2) := by
        field_simp [hη₁.ne']
      linarith
    exact hprod_le.trans hdiv_le
  have hterm1 : 2 / (p.α * Real.sqrt (nibbleH q : ℝ)) ≤ gap / 4 := by
    have hH1 : 64 / (p.α ^ 2 * gap ^ 2) ≤ (nibbleH q : ℝ) := by
      have : 64 / (p.α ^ 2 * gap ^ 2) + 1 ≤ Hmin := le_max_left _ _
      linarith
    have hsq_ge : 8 / (p.α * gap) ≤ Real.sqrt (nibbleH q : ℝ) := by
      have hsq_eq : (8 / (p.α * gap)) ^ 2 = 64 / (p.α ^ 2 * gap ^ 2) := by
        field_simp [hα0.ne', hgap.ne']
        ring
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 8 / (p.α * gap) by positivity), hsq_eq]
      exact Real.sqrt_le_sqrt hH1
    have hsq_pos : 0 < Real.sqrt (nibbleH q : ℝ) := Real.sqrt_pos.2 hh_pos
    rw [div_le_div_iff₀ (mul_pos hα0 hsq_pos) (by norm_num : (0 : ℝ) < 4)]
    have hmul := mul_le_mul_of_nonneg_left hsq_ge (mul_pos hα0 hgap).le
    have hsimp : p.α * gap * (8 / (p.α * gap)) = 8 := by field_simp [hα0.ne', hgap.ne']
    nlinarith
  have hterm2 : 2 * (nibbleD0 p q : ℝ) / (p.α * (nibbleH q : ℝ)) ≤ 3 * nibbleDelta p / p.α + gap / 4 := by
    have hd0_lt : (nibbleD0 p q : ℝ) < (1 + p.α / 8) * nibbleDelta p * (nibbleH q : ℝ) + 1 := by
      unfold nibbleD0
      exact Nat.ceil_lt_add_one (by positivity)
    have hα_half : p.α < 1 / 2 := α_lt_half p
    have h2d0 : 2 * (nibbleD0 p q : ℝ) ≤ 3 * nibbleDelta p * (nibbleH q : ℝ) + 2 := by
      have hcoef : 2 * (1 + p.α / 8) ≤ 3 := by linarith
      have hprod : 2 * (1 + p.α / 8) * (nibbleDelta p * (nibbleH q : ℝ)) ≤
          3 * (nibbleDelta p * (nibbleH q : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoef (mul_pos hδ0 hh_pos).le
      linarith
    have hH2 : 8 / (p.α * gap) ≤ (nibbleH q : ℝ) := by
      have : 8 / (p.α * gap) + 1 ≤ Hmin := le_max_right _ _
      linarith
    have h2_div : 2 / (p.α * (nibbleH q : ℝ)) ≤ gap / 4 := by
      rw [div_le_div_iff₀ (mul_pos hα0 hh_pos) (by norm_num : (0 : ℝ) < 4)]
      have hmul := mul_le_mul_of_nonneg_left hH2 (mul_pos hα0 hgap).le
      have hsimp : p.α * gap * (8 / (p.α * gap)) = 8 := by field_simp [hα0.ne', hgap.ne']
      linarith
    have hstep1 : 2 * (nibbleD0 p q : ℝ) / (p.α * (nibbleH q : ℝ)) ≤
        (3 * nibbleDelta p * (nibbleH q : ℝ) + 2) / (p.α * (nibbleH q : ℝ)) :=
      div_le_div_of_nonneg_right h2d0 (mul_pos hα0 hh_pos).le
    have hstep2 : (3 * nibbleDelta p * (nibbleH q : ℝ) + 2) / (p.α * (nibbleH q : ℝ)) =
        3 * nibbleDelta p / p.α + 2 / (p.α * (nibbleH q : ℝ)) := by
      field_simp [hα0.ne', hh_pos.ne']
    linarith
  have hterm3 : (nibbleH q : ℝ) * (nibbleT p : ℝ) * Real.exp (- cBad * (nibbleH q : ℝ)) ≤ gap / 4 := by
    have hle_sq : (nibbleH q : ℝ) ≤ (nibbleH q : ℝ) ^ 2 := by nlinarith
    have h1 : (nibbleH q : ℝ) * (nibbleT p : ℝ) * Real.exp (- cBad * (nibbleH q : ℝ)) ≤
        (nibbleH q : ℝ) ^ 2 * (nibbleT p : ℝ) * Real.exp (- cBad * (nibbleH q : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right hle_sq (Nat.cast_nonneg _)
    exact h1.trans (hexp_tail.trans (min_le_left _ _))
  refine ⟨hlarge, ?_, hexp_tail.trans (min_le_right _ _)⟩
  dsimp only [gap] at hterm1 hterm2 hterm3 hgap
  linarith

end

end TCC4.M3
