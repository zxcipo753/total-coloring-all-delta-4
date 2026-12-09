module

public import TCC4.Contracts
public import TCC4.M4_EarlyLLLAndReserve.ParamBounds
public import TCC4.M4_EarlyLLLAndReserve.ProbHelpers

@[expose] public section

/-!
# Early-Phase Definitions and Deterministic Properties (`EarlyDefs`)

Defines:
- `EarlyOutput s st`: the deterministic handoff structure from the Early Phase to Reserve Induction.
- Graph balls `ballH`, block supports `blockEarlySupp`, and prefix supports `prefSupp`, with
  exact symmetry and `poly(q)` cardinality bounds derived from `s.hweight_support`.
- The permutation-driven early coloring process (`earlyMenu`, `earlyList`, `earlyRaw`,
  `earlyCollided`, `earlyTent`, `earlyFailMenu`, `earlyFailPrefix`, `earlyAssign`) on
  `Ω_early = Fin s.numEarly → Equiv.Perm (Fin (p.mainN s.q))`.
- Deterministic invariants: list lower bound `|earlyList| ≥ 0.59998 q`, properness, zero outgoing
  sends, nontiny prefix cap `≤ 0.006 - b`, stage-`< t` measurability, and `DependsOn` lemmas.
-/

namespace TCC4.M4

open scoped BigOperators
open TCC4 TCC4.ProbTools

/-! ### 1. Deterministic Handoff Structure `EarlyOutput` -/

open Classical in
/-- Deterministic output of the Early Phase consumed by Reserve Induction. -/
structure EarlyOutput {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B) where
  f_early : Fin s.numEarly → Option (Fin (p.mainN s.q))
  hf_early_proper : ∀ e₁ e₂ : Fin s.numEarly, s.H.Adj (.inr e₁) (.inr e₂) →
    ∀ c, f_early e₁ = some c → f_early e₂ ≠ some c
  hf_early_vs_ord : ∀ (e : Fin s.numEarly) (u : {v : Fin s.N // v ∈ s.S}),
    s.H.Adj (.inr e) (.inl u) → ∀ c, f_early e = some c → st.f_ord u ≠ some c
  hf_early_zero_send : ∀ (e : Fin s.numEarly) (c : Fin (p.mainN s.q)),
    f_early e = some c →
      ∀ u ∈ s.earlyMembers e, ∀ w : Fin s.N, ∀ hadj : s.G.Adj u w,
        s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ ≠ some (Fin.castLE (Nat.sub_le s.q _) c)
  hsmall_early_light : ∀ (i : Fin s.numBlocks), s.cutRatio i < TCC4Params.κ →
    ∀ c : Fin (p.mainN s.q),
      (∑ e ∈ Finset.univ.filter (fun e : Fin s.numEarly =>
          f_early e = some c ∧ s.blockWeight i (.inr e) ≤ TCC4Params.b),
        s.blockWeight i (.inr e)) ≤ (6 : ℝ) / 1000
  hlarge_prod_all : ∀ (i : Fin s.numBlocks), TCC4Params.κ ≤ s.cutRatio i →
    let fMain : s.Site → Option (Fin (p.mainN s.q)) := fun x =>
      match x with | .inl u => st.f_ord u | .inr e => f_early e
    (∑ x : s.Site,
      ∑ y ∈ Finset.univ.filter (fun y : s.Site =>
          y ≠ x ∧ ∃ c, fMain x = some c ∧ fMain y = some c),
        s.blockWeight i x * s.blockWeight i y) ≤
      Jconst p * ((s.cutRatio i) ^ 2) * (s.q : ℝ) +
        ((3 * p.B + 2 : ℕ) : ℝ) * ((s.q : ℝ) / Real.log (s.q : ℝ))
  hunfin_deg : ∀ x : s.Site,
    let fMain : s.Site → Option (Fin (p.mainN s.q)) := fun x =>
      match x with | .inl u => st.f_ord u | .inr e => f_early e
    (((Finset.univ.filter fun y : s.Site => s.H.Adj x y ∧ fMain y = none).card : ℕ) : ℝ) ≤
      p.η * (s.q : ℝ)
  hunfin_res_head : ∀ w : Fin s.N,
    let fMain : s.Site → Option (Fin (p.mainN s.q)) := fun x =>
      match x with | .inl u => st.f_ord u | .inr e => f_early e
    (∑ x ∈ Finset.univ.filter (fun x : s.Site => fMain x = none),
      ((Finset.univ.filter fun c : Fin s.q =>
        p.mainN s.q ≤ c.1 ∧ ∃ u ∈ s.siteMembers x, ∃ hadj : s.G.Adj u w,
          s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c).card : ℝ)) ≤
      p.η * (p.rq s.q : ℝ)
  hunfin_block : ∀ i : Fin s.numBlocks,
    let fMain : s.Site → Option (Fin (p.mainN s.q)) := fun x =>
      match x with | .inl u => st.f_ord u | .inr e => f_early e
    (∑ x ∈ Finset.univ.filter (fun x : s.Site => fMain x = none), s.blockWeight i x) ≤
      (1 : ℝ) / 2 * p.η * s.cutRatio i * (s.q : ℝ) +
        (1 : ℝ) / 100 * p.η * TCC4Params.κ * (s.q : ℝ)

/-! ### 2. Balls in `H[E]`, Block Supports, and Prefix Supports -/

section Supports

variable {p : TCC4Params} (s : SiteSetup p)

lemma H_deg_early_le_q (e : Fin s.numEarly) :
    (Finset.univ.filter fun y : s.Site => s.H.Adj (.inr e) y).card ≤ s.q := by
  have h1 := s.hH_deg_early e
  have hde := D_e_le p
  have hdeg_eq : @SimpleGraph.degree _ s.H (.inr e) (by classical infer_instance) =
      (Finset.univ.filter fun y : s.Site => s.H.Adj (.inr e) y).card := by
    classical
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
  rw [hdeg_eq] at h1
  have hle : ((Finset.univ.filter fun y : s.Site => s.H.Adj (.inr e) y).card : ℝ) ≤ (s.q : ℝ) := by
    have hq_nn : (0 : ℝ) ≤ (s.q : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact_mod_cast hle

lemma H_early_neighbors_le_q (e : Fin s.numEarly) :
    (Finset.univ.filter fun e' : Fin s.numEarly => s.H.Adj (.inr e) (.inr e')).card ≤ s.q := by
  have hinj : (Finset.univ.filter fun e' : Fin s.numEarly => s.H.Adj (.inr e) (.inr e')).card ≤
      (Finset.univ.filter fun y : s.Site => s.H.Adj (.inr e) y).card := by
    refine Finset.card_le_card_of_injOn Sum.inr ?_ ?_
    · intro e' he'
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
      exact he'
    · intro a _ b _ h; exact Sum.inr.inj h
  exact hinj.trans (H_deg_early_le_q s e)

lemma H_deg_site_le_q (x : s.Site) :
    (Finset.univ.filter fun y : s.Site => s.H.Adj x y).card ≤ s.q := by
  cases x with
  | inl v =>
    have h1 := s.hH_deg_ord v
    have hdeg_eq : @SimpleGraph.degree _ s.H (.inl v) (by classical infer_instance) =
        (Finset.univ.filter fun y : s.Site => s.H.Adj (.inl v) y).card := by
      classical
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
    rw [hdeg_eq] at h1
    have hq := s.hq_lo
    omega
  | inr e => exact H_deg_early_le_q s e

/-- Closed ball of radius `r` around `e` inside `H[E]`. -/
def ballH : ℕ → Fin s.numEarly → Finset (Fin s.numEarly)
  | 0, e => {e}
  | r + 1, e =>
      ballH r e ∪
        (ballH r e).biUnion (fun e' => Finset.univ.filter fun e'' => s.H.Adj (.inr e') (.inr e''))

lemma mem_ballH_self : ∀ (r : ℕ) (e : Fin s.numEarly), e ∈ ballH s r e
  | 0, e => Finset.mem_singleton_self e
  | r + 1, e => Finset.mem_union_left _ (mem_ballH_self r e)

lemma ballH_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (e : Fin s.numEarly) :
    ballH s r₁ e ⊆ ballH s r₂ e := by
  induction r₂, h using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ k _ ih => exact ih.trans Finset.subset_union_left

lemma mem_ballH_succ_of_adj {r : ℕ} {e e' e'' : Fin s.numEarly}
    (he' : e' ∈ ballH s r e) (hadj : s.H.Adj (.inr e') (.inr e'')) :
    e'' ∈ ballH s (r + 1) e := by
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.2 ⟨e', he', ?_⟩
  simp [hadj]

lemma ballH_symm : ∀ (r : ℕ) (e₁ e₂ : Fin s.numEarly),
    e₂ ∈ ballH s r e₁ ↔ e₁ ∈ ballH s r e₂ := by
  have hdir : ∀ (r : ℕ) (e₁ e₂ : Fin s.numEarly), e₂ ∈ ballH s r e₁ → e₁ ∈ ballH s r e₂ := by
    intro r
    induction r with
    | zero =>
      intro e₁ e₂ h
      simp only [ballH, Finset.mem_singleton] at h ⊢
      exact h.symm
    | succ k ih =>
      intro e₁ e₂ h
      simp only [ballH, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and] at h
      rcases h with hk | ⟨e', he', hadj⟩
      · exact Finset.mem_union_left _ (ih e₁ e₂ hk)
      · -- `e' ∈ ballH k e₁` and `H.Adj e' e₂`, so `e₁ ∈ ballH k e'` and `e' ∈ ballH 1 e₂`
        have hstep : ∀ (m : ℕ) (a b c : Fin s.numEarly),
            s.H.Adj (.inr a) (.inr b) → c ∈ ballH s m b → c ∈ ballH s (m + 1) a := by
          intro m
          induction m with
          | zero =>
            intro a b c hab hc
            simp only [ballH, Finset.mem_singleton] at hc
            subst hc
            exact mem_ballH_succ_of_adj s (mem_ballH_self s 0 a) hab
          | succ m ihm =>
            intro a b c hab hc
            simp only [ballH, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
              Finset.mem_univ, true_and] at hc
            rcases hc with h1 | ⟨d, hd, hdc⟩
            · exact Finset.mem_union_left _ (ihm a b c hab h1)
            · exact mem_ballH_succ_of_adj s (ihm a b d hab hd) hdc
        exact hstep k e₂ e' e₁ hadj.symm (ih e₁ e' he')
  intro r e₁ e₂
  exact ⟨hdir r e₁ e₂, hdir r e₂ e₁⟩

lemma ballH_card_le : ∀ (r : ℕ) (e : Fin s.numEarly),
    (ballH s r e).card ≤ (s.q + 1) ^ r := by
  intro r
  induction r with
  | zero => intro e; simp [ballH]
  | succ k ih =>
    intro e
    calc
      (ballH s (k + 1) e).card
          ≤ (ballH s k e).card +
            ((ballH s k e).biUnion (fun e' => Finset.univ.filter fun e'' => s.H.Adj (.inr e') (.inr e''))).card :=
        Finset.card_union_le _ _
      _ ≤ (ballH s k e).card +
            ∑ e' ∈ ballH s k e, (Finset.univ.filter fun e'' => s.H.Adj (.inr e') (.inr e'')).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ (ballH s k e).card + ∑ _e' ∈ ballH s k e, s.q :=
        Nat.add_le_add_left (Finset.sum_le_sum fun e' _ => H_early_neighbors_le_q s e') _
      _ = (ballH s k e).card * (s.q + 1) := by
        rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ (s.q + 1) ^ k * (s.q + 1) := Nat.mul_le_mul_right _ (ih e)
      _ = (s.q + 1) ^ (k + 1) := by rw [pow_succ]

/-- Early sites that have a `G`-edge into `blockVerts i`. By `s.hweight_support`,
this contains every early site with `0 < s.blockWeight i (.inr e)`. -/
def blockEarlySupp (i : Fin s.numBlocks) : Finset (Fin s.numEarly) :=
  Finset.univ.filter fun e => ∃ u ∈ s.earlyMembers e, ∃ w ∈ s.blockVerts i, s.G.Adj u w

lemma mem_blockEarlySupp_of_weight_pos {i : Fin s.numBlocks} {e : Fin s.numEarly}
    (h : 0 < s.blockWeight i (.inr e)) : e ∈ blockEarlySupp s i := by
  simp only [blockEarlySupp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact s.hweight_support i (.inr e) h

lemma blockEarlySupp_card_le (i : Fin s.numBlocks) :
    (blockEarlySupp s i).card ≤ 2 * s.q ^ 2 := by
  classical
  rcases (blockEarlySupp s i).eq_empty_or_nonempty with hE | ⟨e0, _⟩
  · rw [hE]; simp
  let pairs : Finset (Fin s.N × Fin s.N) :=
    (s.blockVerts i).biUnion fun w =>
      (Finset.univ.filter fun u : Fin s.N => s.G.Adj u w).image fun u => (w, u)
  have hmap : ∀ e ∈ blockEarlySupp s i, ∃ p ∈ pairs, p.2 ∈ s.earlyMembers e := by
    intro e he
    simp only [blockEarlySupp, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨u, hu, w, hw, hadj⟩
    refine ⟨(w, u), ?_, hu⟩
    refine Finset.mem_biUnion.2 ⟨w, hw, Finset.mem_image.2 ⟨u, ?_, rfl⟩⟩
    simp [hadj]
  have hneN : 0 < s.N := by
    by_contra h0
    have hN0 : s.N = 0 := Nat.eq_zero_of_not_pos h0
    have hEmp : IsEmpty (Fin s.N) := hN0 ▸ Fin.isEmpty
    rcases Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one (s.hearly_card_lo e0)) with ⟨u, _⟩
    exact hEmp.elim u
  let pick : Fin s.numEarly → Fin s.N × Fin s.N := fun e =>
    if h : e ∈ blockEarlySupp s i then Classical.choose (hmap e h) else (⟨0, hneN⟩, ⟨0, hneN⟩)
  have hle_pairs : (blockEarlySupp s i).card ≤ pairs.card := by
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro e he
      have he' : e ∈ blockEarlySupp s i := Finset.mem_coe.1 he
      simp only [pick, he', ↓reduceDIte]
      exact (Classical.choose_spec (hmap e he')).1
    · intro e₁ he₁ e₂ he₂ heq
      have h1 : e₁ ∈ blockEarlySupp s i := Finset.mem_coe.1 he₁
      have h2 : e₂ ∈ blockEarlySupp s i := Finset.mem_coe.1 he₂
      simp only [pick, h1, h2, ↓reduceDIte] at heq
      have hu1 : (Classical.choose (hmap e₁ h1)).2 ∈ s.earlyMembers e₁ :=
        (Classical.choose_spec (hmap e₁ h1)).2
      have hu2 : (Classical.choose (hmap e₂ h2)).2 ∈ s.earlyMembers e₂ :=
        (Classical.choose_spec (hmap e₂ h2)).2
      rw [heq] at hu1
      by_contra hne
      exact Finset.disjoint_left.1 (s.hearly_disj hne) hu1 hu2
  have hpairs_le : pairs.card ≤ (s.blockVerts i).card * s.d := by
    calc
      pairs.card ≤ ∑ w ∈ s.blockVerts i,
          ((Finset.univ.filter fun u : Fin s.N => s.G.Adj u w).image fun u => (w, u)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ w ∈ s.blockVerts i, (Finset.univ.filter fun u : Fin s.N => s.G.Adj u w).card :=
        Finset.sum_le_sum fun w _ => Finset.card_image_le
      _ = ∑ _w ∈ s.blockVerts i, s.d := by
        refine Finset.sum_congr rfl fun w _ => ?_
        have hdeg := s.hreg w
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
        convert hdeg using 2
        ext u; simp [SimpleGraph.mem_neighborFinset, s.G.adj_comm]
      _ = (s.blockVerts i).card * s.d := by rw [Finset.sum_const, smul_eq_mul]
  have hbc : (s.blockVerts i).card ≤ 2 * s.q := by
    have h1 := s.hblock_card_hi i
    have hε := p.ε₀_le
    have h2 : ((s.blockVerts i).card : ℝ) ≤ (2 * s.q : ℕ) := by
      unfold TCC4Params.a at h1
      push_cast
      norm_num at hε h1 ⊢
      nlinarith [Nat.cast_nonneg (α := ℝ) s.q]
    exact_mod_cast h2
  have hdq : s.d ≤ s.q := by have := s.hq_lo; omega
  calc
    (blockEarlySupp s i).card ≤ pairs.card := hle_pairs
    _ ≤ (s.blockVerts i).card * s.d := hpairs_le
    _ ≤ (2 * s.q) * s.q := Nat.mul_le_mul hbc hdq
    _ = 2 * s.q ^ 2 := by ring

lemma blocks_touching_early_card_le (e : Fin s.numEarly) :
    (Finset.univ.filter fun i : Fin s.numBlocks => e ∈ blockEarlySupp s i).card ≤ 2 * s.q := by
  classical
  let nbrs : Finset (Fin s.N) :=
    (s.earlyMembers e).biUnion fun u => Finset.univ.filter fun w : Fin s.N => s.G.Adj u w
  have hmap : ∀ i ∈ Finset.univ.filter (fun i : Fin s.numBlocks => e ∈ blockEarlySupp s i),
      ∃ w ∈ nbrs, w ∈ s.blockVerts i := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockEarlySupp] at hi
    rcases hi with ⟨u, hu, w, hw, hadj⟩
    refine ⟨w, Finset.mem_biUnion.2 ⟨u, hu, ?_⟩, hw⟩
    simp [hadj]
  have hneN : 0 < s.N := by
    by_contra h0
    have hN0 : s.N = 0 := Nat.eq_zero_of_not_pos h0
    have : IsEmpty (Fin s.N) := hN0 ▸ Fin.isEmpty
    rcases Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one (s.hearly_card_lo e)) with ⟨u, _⟩
    exact this.elim u
  let pick : Fin s.numBlocks → Fin s.N := fun i =>
    if h : i ∈ Finset.univ.filter (fun i : Fin s.numBlocks => e ∈ blockEarlySupp s i)
    then Classical.choose (hmap i h)
    else ⟨0, hneN⟩
  have hle_nbrs : (Finset.univ.filter fun i : Fin s.numBlocks => e ∈ blockEarlySupp s i).card ≤
      nbrs.card := by
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro i hi
      have hi' := Finset.mem_coe.1 hi
      simp only [pick, hi', ↓reduceDIte]
      exact (Classical.choose_spec (hmap i hi')).1
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := Finset.mem_coe.1 hi₁
      have h2 := Finset.mem_coe.1 hi₂
      simp only [pick, h1, h2, ↓reduceDIte] at heq
      have hw1 : Classical.choose (hmap i₁ h1) ∈ s.blockVerts i₁ :=
        (Classical.choose_spec (hmap i₁ h1)).2
      have hw2 : Classical.choose (hmap i₂ h2) ∈ s.blockVerts i₂ :=
        (Classical.choose_spec (hmap i₂ h2)).2
      rw [heq] at hw1
      by_contra hne
      exact Finset.disjoint_left.1 (s.hblocks_disj hne) hw1 hw2
  have hnbrs_le : nbrs.card ≤ 2 * s.d := by
    calc
      nbrs.card ≤ ∑ u ∈ s.earlyMembers e, (Finset.univ.filter fun w : Fin s.N => s.G.Adj u w).card :=
        Finset.card_biUnion_le
      _ = ∑ _u ∈ s.earlyMembers e, s.d := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hdeg := s.hreg u
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
        convert hdeg using 2
        ext w; simp [SimpleGraph.mem_neighborFinset]
      _ = (s.earlyMembers e).card * s.d := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * s.d := Nat.mul_le_mul_right s.d (s.hearly_card_hi e)
  have hdq : s.d ≤ s.q := by have := s.hq_lo; omega
  exact hle_nbrs.trans (hnbrs_le.trans (Nat.mul_le_mul_left 2 hdq))

/-- Coordinate support of `failPrefix ω e`: `e` plus every early site sharing a touching block with `e`. -/
def prefSupp (e : Fin s.numEarly) : Finset (Fin s.numEarly) :=
  insert e ((Finset.univ.filter fun i : Fin s.numBlocks => e ∈ blockEarlySupp s i).biUnion
    (blockEarlySupp s))

lemma mem_prefSupp_self (e : Fin s.numEarly) : e ∈ prefSupp s e :=
  Finset.mem_insert_self _ _

lemma prefSupp_symm (e₁ e₂ : Fin s.numEarly) : e₂ ∈ prefSupp s e₁ ↔ e₁ ∈ prefSupp s e₂ := by
  simp only [prefSupp, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨i, h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, h2, h1⟩
  · rintro (rfl | ⟨i, h2, h1⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, h1, h2⟩

lemma prefSupp_card_le (e : Fin s.numEarly) : (prefSupp s e).card ≤ 5 * s.q ^ 3 := by
  have hq1 : 1 ≤ s.q := by have := s.hq_lo; omega
  have hq3 : 1 ≤ s.q ^ 3 := Nat.one_le_pow 3 s.q hq1
  calc
    (prefSupp s e).card ≤ ((Finset.univ.filter fun i : Fin s.numBlocks =>
        e ∈ blockEarlySupp s i).biUnion (blockEarlySupp s)).card + 1 := Finset.card_insert_le _ _
    _ ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin s.numBlocks => e ∈ blockEarlySupp s i),
        (blockEarlySupp s i).card) + 1 := Nat.add_le_add_right Finset.card_biUnion_le 1
    _ ≤ (∑ _i ∈ Finset.univ.filter (fun i : Fin s.numBlocks => e ∈ blockEarlySupp s i),
        (2 * s.q ^ 2)) + 1 :=
      Nat.add_le_add_right (Finset.sum_le_sum fun i _ => blockEarlySupp_card_le s i) 1
    _ = (Finset.univ.filter fun i : Fin s.numBlocks => e ∈ blockEarlySupp s i).card * (2 * s.q ^ 2) + 1 := by
      rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 * s.q) * (2 * s.q ^ 2) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (blocks_touching_early_card_le s e)) 1
    _ = 4 * s.q ^ 3 + 1 := by ring
    _ ≤ 5 * s.q ^ 3 := by omega

/-- Reserve-labeled early-site incidence count at head `w`:
number of reserve colors `c ≥ mainN` appearing on an exterior edge from some member of `e` to `w`. -/
noncomputable def earlyResCard (w : Fin s.N) (e : Fin s.numEarly) : ℕ := by
  classical
  exact (Finset.univ.filter fun c : Fin s.q =>
    p.mainN s.q ≤ c.1 ∧ ∃ u ∈ s.earlyMembers e, ∃ hadj : s.G.Adj u w,
      s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c).card

/-- Early sites having at least one reserve-labeled exterior edge into head `w`. -/
noncomputable def resHeadEarlySupp (w : Fin s.N) : Finset (Fin s.numEarly) := by
  classical
  exact Finset.univ.filter fun e => 0 < earlyResCard s w e

lemma earlyResCard_le_two (w : Fin s.N) (e : Fin s.numEarly) :
    earlyResCard s w e ≤ 2 := by
  classical
  unfold earlyResCard
  let f : Fin s.N → Option (Fin s.q) := fun u =>
    if hadj : s.G.Adj u w then s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ else none
  have hsub : (Finset.univ.filter fun c : Fin s.q =>
      p.mainN s.q ≤ c.1 ∧ ∃ u ∈ s.earlyMembers e, ∃ hadj : s.G.Adj u w,
        s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c) ⊆
      (s.earlyMembers e).biUnion (fun u => (f u).toFinset) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases hc with ⟨_, u, hu, hadj, hφ⟩
    refine Finset.mem_biUnion.2 ⟨u, hu, ?_⟩
    simp [f, hadj, hφ]
  calc
    (Finset.univ.filter fun c : Fin s.q =>
      p.mainN s.q ≤ c.1 ∧ ∃ u ∈ s.earlyMembers e, ∃ hadj : s.G.Adj u w,
        s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c).card
        ≤ ((s.earlyMembers e).biUnion (fun u => (f u).toFinset)).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ s.earlyMembers e, (f u).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ s.earlyMembers e, 1 := Finset.sum_le_sum fun u _ => by cases f u <;> simp
    _ = (s.earlyMembers e).card := by simp
    _ ≤ 2 := s.hearly_card_hi e

lemma sum_earlyResCard_le_rq (w : Fin s.N) :
    ∑ e : Fin s.numEarly, earlyResCard s w e ≤ p.rq s.q := by
  classical
  unfold earlyResCard
  -- Swap sum over `e` and reserve colors `c`; each reserve color `c` matches at most one `e` by `hφ_ext` and `hearly_disj`!
  let resCols : Finset (Fin s.q) := Finset.univ.filter fun c : Fin s.q => p.mainN s.q ≤ c.1
  have hresCols_card : resCols.card = p.rq s.q := by
    have hle : p.rq s.q ≤ s.q := by
      have h1 : (p.rq s.q : ℝ) ≤ (s.q : ℝ) :=
        (rq_le_real p s.q).trans (by nlinarith [p.r_lt_half, Nat.cast_nonneg (α := ℝ) s.q])
      exact_mod_cast h1
    have hbij : resCols.card = (Finset.univ : Finset (Fin (p.rq s.q))).card := by
      refine Finset.card_bij
        (fun c hc => ⟨c.1 - p.mainN s.q, by
          have h1 : p.mainN s.q ≤ c.1 := (Finset.mem_filter.1 hc).2
          unfold TCC4Params.mainN at h1 ⊢
          omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro c₁ hc₁ c₂ hc₂ heq
        have h1 : p.mainN s.q ≤ c₁.1 := (Finset.mem_filter.1 hc₁).2
        have h2 : p.mainN s.q ≤ c₂.1 := (Finset.mem_filter.1 hc₂).2
        have hv : c₁.1 - p.mainN s.q = c₂.1 - p.mainN s.q := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro r _
        refine ⟨⟨p.mainN s.q + r.1, by unfold TCC4Params.mainN; omega⟩, ?_, ?_⟩
        · simp [resCols]
        · exact Fin.ext (by simp)
    simpa using hbij
  have hrewrite : ∀ e : Fin s.numEarly,
      (Finset.univ.filter fun c : Fin s.q =>
        p.mainN s.q ≤ c.1 ∧ ∃ u ∈ s.earlyMembers e, ∃ hadj : s.G.Adj u w,
          s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c).card =
      ∑ c ∈ resCols,
        if ∃ u ∈ s.earlyMembers e, ∃ hadj : s.G.Adj u w,
          s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c then 1 else 0 := by
    intro e
    rw [← Finset.card_filter]
    congr 1; ext c; simp [resCols]
  simp_rw [hrewrite]
  rw [Finset.sum_comm]
  calc
    ∑ c ∈ resCols, ∑ e : Fin s.numEarly,
        (if ∃ u ∈ s.earlyMembers e, ∃ hadj : s.G.Adj u w,
          s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c then 1 else 0)
        ≤ ∑ _c ∈ resCols, 1 := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [← Finset.card_filter]
      refine Finset.card_le_one.2 ?_
      intro e₁ he₁ e₂ he₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      rcases he₁ with ⟨u₁, hu₁, hadj₁, hφ₁⟩
      rcases he₂ with ⟨u₂, hu₂, hadj₂, hφ₂⟩
      have hu_eq : u₁ = u₂ := by
        by_contra hne
        have he_ne : (⟨s(u₁, w), s.G.mem_edgeSet.2 hadj₁⟩ : s.G.edgeSet) ≠
            ⟨s(u₂, w), s.G.mem_edgeSet.2 hadj₂⟩ := by
          intro h
          have hsym := congrArg Subtype.val h
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hne h1
          · exact s.G.loopless.irrefl w (h1 ▸ hadj₁)
        exact s.hφ_ext _ _ he_ne ⟨w, Sym2.mem_mk_right u₁ w, Sym2.mem_mk_right u₂ w⟩ c hφ₁ hφ₂
      subst hu_eq
      by_contra hne_e
      exact Finset.disjoint_left.1 (s.hearly_disj hne_e) hu₁ hu₂
    _ = resCols.card := by simp
    _ = p.rq s.q := hresCols_card

lemma resHeadEarlySupp_card_le (w : Fin s.N) :
    (resHeadEarlySupp s w).card ≤ s.q := by
  classical
  have h1 : (resHeadEarlySupp s w).card ≤ ∑ e : Fin s.numEarly, earlyResCard s w e := by
    calc
      (resHeadEarlySupp s w).card = ∑ _e ∈ resHeadEarlySupp s w, 1 := by simp
      _ ≤ ∑ e ∈ resHeadEarlySupp s w, earlyResCard s w e :=
        Finset.sum_le_sum fun e he => (Finset.mem_filter.1 he).2
      _ ≤ ∑ e : Fin s.numEarly, earlyResCard s w e :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have h2 : p.rq s.q ≤ s.q := by
    have hr : (p.rq s.q : ℝ) ≤ (s.q : ℝ) :=
      (rq_le_real p s.q).trans (by nlinarith [p.r_lt_half, Nat.cast_nonneg (α := ℝ) s.q])
    exact_mod_cast hr
  exact h1.trans ((sum_earlyResCard_le_rq s w).trans h2)

lemma heads_touching_early_card_le (e : Fin s.numEarly) :
    (Finset.univ.filter fun w : Fin s.N => e ∈ resHeadEarlySupp s w).card ≤ 2 * s.q := by
  classical
  let nbrs : Finset (Fin s.N) :=
    (s.earlyMembers e).biUnion fun u => Finset.univ.filter fun w : Fin s.N => s.G.Adj u w
  have hsub : Finset.univ.filter (fun w : Fin s.N => e ∈ resHeadEarlySupp s w) ⊆ nbrs := by
    intro w hw
    have hw1 : e ∈ resHeadEarlySupp s w := (Finset.mem_filter.1 hw).2
    have hw2 : 0 < earlyResCard s w e := (Finset.mem_filter.1 hw1).2
    rcases Finset.card_pos.1 hw2 with ⟨c, hc⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rcases hc with ⟨_, u, hu, hadj, _⟩
    exact Finset.mem_biUnion.2 ⟨u, hu, by simp [hadj]⟩
  have hnbrs_le : nbrs.card ≤ 2 * s.d := by
    calc
      nbrs.card ≤ ∑ u ∈ s.earlyMembers e, (Finset.univ.filter fun w : Fin s.N => s.G.Adj u w).card :=
        Finset.card_biUnion_le
      _ = ∑ _u ∈ s.earlyMembers e, s.d := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have hdeg := s.hreg u
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
        convert hdeg using 2
        ext w; simp [SimpleGraph.mem_neighborFinset]
      _ = (s.earlyMembers e).card * s.d := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * s.d := Nat.mul_le_mul_right s.d (s.hearly_card_hi e)
  have hdq : s.d ≤ s.q := by have := s.hq_lo; omega
  exact (Finset.card_le_card hsub).trans (hnbrs_le.trans (Nat.mul_le_mul_left 2 hdq))

end Supports

/-! ### 3. The Early-Phase Process on `Ω_early` -/

section Process

variable {p : TCC4Params} (s : SiteSetup p) (st : OrdinaryStageState s p.B)

/-- Configuration space for the Early Phase: one independent permutation per early site. -/
abbrev EarlySpace {p : TCC4Params} (s : SiteSetup p) :=
  Fin s.numEarly → Equiv.Perm (Fin (p.mainN s.q))

/-- Product distribution on `EarlySpace s`: i.i.d. uniform permutations of `Fin (p.mainN s.q)`. -/
noncomputable def earlyDist {p : TCC4Params} (s : SiteSetup p) : FinDist (EarlySpace s) :=
  prodDist (fun _ : Fin s.numEarly => permUniform (p.mainN s.q))

/-- Available main colors at early site `e` given an earlier partial early coloring `fprev`. -/
noncomputable def earlyAvailList (fprev : Fin s.numEarly → Option (Fin (p.mainN s.q)))
    (e : Fin s.numEarly) : Finset (Fin (p.mainN s.q)) := by
  classical
  exact Finset.univ.filter fun c : Fin (p.mainN s.q) =>
    (∀ u ∈ s.earlyMembers e, ∀ w : Fin s.N, ∀ hadj : s.G.Adj u w,
      s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ ≠ some (Fin.castLE (Nat.sub_le s.q _) c)) ∧
    (∀ u : {v : Fin s.N // v ∈ s.S}, s.H.Adj (.inr e) (.inl u) → st.f_ord u ≠ some c) ∧
    (∀ e' : Fin s.numEarly, s.H.Adj (.inr e) (.inr e') → fprev e' ≠ some c)

/-- Every history leaves `|earlyAvailList| ≥ 0.599985 * q` (hence `> 0.59998 * q` and nonempty). -/
lemma earlyAvailList_card_ge (fprev : Fin s.numEarly → Option (Fin (p.mainN s.q)))
    (e : Fin s.numEarly) :
    (599985 : ℝ) / 1000000 * (s.q : ℝ) ≤ ((earlyAvailList s st fprev e).card : ℝ) := by
  classical
  let badExt : Finset (Fin (p.mainN s.q)) :=
    Finset.univ.filter fun c : Fin (p.mainN s.q) =>
      ∃ u ∈ s.earlyMembers e, ∃ w : Fin s.N, ∃ hadj : s.G.Adj u w,
        s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some (Fin.castLE (Nat.sub_le s.q _) c)
  let badH : Finset (Fin (p.mainN s.q)) :=
    (Finset.univ.filter fun y : s.Site => s.H.Adj (.inr e) y).biUnion fun y =>
      match y with
      | .inl u => (st.f_ord u).toFinset
      | .inr e' => (fprev e').toFinset
  have hcover : (Finset.univ : Finset (Fin (p.mainN s.q))) ⊆
      earlyAvailList s st fprev e ∪ (badExt ∪ badH) := by
    intro c _
    by_cases h1 : c ∈ badExt
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
    · by_cases h2 : c ∈ badH
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
      · apply Finset.mem_union_left
        simp only [earlyAvailList, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_, ?_⟩
        · intro u hu w hadj hφ
          exact h1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, u, hu, w, hadj, hφ⟩)
        · intro u hadj hfo
          apply h2
          refine Finset.mem_biUnion.2 ⟨.inl u, ?_, ?_⟩
          · simp [hadj]
          · simp [hfo]
        · intro e' hadj hfp
          apply h2
          refine Finset.mem_biUnion.2 ⟨.inr e', ?_, ?_⟩
          · simp [hadj]
          · simp [hfp]
  have hcard_tot : p.mainN s.q ≤ (earlyAvailList s st fprev e).card + badExt.card + badH.card := by
    calc
      p.mainN s.q = (Finset.univ : Finset (Fin (p.mainN s.q))).card := by simp
      _ ≤ (earlyAvailList s st fprev e ∪ (badExt ∪ badH)).card := Finset.card_le_card hcover
      _ ≤ (earlyAvailList s st fprev e).card + (badExt ∪ badH).card := Finset.card_union_le _ _
      _ ≤ (earlyAvailList s st fprev e).card + (badExt.card + badH.card) :=
        Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = (earlyAvailList s st fprev e).card + badExt.card + badH.card := by omega
  have hbadExt : (badExt.card : ℝ) ≤ 2 * p.t_e * (s.q : ℝ) := by
    have hle : badExt.card ≤ (Finset.univ.filter fun c : Fin s.q =>
        ∃ u ∈ s.earlyMembers e, ∃ w : Fin s.N, ∃ hadj : s.G.Adj u w,
          s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ = some c).card := by
      refine Finset.card_le_card_of_injOn (Fin.castLE (Nat.sub_le s.q _)) ?_ ?_
      · intro c hc
        simp only [Finset.mem_coe, badExt, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact hc
      · intro c₁ _ c₂ _ h; exact Fin.castLE_injective _ h
    exact (Nat.cast_le.2 hle).trans (s.hearly_ext_inc e)
  have hbadH : (badH.card : ℝ) ≤ p.D_e * (s.q : ℝ) := by
    have hle : badH.card ≤ @SimpleGraph.degree _ s.H (.inr e) (by classical infer_instance) := by
      have hdeg_eq : @SimpleGraph.degree _ s.H (.inr e) (by classical infer_instance) =
          (Finset.univ.filter fun y : s.Site => s.H.Adj (.inr e) y).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext y; simp [SimpleGraph.mem_neighborFinset]
      rw [hdeg_eq]
      calc
        badH.card ≤ ∑ y ∈ Finset.univ.filter (fun y : s.Site => s.H.Adj (.inr e) y),
            (match y with | .inl u => (st.f_ord u).toFinset | .inr e' => (fprev e').toFinset).card :=
          Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ Finset.univ.filter (fun y : s.Site => s.H.Adj (.inr e) y), 1 := by
          refine Finset.sum_le_sum fun y _ => ?_
          cases y with
          | inl u => rcases h : st.f_ord u with _ | c <;> simp [h]
          | inr e' => rcases h : fprev e' with _ | c <;> simp [h]
        _ = (Finset.univ.filter fun y : s.Site => s.H.Adj (.inr e) y).card := by simp
    exact (Nat.cast_le.2 hle).trans (s.hH_deg_early e)
  have htot_r : (p.mainN s.q : ℝ) ≤
      ((earlyAvailList s st fprev e).card : ℝ) + (badExt.card : ℝ) + (badH.card : ℝ) := by
    exact_mod_cast hcard_tot
  have hn := mainN_ge p s.q
  have hm := early_list_margin p
  have hq_nn : (0 : ℝ) ≤ (s.q : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma earlyAvailList_nonempty (fprev : Fin s.numEarly → Option (Fin (p.mainN s.q)))
    (e : Fin s.numEarly) : (earlyAvailList s st fprev e).Nonempty := by
  apply Finset.card_pos.1
  have h := earlyAvailList_card_ge s st fprev e
  have hq_pos : (0 : ℝ) < (s.q : ℝ) := by
    have : 0 < s.q := by have := s.hq_lo; omega
    exact_mod_cast this
  have hpos : (0 : ℝ) < ((earlyAvailList s st fprev e).card : ℝ) := by nlinarith
  exact_mod_cast hpos

/-- Recursive tentative early coloring `earlyTent s st t ω` after processing stages `0 .. t - 1`. -/
noncomputable def earlyTent :
    ℕ → EarlySpace s → Fin s.numEarly → Option (Fin (p.mainN s.q))
  | 0, _, _ => none
  | t + 1, ω, e =>
      let fprev := earlyTent t ω
      if (st.earlyStage e).1 < t then
        fprev e
      else if (st.earlyStage e).1 = t then
        let c := firstInPerm (ω e) (earlyAvailList s st fprev e) (earlyAvailList_nonempty s st fprev e)
        by
          classical
          exact if ∃ e' : Fin s.numEarly,
              (st.earlyStage e').1 = t ∧ s.H.Adj (.inr e) (.inr e') ∧
                firstInPerm (ω e') (earlyAvailList s st fprev e')
                  (earlyAvailList_nonempty s st fprev e') = c
            then none
            else some c
      else
        none

/-- The actual available list `L_t(ω, e)` seen by early site `e` at its own stage `t = st.earlyStage e`. -/
noncomputable def earlyStageList (ω : EarlySpace s) (e : Fin s.numEarly) :
    Finset (Fin (p.mainN s.q)) :=
  earlyAvailList s st (earlyTent s st (st.earlyStage e).1 ω) e

lemma earlyStageList_card_ge (ω : EarlySpace s) (e : Fin s.numEarly) :
    (599985 : ℝ) / 1000000 * (s.q : ℝ) ≤ ((earlyStageList s st ω e).card : ℝ) :=
  earlyAvailList_card_ge s st _ e

lemma earlyStageList_nonempty (ω : EarlySpace s) (e : Fin s.numEarly) :
    (earlyStageList s st ω e).Nonempty :=
  earlyAvailList_nonempty s st _ e

/-- The raw choice of early site `e` from `earlyStageList s st ω e`. -/
noncomputable def earlyRaw (ω : EarlySpace s) (e : Fin s.numEarly) : Fin (p.mainN s.q) :=
  firstInPerm (ω e) (earlyStageList s st ω e) (earlyStageList_nonempty s st ω e)

/-- Same-stage adjacency collision event for early site `e`. -/
def earlyCollided (ω : EarlySpace s) (e : Fin s.numEarly) : Prop :=
  ∃ e' : Fin s.numEarly, st.earlyStage e' = st.earlyStage e ∧
    s.H.Adj (.inr e) (.inr e') ∧ earlyRaw s st ω e' = earlyRaw s st ω e

lemma earlyTent_eq_of_ge (ω : EarlySpace s) (e : Fin s.numEarly) :
    ∀ t : ℕ, (st.earlyStage e).1 < t →
      earlyTent s st t ω e =
        by
          classical
          exact if earlyCollided s st ω e then none else some (earlyRaw s st ω e) := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ k ih =>
    intro hk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hlt | heq
    · unfold earlyTent
      simp only [hlt, ↓reduceIte]
      exact ih hlt
    · unfold earlyTent
      have hnotlt : ¬ (st.earlyStage e).1 < k := by omega
      simp only [hnotlt, ↓reduceIte]
      simp only [heq, ↓reduceIte]
      classical
      have hiff :
          (∃ e' : Fin s.numEarly,
            (st.earlyStage e').1 = k ∧ s.H.Adj (.inr e) (.inr e') ∧
              firstInPerm (ω e') (earlyAvailList s st (earlyTent s st k ω) e')
                (earlyAvailList_nonempty s st (earlyTent s st k ω) e') =
              firstInPerm (ω e) (earlyAvailList s st (earlyTent s st k ω) e)
                (earlyAvailList_nonempty s st (earlyTent s st k ω) e)) ↔
          earlyCollided s st ω e := by
        unfold earlyCollided earlyRaw earlyStageList
        refine exists_congr fun e' => ?_
        constructor
        · rintro ⟨hk', hadj, heq'⟩
          have hst : st.earlyStage e' = st.earlyStage e := Fin.ext (hk'.trans heq.symm)
          refine ⟨hst, hadj, ?_⟩
          have h1 : (st.earlyStage e').1 = k := hk'
          have h2 : (st.earlyStage e).1 = k := heq
          simpa [h1, h2] using heq'
        · rintro ⟨hst, hadj, heq'⟩
          have hk' : (st.earlyStage e').1 = k := by rw [hst, heq]
          refine ⟨hk', hadj, ?_⟩
          simpa [hk', heq] using heq'
      have hraw : firstInPerm (ω e) (earlyAvailList s st (earlyTent s st k ω) e)
            (earlyAvailList_nonempty s st (earlyTent s st k ω) e) = earlyRaw s st ω e := by
        unfold earlyRaw earlyStageList
        simp [heq]
      by_cases hc : earlyCollided s st ω e
      · have hc' := hiff.2 hc
        simp only [hc, hc', ↓reduceIte]
      · have hc' := mt hiff.1 hc
        simp only [hc, hc', ↓reduceIte]
        rw [hraw]

lemma earlyTent_eq_none_of_le (ω : EarlySpace s) (e : Fin s.numEarly) :
    ∀ t : ℕ, t ≤ (st.earlyStage e).1 → earlyTent s st t ω e = none := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    unfold earlyTent
    have h1 : ¬ (st.earlyStage e).1 < k := by omega
    have h2 : ¬ (st.earlyStage e).1 = k := by omega
    simp only [h1, h2, ↓reduceIte]

/-- Deterministic properness and zero-send guarantees of `earlyTent s st p.B ω`. -/
lemma earlyTent_proper (ω : EarlySpace s) (e₁ e₂ : Fin s.numEarly)
    (hadj : s.H.Adj (.inr e₁) (.inr e₂)) (c : Fin (p.mainN s.q))
    (h1 : earlyTent s st p.B ω e₁ = some c) : earlyTent s st p.B ω e₂ ≠ some c := by
  intro h2
  have h1' := earlyTent_eq_of_ge s st ω e₁ p.B (st.earlyStage e₁).2
  have h2' := earlyTent_eq_of_ge s st ω e₂ p.B (st.earlyStage e₂).2
  rw [h1'] at h1
  rw [h2'] at h2
  classical
  have hnc1 : ¬ earlyCollided s st ω e₁ := by
    intro hc; simp only [hc, ↓reduceIte] at h1; cases h1
  have hnc2 : ¬ earlyCollided s st ω e₂ := by
    intro hc; simp only [hc, ↓reduceIte] at h2; cases h2
  simp only [hnc1, ↓reduceIte] at h1
  simp only [hnc2, ↓reduceIte] at h2
  have hr1 : earlyRaw s st ω e₁ = c := Option.some.inj h1
  have hr2 : earlyRaw s st ω e₂ = c := Option.some.inj h2
  rcases lt_trichotomy (st.earlyStage e₁).1 (st.earlyStage e₂).1 with hlt | heq | hgt
  · have hmem2 : c ∈ earlyStageList s st ω e₂ := hr2 ▸ firstInPerm_mem _ _ _
    simp only [earlyStageList, earlyAvailList, Finset.mem_filter, Finset.mem_univ, true_and] at hmem2
    have htent1 := earlyTent_eq_of_ge s st ω e₁ (st.earlyStage e₂).1 hlt
    simp only [hnc1, ↓reduceIte, hr1] at htent1
    exact hmem2.2.2 e₁ hadj.symm htent1
  · exact hnc1 ⟨e₂, Fin.ext heq.symm, hadj, hr2.trans hr1.symm⟩
  · have hmem1 : c ∈ earlyStageList s st ω e₁ := hr1 ▸ firstInPerm_mem _ _ _
    simp only [earlyStageList, earlyAvailList, Finset.mem_filter, Finset.mem_univ, true_and] at hmem1
    have htent2 := earlyTent_eq_of_ge s st ω e₂ (st.earlyStage e₁).1 hgt
    simp only [hnc2, ↓reduceIte, hr2] at htent2
    exact hmem1.2.2 e₂ hadj htent2

lemma earlyTent_vs_ord (ω : EarlySpace s) (e : Fin s.numEarly) (u : {v : Fin s.N // v ∈ s.S})
    (hadj : s.H.Adj (.inr e) (.inl u)) (c : Fin (p.mainN s.q))
    (h1 : earlyTent s st p.B ω e = some c) : st.f_ord u ≠ some c := by
  have h1' := earlyTent_eq_of_ge s st ω e p.B (st.earlyStage e).2
  rw [h1'] at h1
  classical
  have hnc1 : ¬ earlyCollided s st ω e := by
    intro hc; simp only [hc, ↓reduceIte] at h1; cases h1
  simp only [hnc1, ↓reduceIte] at h1
  have hr1 : earlyRaw s st ω e = c := Option.some.inj h1
  have hmem : c ∈ earlyStageList s st ω e := hr1 ▸ firstInPerm_mem _ _ _
  simp only [earlyStageList, earlyAvailList, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hmem.2.1 u hadj

lemma earlyTent_zero_send (ω : EarlySpace s) (e : Fin s.numEarly) (c : Fin (p.mainN s.q))
    (h1 : earlyTent s st p.B ω e = some c) :
    ∀ u ∈ s.earlyMembers e, ∀ w : Fin s.N, ∀ hadj : s.G.Adj u w,
      s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ ≠ some (Fin.castLE (Nat.sub_le s.q _) c) := by
  have h1' := earlyTent_eq_of_ge s st ω e p.B (st.earlyStage e).2
  rw [h1'] at h1
  classical
  have hnc1 : ¬ earlyCollided s st ω e := by
    intro hc; simp only [hc, ↓reduceIte] at h1; cases h1
  simp only [hnc1, ↓reduceIte] at h1
  have hr1 : earlyRaw s st ω e = c := Option.some.inj h1
  have hmem : c ∈ earlyStageList s st ω e := hr1 ▸ firstInPerm_mem _ _ _
  simp only [earlyStageList, earlyAvailList, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  exact hmem.1

/-! ### 4. Coordinate Dependency (`ballH` and Stage-`< t`) -/

lemma earlyTent_dependsOn_ball :
    ∀ (t : ℕ) (e : Fin s.numEarly),
      ProbTools.DependsOn (fun ω : EarlySpace s => earlyTent s st t ω e) (ballH s (2 * t) e) := by
  intro t
  induction t with
  | zero =>
    intro e ω₁ ω₂ _
    rfl
  | succ k ih =>
    intro e ω₁ ω₂ hagree
    unfold earlyTent
    by_cases hlt : (st.earlyStage e).1 < k
    · simp only [hlt, ↓reduceIte]
      exact ih e ω₁ ω₂ fun z hz => hagree z (ballH_mono s (by omega) e hz)
    · simp only [hlt, ↓reduceIte]
      by_cases heq : (st.earlyStage e).1 = k
      · simp only [heq, ↓reduceIte]
        have hlist_eq : ∀ e' : Fin s.numEarly, e' ∈ ballH s 1 e →
            earlyAvailList s st (earlyTent s st k ω₁) e' =
              earlyAvailList s st (earlyTent s st k ω₂) e' := by
          intro e' he'
          classical
          unfold earlyAvailList
          congr 1; ext c
          refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun e'' hadj => ?_
          have he'' : e'' ∈ ballH s 2 e := mem_ballH_succ_of_adj s he' hadj
          have hsub : ballH s (2 * k) e'' ⊆ ballH s (2 * (k + 1)) e := by
            have htri : ∀ (r₁ r₂ : ℕ) (a b : Fin s.numEarly),
                b ∈ ballH s r₁ a → ballH s r₂ b ⊆ ballH s (r₁ + r₂) a := by
              intro r₁ r₂
              induction r₂ with
              | zero =>
                intro a b hb x hx
                simp only [ballH, Finset.mem_singleton] at hx
                subst hx; simpa using hb
              | succ m ihm =>
                intro a b hb x hx
                simp only [ballH, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
                  Finset.mem_univ, true_and] at hx
                rcases hx with h1 | ⟨y, hy, hyx⟩
                · exact ballH_mono s (by omega) a (ihm a b hb h1)
                · have hy' : y ∈ ballH s (r₁ + m) a := ihm a b hb hy
                  have hx' := mem_ballH_succ_of_adj s hy' hyx
                  simpa [Nat.add_assoc] using hx'
            have := htri 2 (2 * k) e e'' he''
            simpa [show 2 + 2 * k = 2 * (k + 1) by omega] using this
          have hteq : earlyTent s st k ω₁ e'' = earlyTent s st k ω₂ e'' :=
            ih e'' ω₁ ω₂ fun z hz => hagree z (hsub hz)
          rw [hteq]
        have hL_e : earlyAvailList s st (earlyTent s st k ω₁) e =
            earlyAvailList s st (earlyTent s st k ω₂) e :=
          hlist_eq e (mem_ballH_self s 1 e)
        have hω_e : ω₁ e = ω₂ e := hagree e (mem_ballH_self s (2 * (k + 1)) e)
        have hc_eq :
            firstInPerm (ω₁ e) (earlyAvailList s st (earlyTent s st k ω₁) e)
              (earlyAvailList_nonempty s st _ e) =
            firstInPerm (ω₂ e) (earlyAvailList s st (earlyTent s st k ω₂) e)
              (earlyAvailList_nonempty s st _ e) := by
          simp only [hω_e, hL_e]
        have hcol_iff :
            (∃ e' : Fin s.numEarly, (st.earlyStage e').1 = k ∧ s.H.Adj (.inr e) (.inr e') ∧
              firstInPerm (ω₁ e') (earlyAvailList s st (earlyTent s st k ω₁) e')
                (earlyAvailList_nonempty s st _ e') =
              firstInPerm (ω₁ e) (earlyAvailList s st (earlyTent s st k ω₁) e)
                (earlyAvailList_nonempty s st _ e)) ↔
            (∃ e' : Fin s.numEarly, (st.earlyStage e').1 = k ∧ s.H.Adj (.inr e) (.inr e') ∧
              firstInPerm (ω₂ e') (earlyAvailList s st (earlyTent s st k ω₂) e')
                (earlyAvailList_nonempty s st _ e') =
              firstInPerm (ω₂ e) (earlyAvailList s st (earlyTent s st k ω₂) e)
                (earlyAvailList_nonempty s st _ e)) := by
          refine exists_congr fun e' => and_congr_right fun _ => and_congr_right fun hadj => ?_
          have he'1 : e' ∈ ballH s 1 e := mem_ballH_succ_of_adj s (mem_ballH_self s 0 e) hadj
          have hL_e' := hlist_eq e' he'1
          have hω_e' : ω₁ e' = ω₂ e' :=
            hagree e' (ballH_mono s (by omega : 1 ≤ 2 * (k + 1)) e he'1)
          simp only [hω_e', hL_e', hc_eq]
        classical
        by_cases hc :
            ∃ e' : Fin s.numEarly, (st.earlyStage e').1 = k ∧ s.H.Adj (.inr e) (.inr e') ∧
              firstInPerm (ω₁ e') (earlyAvailList s st (earlyTent s st k ω₁) e')
                (earlyAvailList_nonempty s st _ e') =
              firstInPerm (ω₁ e) (earlyAvailList s st (earlyTent s st k ω₁) e)
                (earlyAvailList_nonempty s st _ e)
        · have hc2 := hcol_iff.1 hc
          simp only [hc, hc2, ↓reduceIte]
        · have hc2 := mt hcol_iff.2 hc
          simp only [hc, hc2, ↓reduceIte]
          rw [hc_eq]
      · simp only [heq, ↓reduceIte]

lemma earlyTent_dependsOn_earlier_stages :
    ∀ (t : ℕ) (e : Fin s.numEarly),
      ProbTools.DependsOn (fun ω : EarlySpace s => earlyTent s st t ω e)
        (Finset.univ.filter fun e' : Fin s.numEarly => (st.earlyStage e').1 < t) := by
  intro t
  induction t with
  | zero =>
    intro e ω₁ ω₂ _; rfl
  | succ k ih =>
    intro e ω₁ ω₂ hagree
    have hagree_k : ∀ e' ∈ Finset.univ.filter (fun e' : Fin s.numEarly => (st.earlyStage e').1 < k),
        ω₁ e' = ω₂ e' := fun e' he' => by
      apply hagree
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
      omega
    unfold earlyTent
    by_cases hlt : (st.earlyStage e).1 < k
    · simp only [hlt, ↓reduceIte]
      exact ih e ω₁ ω₂ hagree_k
    · simp only [hlt, ↓reduceIte]
      by_cases heq : (st.earlyStage e).1 = k
      · simp only [heq, ↓reduceIte]
        have htent_eq : earlyTent s st k ω₁ = earlyTent s st k ω₂ :=
          funext fun e' => ih e' ω₁ ω₂ hagree_k
        have hω_e : ω₁ e = ω₂ e := by
          apply hagree
          simp [heq]
        have hcol_iff :
            (∃ e' : Fin s.numEarly, (st.earlyStage e').1 = k ∧ s.H.Adj (.inr e) (.inr e') ∧
              firstInPerm (ω₁ e') (earlyAvailList s st (earlyTent s st k ω₁) e')
                (earlyAvailList_nonempty s st _ e') =
              firstInPerm (ω₁ e) (earlyAvailList s st (earlyTent s st k ω₁) e)
                (earlyAvailList_nonempty s st _ e)) ↔
            (∃ e' : Fin s.numEarly, (st.earlyStage e').1 = k ∧ s.H.Adj (.inr e) (.inr e') ∧
              firstInPerm (ω₂ e') (earlyAvailList s st (earlyTent s st k ω₂) e')
                (earlyAvailList_nonempty s st _ e') =
              firstInPerm (ω₂ e) (earlyAvailList s st (earlyTent s st k ω₂) e)
                (earlyAvailList_nonempty s st _ e)) := by
          refine exists_congr fun e' => and_congr_right fun hk' => and_congr_right fun _ => ?_
          have hω_e' : ω₁ e' = ω₂ e' := by apply hagree; simp [hk']
          simp only [htent_eq, hω_e', hω_e]
        classical
        by_cases hc :
            ∃ e' : Fin s.numEarly, (st.earlyStage e').1 = k ∧ s.H.Adj (.inr e) (.inr e') ∧
              firstInPerm (ω₁ e') (earlyAvailList s st (earlyTent s st k ω₁) e')
                (earlyAvailList_nonempty s st _ e') =
              firstInPerm (ω₁ e) (earlyAvailList s st (earlyTent s st k ω₁) e)
                (earlyAvailList_nonempty s st _ e)
        · have hc2 := hcol_iff.1 hc
          simp only [hc, hc2, ↓reduceIte]
        · have hc2 := mt hcol_iff.2 hc
          simp only [hc, hc2, ↓reduceIte]
          simp only [htent_eq, hω_e]
      · simp only [heq, ↓reduceIte]

/-- Radius `2 * p.B + 1` covers every `earlyStageList`, `earlyRaw`, `earlyCollided`, `earlyTent`. -/
noncomputable def earlyRadius (p : TCC4Params) : ℕ := 2 * p.B + 1

lemma earlyStageList_dependsOn_ball (e : Fin s.numEarly) :
    ProbTools.DependsOn (fun ω : EarlySpace s => earlyStageList s st ω e)
      (ballH s (earlyRadius p) e) := by
  intro ω₁ ω₂ hagree
  classical
  apply Finset.ext
  intro c
  simp only [earlyStageList, earlyAvailList, Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun e' hadj => ?_
  have he'1 : e' ∈ ballH s 1 e := mem_ballH_succ_of_adj s (mem_ballH_self s 0 e) hadj
  have hsub : ballH s (2 * (st.earlyStage e).1) e' ⊆ ballH s (earlyRadius p) e := by
    have htri : ∀ (r : ℕ) (a b : Fin s.numEarly),
        b ∈ ballH s 1 a → ballH s r b ⊆ ballH s (r + 1) a := by
      intro r
      induction r with
      | zero =>
        intro a b hb x hx
        simp only [ballH, Finset.mem_singleton] at hx
        subst hx; exact hb
      | succ m ihm =>
        intro a b hb x hx
        simp only [ballH, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx
        rcases hx with h1 | ⟨y, hy, hyx⟩
        · exact ballH_mono s (by omega) a (ihm a b hb h1)
        · exact mem_ballH_succ_of_adj s (ihm a b hb hy) hyx
    have h1 := htri (2 * (st.earlyStage e).1) e e' he'1
    have hlt : 2 * (st.earlyStage e).1 + 1 ≤ earlyRadius p := by
      unfold earlyRadius; have := (st.earlyStage e).2; omega
    exact h1.trans (ballH_mono s hlt e)
  have hteq : earlyTent s st (st.earlyStage e).1 ω₁ e' = earlyTent s st (st.earlyStage e).1 ω₂ e' :=
    earlyTent_dependsOn_ball s st (st.earlyStage e).1 e' ω₁ ω₂ fun z hz => hagree z (hsub hz)
  rw [hteq]

lemma earlyStageList_dependsOn_earlier_stages (e : Fin s.numEarly) :
    ProbTools.DependsOn (fun ω : EarlySpace s => earlyStageList s st ω e)
      (Finset.univ.filter fun e' : Fin s.numEarly => (st.earlyStage e').1 < (st.earlyStage e).1) := by
  intro ω₁ ω₂ hagree
  classical
  apply Finset.ext
  intro c
  simp only [earlyStageList, earlyAvailList, Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun e' _ => ?_
  have hteq : earlyTent s st (st.earlyStage e).1 ω₁ e' = earlyTent s st (st.earlyStage e).1 ω₂ e' :=
    earlyTent_dependsOn_earlier_stages s st (st.earlyStage e).1 e' ω₁ ω₂ hagree
  rw [hteq]

lemma earlyRaw_dependsOn_ball (e : Fin s.numEarly) :
    ProbTools.DependsOn (fun ω : EarlySpace s => earlyRaw s st ω e)
      (ballH s (earlyRadius p) e) := by
  intro ω₁ ω₂ hagree
  have hL : earlyStageList s st ω₁ e = earlyStageList s st ω₂ e :=
    earlyStageList_dependsOn_ball s st e ω₁ ω₂ hagree
  have hω := hagree e (mem_ballH_self s (earlyRadius p) e)
  unfold earlyRaw
  simp only [hω, hL]

lemma earlyCollided_dependsOn_ball (e : Fin s.numEarly) :
    EventDependsOn {ω : EarlySpace s | earlyCollided s st ω e} (ballH s (earlyRadius p + 1) e) := by
  intro ω₁ ω₂ hagree
  simp only [Set.mem_ofPred_eq, earlyCollided]
  have hr_e : earlyRaw s st ω₁ e = earlyRaw s st ω₂ e :=
    earlyRaw_dependsOn_ball s st e ω₁ ω₂ (fun z hz => hagree z (ballH_mono s (Nat.le_succ _) e hz))
  refine exists_congr fun e' => and_congr_right fun _ => and_congr_right fun hadj => ?_
  have he'1 : e' ∈ ballH s 1 e := mem_ballH_succ_of_adj s (mem_ballH_self s 0 e) hadj
  have hsub : ballH s (earlyRadius p) e' ⊆ ballH s (earlyRadius p + 1) e := by
    have htri : ∀ (r : ℕ) (a b : Fin s.numEarly),
        b ∈ ballH s 1 a → ballH s r b ⊆ ballH s (r + 1) a := by
      intro r
      induction r with
      | zero =>
        intro a b hb x hx
        simp only [ballH, Finset.mem_singleton] at hx
        subst hx; exact hb
      | succ m ihm =>
        intro a b hb x hx
        simp only [ballH, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx
        rcases hx with h1 | ⟨y, hy, hyx⟩
        · exact ballH_mono s (by omega) a (ihm a b hb h1)
        · exact mem_ballH_succ_of_adj s (ihm a b hb hy) hyx
    exact htri (earlyRadius p) e e' he'1
  have hr_e' : earlyRaw s st ω₁ e' = earlyRaw s st ω₂ e' :=
    earlyRaw_dependsOn_ball s st e' ω₁ ω₂ (fun z hz => hagree z (hsub hz))
  rw [hr_e, hr_e']

/-! ### 5. Unrevealed `h_*`-Menus, Static Small-Cut Prefix, and Final Early Assignment -/

/-- Ordered `h_*`-menu of early site `e` under configuration `ω`. -/
noncomputable def earlyMenu (hh : p.hstar ≤ p.mainN s.q) (ω : EarlySpace s) (e : Fin s.numEarly) :
    Finset (Fin (p.mainN s.q)) :=
  menuOfPerm p.hstar hh (ω e)

/-- Menu-failure mark: `earlyRaw s st ω e` is not in the first `h_*` entries of `ω e`. -/
def earlyFailMenu (hh : p.hstar ≤ p.mainN s.q) (ω : EarlySpace s) (e : Fin s.numEarly) : Prop :=
  earlyRaw s st ω e ∉ earlyMenu s hh ω e

lemma earlyFailMenu_iff_disjoint (hh : p.hstar ≤ p.mainN s.q) (ω : EarlySpace s)
    (e : Fin s.numEarly) :
    earlyFailMenu s st hh ω e ↔ Disjoint (earlyMenu s hh ω e) (earlyStageList s st ω e) :=
  firstInPerm_notMem_menuOfPerm_iff hh (ω e) (earlyStageList s st ω e)
    (earlyStageList_nonempty s st ω e)

lemma earlyFailMenu_dependsOn_ball (hh : p.hstar ≤ p.mainN s.q) (e : Fin s.numEarly) :
    EventDependsOn {ω : EarlySpace s | earlyFailMenu s st hh ω e} (ballH s (earlyRadius p) e) := by
  intro ω₁ ω₂ hagree
  simp only [Set.mem_ofPred_eq, earlyFailMenu, earlyMenu]
  have hr : earlyRaw s st ω₁ e = earlyRaw s st ω₂ e :=
    earlyRaw_dependsOn_ball s st e ω₁ ω₂ hagree
  rw [hr, hagree e (mem_ballH_self s (earlyRadius p) e)]

/-- Tiny light early sites at block `i`: `0 < x_i(e) < (log q)⁻²`. -/
noncomputable def tinyEarly (i : Fin s.numBlocks) : Finset (Fin s.numEarly) := by
  classical
  exact (blockEarlySupp s i).filter fun e =>
    0 < s.blockWeight i (.inr e) ∧ s.blockWeight i (.inr e) < (Real.log (s.q : ℝ))⁻¹ ^ 2

/-- Nontiny light early sites at block `i`: `(log q)⁻² ≤ x_i(e) ≤ b`. -/
noncomputable def nontinyEarly (i : Fin s.numBlocks) : Finset (Fin s.numEarly) := by
  classical
  exact (blockEarlySupp s i).filter fun e =>
    (Real.log (s.q : ℝ))⁻¹ ^ 2 ≤ s.blockWeight i (.inr e) ∧
      s.blockWeight i (.inr e) ≤ TCC4Params.b

/-- Strict increasing weight order on `Fin s.numEarly` at block `i`, ties broken by index `e.1`. -/
def weightLt (i : Fin s.numBlocks) (e₁ e₂ : Fin s.numEarly) : Prop :=
  s.blockWeight i (.inr e₁) < s.blockWeight i (.inr e₂) ∨
    (s.blockWeight i (.inr e₁) = s.blockWeight i (.inr e₂) ∧ e₁.1 < e₂.1)

/-- Non-strict increasing weight order at block `i`. -/
def weightLe (i : Fin s.numBlocks) (e₁ e₂ : Fin s.numEarly) : Prop :=
  e₁ = e₂ ∨ weightLt s i e₁ e₂

lemma weightLe_total (i : Fin s.numBlocks) (e₁ e₂ : Fin s.numEarly) :
    weightLe s i e₁ e₂ ∨ weightLe s i e₂ e₁ := by
  rcases lt_trichotomy (s.blockWeight i (.inr e₁)) (s.blockWeight i (.inr e₂)) with h1 | h2 | h3
  · exact Or.inl (Or.inr (Or.inl h1))
  · rcases lt_trichotomy e₁.1 e₂.1 with k1 | k2 | k3
    · exact Or.inl (Or.inr (Or.inr ⟨h2, k1⟩))
    · exact Or.inl (Or.inl (Fin.ext k2))
    · exact Or.inr (Or.inr (Or.inr ⟨h2.symm, k3⟩))
  · exact Or.inr (Or.inr (Or.inl h3))

lemma weightLe_trans (i : Fin s.numBlocks) {e₁ e₂ e₃ : Fin s.numEarly}
    (h12 : weightLe s i e₁ e₂) (h23 : weightLe s i e₂ e₃) : weightLe s i e₁ e₃ := by
  rcases h12 with rfl | (hw12 | ⟨he12, hi12⟩)
  · exact h23
  · rcases h23 with rfl | (hw23 | ⟨he23, _⟩)
    · exact Or.inr (Or.inl hw12)
    · exact Or.inr (Or.inl (lt_trans hw12 hw23))
    · exact Or.inr (Or.inl (he23 ▸ hw12))
  · rcases h23 with rfl | (hw23 | ⟨he23, hi23⟩)
    · exact Or.inr (Or.inr ⟨he12, hi12⟩)
    · exact Or.inr (Or.inl (he12 ▸ hw23))
    · exact Or.inr (Or.inr ⟨he12.trans he23, lt_trans hi12 hi23⟩)

lemma weight_le_of_weightLt (i : Fin s.numBlocks) {e₁ e₂ : Fin s.numEarly}
    (h : weightLt s i e₁ e₂) : s.blockWeight i (.inr e₁) ≤ s.blockWeight i (.inr e₂) := by
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- Static nontiny prefix mark at small-cut block `i` and color `c` for early site `e`. -/
def earlyMarkAt (hh : p.hstar ≤ p.mainN s.q) (ω : EarlySpace s)
    (i : Fin s.numBlocks) (c : Fin (p.mainN s.q)) (e : Fin s.numEarly) : Prop := by
  classical
  exact s.cutRatio i < TCC4Params.κ ∧ e ∈ nontinyEarly s i ∧ c ∈ earlyMenu s hh ω e ∧
    (6 : ℝ) / 1000 - TCC4Params.b <
      ∑ e' ∈ (nontinyEarly s i).filter (fun e' => weightLe s i e' e ∧ c ∈ earlyMenu s hh ω e'),
        s.blockWeight i (.inr e')

/-- Global static prefix mark on early site `e`. -/
def earlyFailPrefix (hh : p.hstar ≤ p.mainN s.q) (ω : EarlySpace s) (e : Fin s.numEarly) : Prop :=
  ∃ (i : Fin s.numBlocks) (c : Fin (p.mainN s.q)), earlyMarkAt s hh ω i c e

lemma earlyFailPrefix_dependsOn_prefSupp (hh : p.hstar ≤ p.mainN s.q) (e : Fin s.numEarly) :
    EventDependsOn {ω : EarlySpace s | earlyFailPrefix s hh ω e} (prefSupp s e) := by
  intro ω₁ ω₂ hagree
  classical
  simp only [Set.mem_ofPred_eq, earlyFailPrefix, earlyMarkAt]
  refine exists_congr fun i => exists_congr fun c =>
    and_congr_right fun _ => and_congr_right fun heN => ?_
  have heB : e ∈ blockEarlySupp s i := (Finset.mem_filter.1 heN).1
  have hωe : ω₁ e = ω₂ e := hagree e (mem_prefSupp_self s e)
  have hfilt :
      (nontinyEarly s i).filter (fun e' => weightLe s i e' e ∧ c ∈ earlyMenu s hh ω₁ e') =
      (nontinyEarly s i).filter (fun e' => weightLe s i e' e ∧ c ∈ earlyMenu s hh ω₂ e') := by
    ext e'
    simp only [Finset.mem_filter]
    refine and_congr_right fun he'N => and_congr_right fun _ => ?_
    have he'B : e' ∈ blockEarlySupp s i := (Finset.mem_filter.1 he'N).1
    have he'P : e' ∈ prefSupp s e :=
      Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, by simp [heB], he'B⟩)
    simp only [earlyMenu, hagree e' he'P]
  rw [hfilt]
  simp only [earlyMenu, hωe]

/-- Final early-phase partial coloring `earlyAssign`: tentative coloring minus menu/prefix marks. -/
noncomputable def earlyAssign (hh : p.hstar ≤ p.mainN s.q) (ω : EarlySpace s)
    (e : Fin s.numEarly) : Option (Fin (p.mainN s.q)) := by
  classical
  exact if earlyFailMenu s st hh ω e ∨ earlyFailPrefix s hh ω e then none
    else earlyTent s st p.B ω e

lemma earlyAssign_proper (hh : p.hstar ≤ p.mainN s.q) (ω : EarlySpace s)
    (e₁ e₂ : Fin s.numEarly) (hadj : s.H.Adj (.inr e₁) (.inr e₂))
    (c : Fin (p.mainN s.q)) (h1 : earlyAssign s st hh ω e₁ = some c) :
    earlyAssign s st hh ω e₂ ≠ some c := by
  classical
  unfold earlyAssign at h1 ⊢
  by_cases hm1 : earlyFailMenu s st hh ω e₁ ∨ earlyFailPrefix s hh ω e₁
  · simp only [hm1, ↓reduceIte] at h1; cases h1
  · simp only [hm1, ↓reduceIte] at h1
    by_cases hm2 : earlyFailMenu s st hh ω e₂ ∨ earlyFailPrefix s hh ω e₂
    · simp [hm2]
    · simp only [hm2, ↓reduceIte]
      exact earlyTent_proper s st ω e₁ e₂ hadj c h1

lemma earlyAssign_vs_ord (hh : p.hstar ≤ p.mainN s.q) (ω : EarlySpace s)
    (e : Fin s.numEarly) (u : {v : Fin s.N // v ∈ s.S})
    (hadj : s.H.Adj (.inr e) (.inl u)) (c : Fin (p.mainN s.q))
    (h1 : earlyAssign s st hh ω e = some c) : st.f_ord u ≠ some c := by
  classical
  unfold earlyAssign at h1
  by_cases hm1 : earlyFailMenu s st hh ω e ∨ earlyFailPrefix s hh ω e
  · simp only [hm1, ↓reduceIte] at h1; cases h1
  · simp only [hm1, ↓reduceIte] at h1
    exact earlyTent_vs_ord s st ω e u hadj c h1

lemma earlyAssign_zero_send (hh : p.hstar ≤ p.mainN s.q) (ω : EarlySpace s)
    (e : Fin s.numEarly) (c : Fin (p.mainN s.q))
    (h1 : earlyAssign s st hh ω e = some c) :
    ∀ u ∈ s.earlyMembers e, ∀ w : Fin s.N, ∀ hadj : s.G.Adj u w,
      s.φ_ext ⟨s(u, w), s.G.mem_edgeSet.2 hadj⟩ ≠ some (Fin.castLE (Nat.sub_le s.q _) c) := by
  classical
  unfold earlyAssign at h1
  by_cases hm1 : earlyFailMenu s st hh ω e ∨ earlyFailPrefix s hh ω e
  · simp only [hm1, ↓reduceIte] at h1; cases h1
  · simp only [hm1, ↓reduceIte] at h1
    exact earlyTent_zero_send s st ω e c h1

/-- Deterministic small-cut nontiny cap: surviving nontiny early light sites at `(i, c)`
always have total weight `≤ 0.006 - b`. -/
lemma earlyAssign_nontiny_le (hh : p.hstar ≤ p.mainN s.q) (ω : EarlySpace s)
    {i : Fin s.numBlocks} (hsmall : s.cutRatio i < TCC4Params.κ) (c : Fin (p.mainN s.q)) :
    (∑ e ∈ (nontinyEarly s i).filter (fun e => earlyAssign s st hh ω e = some c),
      s.blockWeight i (.inr e)) ≤ (6 : ℝ) / 1000 - TCC4Params.b := by
  classical
  let A : Finset (Fin s.numEarly) :=
    (nontinyEarly s i).filter (fun e => earlyAssign s st hh ω e = some c)
  change ∑ e ∈ A, s.blockWeight i (.inr e) ≤ (6 : ℝ) / 1000 - TCC4Params.b
  rcases A.eq_empty_or_nonempty with hA | hAne
  · rw [hA, Finset.sum_empty]
    unfold TCC4Params.b; norm_num
  · have hex_max : ∀ T : Finset (Fin s.numEarly), T.Nonempty →
        ∃ m ∈ T, ∀ e ∈ T, weightLe s i e m := by
      intro T
      induction T using Finset.induction with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | @insert a T ha ih =>
        intro _
        rcases T.eq_empty_or_nonempty with rfl | hTne
        · exact ⟨a, Finset.mem_singleton_self a, fun e he => by
            rw [Finset.mem_singleton.1 he]; exact Or.inl rfl⟩
        · obtain ⟨m, hm, hmax⟩ := ih hTne
          rcases weightLe_total s i a m with ham | hma
          · refine ⟨m, Finset.mem_insert_of_mem hm, fun e he => ?_⟩
            rcases Finset.mem_insert.1 he with rfl | heT
            · exact ham
            · exact hmax e heT
          · refine ⟨a, Finset.mem_insert_self a T, fun e he => ?_⟩
            rcases Finset.mem_insert.1 he with rfl | heT
            · exact Or.inl rfl
            · exact weightLe_trans s i (hmax e heT) hma
    obtain ⟨emax, hemax_A, hmax⟩ := hex_max A hAne
    have hmem_menu : ∀ e ∈ A, c ∈ earlyMenu s hh ω e := by
      intro e he
      have hEA : earlyAssign s st hh ω e = some c := (Finset.mem_filter.1 he).2
      unfold earlyAssign at hEA
      by_cases hmark : earlyFailMenu s st hh ω e ∨ earlyFailPrefix s hh ω e
      · simp only [hmark, ↓reduceIte] at hEA; cases hEA
      · simp only [hmark, ↓reduceIte] at hEA
        push Not at hmark
        have ht := earlyTent_eq_of_ge s st ω e p.B (st.earlyStage e).2
        rw [ht] at hEA
        by_cases hcol : earlyCollided s st ω e
        · simp only [hcol, ↓reduceIte] at hEA; cases hEA
        · simp only [hcol, ↓reduceIte] at hEA
          have hrc : earlyRaw s st ω e = c := Option.some.inj hEA
          have hfm := hmark.1
          unfold earlyFailMenu at hfm
          rw [hrc] at hfm
          exact Classical.not_not.1 hfm
    have hnot_mark : ¬ earlyMarkAt s hh ω i c emax := by
      have hEA : earlyAssign s st hh ω emax = some c := (Finset.mem_filter.1 hemax_A).2
      unfold earlyAssign at hEA
      by_cases hmark : earlyFailMenu s st hh ω emax ∨ earlyFailPrefix s hh ω emax
      · simp only [hmark, ↓reduceIte] at hEA; cases hEA
      · push Not at hmark
        intro hm
        exact hmark.2 ⟨i, c, hm⟩
    have hsub : A ⊆ (nontinyEarly s i).filter (fun e' => weightLe s i e' emax ∧ c ∈ earlyMenu s hh ω e') := by
      intro e he
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 he).1, hmax e he, hmem_menu e he⟩
    have hsum_le : ∑ e ∈ A, s.blockWeight i (.inr e) ≤
        ∑ e' ∈ (nontinyEarly s i).filter (fun e' => weightLe s i e' emax ∧ c ∈ earlyMenu s hh ω e'),
          s.blockWeight i (.inr e') :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun e' _ _ => s.hweight_nonneg i (.inr e')
    have hnot_gt : ¬ ((6 : ℝ) / 1000 - TCC4Params.b <
        ∑ e' ∈ (nontinyEarly s i).filter (fun e' => weightLe s i e' emax ∧ c ∈ earlyMenu s hh ω e'),
          s.blockWeight i (.inr e')) := by
      intro hgt
      exact hnot_mark ⟨hsmall, (Finset.mem_filter.1 hemax_A).1, hmem_menu emax hemax_A, hgt⟩
    linarith

lemma earlyAssign_eq_none_iff (hh : p.hstar ≤ p.mainN s.q) (ω : EarlySpace s) (e : Fin s.numEarly) :
    earlyAssign s st hh ω e = none ↔
      earlyCollided s st ω e ∨ earlyFailMenu s st hh ω e ∨ earlyFailPrefix s hh ω e := by
  classical
  unfold earlyAssign
  rw [earlyTent_eq_of_ge s st ω e p.B (st.earlyStage e).2]
  by_cases hm : earlyFailMenu s st hh ω e ∨ earlyFailPrefix s hh ω e
  · simp [hm]
  · by_cases hc : earlyCollided s st ω e <;> simp [hm, hc]

end Process

end TCC4.M4
