module

public import TCC4.M3_OrdinaryStages.FrozenListNibble.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# Frozen-List Nibble (Lemma 5.2): Menu Marginals, `OnlineCoord` Decomposition & Conditional Moments

Proves the exact distributional engine behind Lemma 5.2 on finite product spaces:
1. Exact uniform menu marginal `Pr(c ∈ menu v) = h / L` and time marginal `Pr(time v = i) = δ`.
2. Equivalence `(∀ v, VInput v) ≃ Layout × (∀ c : OnlineCoord, OnlineVal c)` preserving
   `nibbleDist` as `layoutProdDist.prod onlineFlatDist`.
3. Single-step proposal distribution from `liveU` (`1 / max(|liveU|, l_i)` per live color,
   negative correlation `Pr(≠ c₁ ∧ ≠ c₂) ≤ Pr(≠ c₁) * Pr(≠ c₂)`).
4. Exact conditional live-set moments under `GoodLayoutAt lay v`:
   `Pr(c ∈ liveSet k v | lay) = l_k / h`, `Pr(c₁, c₂ ∈ liveSet k v | lay) ≤ (l_k / h)²`,
   `Var(|liveSet k v| | lay) ≤ l_k ≤ h`.
5. Unconditional-layout conditional joint bound:
   `Pr(∀ v ∈ S, propChoice (time v) v = some (col v) | lay) ≤ ∏_{v ∈ S} (1 / l_{time v})`.
-/

namespace TCC4.M3.FrozenListData

open scoped BigOperators
open TCC4 TCC4.ProbTools

noncomputable section

variable {p : TCC4Params} {q D L : ℕ} (dat : FrozenListData p q D L)

/-! ### 1. Exact Uniform Menu and Time Marginals -/

lemma card_menuType (v : dat.V) :
    Fintype.card (dat.MenuType v) = L.choose (nibbleH q) := by
  classical
  let e : dat.MenuType v ≃ {M : Finset dat.Q // M ∈ (dat.lists v).powersetCard (nibbleH q)} :=
    { toFun := fun M => ⟨M.1, Finset.mem_powersetCard.2 M.2⟩
      invFun := fun M => ⟨M.1, Finset.mem_powersetCard.1 M.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, dat.hL_card v]

lemma card_menuType_mem (v : dat.V) {c : dat.Q} (hc : c ∈ dat.lists v) :
    (Finset.univ.filter fun M : dat.MenuType v => c ∈ M.1).card =
      (L - 1).choose (nibbleH q - 1) := by
  classical
  have hh_pos : 0 < nibbleH q := nibbleH_pos_of_large dat.hlargeQ
  have hcard_erase : ((dat.lists v).erase c).card = L - 1 := by
    rw [Finset.card_erase_of_mem hc, dat.hL_card v]
  rw [← hcard_erase, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun M _ => M.1.erase c) ?_ ?_ ?_
  · intro M hM
    have hcM : c ∈ M.1 := (Finset.mem_filter.1 hM).2
    refine Finset.mem_powersetCard.2 ⟨?_, ?_⟩
    · exact Finset.erase_subset_erase c M.2.1
    · rw [Finset.card_erase_of_mem hcM, M.2.2]
  · intro M₁ hM₁ M₂ hM₂ heq
    have hc₁ : c ∈ M₁.1 := (Finset.mem_filter.1 hM₁).2
    have hc₂ : c ∈ M₂.1 := (Finset.mem_filter.1 hM₂).2
    apply Subtype.ext
    rw [← Finset.insert_erase hc₁, ← Finset.insert_erase hc₂, heq]
  · intro A hA
    obtain ⟨hAsub, hAcard⟩ := Finset.mem_powersetCard.1 hA
    have hcA : c ∉ A := fun h => (Finset.mem_erase.1 (hAsub h)).1 rfl
    have hsub : insert c A ⊆ dat.lists v := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hxA
      · exact hc
      · exact Finset.erase_subset c (dat.lists v) (hAsub hxA)
    have hcard : (insert c A).card = nibbleH q := by
      rw [Finset.card_insert_of_notMem hcA, hAcard]
      omega
    refine ⟨⟨insert c A, hsub, hcard⟩, ?_, Finset.erase_insert hcA⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_insert_self c A⟩

/-- Exact marginal probability that `c ∈ lists v` is sampled in `v`'s uniform `h`-menu: `h / L`. -/
theorem uniform_menu_mem_prob (v : dat.V) {c : dat.Q} (hc : c ∈ dat.lists v) :
    (FinDist.uniform (dat.MenuType v)).probOf {M | c ∈ M.1} = (nibbleH q : ℝ) / (L : ℝ) := by
  classical
  have hh_pos : 0 < nibbleH q := nibbleH_pos_of_large dat.hlargeQ
  have hL_pos : 0 < L := lt_of_lt_of_le hh_pos dat.hh_le_L
  have hchoose_pos : 0 < L.choose (nibbleH q) := Nat.choose_pos dat.hh_le_L
  have hident : nibbleH q * L.choose (nibbleH q) = L * (L - 1).choose (nibbleH q - 1) := by
    have h1 := Nat.add_one_mul_choose_eq (L - 1) (nibbleH q - 1)
    have hL1 : L - 1 + 1 = L := Nat.sub_add_cancel hL_pos
    have hh1 : nibbleH q - 1 + 1 = nibbleH q := Nat.sub_add_cancel hh_pos
    rw [hL1, hh1] at h1
    linarith
  unfold FinDist.probOf FinDist.uniform
  simp only [Set.mem_ofPred_eq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, dat.card_menuType_mem v hc,
    dat.card_menuType v]
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL_pos.ne'
  have hc_ne : (L.choose (nibbleH q) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hchoose_pos.ne'
  have hident_r : (nibbleH q : ℝ) * (L.choose (nibbleH q) : ℝ) =
      (L : ℝ) * ((L - 1).choose (nibbleH q - 1) : ℝ) := by exact_mod_cast hident
  rw [← div_eq_mul_inv, div_eq_div_iff hc_ne hL_ne]
  linarith

theorem uniform_menu_notMem_prob (v : dat.V) {c : dat.Q} (hc : c ∉ dat.lists v) :
    (FinDist.uniform (dat.MenuType v)).probOf {M | c ∈ M.1} = 0 := by
  have hempty : {M : dat.MenuType v | c ∈ M.1} = ∅ := by
    ext M; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h => hc (M.2.1 h)
  rw [hempty, FinDist.probOf_empty]

instance instNonemptyFinT : Nonempty (Fin (nibbleT p)) := ⟨⟨0, nibbleT_pos p⟩⟩

lemma uniform_time_eq_prob (i : Fin (nibbleT p)) :
    (FinDist.uniform (Fin (nibbleT p))).probOf {t | t = i} = nibbleDelta p := by
  classical
  unfold FinDist.probOf FinDist.uniform nibbleDelta
  simp [Fintype.card_fin]

lemma uniform_time_ge_J_prob :
    (FinDist.uniform (Fin (nibbleT p))).probOf {t | nibbleJ p ≤ t.1} ≤ p.α + nibbleDelta p := by
  classical
  unfold FinDist.probOf FinDist.uniform
  simp only [Set.mem_ofPred_eq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fintype.card_fin, ← div_eq_mul_inv]
  have hcard : (Finset.univ.filter fun t : Fin (nibbleT p) => nibbleJ p ≤ t.1).card =
      nibbleT p - nibbleJ p := by
    have hbij :
        (Finset.univ.filter fun t : Fin (nibbleT p) => nibbleJ p ≤ t.1).card =
        (Finset.Ico (nibbleJ p) (nibbleT p)).card := by
      refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
      · intro t ht
        exact Finset.mem_Ico.2 ⟨(Finset.mem_filter.1 ht).2, t.2⟩
      · intro t₁ _ t₂ _ h; exact Fin.ext h
      · intro n hn
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.1 hn
        exact ⟨⟨n, hhi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlo⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  rw [hcard]
  exact unscheduled_frac_le p

/-! ### 2. Layout × Flat `OnlineCoord` Product Decomposition -/

/-- Global layout type assigning `(menu, time)` to every vertex. -/
abbrev Layout : Type := ∀ v : dat.V, dat.LayoutInput v

/-- Flat online coordinate index: `.inl u` = proposal coins of `u`, `.inr (v, i, r)` = thinning coin. -/
abbrev OnlineCoord : Type :=
  dat.V ⊕ (dat.V × Fin (nibbleJ p) × Fin (nibbleH q))

/-- Value type at each flat online coordinate. -/
def OnlineVal : dat.OnlineCoord → Type
  | .inl _ => Equiv.Perm (Fin (nibbleH q)) × Fin (thresholdBins (nibblePropThresholds p q))
  | .inr _ => Fin (thresholdBins (nibbleThinThresholds p q D))

instance instFintypeOnlineVal (c : dat.OnlineCoord) : Fintype (dat.OnlineVal c) := by
  cases c <;> dsimp [OnlineVal] <;> infer_instance

/-- Global layout product distribution. -/
def layoutProdDist : FinDist dat.Layout :=
  prodDist dat.layoutDist

/-- Per-coordinate distribution on `OnlineCoord`. -/
def onlineCoordDist : ∀ c : dat.OnlineCoord, FinDist (dat.OnlineVal c)
  | .inl _ => (FinDist.uniform (Equiv.Perm (Fin (nibbleH q)))).prod
                (thresholdDist (nibblePropThresholds p q))
  | .inr _ => thresholdDist (nibbleThinThresholds p q D)

/-- Global flat product distribution on online coins. -/
def onlineFlatDist : FinDist (∀ c : dat.OnlineCoord, dat.OnlineVal c) :=
  prodDist dat.onlineCoordDist

/-- Recombine a layout `lay` and flat online state `onl` into a full `VInput` outcome. -/
def joinLO (lay : dat.Layout) (onl : ∀ c : dat.OnlineCoord, dat.OnlineVal c) :
    ∀ v : dat.V, dat.VInput v :=
  fun v => (lay v, (onl (.inl v)).1, (onl (.inl v)).2, fun i r => onl (.inr (v, i, r)))

/-- Equivalence between `∀ v, dat.VInput v` and `dat.Layout × (∀ c : dat.OnlineCoord, dat.OnlineVal c)`. -/
def splitLOEquiv :
    (∀ v : dat.V, dat.VInput v) ≃ dat.Layout × (∀ c : dat.OnlineCoord, dat.OnlineVal c) where
  toFun ω :=
    (fun v => (ω v).1,
     fun c => match c with
       | .inl u => ((ω u).2.1, (ω u).2.2.1)
       | .inr (v, i, r) => (ω v).2.2.2 i r)
  invFun lo := dat.joinLO lo.1 lo.2
  left_inv ω := funext fun v => by
    change ((ω v).1, (ω v).2.1, (ω v).2.2.1, fun i r => (ω v).2.2.2 i r) = ω v
    rfl
  right_inv lo := by
    rcases lo with ⟨lay, onl⟩
    apply Prod.ext
    · rfl
    · funext c
      rcases c with u | ⟨v, i, r⟩ <;> rfl

lemma nibbleDist_prob_joinLO (lay : dat.Layout)
    (onl : ∀ c : dat.OnlineCoord, dat.OnlineVal c) :
    dat.nibbleDist.prob (dat.joinLO lay onl) =
      dat.layoutProdDist.prob lay * dat.onlineFlatDist.prob onl := by
  unfold nibbleDist layoutProdDist onlineFlatDist
  rw [prodDist_prob, prodDist_prob, prodDist_prob]
  have hsplit_online :
      (∏ c : dat.OnlineCoord, (dat.onlineCoordDist c).prob (onl c)) =
        (∏ u : dat.V, (dat.onlineCoordDist (.inl u)).prob (onl (.inl u))) *
        (∏ u : dat.V, ∏ i : Fin (nibbleJ p), ∏ r : Fin (nibbleH q),
          (thresholdDist (nibbleThinThresholds p q D)).prob (onl (.inr (u, i, r)))) := by
    rw [Fintype.prod_sum_type]
    congr 1
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [Fintype.prod_prod_type]
    rfl
  rw [hsplit_online, ← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  change (dat.layoutDist v).prob (lay v) *
      ((FinDist.uniform (Equiv.Perm (Fin (nibbleH q)))).prob (onl (.inl v)).1 *
        ((thresholdDist (nibblePropThresholds p q)).prob (onl (.inl v)).2 *
          ∏ i : Fin (nibbleJ p), ∏ r : Fin (nibbleH q),
            (thresholdDist (nibbleThinThresholds p q D)).prob (onl (.inr (v, i, r))))) =
    (dat.layoutDist v).prob (lay v) *
      ((FinDist.uniform (Equiv.Perm (Fin (nibbleH q)))).prob (onl (.inl v)).1 *
        (thresholdDist (nibblePropThresholds p q)).prob (onl (.inl v)).2) *
      ∏ i : Fin (nibbleJ p), ∏ r : Fin (nibbleH q),
        (thresholdDist (nibbleThinThresholds p q D)).prob (onl (.inr (v, i, r)))
  ring

/-- Exact Layout × Online Fubini identity for expectations under `dat.nibbleDist`. -/
theorem nibbleDist_expect_splitLO (X : (∀ v, dat.VInput v) → ℝ) :
    dat.nibbleDist.expect X =
      ∑ lay : dat.Layout, dat.layoutProdDist.prob lay *
        dat.onlineFlatDist.expect (fun onl => X (dat.joinLO lay onl)) := by
  unfold FinDist.expect
  rw [Fintype.sum_equiv dat.splitLOEquiv
    (fun ω => dat.nibbleDist.prob ω * X ω)
    (fun lo => dat.nibbleDist.prob (dat.joinLO lo.1 lo.2) * X (dat.joinLO lo.1 lo.2))
    (fun ω => by
      have h : dat.joinLO (dat.splitLOEquiv ω).1 (dat.splitLOEquiv ω).2 = ω :=
        dat.splitLOEquiv.left_inv ω
      change dat.nibbleDist.prob ω * X ω =
        dat.nibbleDist.prob (dat.joinLO (dat.splitLOEquiv ω).1 (dat.splitLOEquiv ω).2) *
          X (dat.joinLO (dat.splitLOEquiv ω).1 (dat.splitLOEquiv ω).2)
      rw [h])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun lay _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun onl _ => ?_
  rw [dat.nibbleDist_prob_joinLO lay onl]
  ring

/-- Exact Layout × Online Fubini identity for event probabilities under `dat.nibbleDist`. -/
theorem nibbleDist_probOf_splitLO (E : Set (∀ v, dat.VInput v)) :
    dat.nibbleDist.probOf E =
      ∑ lay : dat.Layout, dat.layoutProdDist.prob lay *
        dat.onlineFlatDist.probOf {onl | dat.joinLO lay onl ∈ E} := by
  rw [← FinDist.expect_ind, dat.nibbleDist_expect_splitLO]
  refine Finset.sum_congr rfl fun lay _ => ?_
  congr 1
  rw [← FinDist.expect_ind]
  refine Finset.sum_congr rfl fun onl _ => ?_
  classical
  by_cases h : dat.joinLO lay onl ∈ E <;> simp [FinDist.ind, h]

/-! ### 3. Filtration (`pastCoords`) and Single-Step Proposal Probabilities -/

open Classical in
/-- Online coordinates read strictly before interval `k` under a fixed layout `lay`. -/
def pastCoords (lay : dat.Layout) (k : ℕ) : Finset dat.OnlineCoord :=
  Finset.univ.filter fun c =>
    match c with
    | .inl u => (lay u).2.1 < k
    | .inr (_, i, _) => i.1 < k

lemma mem_pastCoords_inl (lay : dat.Layout) (k : ℕ) (u : dat.V) :
    .inl u ∈ dat.pastCoords lay k ↔ (lay u).2.1 < k := by
  classical
  simp [pastCoords]

lemma mem_pastCoords_inr (lay : dat.Layout) (k : ℕ) (v : dat.V) (i : Fin (nibbleJ p))
    (r : Fin (nibbleH q)) :
    .inr (v, i, r) ∈ dat.pastCoords lay k ↔ i.1 < k := by
  classical
  simp [pastCoords]

lemma pastCoords_mono (lay : dat.Layout) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    dat.pastCoords lay k₁ ⊆ dat.pastCoords lay k₂ := by
  classical
  intro c hc
  simp only [pastCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  cases c with
  | inl u => exact lt_of_lt_of_le hc h
  | inr vir => exact lt_of_lt_of_le hc h

lemma propFromLive_joinLO_dependsOn (lay : dat.Layout) (i : Fin (nibbleJ p))
    (u : dat.V) (liveU : Finset dat.Q) :
    ProbTools.DependsOn
      (fun onl => dat.propFromLive (fun _ => true) (dat.joinLO lay onl) i u liveU)
      {.inl u} := by
  intro onl₁ onl₂ h
  have hu : onl₁ (.inl u) = onl₂ (.inl u) := h (.inl u) (Finset.mem_singleton_self _)
  classical
  unfold propFromLive
  have ht : dat.timeOf (dat.joinLO lay onl₁) u = dat.timeOf (dat.joinLO lay onl₂) u := rfl
  have hp : dat.permOf (dat.joinLO lay onl₁) u = dat.permOf (dat.joinLO lay onl₂) u := by
    change (onl₁ (.inl u)).1 = (onl₂ (.inl u)).1
    exact congrArg Prod.fst hu
  have hc : dat.propCoinOf (dat.joinLO lay onl₁) u = dat.propCoinOf (dat.joinLO lay onl₂) u := by
    change (onl₁ (.inl u)).2 = (onl₂ (.inl u)).2
    exact congrArg Prod.snd hu
  have hm : ∀ r, dat.menuColor (dat.joinLO lay onl₁) u r =
      dat.menuColor (dat.joinLO lay onl₂) u r := fun _ => rfl
  simp only [ht, hp, hc, hm]

/-- `liveSet (joinLO lay onl) k v` depends ONLY on `pastCoords lay k`. -/
lemma liveSet_dependsOn_pastCoords (lay : dat.Layout) :
    ∀ (k : ℕ) (v : dat.V),
      ProbTools.DependsOn (fun onl => dat.liveSet (dat.joinLO lay onl) k v) (dat.pastCoords lay k)
  | 0, v => fun _ _ _ => rfl
  | k + 1, v => fun onl₁ onl₂ h => by
      classical
      dsimp only
      have hsub : dat.pastCoords lay k ⊆ dat.pastCoords lay (k + 1) :=
        dat.pastCoords_mono lay (Nat.le_succ k)
      have hih : ∀ u : dat.V,
          dat.liveSet (dat.joinLO lay onl₁) k u = dat.liveSet (dat.joinLO lay onl₂) k u :=
        fun u => liveSet_dependsOn_pastCoords lay k u onl₁ onl₂ fun c hc => h c (hsub hc)
      unfold liveSet
      rw [dat.liveSetGen_succ, dat.liveSetGen_succ]
      by_cases hk : k < nibbleJ p
      · simp only [dite_eq_left, hk, timeOf, joinLO]
        split_ifs with hact
        · rw [show dat.liveSetGen (fun _ => true) (dat.joinLO lay onl₁) k v =
              dat.liveSetGen (fun _ => true) (dat.joinLO lay onl₂) k v from hih v]
          refine Finset.filter_congr fun c _ => ?_
          have hprop : ∀ u : dat.V,
              dat.propFromLive (fun _ => true) (dat.joinLO lay onl₁) ⟨k, hk⟩ u
                (dat.liveSetGen (fun _ => true) (dat.joinLO lay onl₁) k u) =
              dat.propFromLive (fun _ => true) (dat.joinLO lay onl₂) ⟨k, hk⟩ u
                (dat.liveSetGen (fun _ => true) (dat.joinLO lay onl₂) k u) := by
            intro u
            rw [show dat.liveSetGen (fun _ => true) (dat.joinLO lay onl₁) k u =
                dat.liveSetGen (fun _ => true) (dat.joinLO lay onl₂) k u from hih u]
            by_cases htu : (lay u).2.1 = k
            · refine dat.propFromLive_joinLO_dependsOn lay ⟨k, hk⟩ u _ onl₁ onl₂ fun coord hc => ?_
              rw [Finset.mem_singleton.1 hc]
              exact h (.inl u) ((dat.mem_pastCoords_inl lay (k + 1) u).2 (by omega))
            · unfold propFromLive timeOf joinLO
              simp [htu]
          have hesc :
              dat.escapeProbFromLive (fun _ => true) (dat.joinLO lay onl₁) ⟨k, hk⟩
                (dat.liveSetGen (fun _ => true) (dat.joinLO lay onl₁) k) v c =
              dat.escapeProbFromLive (fun _ => true) (dat.joinLO lay onl₂) ⟨k, hk⟩
                (dat.liveSetGen (fun _ => true) (dat.joinLO lay onl₂) k) v c := by
            unfold escapeProbFromLive
            have hle : ∀ u, dat.liveSetGen (fun _ => true) (dat.joinLO lay onl₁) k u =
                dat.liveSetGen (fun _ => true) (dat.joinLO lay onl₂) k u := hih
            have ht : ∀ u, dat.timeOf (dat.joinLO lay onl₁) u =
                dat.timeOf (dat.joinLO lay onl₂) u := fun _ => rfl
            simp only [hle, ht]
          have htc : ∀ r : Fin (nibbleH q),
              dat.thinCoinOf (dat.joinLO lay onl₁) v ⟨k, hk⟩ r =
              dat.thinCoinOf (dat.joinLO lay onl₂) v ⟨k, hk⟩ r := fun r =>
            h (.inr (v, ⟨k, hk⟩, r)) ((dat.mem_pastCoords_inr lay (k + 1) v ⟨k, hk⟩ r).2 (Nat.lt_succ_self k))
          have hmc : ∀ r : Fin (nibbleH q),
              dat.menuColor (dat.joinLO lay onl₁) v r =
              dat.menuColor (dat.joinLO lay onl₂) v r := fun _ => rfl
          constructor <;> rintro ⟨h1, h2⟩
          · exact ⟨fun u huv => by rw [← hprop u]; exact h1 u huv,
              fun r hr => by rw [← hesc, ← htc r]; exact h2 r (by rw [hmc r]; exact hr)⟩
          · exact ⟨fun u huv => by rw [hprop u]; exact h1 u huv,
              fun r hr => by rw [hesc, htc r]; exact h2 r (by rw [← hmc r]; exact hr)⟩
        · exact hih v
      · simp only [hk, dite_false]
        exact hih v

/-- Exact single-coordinate proposal probability from a fixed subset `liveU ⊆ (lay u).1.1`. -/
lemma single_propFromLive_prob {lay : dat.Layout} {i : Fin (nibbleJ p)} {u : dat.V}
    {liveU : Finset dat.Q} (hlive_sub : liveU ⊆ (lay u).1.1)
    {c : dat.Q} (hc : c ∈ liveU) :
    (dat.onlineCoordDist (.inl u)).probOf
      {x | let liveIdx := Finset.univ.filter fun r : Fin (nibbleH q) =>
              ((lay u).1.1.orderEmbOfFin (lay u).1.2.2) r ∈ liveU
           match pickFromPerm x.1 liveIdx with
           | none => False
           | some r =>
               x.2 ∈ thresholdEvent (nibblePropThresholds p q)
                 ((liveIdx.card : ℝ) / max (liveIdx.card : ℝ) (nibbleL p q i.1)) ∧
               ((lay u).1.1.orderEmbOfFin (lay u).1.2.2) r = c} =
      1 / max (liveU.card : ℝ) (nibbleL p q i.1) := by
  classical
  let emb := (lay u).1.1.orderEmbOfFin (lay u).1.2.2
  let liveIdx : Finset (Fin (nibbleH q)) := Finset.univ.filter fun r => emb r ∈ liveU
  have hcard_eq : liveIdx.card = liveU.card := by
    refine Finset.card_bij (fun r _ => emb r) ?_ ?_ ?_
    · intro r hr; exact (Finset.mem_filter.1 hr).2
    · intro r₁ _ r₂ _ h; exact emb.injective h
    · intro x hx
      have hxM : x ∈ (lay u).1.1 := hlive_sub hx
      have hrange := Finset.range_orderEmbOfFin (lay u).1.1 (lay u).1.2.2
      have hx_in : x ∈ Set.range emb := by rw [show Set.range emb = _ from hrange]; exact Finset.mem_coe.2 hxM
      rcases hx_in with ⟨r, rfl⟩
      exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
  have hcM : c ∈ (lay u).1.1 := hlive_sub hc
  have hrange := Finset.range_orderEmbOfFin (lay u).1.1 (lay u).1.2.2
  have hc_in : c ∈ Set.range emb := by rw [show Set.range emb = _ from hrange]; exact Finset.mem_coe.2 hcM
  rcases hc_in with ⟨r₀, hr₀⟩
  have hr₀_mem : r₀ ∈ liveIdx := Finset.mem_filter.2 ⟨Finset.mem_univ _, hr₀ ▸ hc⟩
  have hX_le : liveIdx.card ≤ nibbleH q := by
    have := Finset.card_le_univ liveIdx
    simpa [Fintype.card_fin] using this
  have hX_pos : (0 : ℝ) < (liveIdx.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 ⟨r₀, hr₀_mem⟩)
  have hL_pos : 0 < nibbleL p q i.1 :=
    lt_of_lt_of_le (by norm_num) (nibbleL_lower_and_bounds dat.hlargeQ i.1 i.2.le).2.2.1
  have hmax_pos : 0 < max (liveIdx.card : ℝ) (nibbleL p q i.1) := lt_of_lt_of_le hL_pos (le_max_right _ _)
  let thr : ℝ := (liveIdx.card : ℝ) / max (liveIdx.card : ℝ) (nibbleL p q i.1)
  have hthr_mem : thr ∈ nibblePropThresholds p q := propThreshold_mem i.2 hX_le
  have hthr_0 : 0 ≤ thr := div_nonneg hX_pos.le hmax_pos.le
  have hthr_1 : thr ≤ 1 := (div_le_one hmax_pos).2 (le_max_left _ _)
  have hevent_eq :
      {x : Equiv.Perm (Fin (nibbleH q)) × Fin (thresholdBins (nibblePropThresholds p q)) |
        match pickFromPerm x.1 liveIdx with
        | none => False
        | some r => x.2 ∈ thresholdEvent (nibblePropThresholds p q) thr ∧ emb r = c} =
      ({π : Equiv.Perm (Fin (nibbleH q)) | pickFromPerm π liveIdx = some r₀} ×ˢ
        thresholdEvent (nibblePropThresholds p q) thr) := by
    ext ⟨π, coin⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod]
    cases hpick : pickFromPerm π liveIdx with
    | none => simp
    | some r =>
      simp only [Option.some.injEq]
      constructor
      · rintro ⟨hcoin, hrc⟩
        exact ⟨emb.injective (hrc.trans hr₀.symm), hcoin⟩
      · rintro ⟨rfl, hcoin⟩
        exact ⟨hcoin, hr₀⟩
  change (FinDist.uniform (Equiv.Perm (Fin (nibbleH q))) |>.prod
      (thresholdDist (nibblePropThresholds p q))).probOf
      {x : Equiv.Perm (Fin (nibbleH q)) × Fin (thresholdBins (nibblePropThresholds p q)) |
        match pickFromPerm x.1 liveIdx with
        | none => False
        | some r => x.2 ∈ thresholdEvent (nibblePropThresholds p q) thr ∧ emb r = c} = _
  rw [hevent_eq, FinDist.prod_probOf_prod, uniform_pickFromPerm_probOf liveIdx hr₀_mem,
    thresholdDist_probOf hthr_mem hthr_0 hthr_1]
  rw [hcard_eq]
  dsimp [thr]
  rw [hcard_eq]
  have hU_ne : (liveU.card : ℝ) ≠ 0 := by rw [← hcard_eq]; exact hX_pos.ne'
  field_simp [hU_ne, hmax_pos.ne']

/-- Exact single-coordinate probability of `propFromLive = some c` under `onlineCoordDist (.inl u)`. -/
lemma propFromLive_coord_prob_mem {lay : dat.Layout} {i : Fin (nibbleJ p)} {u : dat.V}
    (htu : (lay u).2.1 = i.1) {liveU : Finset dat.Q} (hlive_sub : liveU ⊆ (lay u).1.1)
    {c : dat.Q} (hc : c ∈ liveU) (onl₀ : ∀ c' : dat.OnlineCoord, dat.OnlineVal c') :
    (dat.onlineCoordDist (.inl u)).probOf
      {x | dat.propFromLive (fun _ => true)
          (dat.joinLO lay (insertCoord (.inl u) x (fun c' => onl₀ c'.1))) i u liveU = some c} =
      1 / max (liveU.card : ℝ) (nibbleL p q i.1) := by
  classical
  have hEq :
      {x : dat.OnlineVal (.inl u) |
        dat.propFromLive (fun _ => true)
          (dat.joinLO lay (insertCoord (.inl u) x (fun c' => onl₀ c'.1))) i u liveU = some c} =
      {x : dat.OnlineVal (.inl u) |
        let liveIdx := Finset.univ.filter fun r : Fin (nibbleH q) =>
          ((lay u).1.1.orderEmbOfFin (lay u).1.2.2) r ∈ liveU
        match pickFromPerm x.1 liveIdx with
        | none => False
        | some r =>
            x.2 ∈ thresholdEvent (nibblePropThresholds p q)
              ((liveIdx.card : ℝ) / max (liveIdx.card : ℝ) (nibbleL p q i.1)) ∧
            ((lay u).1.1.orderEmbOfFin (lay u).1.2.2) r = c} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    unfold propFromLive
    have htime : (dat.timeOf (dat.joinLO lay (insertCoord (.inl u) x (fun c' => onl₀ c'.1))) u).1 = i.1 := htu
    have hperm : dat.permOf (dat.joinLO lay (insertCoord (.inl u) x (fun c' => onl₀ c'.1))) u = x.1 := by
      simp [permOf, joinLO, insertCoord]
    have hcoin : dat.propCoinOf (dat.joinLO lay (insertCoord (.inl u) x (fun c' => onl₀ c'.1))) u = x.2 := by
      simp [propCoinOf, joinLO, insertCoord]
    have hmc : ∀ r, dat.menuColor (dat.joinLO lay (insertCoord (.inl u) x (fun c' => onl₀ c'.1))) u r =
        ((lay u).1.1.orderEmbOfFin (lay u).1.2.2) r := fun _ => rfl
    simp only [htime, hperm, hcoin, hmc, and_self, ite_true]
    cases pickFromPerm x.1 (Finset.univ.filter fun r => ((lay u).1.1.orderEmbOfFin (lay u).1.2.2) r ∈ liveU) with
    | none => simp
    | some r =>
      split_ifs with hth <;> simp [hth]
  rw [hEq]
  exact dat.single_propFromLive_prob hlive_sub hc

/-- Exact single-coordinate probability of `propFromLive = none` under `onlineCoordDist (.inl u)`:
`1 - |liveU| / max(|liveU|, l_i)`. -/
lemma propFromLive_coord_prob_none {lay : dat.Layout} {i : Fin (nibbleJ p)} {u : dat.V}
    (htu : (lay u).2.1 = i.1) {liveU : Finset dat.Q} (hlive_sub : liveU ⊆ (lay u).1.1)
    (onl₀ : ∀ c' : dat.OnlineCoord, dat.OnlineVal c') :
    (dat.onlineCoordDist (.inl u)).probOf
      {x | dat.propFromLive (fun _ => true)
          (dat.joinLO lay (insertCoord (.inl u) x (fun c' => onl₀ c'.1))) i u liveU = none} =
      1 - (liveU.card : ℝ) / max (liveU.card : ℝ) (nibbleL p q i.1) := by
  classical
  let f : dat.OnlineVal (.inl u) → Option dat.Q := fun x =>
    dat.propFromLive (fun _ => true)
      (dat.joinLO lay (insertCoord (.inl u) x (fun c' => onl₀ c'.1))) i u liveU
  have hcompl : {x | f x = none} = (⋃ c ∈ liveU, {x | f x = some c})ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion]
    cases hfx : f x with
    | none => simp
    | some c =>
      have hc : c ∈ liveU := (dat.propFromLive_mem hfx).2.2.1
      simp only [reduceCtorEq, false_iff, not_not]
      exact ⟨c, hc, rfl⟩
  have hdisj : ∀ T : Finset dat.Q,
      (dat.onlineCoordDist (.inl u)).probOf (⋃ c ∈ T, {x | f x = some c}) =
        ∑ c ∈ T, (dat.onlineCoordDist (.inl u)).probOf {x | f x = some c} := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha, FinDist.probOf_union_eq_of_disjoint]
      · rw [ih]
      · rw [Set.disjoint_left]
        intro x hx1 hx2
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hx1 hx2
        rcases hx2 with ⟨b, hb, hfb⟩
        rw [hx1] at hfb
        injection hfb with hab
        exact ha (hab ▸ hb)
  rw [hcompl, FinDist.probOf_compl, hdisj liveU]
  have hsum : ∑ c ∈ liveU, (dat.onlineCoordDist (.inl u)).probOf {x | f x = some c} =
      (liveU.card : ℝ) / max (liveU.card : ℝ) (nibbleL p q i.1) := by
    calc
      ∑ c ∈ liveU, (dat.onlineCoordDist (.inl u)).probOf {x | f x = some c}
          = ∑ _c ∈ liveU, (1 / max (liveU.card : ℝ) (nibbleL p q i.1)) :=
        Finset.sum_congr rfl fun c hc => dat.propFromLive_coord_prob_mem htu hlive_sub hc onl₀
      _ = (liveU.card : ℝ) * (1 / max (liveU.card : ℝ) (nibbleL p q i.1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = (liveU.card : ℝ) / max (liveU.card : ℝ) (nibbleL p q i.1) := by ring
  rw [hsum]

/-- Negative correlation of avoiding two distinct colors `c₁ ≠ c₂` at a single neighbor `u`:
`Pr(prop ≠ c₁ ∧ prop ≠ c₂) ≤ Pr(prop ≠ c₁) * Pr(prop ≠ c₂)`. -/
lemma propFromLive_coord_avoid_two_le {lay : dat.Layout} {i : Fin (nibbleJ p)} {u : dat.V}
    {liveU : Finset dat.Q} {c₁ c₂ : dat.Q} (hne : c₁ ≠ c₂)
    (onl₀ : ∀ c' : dat.OnlineCoord, dat.OnlineVal c') :
    let f : dat.OnlineVal (.inl u) → Option dat.Q := fun x =>
      dat.propFromLive (fun _ => true)
        (dat.joinLO lay (insertCoord (.inl u) x (fun c' => onl₀ c'.1))) i u liveU
    (dat.onlineCoordDist (.inl u)).probOf {x | f x ≠ some c₁ ∧ f x ≠ some c₂} ≤
      (dat.onlineCoordDist (.inl u)).probOf {x | f x ≠ some c₁} *
      (dat.onlineCoordDist (.inl u)).probOf {x | f x ≠ some c₂} := by
  intro f
  let μ := dat.onlineCoordDist (.inl u)
  have h1 : {x | f x ≠ some c₁ ∧ f x ≠ some c₂} = ({x | f x = some c₁} ∪ {x | f x = some c₂})ᶜ := by
    ext x; simp
  have hdisj : Disjoint {x | f x = some c₁} {x | f x = some c₂} := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [Set.mem_ofPred_eq] at hx1 hx2
    rw [hx1] at hx2
    injection hx2 with heq
    exact hne heq
  have ha : 0 ≤ μ.probOf {x | f x = some c₁} := μ.probOf_nonneg _
  have hb : 0 ≤ μ.probOf {x | f x = some c₂} := μ.probOf_nonneg _
  have hne1 : μ.probOf {x | f x ≠ some c₁} = 1 - μ.probOf {x | f x = some c₁} := by
    rw [show {x | f x ≠ some c₁} = {x | f x = some c₁}ᶜ by ext x; simp, μ.probOf_compl]
  have hne2 : μ.probOf {x | f x ≠ some c₂} = 1 - μ.probOf {x | f x = some c₂} := by
    rw [show {x | f x ≠ some c₂} = {x | f x = some c₂}ᶜ by ext x; simp, μ.probOf_compl]
  rw [h1, μ.probOf_compl, μ.probOf_union_eq_of_disjoint hdisj, hne1, hne2]
  nlinarith

/-! ### 4. Conditional Survival Moments under `GoodLayoutAt lay v` -/

/-- Good layout at vertex `v`: every sampled color `c ∈ menu v` and active interval `i < J`
has at most `d₀` neighbors of `v` scheduled in interval `i` sampling `c`. -/
def GoodLayoutAt (lay : dat.Layout) (v : dat.V) : Prop :=
  ∀ c ∈ (lay v).1.1, ∀ i : Fin (nibbleJ p),
    (Finset.univ.filter fun u : dat.V =>
      dat.G₀.Adj v u ∧ (lay u).2.1 = i.1 ∧ c ∈ (lay u).1.1).card ≤ nibbleD0 p q

lemma escapeProb_ge_nibbleS {lay : dat.Layout} {v : dat.V} (hgood : dat.GoodLayoutAt lay v)
    (onl : ∀ c : dat.OnlineCoord, dat.OnlineVal c) {i : Fin (nibbleJ p)}
    {c : dat.Q} (hc : c ∈ (lay v).1.1) :
    nibbleS p q i.1 ≤
      dat.escapeProbFromLive (fun _ => true) (dat.joinLO lay onl) i
        (dat.liveSet (dat.joinLO lay onl) i.1) v c := by
  classical
  unfold escapeProbFromLive
  let A := Finset.univ.filter fun u : dat.V =>
    true = true ∧ dat.G₀.Adj v u ∧ (dat.timeOf (dat.joinLO lay onl) u).1 = i.1 ∧
      c ∈ dat.liveSet (dat.joinLO lay onl) i.1 u
  have hA_sub : A ⊆ Finset.univ.filter fun u : dat.V =>
      dat.G₀.Adj v u ∧ (lay u).2.1 = i.1 ∧ c ∈ (lay u).1.1 := by
    intro u hu
    obtain ⟨_, hadj, ht, hlive⟩ := (Finset.mem_filter.1 hu).2
    have hmem : c ∈ (lay u).1.1 := dat.liveSetGen_subset_menu _ (dat.joinLO lay onl) i.1 u hlive
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj, ht, hmem⟩
  have hA_card : A.card ≤ nibbleD0 p q :=
    (Finset.card_le_card hA_sub).trans (hgood c hc i)
  have hL_ge4 : (4 : ℝ) ≤ nibbleL p q i.1 := (nibbleL_lower_and_bounds dat.hlargeQ i.1 i.2.le).2.2.1
  have hL_pos : 0 < nibbleL p q i.1 := by linarith
  have hbase_nn : 0 ≤ 1 - 1 / nibbleL p q i.1 := by
    have : 1 / nibbleL p q i.1 ≤ 1 := by rw [div_le_one hL_pos]; linarith
    linarith
  have hbase_le1 : 1 - 1 / nibbleL p q i.1 ≤ 1 := by
    have : 0 ≤ 1 / nibbleL p q i.1 := by positivity
    linarith
  rw [nibbleS_eq]
  calc
    (1 - 1 / nibbleL p q i.1) ^ nibbleD0 p q
        ≤ (1 - 1 / nibbleL p q i.1) ^ A.card :=
      pow_le_pow_of_le_one hbase_nn hbase_le1 hA_card
    _ = ∏ _u ∈ A, (1 - 1 / nibbleL p q i.1) := (Finset.prod_const _).symm
    _ ≤ ∏ u ∈ A, (1 - 1 / max ((dat.liveSet (dat.joinLO lay onl) i.1 u).card : ℝ) (nibbleL p q i.1)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => hbase_nn) fun u _ => ?_
      have hmax : nibbleL p q i.1 ≤ max ((dat.liveSet (dat.joinLO lay onl) i.1 u).card : ℝ) (nibbleL p q i.1) :=
        le_max_right _ _
      have hdiv : 1 / max ((dat.liveSet (dat.joinLO lay onl) i.1 u).card : ℝ) (nibbleL p q i.1) ≤
          1 / nibbleL p q i.1 := div_le_div_of_nonneg_left zero_le_one hL_pos hmax
      linarith

lemma escapeProb_pos (lay : dat.Layout) (onl : ∀ c : dat.OnlineCoord, dat.OnlineVal c)
    (i : Fin (nibbleJ p)) (v : dat.V) (c : dat.Q) :
    0 < dat.escapeProbFromLive (fun _ => true) (dat.joinLO lay onl) i
      (dat.liveSet (dat.joinLO lay onl) i.1) v c := by
  unfold escapeProbFromLive
  refine Finset.prod_pos fun u _ => ?_
  have hL_ge4 : (4 : ℝ) ≤ nibbleL p q i.1 := (nibbleL_lower_and_bounds dat.hlargeQ i.1 i.2.le).2.2.1
  have hmax : (4 : ℝ) ≤ max ((dat.liveSet (dat.joinLO lay onl) i.1 u).card : ℝ) (nibbleL p q i.1) :=
    hL_ge4.trans (le_max_right _ _)
  have hdiv : 1 / max ((dat.liveSet (dat.joinLO lay onl) i.1 u).card : ℝ) (nibbleL p q i.1) ≤ 1 / 4 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) hmax
  linarith

/-- One-step conditional survival of a single color `c` under `GoodLayoutAt lay v`:
`Pr(c ∈ liveSet (k + 1) v | lay) = s_k * Pr(c ∈ liveSet k v | lay)`. -/
theorem liveSet_step_prob_one {lay : dat.Layout} {v : dat.V} (hgood : dat.GoodLayoutAt lay v)
    {k : ℕ} (hkJ : k < nibbleJ p) (hkt : k < (lay v).2.1) {c : dat.Q} (hc : c ∈ (lay v).1.1) :
    dat.onlineFlatDist.probOf {onl | c ∈ dat.liveSet (dat.joinLO lay onl) (k + 1) v} =
      nibbleS p q k * dat.onlineFlatDist.probOf {onl | c ∈ dat.liveSet (dat.joinLO lay onl) k v} := by
  classical
  let S := dat.pastCoords lay k
  let kFin : Fin (nibbleJ p) := ⟨k, hkJ⟩
  let onl₀ : ∀ idx : dat.OnlineCoord, dat.OnlineVal idx :=
    fun idx => Classical.choice (FinDist.nonempty (dat.onlineCoordDist idx))
  let y₀ : (idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1 := fun idx => onl₀ idx.1
  have hc_emb : ∃ r₀ : Fin (nibbleH q), ((lay v).1.1.orderEmbOfFin (lay v).1.2.2) r₀ = c := by
    have hrange := Finset.range_orderEmbOfFin (lay v).1.1 (lay v).1.2.2
    have : c ∈ Set.range ((lay v).1.1.orderEmbOfFin (lay v).1.2.2) := by
      rw [hrange]; exact Finset.mem_coe.2 hc
    exact this
  rcases hc_emb with ⟨r₀, hr₀⟩
  rw [show dat.onlineFlatDist = prodDist dat.onlineCoordDist from rfl,
    prodDist_probOf_fubini (S := S), prodDist_probOf_fubini (S := S), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, mul_comm (nibbleS p q k), mul_assoc]
  congr 1
  simp only [Set.mem_ofPred_eq]
  let liveAt : dat.V → Finset dat.Q := fun u =>
    dat.liveSet (dat.joinLO lay (combine S x y₀)) k u
  have hlive_const : ∀ y : (idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1, ∀ u : dat.V,
      dat.liveSet (dat.joinLO lay (combine S x y)) k u = liveAt u := fun y u =>
    dat.liveSet_dependsOn_pastCoords lay k u _ _ fun idx hidx => by
      have hidx' : idx ∈ S := hidx
      simp [combine, hidx']
  by_cases hcv : c ∈ liveAt v
  · have hprev_one :
        (prodDist (fun idx : {idx // idx ∉ S} => dat.onlineCoordDist idx.1)).probOf
          {y | c ∈ dat.liveSet (dat.joinLO lay (combine S x y)) k v} = 1 := by
      have hEq : {y : (idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1 |
          c ∈ dat.liveSet (dat.joinLO lay (combine S x y)) k v} = Set.univ := by
        ext y; simp [hlive_const y v, hcv]
      rw [hEq, FinDist.probOf_univ]
    rw [hprev_one, mul_one]
    let nb : Finset dat.V := Finset.univ.filter fun u : dat.V =>
      dat.G₀.Adj v u ∧ (lay u).2.1 = k ∧ c ∈ liveAt u
    let P : ℝ := dat.escapeProbFromLive (fun _ => true)
      (dat.joinLO lay (combine S x y₀)) kFin liveAt v c
    have hP_eq : P = ∏ u ∈ nb, (1 - 1 / max ((liveAt u).card : ℝ) (nibbleL p q k)) := by
      unfold P escapeProbFromLive
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext u; simp [nb, timeOf, joinLO, kFin]
    have hP_ge : nibbleS p q k ≤ P := dat.escapeProb_ge_nibbleS hgood (combine S x y₀) (i := kFin) hc
    have hP_pos : 0 < P := dat.escapeProb_pos lay (combine S x y₀) kFin v c
    have hmin_eq : min 1 (nibbleS p q k / P) = nibbleS p q k / P :=
      min_eq_right ((div_le_one hP_pos).2 hP_ge)
    have hS_nn : 0 ≤ nibbleS p q k := (nibbleL_lower_and_bounds dat.hlargeQ k hkJ.le).2.2.2.2.1.le
    have hthr_mem : min 1 (nibbleS p q k / P) ∈ nibbleThinThresholds p q D := by
      rw [hP_eq]
      have hnb_card : nb.card ≤ D := by
        have hsub : nb ⊆ Finset.univ.filter fun u : dat.V => dat.G₀.Adj v u := by
          intro u hu; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hu).2.1⟩
        exact (Finset.card_le_card hsub).trans (dat.hdeg v)
      exact thinThreshold_mem hkJ hnb_card fun u _ =>
        dat.liveSetGen_card_le_h (fun _ => true) (dat.joinLO lay (combine S x y₀)) k u
    let idxThin : {idx : dat.OnlineCoord // idx ∉ S} :=
      ⟨.inr (v, kFin, r₀), by simp [S, pastCoords, kFin]⟩
    let idxOf : dat.V → Option {idx : dat.OnlineCoord // idx ∉ S} := fun u =>
      if h : (lay u).2.1 = k then
        some ⟨.inl u, by simp [S, pastCoords, h]⟩
      else none
    let EvNb : dat.V → Set ((idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1) := fun u =>
      {y | dat.propFromLive (fun _ => true) (dat.joinLO lay (combine S x y)) kFin u (liveAt u) ≠ some c}
    let EvThin : Set ((idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1) :=
      {y | y idxThin ∈ thresholdEvent (nibbleThinThresholds p q D) (min 1 (nibbleS p q k / P))}
    have hset_eq :
        {y : (idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1 |
          c ∈ dat.liveSet (dat.joinLO lay (combine S x y)) (k + 1) v} =
        EvThin ∩ ⋂ u ∈ nb, EvNb u := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, EvThin, EvNb]
      unfold liveSet
      rw [dat.liveSetGen_succ]
      simp only [dite_eq_left, hkJ, timeOf, joinLO, hkt, true_and, ite_true, Finset.mem_filter]
      have hlv : dat.liveSetGen (fun _ => true) (dat.joinLO lay (combine S x y)) k v = liveAt v :=
        hlive_const y v
      rw [hlv]
      have hesc_y :
          dat.escapeProbFromLive (fun _ => true) (dat.joinLO lay (combine S x y)) ⟨k, hkJ⟩
            (dat.liveSetGen (fun _ => true) (dat.joinLO lay (combine S x y)) k) v c = P := by
        unfold P escapeProbFromLive
        have hl : ∀ u, dat.liveSetGen (fun _ => true) (dat.joinLO lay (combine S x y)) k u = liveAt u :=
          hlive_const y
        simp only [hl, timeOf, joinLO, kFin]
      rw [hesc_y]
      constructor
      · rintro ⟨_, h1, h2⟩
        refine ⟨?_, ?_⟩
        · have htc := h2 r₀ hr₀
          have hthin_eq : dat.thinCoinOf (dat.joinLO lay (combine S x y)) v kFin r₀ = y idxThin := by
            change combine S x y idxThin.1 = y idxThin
            simp [combine, idxThin.2]
          rwa [hthin_eq] at htc
        · intro u hu
          have hadj : dat.G₀.Adj v u := (Finset.mem_filter.1 hu).2.1
          have hlu := hlive_const y u
          have := h1 u hadj
          rwa [show dat.liveSetGen (fun _ => true) (dat.joinLO lay (combine S x y)) k u = liveAt u from hlu] at this
      · rintro ⟨hth, hnb⟩
        refine ⟨hcv, ?_, ?_⟩
        · intro u huv
          rw [show dat.liveSetGen (fun _ => true) (dat.joinLO lay (combine S x y)) k u = liveAt u from hlive_const y u]
          by_cases hcond : (lay u).2.1 = k ∧ c ∈ liveAt u
          · exact hnb u (Finset.mem_filter.2 ⟨Finset.mem_univ _, huv, hcond.1, hcond.2⟩)
          · intro hp
            have hmem := dat.propFromLive_mem hp
            exact hcond ⟨hmem.2.1, hmem.2.2.1⟩
        · intro r hr
          have hr_eq : r = r₀ := ((lay v).1.1.orderEmbOfFin (lay v).1.2.2).injective (hr.trans hr₀.symm)
          subst hr_eq
          have hthin_eq : dat.thinCoinOf (dat.joinLO lay (combine S x y)) v kFin r = y idxThin := by
            change combine S x y idxThin.1 = y idxThin
            simp [combine, idxThin.2]
          rwa [hthin_eq]
    rw [hset_eq]
    -- Factor EvThin and ⋂ u ∈ nb, EvNb u via pairwise-disjoint singleton supports!
    let νRest := fun idx : {idx : dat.OnlineCoord // idx ∉ S} => dat.onlineCoordDist idx.1
    let suppNb : dat.V → Finset {idx : dat.OnlineCoord // idx ∉ S} := fun u =>
      if h : (lay u).2.1 = k then {⟨.inl u, by simp [S, pastCoords, h]⟩} else ∅
    have hdep_thin : EventDependsOn EvThin {idxThin} := fun y₁ y₂ hy => by
      have h1 := hy idxThin (Finset.mem_singleton_self _)
      simp [EvThin, h1]
    have hdep_nb : ∀ u ∈ nb, EventDependsOn (EvNb u) (suppNb u) := by
      intro u hu y₁ y₂ hy
      have htu : (lay u).2.1 = k := (Finset.mem_filter.1 hu).2.2.1
      have hmem_s : (⟨.inl u, by simp [S, pastCoords, htu]⟩ : {idx // idx ∉ S}) ∈ suppNb u := by
        simp [suppNb, htu]
      have hu_eq : y₁ ⟨.inl u, by simp [S, pastCoords, htu]⟩ =
          y₂ ⟨.inl u, by simp [S, pastCoords, htu]⟩ := hy _ hmem_s
      have hcomb_eq : combine S x y₁ (.inl u) = combine S x y₂ (.inl u) := by
        have hnotS : (.inl u : dat.OnlineCoord) ∉ S := by simp [S, pastCoords, htu]
        simp [combine, hnotS, hu_eq]
      have hp_eq := dat.propFromLive_joinLO_dependsOn lay kFin u (liveAt u)
        (combine S x y₁) (combine S x y₂) (fun c hc => by rw [Finset.mem_singleton.1 hc]; exact hcomb_eq)
      simp [EvNb, hp_eq]
    have hdisj_thin : Disjoint ({idxThin} : Finset _) (nb.biUnion suppNb) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_biUnion]
      rintro ⟨u, hu, hmem⟩
      have htu : (lay u).2.1 = k := (Finset.mem_filter.1 hu).2.2.1
      simp only [suppNb, dite_eq_left, htu, Finset.mem_singleton] at hmem
      have hval := congrArg Subtype.val hmem
      simp [idxThin] at hval
    have hpair_nb : (nb : Set dat.V).PairwiseDisjoint suppNb := by
      intro u₁ hu₁ u₂ hu₂ hne
      have h1 : (lay u₁).2.1 = k := (Finset.mem_filter.1 hu₁).2.2.1
      have h2 : (lay u₂).2.1 = k := (Finset.mem_filter.1 hu₂).2.2.1
      change Disjoint (suppNb u₁) (suppNb u₂)
      simp only [suppNb, h1, h2, dite_true, Finset.disjoint_singleton]
      intro heq
      have hval := congrArg Subtype.val heq
      injection hval with hval'
      exact hne hval'
    have hdep_inter := eventDependsOn_biInter nb EvNb suppNb hdep_nb
    rw [prodDist_probOf_inter_eq_mul_of_disjoint νRest hdep_thin hdep_inter hdisj_thin,
      prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint νRest nb EvNb suppNb hdep_nb hpair_nb]
    have hprob_thin : (prodDist νRest).probOf EvThin = nibbleS p q k / P := by
      let E : Set (dat.OnlineVal idxThin.1) :=
        thresholdEvent (nibbleThinThresholds p q D) (min 1 (nibbleS p q k / P))
      have hEq : EvThin = {y | y idxThin ∈ E} := rfl
      rw [hEq, prodDist_probOf_coord νRest idxThin]
      change (thresholdDist (nibbleThinThresholds p q D)).probOf
          (thresholdEvent (nibbleThinThresholds p q D) (min 1 (nibbleS p q k / P))) = _
      rw [thresholdDist_probOf hthr_mem (le_min zero_le_one (div_nonneg hS_nn hP_pos.le)) (min_le_left _ _),
        hmin_eq]
    have hprob_nb : ∀ u ∈ nb, (prodDist νRest).probOf (EvNb u) =
        1 - 1 / max ((liveAt u).card : ℝ) (nibbleL p q k) := by
      intro u hu
      have htu : (lay u).2.1 = k := (Finset.mem_filter.1 hu).2.2.1
      have hcu : c ∈ liveAt u := (Finset.mem_filter.1 hu).2.2.2
      have hsub_u : liveAt u ⊆ (lay u).1.1 :=
        dat.liveSetGen_subset_menu _ (dat.joinLO lay (combine S x y₀)) k u
      let idxU : {idx : dat.OnlineCoord // idx ∉ S} := ⟨.inl u, by simp [S, pastCoords, htu]⟩
      have hEqU : EvNb u = {y | y idxU ∈
          {val | dat.propFromLive (fun _ => true)
            (dat.joinLO lay (insertCoord (.inl u) val (fun c' => onl₀ c'.1))) kFin u (liveAt u) ≠ some c}} := by
        ext y
        simp only [EvNb, Set.mem_ofPred_eq]
        have hp_eq := dat.propFromLive_joinLO_dependsOn lay kFin u (liveAt u)
          (combine S x y) (insertCoord (.inl u) (y idxU) (fun c' => onl₀ c'.1))
          (fun coord hc => by
            rw [Finset.mem_singleton.1 hc]
            simp [combine, idxU.2, insertCoord, idxU])
        dsimp only at hp_eq
        rw [hp_eq]
      rw [hEqU, prodDist_probOf_coord νRest idxU]
      change (dat.onlineCoordDist (.inl u)).probOf _ = _
      rw [show {val | dat.propFromLive (fun _ => true)
            (dat.joinLO lay (insertCoord (.inl u) val (fun c' => onl₀ c'.1))) kFin u (liveAt u) ≠ some c} =
          {val | dat.propFromLive (fun _ => true)
            (dat.joinLO lay (insertCoord (.inl u) val (fun c' => onl₀ c'.1))) kFin u (liveAt u) = some c}ᶜ
          by ext val; simp,
        FinDist.probOf_compl, dat.propFromLive_coord_prob_mem htu hsub_u hcu onl₀]
    rw [hprob_thin, Finset.prod_congr rfl hprob_nb, ← hP_eq]
    field_simp [hP_pos.ne']
  · have hprev_zero :
        (prodDist (fun idx : {idx // idx ∉ S} => dat.onlineCoordDist idx.1)).probOf
          {y | c ∈ dat.liveSet (dat.joinLO lay (combine S x y)) k v} = 0 := by
      have hEq : {y : (idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1 |
          c ∈ dat.liveSet (dat.joinLO lay (combine S x y)) k v} = ∅ := by
        ext y; simp [hlive_const y v, hcv]
      rw [hEq, FinDist.probOf_empty]
    have hnext_zero :
        (prodDist (fun idx : {idx // idx ∉ S} => dat.onlineCoordDist idx.1)).probOf
          {y | c ∈ dat.liveSet (dat.joinLO lay (combine S x y)) (k + 1) v} = 0 := by
      have hEq : {y : (idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1 |
          c ∈ dat.liveSet (dat.joinLO lay (combine S x y)) (k + 1) v} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hmem
        have h1 := dat.liveSetGen_subset_succ (fun _ => true) (dat.joinLO lay (combine S x y)) k v hmem
        exact hcv (hlive_const y v ▸ h1)
      rw [hEq, FinDist.probOf_empty]
    rw [hprev_zero, hnext_zero, mul_zero]

/-- One-step conditional joint survival of two distinct colors `c₁ ≠ c₂` under `GoodLayoutAt lay v`:
`Pr(c₁, c₂ ∈ liveSet (k + 1) v | lay) ≤ s_k^2 * Pr(c₁, c₂ ∈ liveSet k v | lay)`. -/
theorem liveSet_step_prob_two {lay : dat.Layout} {v : dat.V} (hgood : dat.GoodLayoutAt lay v)
    {k : ℕ} (hkJ : k < nibbleJ p) (hkt : k < (lay v).2.1)
    {c₁ c₂ : dat.Q} (hc₁ : c₁ ∈ (lay v).1.1) (hc₂ : c₂ ∈ (lay v).1.1) (hne : c₁ ≠ c₂) :
    dat.onlineFlatDist.probOf
        {onl | c₁ ∈ dat.liveSet (dat.joinLO lay onl) (k + 1) v ∧
               c₂ ∈ dat.liveSet (dat.joinLO lay onl) (k + 1) v} ≤
      (nibbleS p q k) ^ 2 * dat.onlineFlatDist.probOf
        {onl | c₁ ∈ dat.liveSet (dat.joinLO lay onl) k v ∧
               c₂ ∈ dat.liveSet (dat.joinLO lay onl) k v} := by
  classical
  let S := dat.pastCoords lay k
  let kFin : Fin (nibbleJ p) := ⟨k, hkJ⟩
  let onl₀ : ∀ idx : dat.OnlineCoord, dat.OnlineVal idx :=
    fun idx => Classical.choice (FinDist.nonempty (dat.onlineCoordDist idx))
  let y₀ : (idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1 := fun idx => onl₀ idx.1
  let emb := (lay v).1.1.orderEmbOfFin (lay v).1.2.2
  have hrange := Finset.range_orderEmbOfFin (lay v).1.1 (lay v).1.2.2
  obtain ⟨r₁, hr₁⟩ : ∃ r₁, emb r₁ = c₁ := by
    have : c₁ ∈ Set.range emb := by rw [show Set.range emb = _ from hrange]; exact Finset.mem_coe.2 hc₁
    exact this
  obtain ⟨r₂, hr₂⟩ : ∃ r₂, emb r₂ = c₂ := by
    have : c₂ ∈ Set.range emb := by rw [show Set.range emb = _ from hrange]; exact Finset.mem_coe.2 hc₂
    exact this
  have hr_ne : r₁ ≠ r₂ := fun h => hne (by rw [← hr₁, ← hr₂, h])
  rw [show dat.onlineFlatDist = prodDist dat.onlineCoordDist from rfl,
    prodDist_probOf_fubini (S := S), prodDist_probOf_fubini (S := S), Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_assoc, mul_comm ((nibbleS p q k) ^ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (FinDist.nonneg _ _)
  simp only [Set.mem_ofPred_eq]
  let liveAt : dat.V → Finset dat.Q := fun u =>
    dat.liveSet (dat.joinLO lay (combine S x y₀)) k u
  have hlive_const : ∀ y : (idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1, ∀ u : dat.V,
      dat.liveSet (dat.joinLO lay (combine S x y)) k u = liveAt u := fun y u =>
    dat.liveSet_dependsOn_pastCoords lay k u _ _ fun idx hidx => by
      have hidx' : idx ∈ S := hidx
      simp [combine, hidx']
  by_cases hboth : c₁ ∈ liveAt v ∧ c₂ ∈ liveAt v
  · have hprev_one :
        (prodDist (fun idx : {idx // idx ∉ S} => dat.onlineCoordDist idx.1)).probOf
          {y | c₁ ∈ dat.liveSet (dat.joinLO lay (combine S x y)) k v ∧
               c₂ ∈ dat.liveSet (dat.joinLO lay (combine S x y)) k v} = 1 := by
      have hEq : {y : (idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1 |
          c₁ ∈ dat.liveSet (dat.joinLO lay (combine S x y)) k v ∧
          c₂ ∈ dat.liveSet (dat.joinLO lay (combine S x y)) k v} = Set.univ := by
        ext y; simp [hlive_const y v, hboth.1, hboth.2]
      rw [hEq, FinDist.probOf_univ]
    rw [hprev_one, mul_one]
    let nbAll : Finset dat.V := Finset.univ.filter fun u : dat.V =>
      dat.G₀.Adj v u ∧ (lay u).2.1 = k
    let P₁ : ℝ := dat.escapeProbFromLive (fun _ => true) (dat.joinLO lay (combine S x y₀)) kFin liveAt v c₁
    let P₂ : ℝ := dat.escapeProbFromLive (fun _ => true) (dat.joinLO lay (combine S x y₀)) kFin liveAt v c₂
    have hP₁_ge : nibbleS p q k ≤ P₁ := dat.escapeProb_ge_nibbleS hgood (combine S x y₀) (i := kFin) hc₁
    have hP₂_ge : nibbleS p q k ≤ P₂ := dat.escapeProb_ge_nibbleS hgood (combine S x y₀) (i := kFin) hc₂
    have hP₁_pos : 0 < P₁ := dat.escapeProb_pos lay (combine S x y₀) kFin v c₁
    have hP₂_pos : 0 < P₂ := dat.escapeProb_pos lay (combine S x y₀) kFin v c₂
    have hS_nn : 0 ≤ nibbleS p q k := (nibbleL_lower_and_bounds dat.hlargeQ k hkJ.le).2.2.2.2.1.le
    have hthr_mem : ∀ {c : dat.Q},
        min 1 (nibbleS p q k / dat.escapeProbFromLive (fun _ => true)
          (dat.joinLO lay (combine S x y₀)) kFin liveAt v c) ∈ nibbleThinThresholds p q D := by
      intro c
      unfold escapeProbFromLive
      refine thinThreshold_mem hkJ ?_ fun u _ =>
        dat.liveSetGen_card_le_h (fun _ => true) (dat.joinLO lay (combine S x y₀)) k u
      have hsub : (Finset.univ.filter fun u : dat.V =>
          true = true ∧ dat.G₀.Adj v u ∧
            (dat.timeOf (dat.joinLO lay (combine S x y₀)) u).1 = k ∧ c ∈ liveAt u) ⊆
          Finset.univ.filter fun u : dat.V => dat.G₀.Adj v u := by
        intro u hu; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hu).2.2.1⟩
      exact (Finset.card_le_card hsub).trans (dat.hdeg v)
    let idxT₁ : {idx : dat.OnlineCoord // idx ∉ S} := ⟨.inr (v, kFin, r₁), by simp [S, pastCoords, kFin]⟩
    let idxT₂ : {idx : dat.OnlineCoord // idx ∉ S} := ⟨.inr (v, kFin, r₂), by simp [S, pastCoords, kFin]⟩
    let EvT₁ : Set ((idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1) :=
      {y | y idxT₁ ∈ thresholdEvent (nibbleThinThresholds p q D) (min 1 (nibbleS p q k / P₁))}
    let EvT₂ : Set ((idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1) :=
      {y | y idxT₂ ∈ thresholdEvent (nibbleThinThresholds p q D) (min 1 (nibbleS p q k / P₂))}
    let EvNb : dat.V → Set ((idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1) := fun u =>
      {y | dat.propFromLive (fun _ => true) (dat.joinLO lay (combine S x y)) kFin u (liveAt u) ≠ some c₁ ∧
           dat.propFromLive (fun _ => true) (dat.joinLO lay (combine S x y)) kFin u (liveAt u) ≠ some c₂}
    have hsub_ev :
        {y : (idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1 |
          c₁ ∈ dat.liveSet (dat.joinLO lay (combine S x y)) (k + 1) v ∧
          c₂ ∈ dat.liveSet (dat.joinLO lay (combine S x y)) (k + 1) v} ⊆
        (EvT₁ ∩ EvT₂) ∩ ⋂ u ∈ nbAll, EvNb u := by
      intro y ⟨hm1, hm2⟩
      unfold liveSet at hm1 hm2
      rw [dat.liveSetGen_succ] at hm1 hm2
      simp only [dite_eq_left, hkJ, timeOf, joinLO, hkt, true_and, ite_true, Finset.mem_filter] at hm1 hm2
      have hesc_y : ∀ c,
          dat.escapeProbFromLive (fun _ => true) (dat.joinLO lay (combine S x y)) ⟨k, hkJ⟩
            (dat.liveSetGen (fun _ => true) (dat.joinLO lay (combine S x y)) k) v c =
          dat.escapeProbFromLive (fun _ => true) (dat.joinLO lay (combine S x y₀)) kFin liveAt v c := by
        intro c; unfold escapeProbFromLive
        have hl : ∀ u, dat.liveSetGen (fun _ => true) (dat.joinLO lay (combine S x y)) k u = liveAt u :=
          hlive_const y
        simp only [hl, timeOf, joinLO, kFin]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have h1 := hm1.2.2 r₁ hr₁
        rw [hesc_y c₁] at h1
        have hteq : dat.thinCoinOf (dat.joinLO lay (combine S x y)) v kFin r₁ = y idxT₁ := by
          change combine S x y idxT₁.1 = y idxT₁
          simp [combine, idxT₁.2]
        rwa [hteq] at h1
      · have h2 := hm2.2.2 r₂ hr₂
        rw [hesc_y c₂] at h2
        have hteq : dat.thinCoinOf (dat.joinLO lay (combine S x y)) v kFin r₂ = y idxT₂ := by
          change combine S x y idxT₂.1 = y idxT₂
          simp [combine, idxT₂.2]
        rwa [hteq] at h2
      · simp only [Set.mem_iInter, EvNb, Set.mem_ofPred_eq]
        intro u hu
        have hadj : dat.G₀.Adj v u := (Finset.mem_filter.1 hu).2.1
        have hlu' : dat.liveSetGen (fun _ => true) (dat.joinLO lay (combine S x y)) k u = liveAt u :=
          hlive_const y u
        exact ⟨by rw [← hlu']; exact hm1.2.1 u hadj, by rw [← hlu']; exact hm2.2.1 u hadj⟩
    let νRest := fun idx : {idx : dat.OnlineCoord // idx ∉ S} => dat.onlineCoordDist idx.1
    let suppNb : dat.V → Finset {idx : dat.OnlineCoord // idx ∉ S} := fun u =>
      if h : (lay u).2.1 = k then {⟨.inl u, by simp [S, pastCoords, h]⟩} else ∅
    have hdep1 : EventDependsOn EvT₁ {idxT₁} := fun y₁ y₂ hy => by
      simp [EvT₁, hy idxT₁ (Finset.mem_singleton_self _)]
    have hdep2 : EventDependsOn EvT₂ {idxT₂} := fun y₁ y₂ hy => by
      simp [EvT₂, hy idxT₂ (Finset.mem_singleton_self _)]
    have hdisj12 : Disjoint ({idxT₁} : Finset _) {idxT₂} := by
      rw [Finset.disjoint_singleton]
      intro heq
      have hv := congrArg Subtype.val heq
      simp only [idxT₁, idxT₂, Sum.inr.injEq, Prod.mk.injEq] at hv
      exact hr_ne hv.2.2
    have hdep_nb : ∀ u ∈ nbAll, EventDependsOn (EvNb u) (suppNb u) := by
      intro u hu y₁ y₂ hy
      have htu : (lay u).2.1 = k := (Finset.mem_filter.1 hu).2.2
      have hmem_s : (⟨.inl u, by simp [S, pastCoords, htu]⟩ : {idx // idx ∉ S}) ∈ suppNb u := by
        simp [suppNb, htu]
      have hcomb_eq : combine S x y₁ (.inl u) = combine S x y₂ (.inl u) := by
        have hnotS : (.inl u : dat.OnlineCoord) ∉ S := by simp [S, pastCoords, htu]
        simp [combine, hnotS, hy _ hmem_s]
      have hp_eq := dat.propFromLive_joinLO_dependsOn lay kFin u (liveAt u)
        (combine S x y₁) (combine S x y₂) (fun c hc => by rw [Finset.mem_singleton.1 hc]; exact hcomb_eq)
      simp [EvNb, hp_eq]
    have hdisj_T_nb : Disjoint ({idxT₁} ∪ {idxT₂} : Finset _) (nbAll.biUnion suppNb) := by
      rw [Finset.disjoint_union_left]
      constructor <;> (
        rw [Finset.disjoint_singleton_left, Finset.mem_biUnion]
        rintro ⟨u, hu, hmem⟩
        have htu : (lay u).2.1 = k := (Finset.mem_filter.1 hu).2.2
        simp only [suppNb, dite_eq_left, htu, Finset.mem_singleton] at hmem
        have hv := congrArg Subtype.val hmem
        simp [idxT₁, idxT₂] at hv)
    have hpair_nb : (nbAll : Set dat.V).PairwiseDisjoint suppNb := by
      intro u₁ hu₁ u₂ hu₂ hne_u
      have h1 : (lay u₁).2.1 = k := (Finset.mem_filter.1 hu₁).2.2
      have h2 : (lay u₂).2.1 = k := (Finset.mem_filter.1 hu₂).2.2
      change Disjoint (suppNb u₁) (suppNb u₂)
      simp only [suppNb, h1, h2, dite_true, Finset.disjoint_singleton]
      intro heq
      have hv := congrArg Subtype.val heq
      injection hv with hv'
      exact hne_u hv'
    have hmono := (prodDist νRest).probOf_mono hsub_ev
    rw [prodDist_probOf_inter_eq_mul_of_disjoint νRest
        (eventDependsOn_inter hdep1 hdep2)
        (eventDependsOn_biInter nbAll EvNb suppNb hdep_nb) hdisj_T_nb,
      prodDist_probOf_inter_eq_mul_of_disjoint νRest hdep1 hdep2 hdisj12,
      prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint νRest nbAll EvNb suppNb hdep_nb hpair_nb] at hmono
    have hT₁_eq : (prodDist νRest).probOf EvT₁ = nibbleS p q k / P₁ := by
      let E₁ : Set (dat.OnlineVal idxT₁.1) :=
        thresholdEvent (nibbleThinThresholds p q D) (min 1 (nibbleS p q k / P₁))
      have hEq : EvT₁ = {y | y idxT₁ ∈ E₁} := rfl
      rw [hEq, prodDist_probOf_coord νRest idxT₁]
      change (thresholdDist _).probOf (thresholdEvent _ _) = _
      rw [thresholdDist_probOf hthr_mem (le_min zero_le_one (div_nonneg hS_nn hP₁_pos.le)) (min_le_left _ _),
        min_eq_right ((div_le_one hP₁_pos).2 hP₁_ge)]
    have hT₂_eq : (prodDist νRest).probOf EvT₂ = nibbleS p q k / P₂ := by
      let E₂ : Set (dat.OnlineVal idxT₂.1) :=
        thresholdEvent (nibbleThinThresholds p q D) (min 1 (nibbleS p q k / P₂))
      have hEq : EvT₂ = {y | y idxT₂ ∈ E₂} := rfl
      rw [hEq, prodDist_probOf_coord νRest idxT₂]
      change (thresholdDist _).probOf (thresholdEvent _ _) = _
      rw [thresholdDist_probOf hthr_mem (le_min zero_le_one (div_nonneg hS_nn hP₂_pos.le)) (min_le_left _ _),
        min_eq_right ((div_le_one hP₂_pos).2 hP₂_ge)]
    have hnb_le : ∀ u ∈ nbAll, (prodDist νRest).probOf (EvNb u) ≤
        (if c₁ ∈ liveAt u then 1 - 1 / max ((liveAt u).card : ℝ) (nibbleL p q k) else 1) *
        (if c₂ ∈ liveAt u then 1 - 1 / max ((liveAt u).card : ℝ) (nibbleL p q k) else 1) := by
      intro u hu
      have htu : (lay u).2.1 = k := (Finset.mem_filter.1 hu).2.2
      have hsub_u : liveAt u ⊆ (lay u).1.1 :=
        dat.liveSetGen_subset_menu _ (dat.joinLO lay (combine S x y₀)) k u
      let idxU : {idx : dat.OnlineCoord // idx ∉ S} := ⟨.inl u, by simp [S, pastCoords, htu]⟩
      let fu : dat.OnlineVal (.inl u) → Option dat.Q := fun val =>
        dat.propFromLive (fun _ => true)
          (dat.joinLO lay (insertCoord (.inl u) val (fun c' => onl₀ c'.1))) kFin u (liveAt u)
      have hEqU : EvNb u = {y | y idxU ∈ {val | fu val ≠ some c₁ ∧ fu val ≠ some c₂}} := by
        ext y
        simp only [EvNb, Set.mem_ofPred_eq, fu]
        have hp_eq := dat.propFromLive_joinLO_dependsOn lay kFin u (liveAt u)
          (combine S x y) (insertCoord (.inl u) (y idxU) (fun c' => onl₀ c'.1))
          (fun coord hc => by rw [Finset.mem_singleton.1 hc]; simp [combine, idxU.2, insertCoord, idxU])
        dsimp only at hp_eq
        rw [hp_eq]
      rw [hEqU, prodDist_probOf_coord νRest idxU]
      have hle2 := dat.propFromLive_coord_avoid_two_le (lay := lay) (i := kFin) (u := u) (liveU := liveAt u) hne onl₀
      have hfactor : ∀ c : dat.Q,
          (dat.onlineCoordDist (.inl u)).probOf {val | fu val ≠ some c} =
            if c ∈ liveAt u then 1 - 1 / max ((liveAt u).card : ℝ) (nibbleL p q k) else 1 := by
        intro c
        rw [show {val | fu val ≠ some c} = {val | fu val = some c}ᶜ by ext val; simp,
          FinDist.probOf_compl]
        by_cases hcu : c ∈ liveAt u
        · simp only [hcu, ite_true]
          rw [dat.propFromLive_coord_prob_mem htu hsub_u hcu onl₀]
        · simp only [hcu, ite_false]
          have hempty : {val | fu val = some c} = ∅ := by
            ext val; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            intro hf; exact hcu (dat.propFromLive_mem hf).2.2.1
          rw [hempty, FinDist.probOf_empty, sub_zero]
      change (dat.onlineCoordDist (.inl u)).probOf {val | fu val ≠ some c₁ ∧ fu val ≠ some c₂} ≤ _
      dsimp only at hle2
      change (dat.onlineCoordDist (.inl u)).probOf {val | fu val ≠ some c₁ ∧ fu val ≠ some c₂} ≤
          (dat.onlineCoordDist (.inl u)).probOf {val | fu val ≠ some c₁} *
          (dat.onlineCoordDist (.inl u)).probOf {val | fu val ≠ some c₂} at hle2
      rw [hfactor c₁, hfactor c₂] at hle2
      exact hle2
    have hprod_le : ∏ u ∈ nbAll, (prodDist νRest).probOf (EvNb u) ≤ P₁ * P₂ := by
      calc
        ∏ u ∈ nbAll, (prodDist νRest).probOf (EvNb u)
            ≤ ∏ u ∈ nbAll,
                ((if c₁ ∈ liveAt u then 1 - 1 / max ((liveAt u).card : ℝ) (nibbleL p q k) else 1) *
                 (if c₂ ∈ liveAt u then 1 - 1 / max ((liveAt u).card : ℝ) (nibbleL p q k) else 1)) :=
          Finset.prod_le_prod₀ (fun u _ => (prodDist νRest).probOf_nonneg _) hnb_le
        _ = (∏ u ∈ nbAll, if c₁ ∈ liveAt u then 1 - 1 / max ((liveAt u).card : ℝ) (nibbleL p q k) else 1) *
            (∏ u ∈ nbAll, if c₂ ∈ liveAt u then 1 - 1 / max ((liveAt u).card : ℝ) (nibbleL p q k) else 1) :=
          Finset.prod_mul_distrib
        _ = P₁ * P₂ := by
          have hP_rw : ∀ c : dat.Q,
              (∏ u ∈ nbAll, if c ∈ liveAt u then 1 - 1 / max ((liveAt u).card : ℝ) (nibbleL p q k) else 1) =
              dat.escapeProbFromLive (fun _ => true) (dat.joinLO lay (combine S x y₀)) kFin liveAt v c := by
            intro c
            rw [← Finset.prod_filter]
            unfold escapeProbFromLive
            refine Finset.prod_congr ?_ (fun _ _ => rfl)
            ext u; simp [nbAll, timeOf, joinLO, kFin, and_assoc]
          rw [hP_rw c₁, hP_rw c₂]
    calc
      (prodDist νRest).probOf
          {y | c₁ ∈ dat.liveSet (dat.joinLO lay (combine S x y)) (k + 1) v ∧
               c₂ ∈ dat.liveSet (dat.joinLO lay (combine S x y)) (k + 1) v}
          ≤ ((nibbleS p q k / P₁) * (nibbleS p q k / P₂)) * (∏ u ∈ nbAll, (prodDist νRest).probOf (EvNb u)) := by
        rwa [hT₁_eq, hT₂_eq] at hmono
      _ ≤ ((nibbleS p q k / P₁) * (nibbleS p q k / P₂)) * (P₁ * P₂) :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = (nibbleS p q k) ^ 2 := by field_simp [hP₁_pos.ne', hP₂_pos.ne']
  · have hnext_zero :
        (prodDist (fun idx : {idx // idx ∉ S} => dat.onlineCoordDist idx.1)).probOf
          {y | c₁ ∈ dat.liveSet (dat.joinLO lay (combine S x y)) (k + 1) v ∧
               c₂ ∈ dat.liveSet (dat.joinLO lay (combine S x y)) (k + 1) v} = 0 := by
      have hEq : {y : (idx : {idx // idx ∉ S}) → dat.OnlineVal idx.1 |
          c₁ ∈ dat.liveSet (dat.joinLO lay (combine S x y)) (k + 1) v ∧
          c₂ ∈ dat.liveSet (dat.joinLO lay (combine S x y)) (k + 1) v} = ∅ := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2⟩
        have h1' := dat.liveSetGen_subset_succ (fun _ => true) (dat.joinLO lay (combine S x y)) k v h1
        have h2' := dat.liveSetGen_subset_succ (fun _ => true) (dat.joinLO lay (combine S x y)) k v h2
        exact hboth ⟨hlive_const y v ▸ h1', hlive_const y v ▸ h2'⟩
      rw [hEq, FinDist.probOf_empty]
    rw [hnext_zero]
    exact mul_nonneg (sq_nonneg _) (FinDist.probOf_nonneg _ _)

/-- Exact marginal survival probability of `c ∈ menu v` at step `k ≤ min (time v) J`: `l_k / h`. -/
theorem liveSet_prob_one {lay : dat.Layout} {v : dat.V} (hgood : dat.GoodLayoutAt lay v)
    {k : ℕ} (hkJ : k ≤ nibbleJ p) (hkt : k ≤ (lay v).2.1) {c : dat.Q} (hc : c ∈ (lay v).1.1) :
    dat.onlineFlatDist.probOf {onl | c ∈ dat.liveSet (dat.joinLO lay onl) k v} =
      nibbleL p q k / (nibbleH q : ℝ) := by
  have hh_pos : (0 : ℝ) < (nibbleH q : ℝ) := Nat.cast_pos.2 (nibbleH_pos_of_large dat.hlargeQ)
  induction k with
  | zero =>
    rw [nibbleL_zero, div_self hh_pos.ne']
    have hEq : {onl : ∀ idx : dat.OnlineCoord, dat.OnlineVal idx |
        c ∈ dat.liveSet (dat.joinLO lay onl) 0 v} = Set.univ := by
      ext onl; simp [liveSet, liveSetGen_zero, menuOf, joinLO, hc]
    rw [hEq, FinDist.probOf_univ]
  | succ m ih =>
    rw [dat.liveSet_step_prob_one hgood hkJ hkt hc, ih (Nat.le_of_succ_le hkJ) (Nat.le_of_succ_le hkt),
      nibbleL_succ, mul_div_assoc]

/-- Pairwise survival bound for `c₁ ≠ c₂ ∈ menu v` at step `k ≤ min (time v) J`: `≤ (l_k / h)²`. -/
theorem liveSet_prob_two {lay : dat.Layout} {v : dat.V} (hgood : dat.GoodLayoutAt lay v)
    {k : ℕ} (hkJ : k ≤ nibbleJ p) (hkt : k ≤ (lay v).2.1)
    {c₁ c₂ : dat.Q} (hc₁ : c₁ ∈ (lay v).1.1) (hc₂ : c₂ ∈ (lay v).1.1) (hne : c₁ ≠ c₂) :
    dat.onlineFlatDist.probOf
        {onl | c₁ ∈ dat.liveSet (dat.joinLO lay onl) k v ∧
               c₂ ∈ dat.liveSet (dat.joinLO lay onl) k v} ≤
      (nibbleL p q k / (nibbleH q : ℝ)) ^ 2 := by
  have hh_pos : (0 : ℝ) < (nibbleH q : ℝ) := Nat.cast_pos.2 (nibbleH_pos_of_large dat.hlargeQ)
  induction k with
  | zero =>
    rw [nibbleL_zero, div_self hh_pos.ne', one_pow]
    exact FinDist.probOf_le_one _ _
  | succ m ih =>
    have hstep := dat.liveSet_step_prob_two hgood hkJ hkt hc₁ hc₂ hne
    have hih := ih (Nat.le_of_succ_le hkJ) (Nat.le_of_succ_le hkt)
    calc
      dat.onlineFlatDist.probOf
          {onl | c₁ ∈ dat.liveSet (dat.joinLO lay onl) (m + 1) v ∧
                 c₂ ∈ dat.liveSet (dat.joinLO lay onl) (m + 1) v}
          ≤ (nibbleS p q m) ^ 2 * (nibbleL p q m / (nibbleH q : ℝ)) ^ 2 :=
        hstep.trans (mul_le_mul_of_nonneg_left hih (sq_nonneg _))
      _ = (nibbleL p q (m + 1) / (nibbleH q : ℝ)) ^ 2 := by
        rw [nibbleL_succ]; ring

/-- Mean and variance of `X = |liveSet k v|` under `GoodLayoutAt lay v`:
`E[X] = l_k` and `E[(X - l_k)^2] ≤ l_k ≤ h`. -/
theorem liveSet_mean_and_var {lay : dat.Layout} {v : dat.V} (hgood : dat.GoodLayoutAt lay v)
    {k : ℕ} (hkJ : k ≤ nibbleJ p) (hkt : k ≤ (lay v).2.1) :
    dat.onlineFlatDist.expect (fun onl => ((dat.liveSet (dat.joinLO lay onl) k v).card : ℝ)) =
      nibbleL p q k ∧
    dat.onlineFlatDist.expect (fun onl =>
      (((dat.liveSet (dat.joinLO lay onl) k v).card : ℝ) - nibbleL p q k) ^ 2) ≤
      (nibbleH q : ℝ) := by
  classical
  let M : Finset dat.Q := (lay v).1.1
  have hMcard : M.card = nibbleH q := (lay v).1.2.2
  have hh_pos : (0 : ℝ) < (nibbleH q : ℝ) := Nat.cast_pos.2 (nibbleH_pos_of_large dat.hlargeQ)
  let indC : dat.Q → (∀ idx : dat.OnlineCoord, dat.OnlineVal idx) → ℝ := fun c onl =>
    FinDist.ind {onl' | c ∈ dat.liveSet (dat.joinLO lay onl') k v} onl
  have hX_eq : ∀ onl, ((dat.liveSet (dat.joinLO lay onl) k v).card : ℝ) = ∑ c ∈ M, indC c onl := by
    intro onl
    have hsub : dat.liveSet (dat.joinLO lay onl) k v ⊆ M :=
      dat.liveSetGen_subset_menu _ (dat.joinLO lay onl) k v
    have hfilt : M.filter (fun c => c ∈ dat.liveSet (dat.joinLO lay onl) k v) =
        dat.liveSet (dat.joinLO lay onl) k v := by
      ext c; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    rw [← hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : c ∈ dat.liveSet (dat.joinLO lay onl) k v <;> simp [indC, FinDist.ind, h]
  have hmean :
      dat.onlineFlatDist.expect (fun onl => ((dat.liveSet (dat.joinLO lay onl) k v).card : ℝ)) =
        nibbleL p q k := by
    calc
      dat.onlineFlatDist.expect (fun onl => ((dat.liveSet (dat.joinLO lay onl) k v).card : ℝ))
          = dat.onlineFlatDist.expect (fun onl => ∑ c ∈ M, indC c onl) := by
        simp_rw [hX_eq]
      _ = ∑ c ∈ M, dat.onlineFlatDist.expect (indC c) := dat.onlineFlatDist.expect_sum M indC
      _ = ∑ c ∈ M, dat.onlineFlatDist.probOf {onl | c ∈ dat.liveSet (dat.joinLO lay onl) k v} := by
        refine Finset.sum_congr rfl fun c _ => FinDist.expect_ind _ _
      _ = ∑ _c ∈ M, (nibbleL p q k / (nibbleH q : ℝ)) :=
        Finset.sum_congr rfl fun c hc => dat.liveSet_prob_one hgood hkJ hkt hc
      _ = (M.card : ℝ) * (nibbleL p q k / (nibbleH q : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = nibbleL p q k := by rw [hMcard]; field_simp [hh_pos.ne']
  have hsq :
      dat.onlineFlatDist.expect (fun onl => ((dat.liveSet (dat.joinLO lay onl) k v).card : ℝ) ^ 2) ≤
        nibbleL p q k + (nibbleL p q k) ^ 2 := by
    have hsq_exp : ∀ onl, ((dat.liveSet (dat.joinLO lay onl) k v).card : ℝ) ^ 2 =
        ∑ c₁ ∈ M, ∑ c₂ ∈ M, indC c₁ onl * indC c₂ onl := by
      intro onl
      rw [hX_eq onl, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c₁ _ => Finset.mul_sum _ _ _
    simp_rw [hsq_exp]
    rw [dat.onlineFlatDist.expect_sum]
    have hinner : ∀ c₁ ∈ M,
        dat.onlineFlatDist.expect (fun onl => ∑ c₂ ∈ M, indC c₁ onl * indC c₂ onl) ≤
          nibbleL p q k / (nibbleH q : ℝ) +
          (M.card : ℝ) * (nibbleL p q k / (nibbleH q : ℝ)) ^ 2 := by
      intro c₁ hc₁
      rw [dat.onlineFlatDist.expect_sum]
      calc
        ∑ c₂ ∈ M, dat.onlineFlatDist.expect (fun onl => indC c₁ onl * indC c₂ onl)
            ≤ ∑ c₂ ∈ M, (if c₂ = c₁ then nibbleL p q k / (nibbleH q : ℝ)
                else (nibbleL p q k / (nibbleH q : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun c₂ hc₂ => ?_
          have hind_mul : (fun onl => indC c₁ onl * indC c₂ onl) =
              FinDist.ind {onl | c₁ ∈ dat.liveSet (dat.joinLO lay onl) k v ∧
                c₂ ∈ dat.liveSet (dat.joinLO lay onl) k v} := by
            ext onl; exact (FinDist.ind_inter _ _ onl).symm
          rw [hind_mul, FinDist.expect_ind]
          by_cases heq : c₂ = c₁
          · subst heq
            simp only [ite_true]
            rw [show {onl | c₂ ∈ dat.liveSet (dat.joinLO lay onl) k v ∧
                c₂ ∈ dat.liveSet (dat.joinLO lay onl) k v} =
              {onl | c₂ ∈ dat.liveSet (dat.joinLO lay onl) k v} by ext onl; simp,
              dat.liveSet_prob_one hgood hkJ hkt hc₂]
          · simp only [heq, ite_false]
            exact dat.liveSet_prob_two hgood hkJ hkt hc₁ hc₂ (Ne.symm heq)
        _ ≤ nibbleL p q k / (nibbleH q : ℝ) +
            ∑ _c₂ ∈ M, (nibbleL p q k / (nibbleH q : ℝ)) ^ 2 := by
          rw [← Finset.add_sum_erase M _ hc₁]
          simp only [ite_true]
          have hrest :
              ∑ c₂ ∈ M.erase c₁, (if c₂ = c₁ then nibbleL p q k / (nibbleH q : ℝ)
                  else (nibbleL p q k / (nibbleH q : ℝ)) ^ 2) ≤
              ∑ _c₂ ∈ M, (nibbleL p q k / (nibbleH q : ℝ)) ^ 2 := by
            calc
              ∑ c₂ ∈ M.erase c₁, (if c₂ = c₁ then nibbleL p q k / (nibbleH q : ℝ)
                  else (nibbleL p q k / (nibbleH q : ℝ)) ^ 2)
                  = ∑ _c₂ ∈ M.erase c₁, (nibbleL p q k / (nibbleH q : ℝ)) ^ 2 :=
                Finset.sum_congr rfl fun c₂ hc₂ => by simp [(Finset.mem_erase.1 hc₂).1]
              _ ≤ ∑ _c₂ ∈ M, (nibbleL p q k / (nibbleH q : ℝ)) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                  (fun _ _ _ => sq_nonneg _)
          linarith
        _ = nibbleL p q k / (nibbleH q : ℝ) +
            (M.card : ℝ) * (nibbleL p q k / (nibbleH q : ℝ)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
    calc
      ∑ c₁ ∈ M, dat.onlineFlatDist.expect (fun onl => ∑ c₂ ∈ M, indC c₁ onl * indC c₂ onl)
          ≤ ∑ _c₁ ∈ M, (nibbleL p q k / (nibbleH q : ℝ) +
              (M.card : ℝ) * (nibbleL p q k / (nibbleH q : ℝ)) ^ 2) :=
        Finset.sum_le_sum hinner
      _ = (M.card : ℝ) * (nibbleL p q k / (nibbleH q : ℝ) +
            (M.card : ℝ) * (nibbleL p q k / (nibbleH q : ℝ)) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = nibbleL p q k + (nibbleL p q k) ^ 2 := by
        rw [hMcard]; field_simp [hh_pos.ne']
  refine ⟨hmean, ?_⟩
  have hvar_id :
      dat.onlineFlatDist.expect (fun onl =>
        (((dat.liveSet (dat.joinLO lay onl) k v).card : ℝ) - nibbleL p q k) ^ 2) =
      dat.onlineFlatDist.expect (fun onl => ((dat.liveSet (dat.joinLO lay onl) k v).card : ℝ) ^ 2) -
        (nibbleL p q k) ^ 2 := by
    have hexp :
        (fun onl => (((dat.liveSet (dat.joinLO lay onl) k v).card : ℝ) - nibbleL p q k) ^ 2) =
        fun onl => ((dat.liveSet (dat.joinLO lay onl) k v).card : ℝ) ^ 2 -
          2 * nibbleL p q k * ((dat.liveSet (dat.joinLO lay onl) k v).card : ℝ) +
          (nibbleL p q k) ^ 2 := by
      ext onl; ring
    rw [hexp, dat.onlineFlatDist.expect_add, dat.onlineFlatDist.expect_sub,
      dat.onlineFlatDist.expect_const_mul, dat.onlineFlatDist.expect_const, hmean]
    ring
  rw [hvar_id]
  have hL_le := (nibbleL_lower_and_bounds dat.hlargeQ k hkJ).2.2.2.1
  linarith

/-! ### 5. Conditional Joint Proposal Bound (Unconditional in Layout!) -/

/-- For EVERY layout `lay`, every `S : Finset dat.V` with `∀ v ∈ S, (lay v).2.1 < J`,
and every color prescription `col : dat.V → dat.Q`:
`Pr_{onl}(∀ v ∈ S, propChoice (time v) v = some (col v)) ≤ ∏ v ∈ S, (1 / l_{time v})`. -/
theorem online_joint_prop_le (lay : dat.Layout) (S : Finset dat.V) (col : dat.V → dat.Q)
    (hS : ∀ v ∈ S, (lay v).2.1 < nibbleJ p) :
    dat.onlineFlatDist.probOf
        {onl | ∀ v ∈ S, ∀ hlt : (lay v).2.1 < nibbleJ p,
          dat.propChoice (dat.joinLO lay onl) ⟨(lay v).2.1, hlt⟩ v = some (col v)} ≤
      ∏ v ∈ S, (1 / nibbleL p q (lay v).2.1) := by
  classical
  have hind : ∀ k : ℕ, k ≤ nibbleJ p →
      let Sk := S.filter fun v => (lay v).2.1 < k
      dat.onlineFlatDist.probOf
          {onl | ∀ v ∈ Sk, ∀ hlt : (lay v).2.1 < nibbleJ p,
            dat.propChoice (dat.joinLO lay onl) ⟨(lay v).2.1, hlt⟩ v = some (col v)} ≤
        ∏ v ∈ Sk, (1 / nibbleL p q (lay v).2.1) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hempty : S.filter (fun v => (lay v).2.1 < 0) = ∅ := by ext v; simp
      dsimp only
      rw [hempty, Finset.prod_empty]
      exact FinDist.probOf_le_one _ _
    | succ m ih =>
      intro hmJ
      have hm_lt : m < nibbleJ p := hmJ
      let Sm := S.filter fun v => (lay v).2.1 < m
      let Seq := S.filter fun v => (lay v).2.1 = m
      let Sm1 := S.filter fun v => (lay v).2.1 < m + 1
      have hdisj_S : Disjoint Sm Seq := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have h1 := (Finset.mem_filter.1 hv1).2
        have h2 := (Finset.mem_filter.1 hv2).2
        omega
      have hunion_S : Sm ∪ Seq = Sm1 := by
        ext v; simp only [Sm, Seq, Sm1, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hv, h1⟩ | ⟨hv, h2⟩) <;> exact ⟨hv, by omega⟩
        · rintro ⟨hv, h⟩; by_cases hm : (lay v).2.1 = m
          · exact Or.inr ⟨hv, hm⟩
          · exact Or.inl ⟨hv, by omega⟩
      let P := dat.pastCoords lay m
      let mFin : Fin (nibbleJ p) := ⟨m, hm_lt⟩
      let onl₀ : ∀ idx : dat.OnlineCoord, dat.OnlineVal idx :=
        fun idx => Classical.choice (FinDist.nonempty (dat.onlineCoordDist idx))
      let y₀ : (idx : {idx // idx ∉ P}) → dat.OnlineVal idx.1 := fun idx => onl₀ idx.1
      let EvPast : Set (∀ idx : dat.OnlineCoord, dat.OnlineVal idx) :=
        {onl | ∀ v ∈ Sm, ∀ hlt : (lay v).2.1 < nibbleJ p,
          dat.propChoice (dat.joinLO lay onl) ⟨(lay v).2.1, hlt⟩ v = some (col v)}
      have hEvPast_dep : EventDependsOn EvPast P := by
        intro onl₁ onl₂ h
        simp only [EvPast, Set.mem_ofPred_eq]
        refine forall₂_congr fun v hv => forall_congr' fun hlt => ?_
        have hvm : (lay v).2.1 < m := (Finset.mem_filter.1 hv).2
        have hlv : dat.liveSet (dat.joinLO lay onl₁) (lay v).2.1 v =
            dat.liveSet (dat.joinLO lay onl₂) (lay v).2.1 v :=
          dat.liveSet_dependsOn_pastCoords lay (lay v).2.1 v onl₁ onl₂ fun c hc =>
            h c (dat.pastCoords_mono lay hvm.le hc)
        have hpu : dat.propFromLive (fun _ => true) (dat.joinLO lay onl₁) ⟨(lay v).2.1, hlt⟩ v
              (dat.liveSet (dat.joinLO lay onl₁) (lay v).2.1 v) =
            dat.propFromLive (fun _ => true) (dat.joinLO lay onl₂) ⟨(lay v).2.1, hlt⟩ v
              (dat.liveSet (dat.joinLO lay onl₂) (lay v).2.1 v) := by
          rw [hlv]
          refine dat.propFromLive_joinLO_dependsOn lay ⟨(lay v).2.1, hlt⟩ v _ onl₁ onl₂ fun c hc => ?_
          rw [Finset.mem_singleton.1 hc]
          exact h (.inl v) ((dat.mem_pastCoords_inl lay m v).2 hvm)
        change dat.propFromLive (fun _ => true) (dat.joinLO lay onl₁) ⟨(lay v).2.1, hlt⟩ v
              (dat.liveSet (dat.joinLO lay onl₁) (lay v).2.1 v) = some (col v) ↔
            dat.propFromLive (fun _ => true) (dat.joinLO lay onl₂) ⟨(lay v).2.1, hlt⟩ v
              (dat.liveSet (dat.joinLO lay onl₂) (lay v).2.1 v) = some (col v)
        rw [hpu]
      change dat.onlineFlatDist.probOf
          {onl | ∀ v ∈ Sm1, ∀ hlt : (lay v).2.1 < nibbleJ p,
            dat.propChoice (dat.joinLO lay onl) ⟨(lay v).2.1, hlt⟩ v = some (col v)} ≤
        ∏ v ∈ Sm1, (1 / nibbleL p q (lay v).2.1)
      rw [← hunion_S, Finset.prod_union hdisj_S]
      have hFub_step :
          dat.onlineFlatDist.probOf
              {onl | ∀ v ∈ Sm ∪ Seq, ∀ hlt : (lay v).2.1 < nibbleJ p,
                dat.propChoice (dat.joinLO lay onl) ⟨(lay v).2.1, hlt⟩ v = some (col v)} ≤
            dat.onlineFlatDist.probOf EvPast * ∏ v ∈ Seq, (1 / nibbleL p q (lay v).2.1) := by
        rw [show dat.onlineFlatDist = prodDist dat.onlineCoordDist from rfl,
          prodDist_probOf_fubini (S := P), prodDist_probOf_fubini (S := P), Finset.sum_mul]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (FinDist.nonneg _ _)
        let νRest := fun idx : {idx : dat.OnlineCoord // idx ∉ P} => dat.onlineCoordDist idx.1
        change (prodDist νRest).probOf
            {y | ∀ v ∈ Sm ∪ Seq, ∀ hlt : (lay v).2.1 < nibbleJ p,
              dat.propChoice (dat.joinLO lay (combine P x y)) ⟨(lay v).2.1, hlt⟩ v = some (col v)} ≤
          (prodDist νRest).probOf {y | combine P x y ∈ EvPast} *
            ∏ v ∈ Seq, (1 / nibbleL p q (lay v).2.1)
        by_cases hx : combine P x y₀ ∈ EvPast
        · have hx_all : ∀ y, combine P x y ∈ EvPast := fun y =>
            (hEvPast_dep (combine P x y₀) (combine P x y) fun c hc => by simp [combine, hc]).1 hx
          have hpast_one : (prodDist νRest).probOf {y | combine P x y ∈ EvPast} = 1 := by
            have hEq : {y : (idx : {idx // idx ∉ P}) → dat.OnlineVal idx.1 | combine P x y ∈ EvPast} = Set.univ := by
              ext y; simp [hx_all y]
            rw [hEq, FinDist.probOf_univ]
          rw [hpast_one, one_mul]
          let liveAt : dat.V → Finset dat.Q := fun u => dat.liveSet (dat.joinLO lay (combine P x y₀)) m u
          have hlive_const : ∀ y u, dat.liveSet (dat.joinLO lay (combine P x y)) m u = liveAt u :=
            fun y u => dat.liveSet_dependsOn_pastCoords lay m u _ _ fun c hc => by
              have hc' : c ∈ P := hc
              simp [combine, hc']
          let EvEq : dat.V → Set ((idx : {idx // idx ∉ P}) → dat.OnlineVal idx.1) := fun v =>
            {y | dat.propFromLive (fun _ => true) (dat.joinLO lay (combine P x y)) mFin v (liveAt v) = some (col v)}
          have hsub :
              {y : (idx : {idx // idx ∉ P}) → dat.OnlineVal idx.1 |
                ∀ v ∈ Sm ∪ Seq, ∀ hlt : (lay v).2.1 < nibbleJ p,
                  dat.propChoice (dat.joinLO lay (combine P x y)) ⟨(lay v).2.1, hlt⟩ v = some (col v)} ⊆
              ⋂ v ∈ Seq, EvEq v := by
            intro y hy
            simp only [Set.mem_iInter, EvEq, Set.mem_ofPred_eq]
            intro v hv
            have hvm : (lay v).2.1 = m := (Finset.mem_filter.1 hv).2
            have h := hy v (Finset.mem_union_right _ hv) (hvm ▸ hm_lt)
            have hfin : (⟨(lay v).2.1, hvm ▸ hm_lt⟩ : Fin (nibbleJ p)) = mFin := Fin.ext hvm
            rw [hfin] at h
            unfold propChoice propChoiceGen at h
            rwa [show dat.liveSetGen (fun _ => true) (dat.joinLO lay (combine P x y)) m v = liveAt v from hlive_const y v] at h
          let suppEq : dat.V → Finset {idx : dat.OnlineCoord // idx ∉ P} := fun v =>
            if h : (lay v).2.1 = m then {⟨.inl v, by simp [P, pastCoords, h]⟩} else ∅
          have hdep_eq : ∀ v ∈ Seq, EventDependsOn (EvEq v) (suppEq v) := by
            intro v hv y₁ y₂ hy
            have hvm : (lay v).2.1 = m := (Finset.mem_filter.1 hv).2
            have hmem_s : (⟨.inl v, by simp [P, pastCoords, hvm]⟩ : {idx // idx ∉ P}) ∈ suppEq v := by
              simp [suppEq, hvm]
            have hcomb_eq : combine P x y₁ (.inl v) = combine P x y₂ (.inl v) := by
              have hnotP : (.inl v : dat.OnlineCoord) ∉ P := by simp [P, pastCoords, hvm]
              simp [combine, hnotP, hy _ hmem_s]
            have hp_eq := dat.propFromLive_joinLO_dependsOn lay mFin v (liveAt v)
              (combine P x y₁) (combine P x y₂) (fun c hc => by rw [Finset.mem_singleton.1 hc]; exact hcomb_eq)
            simp [EvEq, hp_eq]
          have hpair_eq : (Seq : Set dat.V).PairwiseDisjoint suppEq := by
            intro v₁ hv₁ v₂ hv₂ hne_v
            have h1 : (lay v₁).2.1 = m := (Finset.mem_filter.1 hv₁).2
            have h2 : (lay v₂).2.1 = m := (Finset.mem_filter.1 hv₂).2
            change Disjoint (suppEq v₁) (suppEq v₂)
            simp only [suppEq, h1, h2, dite_true, Finset.disjoint_singleton]
            intro heq
            have hv := congrArg Subtype.val heq
            injection hv with hv'
            exact hne_v hv'
          calc
            (prodDist νRest).probOf
                {y | ∀ v ∈ Sm ∪ Seq, ∀ hlt : (lay v).2.1 < nibbleJ p,
                  dat.propChoice (dat.joinLO lay (combine P x y)) ⟨(lay v).2.1, hlt⟩ v = some (col v)}
                ≤ (prodDist νRest).probOf (⋂ v ∈ Seq, EvEq v) := (prodDist νRest).probOf_mono hsub
            _ = ∏ v ∈ Seq, (prodDist νRest).probOf (EvEq v) :=
              prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint νRest Seq EvEq suppEq hdep_eq hpair_eq
            _ ≤ ∏ v ∈ Seq, (1 / nibbleL p q (lay v).2.1) := by
              refine Finset.prod_le_prod₀ (fun v _ => (prodDist νRest).probOf_nonneg _) fun v hv => ?_
              have hvm : (lay v).2.1 = m := (Finset.mem_filter.1 hv).2
              rw [hvm]
              have hL_pos : 0 < nibbleL p q m :=
                lt_of_lt_of_le (by norm_num) (nibbleL_lower_and_bounds dat.hlargeQ m hm_lt.le).2.2.1
              let idxV : {idx : dat.OnlineCoord // idx ∉ P} := ⟨.inl v, by simp [P, pastCoords, hvm]⟩
              have hEqV : EvEq v = {y | y idxV ∈
                  {val | dat.propFromLive (fun _ => true)
                    (dat.joinLO lay (insertCoord (.inl v) val (fun c' => onl₀ c'.1))) mFin v (liveAt v) = some (col v)}} := by
                ext y; simp only [EvEq, Set.mem_ofPred_eq]
                have hp_eq := dat.propFromLive_joinLO_dependsOn lay mFin v (liveAt v)
                  (combine P x y) (insertCoord (.inl v) (y idxV) (fun c' => onl₀ c'.1))
                  (fun c hc => by rw [Finset.mem_singleton.1 hc]; simp [combine, idxV.2, insertCoord, idxV])
                dsimp only at hp_eq
                rw [hp_eq]
              rw [hEqV, prodDist_probOf_coord νRest idxV]
              by_cases hc_live : col v ∈ liveAt v
              · have hsub_v : liveAt v ⊆ (lay v).1.1 :=
                  dat.liveSetGen_subset_menu _ (dat.joinLO lay (combine P x y₀)) m v
                change (dat.onlineCoordDist (.inl v)).probOf _ ≤ _
                rw [dat.propFromLive_coord_prob_mem hvm hsub_v hc_live onl₀]
                exact div_le_div_of_nonneg_left zero_le_one hL_pos (le_max_right _ _)
              · have hempty : {val : dat.OnlineVal (.inl v) |
                    dat.propFromLive (fun _ => true)
                      (dat.joinLO lay (insertCoord (.inl v) val (fun c' => onl₀ c'.1))) mFin v (liveAt v) = some (col v)} = ∅ := by
                  ext val; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                  intro hp; exact hc_live (dat.propFromLive_mem hp).2.2.1
                change (dat.onlineCoordDist (.inl v)).probOf _ ≤ _
                rw [hempty, FinDist.probOf_empty]
                exact (one_div_pos.2 hL_pos).le
        · have hzero : (prodDist νRest).probOf
              {y | ∀ v ∈ Sm ∪ Seq, ∀ hlt : (lay v).2.1 < nibbleJ p,
                dat.propChoice (dat.joinLO lay (combine P x y)) ⟨(lay v).2.1, hlt⟩ v = some (col v)} = 0 := by
            have hempty :
                {y : (idx : {idx // idx ∉ P}) → dat.OnlineVal idx.1 |
                  ∀ v ∈ Sm ∪ Seq, ∀ hlt : (lay v).2.1 < nibbleJ p,
                    dat.propChoice (dat.joinLO lay (combine P x y)) ⟨(lay v).2.1, hlt⟩ v = some (col v)} = ∅ := by
              ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
              intro hy
              have hy_past : combine P x y ∈ EvPast := fun v hv hlt =>
                hy v (Finset.mem_union_left _ hv) hlt
              exact hx ((hEvPast_dep (combine P x y₀) (combine P x y) fun c hc => by simp [combine, hc]).2 hy_past)
            rw [hempty, FinDist.probOf_empty]
          rw [hzero]
          refine mul_nonneg (FinDist.probOf_nonneg _ _) (Finset.prod_nonneg fun v hv => ?_)
          have hvm : (lay v).2.1 = m := (Finset.mem_filter.1 hv).2
          rw [hvm]
          have hL_pos : 0 < nibbleL p q m :=
            lt_of_lt_of_le (by norm_num) (nibbleL_lower_and_bounds dat.hlargeQ m hm_lt.le).2.2.1
          exact (one_div_pos.2 hL_pos).le
      have hih := ih (Nat.le_of_succ_le hmJ)
      have hprod_nn : 0 ≤ ∏ v ∈ Seq, (1 / nibbleL p q (lay v).2.1) := by
        refine Finset.prod_nonneg fun v hv => ?_
        have hvm : (lay v).2.1 = m := (Finset.mem_filter.1 hv).2
        rw [hvm]
        have hL_pos : 0 < nibbleL p q m :=
          lt_of_lt_of_le (by norm_num) (nibbleL_lower_and_bounds dat.hlargeQ m hm_lt.le).2.2.1
        exact (one_div_pos.2 hL_pos).le
      exact hFub_step.trans (mul_le_mul_of_nonneg_right hih hprod_nn)
  have hfull := hind (nibbleJ p) le_rfl
  have hS_eq : S.filter (fun v => (lay v).2.1 < nibbleJ p) = S :=
    Finset.filter_true_of_mem hS
  dsimp only at hfull
  rwa [hS_eq] at hfull

end

end TCC4.M3.FrozenListData
