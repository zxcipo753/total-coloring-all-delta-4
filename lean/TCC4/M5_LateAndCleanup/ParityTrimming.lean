module

public import TCC4.M5_LateAndCleanup.WeakPeeling
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

/-!
# `p`-Batch Hall Parity Trimming (`p ∈ {2, 3}`)

Proves `parity_trimming`: given a dense core graph `C` on `Fin m` (`0.99 d ≤ m ≤ 1.01 d`)
and prelists `L_core v ⊆ Fin Q₀` (`Q₀ = d + p_spare + 1`, `p_spare ∈ {2, 3}`) of exact size
`d_C(v) + p_spare` with row and column omissions `≤ 4 ζ m`, we can trim `p_spare` colors from
each prelist in `p_spare` Hall-matching batches so that every resulting palette `P v ⊆ L_core v`
has exact size `d_C(v)`, every color has even support `2 ∣ |{v : c ∈ P v}|`, and all row and
column omissions are at most `η_p * m`.
-/

namespace TCC4.M5

open scoped BigOperators

/-- Helper: counting occurrences of `c` in `(List.finRange Q₀).flatMap (fun x => List.replicate (mult x) x)`. -/
lemma count_flatMap_replicate_finRange {Q₀ : ℕ} (mult : Fin Q₀ → ℕ) (c : Fin Q₀) :
    ((List.finRange Q₀).flatMap fun x => List.replicate (mult x) x).count c = mult c := by
  have hnodup : (List.finRange Q₀).Nodup := List.nodup_finRange Q₀
  have hmem : c ∈ List.finRange Q₀ := List.mem_finRange c
  have hgen : ∀ (l : List (Fin Q₀)), l.Nodup →
      (l.flatMap fun x => List.replicate (mult x) x).count c = if c ∈ l then mult c else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.count_append, ih hnd.2, List.count_replicate]
      by_cases hca : a = c
      · subst hca
        simp [hnd.1]
      · have hne : c ≠ a := Ne.symm hca
        simp [hca, hne]
  rw [hgen (List.finRange Q₀) hnodup]
  simp [hmem]

/-- Helper: length of `(List.finRange Q₀).flatMap (fun x => List.replicate (mult x) x)`. -/
lemma length_flatMap_replicate_finRange {Q₀ : ℕ} (mult : Fin Q₀ → ℕ) :
    ((List.finRange Q₀).flatMap fun x => List.replicate (mult x) x).length = ∑ x : Fin Q₀, mult x := by
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  have hsum : ∑ x : Fin Q₀, mult x = ((List.finRange Q₀).map mult).sum := by
    rw [Fin.sum_univ_def]
  rw [hsum]

/-- Helper: `List.count c l` equals the cardinality of indices `i : Fin l.length` with `l[i] = c`. -/
lemma count_eq_card_fin_get {α : Type*} [DecidableEq α] (l : List α) (c : α) :
    l.count c = (Finset.univ.filter fun i : Fin l.length => l[i] = c).card := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.count_cons, ih]
    have hcard :
        (Finset.univ.filter fun i : Fin (a :: t).length => (a :: t)[i] = c).card =
        (if a = c then 1 else 0) +
        (Finset.univ.filter fun i : Fin t.length => t[i] = c).card := by
      have hsplit := Fin.sum_univ_succ (f := fun i : Fin (t.length + 1) =>
        if (a :: t)[i] = c then (1 : ℕ) else 0)
      have hlhs : (Finset.univ.filter fun i : Fin (a :: t).length => (a :: t)[i] = c).card =
          ∑ i : Fin (t.length + 1), if (a :: t)[i] = c then 1 else 0 := by
        rw [Finset.card_filter]; rfl
      have hrhs : (Finset.univ.filter fun i : Fin t.length => t[i] = c).card =
          ∑ i : Fin t.length, if t[i] = c then 1 else 0 := by
        rw [Finset.card_filter]
      rw [hlhs, hrhs, hsplit]
      rfl
    rw [hcard]
    by_cases hac : a = c
    · subst hac; simp [add_comm]
    · simp [hac, beq_false_of_ne hac]

/-- **`p`-Batch Hall Parity Trimming Theorem** (`p ∈ {2, 3}`):
trims `p_spare` colors from each core prelist `L_core v` so every resulting palette
`P v ⊆ L_core v` has exact degree `C.degree v`, even color support everywhere, and
row/column omissions at most `η_p * m`. -/
theorem parity_trimming
    {m d Q₀ p_spare : ℕ}
    (C : SimpleGraph (Fin m)) [DecidableRel C.Adj]
    (p : TCC4Params) (η_p : ℝ)
    (L_core : Fin m → Finset (Fin Q₀))
    (hp_lo : 2 ≤ p_spare)
    (hp_hi : p_spare ≤ 3)
    (hQ₀ : Q₀ = d + p_spare + 1)
    (hηp : p.ζ ≤ η_p / 100)
    (hd_large : Nat.ceil (1000 / p.ε₀) ≤ d)
    (hm_lo : (99 : ℝ) / 100 * (d : ℝ) ≤ (m : ℝ))
    (hm_hi : (m : ℝ) ≤ (101 : ℝ) / 100 * (d : ℝ))
    (hL_card : ∀ v : Fin m, (L_core v).card = @SimpleGraph.degree _ C v (by classical infer_instance) + p_spare)
    (hrow_omit : ∀ v : Fin m, ((Q₀ - (L_core v).card : ℕ) : ℝ) ≤ 4 * p.ζ * (m : ℝ))
    (hcol_omit : ∀ c : Fin Q₀, ((Finset.univ.filter fun v : Fin m => c ∉ L_core v).card : ℝ) ≤ 4 * p.ζ * (m : ℝ)) :
    ∃ P : Fin m → Finset (Fin Q₀),
      (∀ v : Fin m, P v ⊆ L_core v) ∧
      (∀ v : Fin m, (P v).card = @SimpleGraph.degree _ C v (by classical infer_instance)) ∧
      (∀ v : Fin m, ((Q₀ - (P v).card : ℕ) : ℝ) ≤ η_p * (m : ℝ)) ∧
      (∀ c : Fin Q₀, Even (Finset.univ.filter fun v : Fin m => c ∈ P v).card) ∧
      (∀ c : Fin Q₀, ((Finset.univ.filter fun v : Fin m => c ∉ P v).card : ℝ) ≤ η_p * (m : ℝ)) := by
  classical
  -- Step 1: Numeric bounds on `d`, `m`, `Q₀`, `p_spare * m`, and `ζ * m`.
  have hζ_pos := p.hζ_pos
  have hζ_le := p.hζ_le
  have hε_pos := p.ε₀_pos
  have hε_le := p.ε₀_le
  have hd_ge_real : (1000 : ℝ) / p.ε₀ ≤ (d : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hd_large)
  have hd_ge_1000 : (1000 : ℝ) ≤ (d : ℝ) := by
    have : (1000 : ℝ) ≤ 1000 / p.ε₀ := by
      rw [le_div_iff₀ hε_pos]
      norm_num at hε_le ⊢
      nlinarith
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_pos : 0 < m := Nat.cast_pos.1 hm_pos_r
  have hQ₀_pos : 0 < Q₀ := by omega
  have hQ₀_le_pm : Q₀ ≤ p_spare * m := by
    have h1 : (Q₀ : ℝ) ≤ (p_spare * m : ℝ) := by
      have hp2 : (2 : ℝ) ≤ (p_spare : ℝ) := by exact_mod_cast hp_lo
      have hp3 : (p_spare : ℝ) ≤ 3 := by exact_mod_cast hp_hi
      have hQ : (Q₀ : ℝ) = (d : ℝ) + (p_spare : ℝ) + 1 := by exact_mod_cast hQ₀
      nlinarith [hm_lo, hd_ge_1000]
    exact_mod_cast h1
  have hpm_lt_4Q₀ : p_spare * m < 4 * Q₀ := by
    have h1 : (p_spare * m : ℝ) < 4 * (Q₀ : ℝ) := by
      have hp3 : (p_spare : ℝ) ≤ 3 := by exact_mod_cast hp_hi
      have hQ : (Q₀ : ℝ) = (d : ℝ) + (p_spare : ℝ) + 1 := by exact_mod_cast hQ₀
      nlinarith [hm_hi, hd_ge_1000]
    exact_mod_cast h1
  have h7_le_ζm : (7 : ℝ) ≤ p.ζ * (m : ℝ) := by
    have h1 : (1000 : ℝ) ≤ p.ε₀ * (d : ℝ) := by
      rwa [div_le_iff₀ hε_pos, mul_comm] at hd_ge_real
    have hεdef : p.ε₀ = p.ζ ^ 2 / 100 := rfl
    rw [hεdef] at h1
    nlinarith [hζ_pos, hζ_le, hm_lo, hd_pos]
  -- Step 2: Odd-support colors `O` and exact parity `O.card ≡ p_spare * m [MOD 2]`.
  let supp (c : Fin Q₀) : ℕ := (Finset.univ.filter fun v : Fin m => c ∈ L_core v).card
  let O : Finset (Fin Q₀) := Finset.univ.filter fun c : Fin Q₀ => Odd (supp c)
  have hO_le_Q₀ : O.card ≤ Q₀ := by
    calc O.card ≤ (Finset.univ : Finset (Fin Q₀)).card := Finset.card_le_card (Finset.subset_univ _)
         _ = Q₀ := by simp
  have hO_le_pm : O.card ≤ p_spare * m := le_trans hO_le_Q₀ hQ₀_le_pm
  have hdouble : ∑ c : Fin Q₀, supp c = ∑ v : Fin m, (L_core v).card := by
    have hL_eq : ∀ v : Fin m, (L_core v).card = ∑ c : Fin Q₀, if c ∈ L_core v then (1 : ℕ) else 0 := by
      intro v
      rw [← Finset.card_filter]
      congr 1; ext c; simp
    simp_rw [hL_eq, supp, Finset.card_filter]
    exact Finset.sum_comm
  have hsum_L : ∑ v : Fin m, (L_core v).card = 2 * C.edgeFinset.card + p_spare * m := by
    have hdeg_sum : ∑ v : Fin m, @SimpleGraph.degree _ C v (by classical infer_instance) =
        2 * C.edgeFinset.card := by
      have h := C.sum_degrees_eq_twice_card_edges
      convert h using 2
    calc
      ∑ v : Fin m, (L_core v).card
        = ∑ v : Fin m, (@SimpleGraph.degree _ C v (by classical infer_instance) + p_spare) :=
            Finset.sum_congr rfl fun v _ => hL_card v
      _ = (∑ v : Fin m, @SimpleGraph.degree _ C v (by classical infer_instance)) + ∑ _v : Fin m, p_spare :=
            Finset.sum_add_distrib
      _ = 2 * C.edgeFinset.card + p_spare * m := by
            rw [hdeg_sum]; simp [mul_comm]
  have hO_mod : (∑ c : Fin Q₀, supp c) % 2 = O.card % 2 := by
    have hmod_sum : ∀ (S : Finset (Fin Q₀)),
        (∑ c ∈ S, supp c) % 2 = (S.filter fun c => Odd (supp c)).card % 2 := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.filter_insert]
        by_cases hodd : Odd (supp a)
        · simp only [hodd, ↓reduceIte, Finset.card_insert_of_notMem (by simp [ha] : a ∉ s.filter fun c => Odd (supp c))]
          rcases hodd with ⟨k, hk⟩
          omega
        · simp only [hodd, ↓reduceIte]
          rcases Nat.not_odd_iff_even.1 hodd with ⟨k, hk⟩
          omega
    exact hmod_sum Finset.univ
  have hparity : (p_spare * m - O.card) % 2 = 0 := by
    have h1 : (∑ c : Fin Q₀, supp c) % 2 = (p_spare * m) % 2 := by
      rw [hdouble, hsum_L]; omega
    omega
  -- Step 3: Evenly balanced deletion multiplicities `mult c ≤ 5` summing to `p_spare * m`.
  let K_pairs : ℕ := (p_spare * m - O.card) / 2
  let q_div : ℕ := K_pairs / Q₀
  let r_rem : ℕ := K_pairs % Q₀
  let mult (c : Fin Q₀) : ℕ :=
    (if c ∈ O then 1 else 0) + 2 * (q_div + if c.1 < r_rem then 1 else 0)
  have hmult_le_5 : ∀ c : Fin Q₀, mult c ≤ 5 := by
    intro c
    have hK_lt : K_pairs < 2 * Q₀ := by dsimp only [K_pairs]; omega
    have hq_le : q_div ≤ 1 := by
      dsimp only [q_div]
      have : K_pairs / Q₀ < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    dsimp only [mult]
    split_ifs <;> omega
  have hmult_sum : ∑ c : Fin Q₀, mult c = p_spare * m := by
    have hr_lt : r_rem < Q₀ := Nat.mod_lt K_pairs hQ₀_pos
    have hsum_O : ∑ c : Fin Q₀, (if c ∈ O then (1 : ℕ) else 0) = O.card := by
      rw [← Finset.card_filter]
      congr 1; ext c; simp
    have hsum_r : ∑ c : Fin Q₀, (if c.1 < r_rem then (1 : ℕ) else 0) = r_rem := by
      rw [← Finset.card_filter]
      have hbij : (Finset.univ.filter fun c : Fin Q₀ => c.1 < r_rem).card =
          (Finset.univ : Finset (Fin r_rem)).card := by
        refine Finset.card_bij (fun c hc => (⟨c.1, (Finset.mem_filter.1 hc).2⟩ : Fin r_rem)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro c₁ _ c₂ _ heq; exact Fin.ext (congrArg (Fin.val : Fin r_rem → ℕ) heq)
        · intro j _
          exact ⟨⟨j.1, lt_trans j.2 hr_lt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    dsimp only [mult]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    rw [hsum_O, hsum_r]
    have hdiv_mod : Q₀ * q_div + r_rem = K_pairs := Nat.div_add_mod K_pairs Q₀
    have h2K : 2 * K_pairs = p_spare * m - O.card := by dsimp only [K_pairs]; omega
    omega
  have hmult_parity : ∀ c : Fin Q₀, Even (supp c - mult c) ∧ mult c ≤ supp c := by
    intro c
    have hmiss_le : ((Finset.univ.filter fun v : Fin m => c ∉ L_core v).card : ℝ) ≤ 4 * p.ζ * (m : ℝ) :=
      hcol_omit c
    have hpart : supp c + (Finset.univ.filter fun v : Fin m => c ∉ L_core v).card = m := by
      dsimp only [supp]
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun v => c ∈ L_core v)
      simpa using h
    have hle_supp : mult c ≤ supp c := by
      have hm5 : mult c ≤ 5 := hmult_le_5 c
      have h5_lt : (5 : ℝ) ≤ (supp c : ℝ) := by
        have hpart_r : (supp c : ℝ) + ((Finset.univ.filter fun v : Fin m => c ∉ L_core v).card : ℝ) = (m : ℝ) := by
          exact_mod_cast hpart
        nlinarith [hmiss_le, h7_le_ζm, hζ_le, hm_pos_r]
      have : 5 ≤ supp c := by exact_mod_cast h5_lt
      omega
    refine ⟨?_, hle_supp⟩
    rw [Nat.even_iff]
    dsimp only [mult]
    by_cases hcO : c ∈ O
    · have hodd : Odd (supp c) := (Finset.mem_filter.1 hcO).2
      rcases hodd with ⟨k, hk⟩
      simp only [hcO, ↓reduceIte]
      omega
    · have hev : Even (supp c) := Nat.not_odd_iff_even.1 fun hodd =>
        hcO (Finset.mem_filter.2 ⟨Finset.mem_univ _, hodd⟩)
      rcases hev with ⟨k, hk⟩
      simp only [hcO, ↓reduceIte]
      omega
  -- Step 4: Arrange all `p_spare * m` deletion slots into `p_spare` batches of size `m`.
  let slotList : List (Fin Q₀) := (List.finRange Q₀).flatMap fun c => List.replicate (mult c) c
  have hslot_len : slotList.length = p_spare * m :=
    (length_flatMap_replicate_finRange mult).trans hmult_sum
  let slotColor (b : Fin p_spare) (k : Fin m) : Fin Q₀ :=
    slotList[(finProdFinEquiv (b, k)).1]'(by rw [hslot_len]; exact (finProdFinEquiv (b, k)).2)
  have hslot_count : ∀ c : Fin Q₀,
      (Finset.univ.filter fun bk : Fin p_spare × Fin m => slotColor bk.1 bk.2 = c).card = mult c := by
    intro c
    rw [← count_flatMap_replicate_finRange mult c, count_eq_card_fin_get slotList c]
    refine Finset.card_bij
      (fun bk _ => (⟨(finProdFinEquiv bk).1, by rw [hslot_len]; exact (finProdFinEquiv bk).2⟩ : Fin slotList.length))
      ?_ ?_ ?_
    · intro bk hbk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbk ⊢
      exact hbk
    · intro bk₁ _ bk₂ _ heq
      have hfin : finProdFinEquiv bk₁ = finProdFinEquiv bk₂ :=
        Fin.ext (congrArg (Fin.val : Fin slotList.length → ℕ) heq)
      exact finProdFinEquiv.injective hfin
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      let j : Fin (p_spare * m) := ⟨i.1, hslot_len ▸ i.2⟩
      refine ⟨finProdFinEquiv.symm j, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, slotColor]
        have hEq : (finProdFinEquiv (finProdFinEquiv.symm j)).1 = i.1 := by
          rw [Equiv.apply_symm_apply]
        have hget : slotList[(finProdFinEquiv (finProdFinEquiv.symm j)).1]'(by rw [hslot_len]; exact (finProdFinEquiv _).2) =
            slotList[i.1]'i.2 := by
          congr 1
        exact hget.trans hi
      · apply Fin.ext
        change (finProdFinEquiv (finProdFinEquiv.symm j)).1 = i.1
        rw [Equiv.apply_symm_apply]
  -- Step 5: Match `p_spare` batches sequentially via `two_size_hall`.
  have hbatch_ind : ∀ b : ℕ, b ≤ p_spare →
      ∃ del : Fin m → Finset (Fin Q₀),
        (∀ v : Fin m, del v ⊆ L_core v) ∧
        (∀ v : Fin m, (del v).card = b) ∧
        (∀ c : Fin Q₀,
          (Finset.univ.filter fun v : Fin m => c ∈ del v).card =
          (Finset.univ.filter fun bk : Fin p_spare × Fin m => bk.1.1 < b ∧ slotColor bk.1 bk.2 = c).card) := by
    intro b
    induction b with
    | zero =>
      intro _
      refine ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ => rfl, fun c => by simp⟩
    | succ b ih =>
      intro hb_le
      have hb_lt : b < p_spare := Nat.lt_of_succ_le hb_le
      obtain ⟨del, hdel_sub, hdel_card, hdel_count⟩ := ih (Nat.le_of_succ_le hb_le)
      let bFin : Fin p_spare := ⟨b, hb_lt⟩
      let avail (k : Fin m) : Finset (Fin m) :=
        Finset.univ.filter fun v : Fin m => slotColor bFin k ∈ L_core v ∧ slotColor bFin k ∉ del v
      -- Row lower bound on `|avail k|` and column upper bound on `|{k : v ∉ avail k}|`.
      let C_hi : ℕ := 7 * (Nat.floor (4 * p.ζ * (m : ℝ)) + 3)
      let R_lo : ℕ := m - (Nat.floor (4 * p.ζ * (m : ℝ)) + 7)
      have hrow : ∀ k : Fin m, R_lo ≤ (avail k).card := by
        intro k
        set c := slotColor bFin k
        let badMiss := Finset.univ.filter fun v : Fin m => c ∉ L_core v
        let badDel := Finset.univ.filter fun v : Fin m => c ∈ del v
        have hcomp : Finset.univ \ avail k ⊆ badMiss ∪ badDel := by
          intro v hv
          have hnot : ¬ (c ∈ L_core v ∧ c ∉ del v) := by
            intro h; exact (Finset.mem_sdiff.1 hv).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
          by_cases hL : c ∈ L_core v
          · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
            by_contra hnd; exact hnot ⟨hL, hnd⟩
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL⟩)
        have hmiss_le : badMiss.card ≤ Nat.floor (4 * p.ζ * (m : ℝ)) :=
          Nat.le_floor (hcol_omit c)
        have hdel_le : badDel.card ≤ 7 := by
          have hsub : (Finset.univ.filter fun bk : Fin p_spare × Fin m => bk.1.1 < b ∧ slotColor bk.1 bk.2 = c) ⊆
              (Finset.univ.filter fun bk : Fin p_spare × Fin m => slotColor bk.1 bk.2 = c) :=
            fun bk hbk => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hbk).2.2⟩
          have h1 := Finset.card_le_card hsub
          rw [← hdel_count c, hslot_count c] at h1
          exact le_trans h1 (le_trans (hmult_le_5 c) (by omega))
        have hdiff_card : m - (avail k).card = (Finset.univ \ avail k).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have hle := le_trans (Finset.card_le_card hcomp) (Finset.card_union_le _ _)
        dsimp only [R_lo]
        omega
      have hcol : ∀ v ∈ (Finset.univ : Finset (Fin m)),
          (Finset.univ.filter fun k : Fin m => v ∉ avail k).card ≤ C_hi := by
        intro v _
        let badC : Finset (Fin Q₀) := (Finset.univ \ L_core v) ∪ del v
        have hsub : (Finset.univ.filter fun k : Fin m => v ∉ avail k) ⊆
            badC.biUnion (fun c => Finset.univ.filter fun k : Fin m => slotColor bFin k = c) := by
          intro k hk
          have hnot : ¬ (slotColor bFin k ∈ L_core v ∧ slotColor bFin k ∉ del v) := by
            intro h; exact (Finset.mem_filter.1 hk).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
          refine Finset.mem_biUnion.2 ⟨slotColor bFin k, ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
          by_cases hL : slotColor bFin k ∈ L_core v
          · refine Finset.mem_union_right _ ?_
            by_contra hnd; exact hnot ⟨hL, hnd⟩
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hL⟩)
        have heach : ∀ c ∈ badC, (Finset.univ.filter fun k : Fin m => slotColor bFin k = c).card ≤ 7 := by
          intro c _
          have hinj : (Finset.univ.filter fun k : Fin m => slotColor bFin k = c).card ≤
              (Finset.univ.filter fun bk : Fin p_spare × Fin m => slotColor bk.1 bk.2 = c).card := by
            refine Finset.card_le_card_of_injOn (fun k => (bFin, k)) ?_ ?_
            · intro k hk
              rw [Finset.mem_coe] at hk
              exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2⟩)
            · intro k₁ _ k₂ _ heq; exact congrArg Prod.snd heq
          rw [hslot_count c] at hinj
          exact le_trans hinj (le_trans (hmult_le_5 c) (by omega))
        have hbadC_card : badC.card ≤ Nat.floor (4 * p.ζ * (m : ℝ)) + 3 := by
          dsimp only [badC]
          have h1 := Finset.card_union_le (Finset.univ \ L_core v) (del v)
          have h2 : (Finset.univ \ L_core v).card = Q₀ - (L_core v).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          have h3 : Q₀ - (L_core v).card ≤ Nat.floor (4 * p.ζ * (m : ℝ)) :=
            Nat.le_floor (hrow_omit v)
          have h4 : (del v).card = b := hdel_card v
          omega
        calc
          (Finset.univ.filter fun k : Fin m => v ∉ avail k).card
            ≤ (badC.biUnion fun c => Finset.univ.filter fun k : Fin m => slotColor bFin k = c).card :=
                Finset.card_le_card hsub
          _ ≤ ∑ c ∈ badC, (Finset.univ.filter fun k : Fin m => slotColor bFin k = c).card :=
                Finset.card_biUnion_le
          _ ≤ ∑ _c ∈ badC, 7 := Finset.sum_le_sum heach
          _ = badC.card * 7 := by simp
          _ ≤ 7 * (Nat.floor (4 * p.ζ * (m : ℝ)) + 3) := by omega
      have hgap : C_hi ≤ R_lo := by
        have hfl_le : (Nat.floor (4 * p.ζ * (m : ℝ)) : ℝ) ≤ 4 * p.ζ * (m : ℝ) :=
          Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hζ_pos.le) hm_pos_r.le)
        have hsum_r : (C_hi : ℝ) + ((Nat.floor (4 * p.ζ * (m : ℝ)) : ℝ) + 7) ≤ (m : ℝ) := by
          dsimp only [C_hi]
          push_cast
          nlinarith [hfl_le, hζ_le, h7_le_ζm, hm_pos_r]
        have hsum_nat : C_hi + (Nat.floor (4 * p.ζ * (m : ℝ)) + 7) ≤ m := by exact_mod_cast hsum_r
        dsimp only [R_lo]
        omega
      have hcard_U : Fintype.card (Fin m) ≤ (Finset.univ : Finset (Fin m)).card := by simp
      obtain ⟨fMatch, hf_inj, hf_mem⟩ :=
        two_size_hall (Finset.univ : Finset (Fin m)) avail R_lo C_hi hcard_U hrow hcol hgap
      let eMatch : Fin m ≃ Fin m := Equiv.ofBijective fMatch (Finite.injective_iff_bijective.1 hf_inj)
      let del' (v : Fin m) : Finset (Fin Q₀) := insert (slotColor bFin (eMatch.symm v)) (del v)
      have hmem_at : ∀ v : Fin m,
          slotColor bFin (eMatch.symm v) ∈ L_core v ∧ slotColor bFin (eMatch.symm v) ∉ del v := by
        intro v
        have h := Finset.mem_filter.1 (hf_mem (eMatch.symm v)) |>.2
        have heq : fMatch (eMatch.symm v) = v := eMatch.apply_symm_apply v
        rwa [heq] at h
      refine ⟨del', ?_, ?_, ?_⟩
      · intro v c hc
        rcases Finset.mem_insert.1 hc with rfl | hcd
        · exact (hmem_at v).1
        · exact hdel_sub v hcd
      · intro v
        rw [Finset.card_insert_of_notMem (hmem_at v).2, hdel_card v]
      · intro c
        have hdisj_v : Disjoint
            (Finset.univ.filter fun v : Fin m => c ∈ del v)
            (Finset.univ.filter fun v : Fin m => slotColor bFin (eMatch.symm v) = c) := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have h1 : c ∈ del v := (Finset.mem_filter.1 hv1).2
          have h2 : slotColor bFin (eMatch.symm v) = c := (Finset.mem_filter.1 hv2).2
          exact (hmem_at v).2 (h2.symm ▸ h1)
        have hunion_v :
            (Finset.univ.filter fun v : Fin m => c ∈ del' v) =
            (Finset.univ.filter fun v : Fin m => c ∈ del v) ∪
            (Finset.univ.filter fun v : Fin m => slotColor bFin (eMatch.symm v) = c) := by
          ext v
          simp only [del', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_insert]
          exact ⟨fun h => h.elim (fun h1 => Or.inr h1.symm) Or.inl,
                 fun h => h.elim Or.inr (fun h1 => Or.inl h1.symm)⟩
        rw [hunion_v, Finset.card_union_of_disjoint hdisj_v, hdel_count c]
        have hnew_card :
            (Finset.univ.filter fun v : Fin m => slotColor bFin (eMatch.symm v) = c).card =
            (Finset.univ.filter fun bk : Fin p_spare × Fin m => bk.1.1 = b ∧ slotColor bk.1 bk.2 = c).card := by
          refine Finset.card_bij (fun v _ => (bFin, eMatch.symm v)) ?_ ?_ ?_
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact ⟨rfl, hv⟩
          · intro v₁ _ v₂ _ heq
            exact eMatch.symm.injective (congrArg Prod.snd heq)
          · rintro ⟨b', k⟩ hbk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbk
            have hb_eq : b' = bFin := Fin.ext hbk.1
            subst hb_eq
            refine ⟨eMatch k, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
              exact hbk.2
            · simp
        rw [hnew_card]
        have hdisj_bk : Disjoint
            (Finset.univ.filter fun bk : Fin p_spare × Fin m => bk.1.1 < b ∧ slotColor bk.1 bk.2 = c)
            (Finset.univ.filter fun bk : Fin p_spare × Fin m => bk.1.1 = b ∧ slotColor bk.1 bk.2 = c) := by
          rw [Finset.disjoint_left]
          intro bk h1 h2
          have := (Finset.mem_filter.1 h1).2.1
          have := (Finset.mem_filter.1 h2).2.1
          omega
        rw [← Finset.card_union_of_disjoint hdisj_bk]
        congr 1; ext bk
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h1, hc⟩ | ⟨h2, hc⟩) <;> exact ⟨by omega, hc⟩
        · rintro ⟨hlt, hc⟩
          by_cases heq : bk.1.1 = b
          · exact Or.inr ⟨heq, hc⟩
          · exact Or.inl ⟨by omega, hc⟩
  -- Step 6: Set `P v := L_core v \ del_final v` and verify all 5 postconditions!
  obtain ⟨del_final, hdel_sub, hdel_card, hdel_count⟩ := hbatch_ind p_spare le_rfl
  let P (v : Fin m) : Finset (Fin Q₀) := L_core v \ del_final v
  have hdel_total : ∀ c : Fin Q₀, (Finset.univ.filter fun v : Fin m => c ∈ del_final v).card = mult c := by
    intro c
    rw [hdel_count c, ← hslot_count c]
    congr 1; ext bk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro _; exact bk.1.2
  have h5ζ_le_ηp : 5 * p.ζ ≤ η_p := by linarith [hηp, hζ_pos]
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; exact Finset.sdiff_subset
  · intro v
    dsimp only [P]
    rw [Finset.card_sdiff_of_subset (hdel_sub v), hL_card v, hdel_card v]
    omega
  · intro v
    have hPcard : (P v).card = (L_core v).card - p_spare := by
      dsimp only [P]
      rw [Finset.card_sdiff_of_subset (hdel_sub v), hdel_card v]
    have hL_le_Q₀ : (L_core v).card ≤ Q₀ := by
      calc _ ≤ (Finset.univ : Finset (Fin Q₀)).card := Finset.card_le_card (Finset.subset_univ _)
           _ = Q₀ := by simp
    have hp_le_L : p_spare ≤ (L_core v).card := by rw [hL_card v]; omega
    have hsub_eq : Q₀ - (P v).card = (Q₀ - (L_core v).card) + p_spare := by omega
    rw [hsub_eq, Nat.cast_add]
    have hp3 : (p_spare : ℝ) ≤ 3 := by exact_mod_cast hp_hi
    have hro := hrow_omit v
    nlinarith [hro, hp3, h7_le_ζm, h5ζ_le_ηp, hm_pos_r]
  · intro c
    have hsub_del : (Finset.univ.filter fun v : Fin m => c ∈ del_final v) ⊆
        (Finset.univ.filter fun v : Fin m => c ∈ L_core v) := by
      intro v hv
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hdel_sub v (Finset.mem_filter.1 hv).2⟩
    have hsdiff_eq : (Finset.univ.filter fun v : Fin m => c ∈ P v) =
        (Finset.univ.filter fun v : Fin m => c ∈ L_core v) \
        (Finset.univ.filter fun v : Fin m => c ∈ del_final v) := by
      ext v
      simp [P, Finset.mem_sdiff]
    rw [hsdiff_eq, Finset.card_sdiff_of_subset hsub_del, hdel_total c]
    exact (hmult_parity c).1
  · intro c
    have hsub : (Finset.univ.filter fun v : Fin m => c ∉ P v) ⊆
        (Finset.univ.filter fun v : Fin m => c ∉ L_core v) ∪
        (Finset.univ.filter fun v : Fin m => c ∈ del_final v) := by
      intro v hv
      have hnot : c ∉ L_core v \ del_final v := (Finset.mem_filter.1 hv).2
      rw [Finset.mem_sdiff] at hnot
      by_cases hL : c ∈ L_core v
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        by_contra hnd; exact hnot ⟨hL, hnd⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hL⟩)
    have hle_nat := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    rw [hdel_total c] at hle_nat
    have hle_r : ((Finset.univ.filter fun v : Fin m => c ∉ P v).card : ℝ) ≤
        ((Finset.univ.filter fun v : Fin m => c ∉ L_core v).card : ℝ) + (mult c : ℝ) := by
      exact_mod_cast hle_nat
    have hm5 : (mult c : ℝ) ≤ 5 := by exact_mod_cast hmult_le_5 c
    have hco := hcol_omit c
    have h5ζm : (Finset.univ.filter fun v : Fin m => c ∉ P v).card ≤ (5 * p.ζ * (m : ℝ)) := by
      linarith [hle_r, hco, hm5, h7_le_ζm]
    exact le_trans h5ζm (mul_le_mul_of_nonneg_right h5ζ_le_ηp hm_pos_r.le)

end TCC4.M5
