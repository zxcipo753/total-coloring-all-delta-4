module

public import TCC4.Contracts
public import TCC4.M1_VizingAndBlocks.Vizing
public import TCC4.M1_VizingAndBlocks.ReedBlocks

@[expose] public section

/-!
# Complement-Matching Rows of a Dense Block (Section 2 of TCC4)

Given a dense block `D` from `ReedBlocksData`, applies Vizing's theorem to the
complement graph `Gc = (G[D])^c` to extract a large matching of nonadjacent pairs
inside `D`, leaving `≥ C_i q` empty rows and `≤ 0.051 ζ q` early-row members.
-/

namespace TCC4.M1

open scoped BigOperators
open TCC4.SpecGate ReedBlocks

namespace BlockRows

/-- Handshaking lemma on `SimpleGraph (Fin m)`: `∑ a, G.degree a = 2 * G.edgeFinset.card`. -/
lemma sum_degrees_eq_twice_card_edges {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] :
    ∑ a : Fin m, H.degree a = 2 * H.edgeFinset.card := by
  classical
  let pairs : Finset (Fin m × Fin m) :=
    Finset.univ.filter fun p : Fin m × Fin m => H.Adj p.1 p.2
  have hpairs_deg : pairs.card = ∑ a : Fin m, H.degree a := by
    let sig := (Finset.univ : Finset (Fin m)).sigma fun a => H.neighborFinset a
    have hsig_card : sig.card = ∑ a : Fin m, H.degree a := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun a _ => H.card_neighborFinset_eq_degree a
    rw [← hsig_card]
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, (H.mem_neighborFinset _ _).2 (Finset.mem_filter.1 hp).2⟩
    · intro p₁ _ p₂ _ h
      have h1 := Sigma.mk.inj h
      exact Prod.ext h1.1 (eq_of_heq h1.2)
    · intro x hx
      refine ⟨(x.1, x.2), Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (H.mem_neighborFinset _ _).1 (Finset.mem_sigma.1 hx).2⟩, rfl⟩
  rw [← hpairs_deg]
  have hmaps : ∀ p ∈ pairs, s(p.1, p.2) ∈ H.edgeFinset := fun p hp =>
    H.mem_edgeFinset.2 (Finset.mem_filter.1 hp).2
  have hfiber : ∀ e ∈ H.edgeFinset, (pairs.filter fun p => s(p.1, p.2) = e).card = 2 := by
    intro e he
    have heG : e ∈ H.edgeSet := H.mem_edgeFinset.1 he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := H.mem_edgeSet.1 heG
      have hne : a ≠ b := H.ne_of_adj hab
      have hfil : pairs.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
          Sym2.eq_iff, pairs, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hxy⟩; exact hxy
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [hfil, Finset.card_pair]
      intro h; exact hne (congrArg Prod.fst h)
  calc
    pairs.card = ∑ e ∈ H.edgeFinset, (pairs.filter fun p => s(p.1, p.2) = e).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ _e ∈ H.edgeFinset, 2 := Finset.sum_congr rfl hfiber
    _ = 2 * H.edgeFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Row partition of a single dense block `D`. -/
structure BlockRowsData (p : TCC4Params) {N : ℕ} (d : ℕ)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (D : Finset (Fin N)) where
  earlyRows : Finset (Finset (Fin N))
  lateVerts : Finset (Fin N)
  numEmpty : ℕ
  hrow_sub : ∀ r ∈ earlyRows, r ⊆ D
  hrow_card_lo : ∀ r ∈ earlyRows, 1 ≤ r.card
  hrow_card_hi : ∀ r ∈ earlyRows, r.card ≤ 2
  hrow_disj : Set.Pairwise (earlyRows : Set (Finset (Fin N))) Disjoint
  hrow_indep : ∀ r ∈ earlyRows, ∀ u ∈ r, ∀ v ∈ r, ¬ G.Adj u v
  hlate_def : ∀ v : Fin N, v ∈ lateVerts ↔ v ∈ D ∧ ∀ r ∈ earlyRows, v ∉ r
  hrow_count : earlyRows.card + lateVerts.card + numEmpty = d + 1
  hempty_ge : (cutCount G D : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ (numEmpty : ℝ)
  hearly_members_le :
    (((D \ lateVerts).card : ℕ) : ℝ) ≤ (51 : ℝ) / 1000 * p.ζ * ((d + 1 : ℕ) : ℝ)
  hlate_ext_deg : ∀ v ∈ lateVerts, (degOut G D v : ℝ) ≤ p.ζ * ((d + 1 : ℕ) : ℝ)

/-- Numeric helper isolating the early-member-count algebra from large local contexts. -/
lemma early_members_arith (p : TCC4Params) {d : ℕ}
    (hd_big : max 100000 (Nat.ceil ((100000 : ℝ) / p.ε₀)) ≤ d)
    {r_val s_val : ℝ}
    (hr_hi : r_val ≤ (p.K + p.ε₀ / TCC4Params.a) * ((d + 1 : ℕ) : ℝ) + 1)
    (hsing_hi : s_val ≤ p.K / p.ζ * ((d + 1 : ℕ) : ℝ)) :
    2 * r_val + s_val ≤ (51 : ℝ) / 1000 * p.ζ * ((d + 1 : ℕ) : ℝ) := by
  have hε_pos : 0 < p.ε₀ := p.ε₀_pos
  have hζ_pos : 0 < p.ζ := p.hζ_pos
  have hζ_le : p.ζ ≤ (1 : ℝ) / 10000 := p.hζ_le
  have hd_ε : (100000 : ℝ) / p.ε₀ ≤ (d : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hd_big)
  have hq_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos d)
  have hK_le := p.K_le_of_ζ
  have hK_div : p.K / p.ζ ≤ (50001 : ℝ) / 1000000 * p.ζ := by
    rw [div_le_iff₀ hζ_pos]
    nlinarith only [hK_le]
  have h2K : 2 * p.K ≤ (11 : ℝ) / 1000000 * p.ζ := by
    nlinarith only [hK_le, hζ_pos, hζ_le]
  have h2ε : 2 * (p.ε₀ / TCC4Params.a) ≤ (3 : ℝ) / 1000000 * p.ζ := by
    have ha : TCC4Params.a = (9 : ℝ) / 10 := rfl
    have hε : p.ε₀ = p.ζ ^ 2 / 100 := rfl
    rw [ha, hε]
    nlinarith only [hζ_pos, hζ_le]
  have h2_le : (2 : ℝ) ≤ (1 : ℝ) / 10000 * p.ζ * ((d + 1 : ℕ) : ℝ) := by
    have hq_ge : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
    have hεd : (100000 : ℝ) ≤ (d : ℝ) * p.ε₀ := (div_le_iff₀ hε_pos).1 hd_ε
    have hε_eq : p.ε₀ = p.ζ ^ 2 / 100 := rfl
    have hζd : (100000 : ℝ) ≤ p.ζ * (d : ℝ) := by nlinarith only [hεd, hε_eq, hζ_pos, hζ_le]
    nlinarith only [hζd, hq_ge, hζ_pos]
  nlinarith only [hr_hi, hsing_hi, hK_div, h2K, h2ε, h2_le, hq_pos]

/-- Build the complement-matching row partition of a single dense block `D`. -/
theorem build_block_rows (p : TCC4Params) {N d : ℕ}
    (hd_big : max 100000 (Nat.ceil ((100000 : ℝ) / p.ε₀)) ≤ d)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin N, G.degree v = d)
    (D : Finset (Fin N))
    (hcard_hi : (D.card : ℝ) ≤ (1 + p.ε₀ / TCC4Params.a) * ((d + 1 : ℕ) : ℝ))
    (hmin_deg : ∀ v ∈ D, (TCC4Params.a - p.c₀) * (d : ℝ) ≤ (degIn G D v : ℝ))
    (hcut_le : (cutCount G D : ℝ) ≤ p.K * (((d + 1 : ℕ) : ℝ) ^ 2)) :
    Nonempty (BlockRowsData p d G D) := by
  classical
  set q : ℕ := d + 1
  have hd_ge : 100000 ≤ d := le_trans (le_max_left _ _) hd_big
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
  have hε_pos : 0 < p.ε₀ := p.ε₀_pos
  have hε_le : p.ε₀ ≤ (1 : ℝ) / (10 : ℝ) ^ 10 := p.ε₀_le
  have hζ_pos : 0 < p.ζ := p.hζ_pos
  have ha_eq : TCC4Params.a = (9 : ℝ) / 10 := rfl
  have hc0_le : p.c₀ ≤ (1 : ℝ) / (10 : ℝ) ^ 8 := by
    unfold TCC4Params.c₀
    rw [TCC4Params.t_eq]
    norm_num at hε_le ⊢
    nlinarith only [hε_pos, hε_le]
  let m := D.card
  let eD : Fin m ≃ {u : Fin N // u ∈ D} := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
  let Gc : SimpleGraph (Fin m) :=
    { Adj := fun a b => a ≠ b ∧ ¬ G.Adj (eD a).1 (eD b).1
      symm := ⟨fun _ _ ⟨hne, hna⟩ => ⟨hne.symm, fun h => hna h.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  -- Degree identity in `Gc`: `Gc.degree a + degIn G D (eD a) + 1 = m`
  have hGc_deg : ∀ a : Fin m, Gc.degree a + degIn G D (eD a).1 + 1 = m := by
    intro a
    rw [← Gc.card_neighborFinset_eq_degree]
    let adjSet : Finset (Fin m) := Finset.univ.filter fun b => G.Adj (eD a).1 (eD b).1
    have hadj_card : adjSet.card = degIn G D (eD a).1 := by
      unfold degIn
      refine Finset.card_bij (fun b _ => (eD b).1) ?_ ?_ ?_
      · intro b hb
        exact Finset.mem_filter.2 ⟨(eD b).2, (Finset.mem_filter.1 hb).2⟩
      · intro b₁ _ b₂ _ h
        exact eD.injective (Subtype.ext h)
      · intro u hu
        obtain ⟨huD, hadj⟩ := Finset.mem_filter.1 hu
        refine ⟨eD.symm ⟨u, huD⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hadj⟩, ?_⟩
        simp
    have hdisj : Disjoint (Gc.neighborFinset a) adjSet := by
      rw [Finset.disjoint_left]; intro b h1 h2
      exact ((Gc.mem_neighborFinset a b).1 h1).2 (Finset.mem_filter.1 h2).2
    have hunion : Gc.neighborFinset a ∪ adjSet = Finset.univ.erase a := by
      ext b
      simp only [Finset.mem_union, Gc.mem_neighborFinset, adjSet, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_erase, Gc]
      by_cases hba : b = a
      · subst hba; simp
      · by_cases hadj : G.Adj (eD a).1 (eD b).1 <;> simp [hba, Ne.symm hba, hadj]
    rw [← hadj_card, ← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    have hm_pos : 0 < m := Fin.pos a
    omega
  -- Maximum degree of `Gc` satisfies `Gc.maxDegree + 1 ≤ q / 2`
  have hGc_maxdeg : Gc.maxDegree + 1 ≤ q / 2 := by
    have hdeg_le : ∀ a : Fin m, Gc.degree a + 1 ≤ q / 2 := by
      intro a
      have h1 := hGc_deg a
      have h2 := hmin_deg (eD a).1 (eD a).2
      have h1R : (Gc.degree a : ℝ) + (degIn G D (eD a).1 : ℝ) + 1 = (m : ℝ) := by exact_mod_cast h1
      have hreal : (Gc.degree a : ℝ) + 1 ≤ (q : ℝ) / 3 := by
        have hmR : (m : ℝ) ≤ (1 + p.ε₀ / TCC4Params.a) * (q : ℝ) := hcard_hi
        have hq_d : (q : ℝ) = (d : ℝ) + 1 := by exact_mod_cast (rfl : q = d + 1)
        rw [ha_eq] at h2 hmR
        have hdiv : p.ε₀ / ((9 : ℝ) / 10) ≤ (1 : ℝ) / (10 : ℝ) ^ 9 := by
          norm_num at hε_le ⊢; linarith
        have hge100 : (100000 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge
        nlinarith only [h1R, h2, hmR, hc0_le, hdiv, hq_d, hge100]
      have hnat : 3 * (Gc.degree a + 1) ≤ q := by
        have : 3 * ((Gc.degree a : ℝ) + 1) ≤ (q : ℝ) := by linarith
        exact_mod_cast this
      omega
    by_cases hm0 : m = 0
    · have : Gc.maxDegree = 0 := by
        unfold SimpleGraph.maxDegree
        have : IsEmpty (Fin m) := by rw [hm0]; infer_instance
        simp
      omega
    · have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
      obtain ⟨a, ha⟩ := Gc.exists_maximal_degree_vertex
      rw [ha]
      exact hdeg_le a
  -- Vizing's theorem on `Gc` gives a proper `(q / 2)`-edge coloring `ψ`
  let K := q / 2
  have hK_pos : 0 < K := by omega
  obtain ⟨ψ, hψ⟩ := (vizing_edge_coloring m Gc).mono hGc_maxdeg
  -- Sum of degrees in `Gc` equals `2 * Gc.edgeFinset.card` AND equals `m * (m - q) + cutCount G D`
  have htwice_edges : 2 * (Gc.edgeFinset.card : ℤ) =
      (m : ℤ) * ((m : ℤ) - (q : ℤ)) + (cutCount G D : ℤ) := by
    have hhs : ∑ a : Fin m, Gc.degree a = 2 * Gc.edgeFinset.card :=
      sum_degrees_eq_twice_card_edges Gc
    have hhsZ : (∑ a : Fin m, (Gc.degree a : ℤ)) = 2 * (Gc.edgeFinset.card : ℤ) := by
      exact_mod_cast hhs
    rw [← hhsZ, cutCount_eq_sum_degOut G D]
    have hsum_degOut : (∑ u ∈ D, (degOut G D u : ℤ)) = ∑ a : Fin m, (degOut G D (eD a).1 : ℤ) := by
      symm
      refine Finset.sum_bij (fun a _ => (eD a).1) (fun a _ => (eD a).2)
        (fun a₁ _ a₂ _ h => eD.injective (Subtype.ext h))
        (fun u hu => ⟨eD.symm ⟨u, hu⟩, Finset.mem_univ _, by
          rw [Equiv.apply_symm_apply]⟩) (fun _ _ => rfl)
    push_cast
    rw [hsum_degOut]
    have hconst : (m : ℤ) * ((m : ℤ) - (q : ℤ)) = ∑ _a : Fin m, ((m : ℤ) - (q : ℤ)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 := hGc_deg a
    have h2 := degIn_add_degOut G hreg D (eD a).1
    omega
  -- By averaging over the `K` color classes of `ψ`, pick a largest matching `M_edges`
  let colClass : Fin K → Finset Gc.edgeSet := fun c => Finset.univ.filter fun e => ψ e = c
  have hcard_edge_eq : Fintype.card Gc.edgeSet = Gc.edgeFinset.card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun e _ => (e : Sym2 (Fin m)))
      (fun e _ => Gc.mem_edgeFinset.2 e.2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun e he => ⟨⟨e, Gc.mem_edgeFinset.1 he⟩, Finset.mem_univ _, rfl⟩)
  have hsum_classes : ∑ c : Fin K, (colClass c).card = Gc.edgeFinset.card := by
    have h1 : (Finset.univ.biUnion colClass).card = ∑ c : Fin K, (colClass c).card := by
      refine Finset.card_biUnion fun c₁ _ c₂ _ hne => ?_
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro e h1 h2
      exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    have h2 : Finset.univ.biUnion colClass = (Finset.univ : Finset Gc.edgeSet) := by
      ext e
      simp [colClass]
    rw [← h1, h2, Finset.card_univ, hcard_edge_eq]
  obtain ⟨c₀, _, hc₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin K))
    (fun c => (colClass c).card) ⟨⟨0, hK_pos⟩, Finset.mem_univ _⟩
  let M_edges := colClass c₀
  have hM_avg : Gc.edgeFinset.card ≤ K * M_edges.card := by
    rw [← hsum_classes]
    calc
      ∑ c : Fin K, (colClass c).card ≤ ∑ _c : Fin K, M_edges.card :=
        Finset.sum_le_sum fun c hc => hc₀_max c hc
      _ = K * M_edges.card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- Hence `|M_edges| ≥ (m - q) + cutCount G D / q`
  have hM_ge_real : ((m : ℝ) - (q : ℝ)) + (cutCount G D : ℝ) / (q : ℝ) ≤ (M_edges.card : ℝ) := by
    have h2K : 2 * K ≤ q := by omega
    have hmul_Z : (q : ℤ) * ((m : ℤ) - (q : ℤ)) + (cutCount G D : ℤ) ≤ (q : ℤ) * (M_edges.card : ℤ) := by
      have hsq : (0 : ℤ) ≤ ((m : ℤ) - (q : ℤ)) ^ 2 := sq_nonneg _
      have hm_sq : (q : ℤ) * ((m : ℤ) - (q : ℤ)) + (cutCount G D : ℤ) ≤ 2 * (Gc.edgeFinset.card : ℤ) := by
        nlinarith only [htwice_edges, hsq]
      have hK_Z : 2 * (Gc.edgeFinset.card : ℤ) ≤ 2 * (K : ℤ) * (M_edges.card : ℤ) := by
        have hM_Z : (Gc.edgeFinset.card : ℤ) ≤ (K : ℤ) * (M_edges.card : ℤ) := by exact_mod_cast hM_avg
        linarith
      have h2K_Z : 2 * (K : ℤ) ≤ (q : ℤ) := by exact_mod_cast h2K
      have hM0 : (0 : ℤ) ≤ (M_edges.card : ℤ) := Nat.cast_nonneg _
      nlinarith only [hm_sq, hK_Z, h2K_Z, hM0]
    have hmul_R : (q : ℝ) * ((m : ℝ) - (q : ℝ)) + (cutCount G D : ℝ) ≤ (q : ℝ) * (M_edges.card : ℝ) := by
      exact_mod_cast hmul_Z
    have hdiv : ((m : ℝ) - (q : ℝ)) + (cutCount G D : ℝ) / (q : ℝ) =
        ((q : ℝ) * ((m : ℝ) - (q : ℝ)) + (cutCount G D : ℝ)) / (q : ℝ) := by
      field_simp
    rw [hdiv, div_le_iff₀ hq_pos]
    linarith
  -- Select `r = ⌈(m - q) + cutCount G D / q⌉` edges from `M_edges`
  let target : ℝ := ((m : ℝ) - (q : ℝ)) + (cutCount G D : ℝ) / (q : ℝ)
  let r : ℕ := Nat.ceil target
  have hr_le_M : r ≤ M_edges.card := Nat.ceil_le.2 hM_ge_real
  obtain ⟨M_sub, hM_sub, hM_card⟩ := Finset.exists_subset_card_eq hr_le_M
  let pairOf : Gc.edgeSet → Finset (Fin N) := fun e =>
    Sym2.lift ⟨fun a b => {(eD a).1, (eD b).1}, fun a b => Finset.pair_comm _ _⟩ e.1
  have hpair_props : ∀ e : Gc.edgeSet,
      pairOf e ⊆ D ∧ (pairOf e).card = 2 ∧
      (∀ u ∈ pairOf e, ∀ v ∈ pairOf e, ¬ G.Adj u v) ∧
      (∀ u : Fin N, u ∈ pairOf e ↔ ∃ a : Fin m, a ∈ (e : Sym2 (Fin m)) ∧ (eD a).1 = u) := by
    intro ⟨z, hz⟩
    induction z using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b ∧ ¬ G.Adj (eD a).1 (eD b).1 := Gc.mem_edgeSet.1 hz
      have hne_N : (eD a).1 ≠ (eD b).1 := fun h => hab.1 (eD.injective (Subtype.ext h))
      refine ⟨?_, Finset.card_pair hne_N, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hb
        · exact (eD a).2
        · rw [Finset.mem_singleton.1 hb]; exact (eD b).2
      · intro u hu v hv
        rcases Finset.mem_insert.1 hu with rfl | hu2 <;>
        rcases Finset.mem_insert.1 hv with rfl | hv2
        · exact G.loopless.irrefl _
        · rw [Finset.mem_singleton.1 hv2]; exact hab.2
        · rw [Finset.mem_singleton.1 hu2]; exact fun h => hab.2 h.symm
        · rw [Finset.mem_singleton.1 hu2, Finset.mem_singleton.1 hv2]; exact G.loopless.irrefl _
      · intro u
        change u ∈ ({(eD a).1, (eD b).1} : Finset (Fin N)) ↔ ∃ c : Fin m, c ∈ s(a, b) ∧ (eD c).1 = u
        simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.mem_iff]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨a, Or.inl rfl, rfl⟩
          · exact ⟨b, Or.inr rfl, rfl⟩
        · rintro ⟨c, rfl | rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
  have hpair_disj_M : ∀ e₁ ∈ M_sub, ∀ e₂ ∈ M_sub, e₁ ≠ e₂ → Disjoint (pairOf e₁) (pairOf e₂) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    obtain ⟨a₁, ha1, rfl⟩ := (hpair_props e₁).2.2.2 u |>.1 hu1
    obtain ⟨a₂, ha2, hEq⟩ := (hpair_props e₂).2.2.2 _ |>.1 hu2
    have ha_eq : a₁ = a₂ := eD.injective (Subtype.ext hEq.symm)
    subst ha_eq
    have hc1 : ψ e₁ = c₀ := (Finset.mem_filter.1 (hM_sub he₁)).2
    have hc2 : ψ e₂ = c₀ := (Finset.mem_filter.1 (hM_sub he₂)).2
    exact hψ e₁ e₂ hne ⟨a₁, ha1, ha2⟩ (hc1.trans hc2.symm)
  let pairRows : Finset (Finset (Fin N)) := M_sub.image pairOf
  have hpairRows_card : pairRows.card = r := by
    rw [← hM_card]
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
    by_contra hne
    have hdisj := hpair_disj_M e₁ he₁ e₂ he₂ hne
    have hne_p : (pairOf e₁).Nonempty := Finset.card_pos.1 (by rw [(hpair_props e₁).2.1]; omega)
    obtain ⟨u, hu⟩ := hne_p
    exact Finset.disjoint_left.1 hdisj hu (heq ▸ hu)
  let pairedVerts : Finset (Fin N) := pairRows.biUnion id
  have hpaired_sub : pairedVerts ⊆ D := by
    intro u hu
    rcases Finset.mem_biUnion.1 hu with ⟨P, hP, huP⟩
    rcases Finset.mem_image.1 hP with ⟨e, _, rfl⟩
    exact (hpair_props e).1 huP
  have hpaired_card : pairedVerts.card = 2 * r := by
    have hpair_pw : Set.Pairwise (pairRows : Set (Finset (Fin N))) Disjoint := by
      intro P₁ hP₁ P₂ hP₂ hne
      rcases Finset.mem_image.1 hP₁ with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.1 hP₂ with ⟨e₂, he₂, rfl⟩
      exact hpair_disj_M e₁ he₁ e₂ he₂ (fun h => hne (congrArg pairOf h))
    dsimp only [pairedVerts]
    rw [Finset.card_biUnion (t := id) (fun P₁ hP₁ P₂ hP₂ hne => hpair_pw hP₁ hP₂ hne)]
    dsimp only [id]
    calc
      ∑ P ∈ pairRows, P.card = ∑ _P ∈ pairRows, 2 := by
        refine Finset.sum_congr rfl fun P hP => ?_
        rcases Finset.mem_image.1 hP with ⟨e, _, rfl⟩
        exact (hpair_props e).2.1
      _ = 2 * pairRows.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = 2 * r := by rw [hpairRows_card]
  -- Partition `unpaired = D \ pairedVerts` into early singletons (`degOut > ζ q`) and `lateVerts`
  let unpaired : Finset (Fin N) := D \ pairedVerts
  let earlySingVerts : Finset (Fin N) := unpaired.filter fun v => p.ζ * (q : ℝ) < (degOut G D v : ℝ)
  let lateVerts : Finset (Fin N) := unpaired.filter fun v => (degOut G D v : ℝ) ≤ p.ζ * (q : ℝ)
  let singRows : Finset (Finset (Fin N)) := earlySingVerts.image fun v => ({v} : Finset (Fin N))
  let earlyRows : Finset (Finset (Fin N)) := pairRows ∪ singRows
  have hrows_disj_ps : Disjoint pairRows singRows := by
    rw [Finset.disjoint_left]; intro R h1 h2
    rcases Finset.mem_image.1 h1 with ⟨e, _, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨v, _, hv⟩
    have hcard := (hpair_props e).2.1
    rw [← hv, Finset.card_singleton] at hcard
    omega
  have hsing_card : singRows.card = earlySingVerts.card :=
    Finset.card_image_of_injective _ fun _ _ h => Finset.singleton_injective h
  have hunpaired_card : unpaired.card = m - 2 * r := by
    rw [Finset.card_sdiff_of_subset hpaired_sub, hpaired_card]
  have h2r_le_m : 2 * r ≤ m := by
    rw [← hpaired_card]
    exact Finset.card_le_card hpaired_sub
  have hunpaired_split : earlySingVerts.card + lateVerts.card = unpaired.card := by
    have hd' : Disjoint earlySingVerts lateVerts := by
      rw [Finset.disjoint_left]; intro v h1 h2
      linarith [(Finset.mem_filter.1 h1).2, (Finset.mem_filter.1 h2).2]
    have hu' : earlySingVerts ∪ lateVerts = unpaired := by
      ext v
      simp only [earlySingVerts, lateVerts, Finset.mem_union, Finset.mem_filter]
      by_cases hv : v ∈ unpaired
      · by_cases hlt : p.ζ * (q : ℝ) < (degOut G D v : ℝ)
        · simp [hv, hlt]
        · have hle : (degOut G D v : ℝ) ≤ p.ζ * (q : ℝ) := le_of_not_gt hlt
          simp [hv, hle]
      · simp [hv]
    rw [← Finset.card_union_of_disjoint hd', hu']
  have hnonempty_count : earlyRows.card + lateVerts.card = m - r := by
    rw [Finset.card_union_of_disjoint hrows_disj_ps, hpairRows_card, hsing_card]
    omega
  have hm_sub_r_le_q : m - r ≤ q := by
    have hr_ge : target ≤ (r : ℝ) := Nat.le_ceil target
    have hcut0 : (0 : ℝ) ≤ (cutCount G D : ℝ) / (q : ℝ) := by positivity
    have hreal2 : (m : ℝ) ≤ (q : ℝ) + (r : ℝ) := by
      dsimp only [target] at hr_ge; linarith
    have hnat : m ≤ q + r := by exact_mod_cast hreal2
    omega
  let numEmpty : ℕ := q - (m - r)
  have hrow_count : earlyRows.card + lateVerts.card + numEmpty = q := by
    rw [hnonempty_count]; omega
  have hempty_ge : (cutCount G D : ℝ) / (q : ℝ) ≤ (numEmpty : ℝ) := by
    have hr_ge : target ≤ (r : ℝ) := Nat.le_ceil target
    have hr_le_m : r ≤ m := by omega
    have hcast : (numEmpty : ℝ) = (q : ℝ) - ((m : ℝ) - (r : ℝ)) := by
      have h1 : numEmpty + (m - r) = q := by omega
      have h2 : (m - r) + r = m := Nat.sub_add_cancel hr_le_m
      have h1R : (numEmpty : ℝ) + ((m - r : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast h1
      have h2R : ((m - r : ℕ) : ℝ) + (r : ℝ) = (m : ℝ) := by exact_mod_cast h2
      linarith
    dsimp only [target] at hr_ge
    linarith
  have hD_sdiff_late : D \ lateVerts = pairedVerts ∪ earlySingVerts := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union, lateVerts, earlySingVerts, unpaired,
      Finset.mem_filter]
    by_cases hvD : v ∈ D <;> by_cases hvP : v ∈ pairedVerts
    · simp [hvD, hvP]
    · by_cases hlt : p.ζ * (q : ℝ) < (degOut G D v : ℝ)
      · have hnot : ¬ (degOut G D v : ℝ) ≤ p.ζ * (q : ℝ) := not_le.2 hlt
        simp [hvD, hvP, hlt, hnot]
      · have hle : (degOut G D v : ℝ) ≤ p.ζ * (q : ℝ) := le_of_not_gt hlt
        simp [hvD, hvP, hlt, hle]
    · exact absurd (hpaired_sub hvP) hvD
    · simp [hvD, hvP]
  have hps_vert_disj : Disjoint pairedVerts earlySingVerts := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 h2).1).2 h1
  have hearly_members_le : (((D \ lateVerts).card : ℕ) : ℝ) ≤ (51 : ℝ) / 1000 * p.ζ * (q : ℝ) := by
    rw [hD_sdiff_late, Finset.card_union_of_disjoint hps_vert_disj, hpaired_card]
    push_cast
    have hr_hi : (r : ℝ) ≤ (p.K + p.ε₀ / TCC4Params.a) * (q : ℝ) + 1 := by
      have hcut_div : (cutCount G D : ℝ) / (q : ℝ) ≤ p.K * (q : ℝ) := by
        rw [div_le_iff₀ hq_pos]
        nlinarith only [hcut_le]
      have htarget_hi : target ≤ (p.K + p.ε₀ / TCC4Params.a) * (q : ℝ) := by
        dsimp only [target]
        linarith only [hcard_hi, hcut_div]
      by_cases hpos : 0 < target
      · have hceil := Nat.ceil_lt_add_one hpos.le
        linarith
      · have h0 : r = 0 := Nat.ceil_eq_zero.2 (le_of_not_gt hpos)
        rw [h0, Nat.cast_zero]
        have hK0 : 0 ≤ p.K := p.K_pos.le
        have ha0 : (0 : ℝ) < TCC4Params.a := by rw [ha_eq]; norm_num
        have hdiv0 : 0 ≤ p.ε₀ / TCC4Params.a := div_nonneg hε_pos.le ha0.le
        nlinarith only [hK0, hdiv0, hq_pos]
    have hsing_hi : (earlySingVerts.card : ℝ) ≤ p.K / p.ζ * (q : ℝ) := by
      have h1 : p.ζ * (q : ℝ) * (earlySingVerts.card : ℝ) ≤ ∑ v ∈ earlySingVerts, (degOut G D v : ℝ) := by
        calc
          p.ζ * (q : ℝ) * (earlySingVerts.card : ℝ)
            = ∑ _v ∈ earlySingVerts, p.ζ * (q : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ earlySingVerts, (degOut G D v : ℝ) :=
                Finset.sum_le_sum fun v hv => le_of_lt (Finset.mem_filter.1 hv).2
      have h2 : ∑ v ∈ earlySingVerts, degOut G D v ≤ cutCount G D := by
        rw [cutCount_eq_sum_degOut G D]
        exact Finset.sum_le_sum_of_subset fun v hv => (Finset.mem_sdiff.1 (Finset.mem_filter.1 hv).1).1
      have h2R : (∑ v ∈ earlySingVerts, (degOut G D v : ℝ)) ≤ (cutCount G D : ℝ) := by exact_mod_cast h2
      have h3 : p.ζ * (q : ℝ) * (earlySingVerts.card : ℝ) ≤ p.K * ((q : ℝ) ^ 2) := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hζ_pos]
      nlinarith only [h3, hq_pos]
    exact early_members_arith p hd_big hr_hi hsing_hi
  refine ⟨{
    earlyRows := earlyRows
    lateVerts := lateVerts
    numEmpty := numEmpty
    hrow_sub := fun R hR => by
      rcases Finset.mem_union.1 hR with hP | hS
      · rcases Finset.mem_image.1 hP with ⟨e, _, rfl⟩; exact (hpair_props e).1
      · rcases Finset.mem_image.1 hS with ⟨v, hv, rfl⟩
        exact Finset.singleton_subset_iff.2 (Finset.mem_sdiff.1 (Finset.mem_filter.1 hv).1).1
    hrow_card_lo := fun R hR => by
      rcases Finset.mem_union.1 hR with hP | hS
      · rcases Finset.mem_image.1 hP with ⟨e, _, rfl⟩; rw [(hpair_props e).2.1]; omega
      · rcases Finset.mem_image.1 hS with ⟨v, _, rfl⟩; simp
    hrow_card_hi := fun R hR => by
      rcases Finset.mem_union.1 hR with hP | hS
      · rcases Finset.mem_image.1 hP with ⟨e, _, rfl⟩; rw [(hpair_props e).2.1]
      · rcases Finset.mem_image.1 hS with ⟨v, _, rfl⟩; simp
    hrow_disj := fun R₁ hR₁ R₂ hR₂ hne => by
      rcases Finset.mem_union.1 hR₁ with hP1 | hS1 <;>
      rcases Finset.mem_union.1 hR₂ with hP2 | hS2
      · rcases Finset.mem_image.1 hP1 with ⟨e₁, he₁, rfl⟩
        rcases Finset.mem_image.1 hP2 with ⟨e₂, he₂, rfl⟩
        exact hpair_disj_M e₁ he₁ e₂ he₂ (fun h => hne (congrArg pairOf h))
      · rcases Finset.mem_image.1 hS2 with ⟨v, hv, rfl⟩
        rw [Finset.disjoint_singleton_right]
        intro hvR1
        exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hv).1).2
          (Finset.mem_biUnion.2 ⟨R₁, hP1, hvR1⟩)
      · rcases Finset.mem_image.1 hS1 with ⟨v, hv, rfl⟩
        rw [Finset.disjoint_singleton_left]
        intro hvR2
        exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hv).1).2
          (Finset.mem_biUnion.2 ⟨R₂, hP2, hvR2⟩)
      · rcases Finset.mem_image.1 hS1 with ⟨v₁, _, rfl⟩
        rcases Finset.mem_image.1 hS2 with ⟨v₂, _, rfl⟩
        rw [Finset.disjoint_singleton]
        intro h; exact hne (congrArg (fun x => ({x} : Finset (Fin N))) h)
    hrow_indep := fun R hR u hu v hv => by
      rcases Finset.mem_union.1 hR with hP | hS
      · rcases Finset.mem_image.1 hP with ⟨e, _, rfl⟩; exact (hpair_props e).2.2.1 u hu v hv
      · rcases Finset.mem_image.1 hS with ⟨w, _, rfl⟩
        rw [Finset.mem_singleton.1 hu, Finset.mem_singleton.1 hv]
        exact G.loopless.irrefl w
    hlate_def := fun v => by
      simp only [lateVerts, unpaired, Finset.mem_filter, Finset.mem_sdiff, earlyRows,
        Finset.mem_union, pairRows, singRows, Finset.mem_image]
      constructor
      · rintro ⟨⟨hvD, hvNotP⟩, hdeg⟩
        refine ⟨hvD, fun R hR hvR => ?_⟩
        rcases hR with ⟨e, he, rfl⟩ | ⟨w, hw, rfl⟩
        · exact hvNotP (Finset.mem_biUnion.2 ⟨pairOf e, Finset.mem_image.2 ⟨e, he, rfl⟩, hvR⟩)
        · rw [Finset.mem_singleton.1 hvR] at hdeg
          linarith [(Finset.mem_filter.1 hw).2]
      · rintro ⟨hvD, hnotR⟩
        have hvNotP : v ∉ pairedVerts := by
          intro hvP
          rcases Finset.mem_biUnion.1 hvP with ⟨R, hR, hvR⟩
          exact hnotR R (Or.inl (Finset.mem_image.1 hR)) hvR
        refine ⟨⟨hvD, hvNotP⟩, ?_⟩
        by_contra hgt
        push Not at hgt
        have hvSing : v ∈ earlySingVerts :=
          Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hvD, hvNotP⟩, hgt⟩
        exact hnotR {v} (Or.inr ⟨v, hvSing, rfl⟩) (Finset.mem_singleton_self v)
    hrow_count := hrow_count
    hempty_ge := hempty_ge
    hearly_members_le := hearly_members_le
    hlate_ext_deg := fun v hv => (Finset.mem_filter.1 hv).2 }⟩

end BlockRows

end TCC4.M1
