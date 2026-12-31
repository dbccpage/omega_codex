import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.MarkingSections
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Cover.Sheaves
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Finset
open AbelianMotives (Z kappa logPrime QGroup)
open ShtukaTheory.Scaling (Slot step step_mono step_top step_push gap_stair gap_le_sum sum_tail_le exists_cut_ht gap_step_le)

variable {𝒲 : HeightedPlaceSystem} {X : Colours 𝒲} {k : ℕ} {p : Nat.Primes} {N : OpenNormalSubgroup GalQ} {S : Stage X k p N}
  {Ω : Type} [Finite Ω] [Nonempty Ω] (M : StageLattice S Ω) {q : Nat.Primes} {T T' : M.V}

theorem slot (h : M.Left T) : Slot M.right ⊤ T := ⟨le_top, M.indep M.left_top, M.indep h⟩

theorem slotAt (x : S.Pl q) (Δ) (h : M.Left T) : Slot (M.rightAt x Δ) (M.sp x Δ ⊤) (M.sp x Δ T) :=
  ⟨(M.sp x Δ).mono le_top, M.indepAt x Δ M.left_top, M.indepAt x Δ h⟩

theorem sp_sup_right_eq (x : S.Pl q) (Δ) (h : M.Left T) (Y) :
    M.sp x Δ (T ⊔ M.right Y) = M.sp x Δ T ⊔ M.rightAt x Δ ((𝒲.red (S.pl x) Δ).sub Y) := by
  simpa [Scaling.cond, (M.sp x Δ).top] using
    (slot M h).map_cond (M.grade x Δ) ((𝒲.red (S.pl x) Δ).grade Ω) (M.right_stability x Δ) (slotAt M x Δ h) Y

theorem rk_sp_eq (x : S.Pl q) (Δ Y) : GaussianFoundations.rk (M.sp x Δ Y) = GaussianFoundations.rk Y := (M.grade x Δ).rk_eq Y

theorem sup_inf_le (h : M.Left T) (h' : M.Left T') (Y) : (T ⊔ M.right Y) ⊓ T' ≤ T ⊓ T' ⊔ M.right Y := by
  have le : T ⊓ T' ⊔ T' ⊓ M.right Y ≤ (T ⊔ M.right Y) ⊓ T' := by order
  have val (a b : M.V) : GaussianFoundations.rk (a ⊔ b) = GaussianFoundations.rk a + GaussianFoundations.rk b - GaussianFoundations.rk (a ⊓ b) := by linarith [GaussianFoundations.excess_eq_rank_sub_rank_inf₂ a b, FiniteCoverTheory.Flags.excess_eq_rank_sup_sub a b]
  refine le_trans (GaussianFoundations.excess_eq_zero₂.1 ?_) (by order : T ⊓ T' ⊔ T' ⊓ M.right Y ≤ _)
  have a := val (T ⊔ M.right Y) T'
  rw [sup_right_comm, val (T ⊔ T'), M.indep (M.left_sup h h'), val T, val T, M.indep h] at a
  rw [GaussianFoundations.excess_of_ge₂ le, val, show T ⊓ T' ⊓ (T' ⊓ M.right Y) = T ⊓ T' ⊓ M.right Y by order, M.indep h', M.indep (M.left_inf h h')]
  linarith

theorem ht_inf (Y Y' : M.V) : M.ht (Y ⊓ Y') ≤ M.ht Y + M.ht Y' := le_self_add.trans (M.det ∅ Y Y' one_pos)

theorem exists_loss {ι : Type} {Δ : ℝ} (hΔ : 0 < Δ) (s : Finset ι) (Y : ι → M.V) :
    ∃ e : S.Pl p → ℝ, Measurable e ∧ M.ht (s.inf Y) + ∫⁻ x, .ofReal (Δ * e x) ∂S.law p ≤ ∑ i ∈ s, M.ht (Y i) ∧
      ∀ x (g : GaussianFoundations.Flag.Map M.V M.V), GaussianFoundations.Flag.Map.IsEmb g → (∀ Y Y', GaussianFoundations.rk (M.sp x Δ (g Y) ⊓ M.sp x Δ (g Y')) = GaussianFoundations.rk (M.sp x Δ Y ⊓ M.sp x Δ Y')) →
      GaussianFoundations.exc (s.inf fun i => M.sp x Δ (g (Y i))) (M.sp x Δ (g (s.inf Y))) ≤ e x := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, measurable_const, by simp [M.ht_top], fun x g hg _ => by simp⟩
  | cons i s hi ih =>
    obtain ⟨e, m, int, h⟩ := ih
    simp only [inf_cons, sum_cons]
    let l (x : S.Pl p) := GaussianFoundations.rk (M.sp x Δ (Y i) ⊓ M.sp x Δ (s.inf Y)) - GaussianFoundations.rk (Y i ⊓ s.inf Y)
    refine ⟨fun x => e x + l x, m.add ((M.measurable ..).sub_const _), ?_, fun x g hg k => ?_⟩
    · have : ∫⁻ x, .ofReal (Δ * (e x + l x)) ∂S.law p ≤ ∫⁻ x, .ofReal (Δ * l x) ∂S.law p + ∫⁻ x, .ofReal (Δ * e x) ∂S.law p := by
        rw [← lintegral_add_right _ (m.const_mul Δ).ennreal_ofReal]
        exact lintegral_mono fun x => by rw [add_comm, mul_add]; exact ENNReal.ofReal_add_le
      grw [this, ← int, ← add_assoc, ← add_assoc]
      gcongr ?_ + _
      simpa only [sum_singleton] using M.det {p} (Y i) (s.inf Y) hΔ
    · have a := GaussianFoundations.excess_of_ge₂ ((M.sp x Δ).inf_le (g (Y i)) (g (s.inf Y)))
      rw [k, rk_sp_eq, ← hg.inf, hg.rk_eq] at a
      exact (GaussianFoundations.excess_triangle₄ _ (M.sp x Δ (g (Y i)) ⊓ M.sp x Δ (g (s.inf Y))) _).trans
        (add_le_add ((FiniteCoverTheory.Flags.exc_inf_inf_le ..).trans (h x g hg k)) a.le)

variable {n : ℕ} {μ : Fin n → ℝ} {K : Fin n → ℝ → M.V} {C : Fin n → 𝒲.Flag Ω} {H H' δ : ℝ}

structure Solves (μ : Fin n → ℝ) (K : Fin n → ℝ → M.V) (C : Fin n → 𝒲.Flag Ω) (H δ : ℝ) (Y : M.V) : Prop where
  ht : M.ht Y ≤ .ofReal H
  corank : 1 - GaussianFoundations.rk Y ≤ ∑ i, μ i * -GaussianFoundations.Flag.mean (C i)
  le (i) : ∀ u > 0, Y ≤ K i u ⊔ M.right (step (C i) (u + 4 * δ))

variable {M} (h : ∀ i, M.Curve (K i) (μ i) H') (μ0 : ∀ i, 0 ≤ μ i) (μ1 : ∑ i, μ i ≤ 1) (cap : ∀ i, (C i ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)))
  (H0 : 0 ≤ H) (H1 : 0 ≤ H') {m : ℕ} (hδ : 0 < δ) (hm : m * δ = 1)
include h μ0 μ1 cap H0 H1 hδ hm

theorem solves {u : Fin n → ℕ → ℝ} (mono : ∀ i, Monotone (u i)) (hu : ∀ i (t : ℕ), (t + 1) * δ ≤ u i t ∧ u i t ≤ (t + 4) * δ)
    (low : ∀ i t, 𝒲.ht (step (C i) (u i t)) ≤ .ofReal (H / δ)) :
    let Y (x : Fin n × ℕ) := K x.1 ((x.2 + 1 : ℕ) * δ) ⊔ M.right (step (C x.1) (u x.1 x.2))
    ∑ x ∈ univ ×ˢ range m, M.ht (Y x) ≤ .ofReal (m * (n * H' + H / δ)) ∧
      Solves M μ K C (m * (n * H' + H / δ)) δ ((univ ×ˢ range m).inf Y) := by
  intro Y
  have hts : ∑ x ∈ univ ×ˢ range m, M.ht (Y x) ≤ .ofReal (m * (n * H' + H / δ)) := by
    have e : ∑ x ∈ univ ×ˢ range m, (H' + μ x.1 * (H / δ)) ≤ m * (n * H' + H / δ) := by
      simp only [sum_product_right, sum_const, card_range, nsmul_eq_mul]
      grw [sum_add_distrib, ← sum_mul, μ1]
      simp
    grw [← e, ENNReal.ofReal_sum_of_nonneg fun x hx => by have := μ0 x.1; positivity]
    refine sum_le_sum fun ⟨i, t⟩ hx => ?_
    have le : (t + 1 : ℕ) * δ ≤ 1 := hm ▸ by gcongr; exact mem_range.1 (mem_product.1 hx).2
    have rk : 1 - GaussianFoundations.rk (K i ((t + 1 : ℕ) * δ)) ≤ μ i := by
      linarith [(h i).rank ((t + 1 : ℕ) * δ) (by positivity), mul_le_of_le_one_right (μ0 i) le]
    have := μ0 i
    refine (M.ht_cond ((h i).left _) (ne_top_of_le_ne_top (by simp) (low i t))).trans ?_
    grw [(h i).ht, rk, low i t, ← ENNReal.ofReal_mul this, ← ENNReal.ofReal_add H1 (by positivity)]
  refine ⟨hts, ?_, ?_, fun i x hx => ?_⟩
  · obtain ⟨e, -, int, -⟩ := exists_loss M one_pos (univ ×ˢ range m) Y
    exact (le_self_add.trans int).trans hts
  · rw [← M.total_eq, ← GaussianFoundations.excess_of_ge₂ le_top, inf_product_left]
    refine (gap_le_sum ..).trans (sum_le_sum fun i _ => ?_)
    have := gap_stair (T := fun t => K i (t * δ)) (X := fun t => step (C i) (u i t)) (μ := μ i * δ) (𝒲.total_eq Ω)
      (fun t => slot M ((h i).left _)) (fun a b l => (h i).anti (by gcongr)) ((step_mono _).comp (mono i)) (fun t => by
        rw [GaussianFoundations.excess_of_ge₂ le_top, M.total_eq]
        linarith [(h i).rank (t * δ) (by positivity)]) m
    simp only [Scaling.stair, Scaling.cond, top_inf_eq, mul_assoc] at this
    exact this.trans (mul_le_mul_of_nonneg_left (sum_tail_le (𝒲.total_eq Ω) (cap i) hδ.le (fun t => (hu i t).1) m) (μ0 i))
  · rcases le_or_gt 1 x with big | small
    · simp [step_top (cap i) (show 1 ≤ x + 4 * δ by linarith)]
    obtain ⟨t, l, r⟩ : ∃ t : ℕ, t * δ ≤ x ∧ x < (t + 1) * δ :=
      ⟨_, (le_div_iff₀ hδ).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one _)⟩
    have : (t : ℝ) < m := by nlinarith
    exact (inf_le (b := (i, t)) (mem_product.2 ⟨mem_univ _, mem_range.2 (mod_cast this)⟩)).trans
      (sup_le_sup ((h i).anti (by simpa using r.le)) (OrderHomClass.mono M.right (step_mono _ (by linarith [(hu i t).2]))))

theorem exists_solves (height : ∀ i, 𝒲.height (C i) ≤ .ofReal H) : let B := m * (n * H' + H / δ)
    ∃ Y Y', Solves M μ K C B δ Y ∧ Solves M μ K C B δ Y' ∧ ∀ Δ > 0, ∃ e : S.Pl p → ℝ, Measurable e ∧
      ∫⁻ x, .ofReal (Δ * e x) ∂S.law p ≤ .ofReal B ∧ ∀ x (γ : Ω ≃ Ω) (g : GaussianFoundations.Flag.Map M.V M.V), GaussianFoundations.Flag.Map.IsEmb g →
      (∀ T, M.Left T → g T = T) → (∀ Y, g (M.right Y) = M.right (𝒲.map γ Y)) →
      (∀ Y Y', GaussianFoundations.rk (M.sp x Δ (g Y) ⊓ M.sp x Δ (g Y')) = GaussianFoundations.rk (M.sp x Δ Y ⊓ M.sp x Δ Y')) →
      (∀ i, SingleIndex.dAt (S.pl x) Δ (C i) (𝒲.move γ (C i)) ≤ δ ^ 3) → GaussianFoundations.exc (M.sp x Δ Y) (M.sp x Δ (g Y')) ≤ δ + e x := by
  have ex (i) (t : ℕ) : ∃ u, (t + 1) * δ ≤ u ∧ u ≤ (t + 2) * δ ∧ 𝒲.ht (step (C i) u) ≤ .ofReal (H / δ) := by
    obtain ⟨x, ⟨a, b⟩, c⟩ := exists_cut_ht (height i) hδ (-((t + 2) * δ))
    exact ⟨-x, by linarith, by linarith, by rwa [step, neg_neg]⟩
  choose u l r low using ex
  have mono (i) : Monotone (u i) := monotone_nat_of_le_succ fun t => by
    have := l i (t + 1); push_cast at this; linarith [r i t]
  have l2 (i) (t : ℕ) : (t + 3) * δ ≤ u i (t + 2) := by have := l i (t + 2); push_cast at this; linarith
  obtain ⟨-, hN⟩ := solves h μ0 μ1 cap H0 H1 hδ hm mono (fun i t => ⟨l i t, by linarith [r i t]⟩) low
  obtain ⟨hts, hN'⟩ := solves h μ0 μ1 cap H0 H1 hδ hm (u := fun i t => u i (t + 2)) (fun i a b l => mono i (by omega))
    (fun i t => ⟨by linarith [l2 i t], by have := r i (t + 2); push_cast at this; linarith⟩) fun i t => low i _
  refine ⟨_, _, hN, hN', fun Δ hΔ => ?_⟩
  set Y := fun x : Fin n × ℕ => K x.1 ((x.2 + 1 : ℕ) * δ) ⊔ M.right (step (C x.1) (u x.1 (x.2 + 2)))
  obtain ⟨e, me, int, he⟩ := exists_loss M hΔ (univ ×ˢ range m) Y
  refine ⟨e, me, (le_add_self.trans int).trans hts, fun x γ g hg fix right keep near => ?_⟩
  refine (GaussianFoundations.excess_triangle₄ _ _ _).trans (add_le_add ?_ (he x g hg keep))
  have e : ∑ x ∈ univ ×ˢ range m, μ x.1 * δ ^ 2 ≤ δ := by
    simp only [sum_product_right, sum_const, card_range, nsmul_eq_mul]
    grw [← sum_mul, μ1]
    nlinarith
  refine ((gap_le_sum ..).trans (sum_le_sum fun ⟨i, t⟩ hx => ?_)).trans e
  have le : (t + 1 : ℕ) * δ ≤ 1 := hm ▸ by gcongr; exact mem_range.1 (mem_product.1 hx).2
  have L := (h i).left ((t + 1 : ℕ) * δ)
  have key := (slotAt M x Δ L).gap_cond
  rw [GaussianFoundations.excess_of_ge₂ ((M.sp x Δ).mono le_top), rk_sp_eq, rk_sp_eq, M.total_eq] at key
  simp only [Scaling.cond, (M.sp x Δ).top, top_inf_eq] at key
  refine (FiniteCoverTheory.Flags.excess_mono_left ((M.sp x Δ).mono (inf_le hx)) _).trans ?_
  have s₁ (y : 𝒲.Flag Ω) (v) : 𝒲.map γ (step y v) = step (𝒲.move γ y) v := by
    rw [𝒲.move_eq, step_push (𝒲.embed_map γ).toIsSpec, 𝒲.coe_mapM]
  have s₂ (y : 𝒲.Flag Ω) (v) : (𝒲.red (S.pl x) Δ).sub (step y v) = step ((𝒲.red (S.pl x) Δ).flag y) v := by
    rw [System.Hom.flag_eq_map, step_push ((𝒲.red (S.pl x) Δ).grade Ω), System.Hom.coe_subFlagMap₂]
  simp only [Y, hg.sup, fix _ L, right, sp_sup_right_eq M x Δ L, key, s₁, s₂]
  refine mul_le_mul ?_ (le_of_mul_le_mul_left (((gap_step_le _ _ hδ.le (by linarith [r i t, l2 i t])).trans
    (near i)).trans_eq (by ring)) hδ) (GaussianFoundations.exc_nonneg _ _) (μ0 i)
  linarith [(h i).rank ((t + 1 : ℕ) * δ) (by positivity), mul_le_of_le_one_right (μ0 i) le]

end ShtukaTheory.Positive.Cover.Sheaves
