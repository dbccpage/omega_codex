import Gln.Motives.AbelianVarieties.Shtukas.Scaling.StageLattice
import Gln.Motives.AbelianVarieties.Shtukas.Galois.AlgebraicPrimes
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Scaling
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Real Finset
open scoped ENNReal BigOperators
set_option linter.unusedSectionVars false

section Step
variable {L L' : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice L'] [GaussianFoundations.RankLattice L'] [CompleteSpace L'] {Z : GaussianFoundations.Flag L} {f : GaussianFoundations.Flag.Map L L'}

def step (Z : GaussianFoundations.Flag L) (u : ℝ) : L := Z (-u)

theorem tail_eq (Z : GaussianFoundations.Flag L) (u : ℝ) : tail Z u = 1 - GaussianFoundations.rk (step Z u) := rfl
theorem step_mono (Z : GaussianFoundations.Flag L) : Monotone (step Z) := fun _ _ h => GaussianFoundations.Flag.antitone Z (neg_le_neg h)
theorem step_inf (Y Z : GaussianFoundations.Flag L) (u : ℝ) : step (Y ⊓ Z) u = step Y u ⊓ step Z u := GaussianFoundations.Flag.inf_apply ..
theorem step_top (h : Z ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) {u : ℝ} (hu : 1 ≤ u) : step Z u = ⊤ := FiniteCoverTheory.Flags.InCap.cut_top h (neg_le_neg hu)

theorem step_push (hf : GaussianFoundations.Flag.Map.IsSpec f) (Z : GaussianFoundations.Flag L) (u : ℝ) : step (GaussianFoundations.Flag.map Z f) u = f (step Z u) :=
  GaussianFoundations.Flag.map_apply Z _ _

theorem mean_map₂ (hf : GaussianFoundations.Flag.Map.IsSpec f) (Z : GaussianFoundations.Flag L) : GaussianFoundations.Flag.mean (GaussianFoundations.Flag.map Z f) = GaussianFoundations.Flag.mean Z :=
  hf.mean Z

theorem dist1_map_le (hf : GaussianFoundations.Flag.Map.IsSpec f) (Y Z : GaussianFoundations.Flag L) : dist₁ (GaussianFoundations.Flag.map Y f) (GaussianFoundations.Flag.map Z f) ≤ dist₁ Y Z :=
  hf.dist_le Y Z

theorem cap_push (hf : GaussianFoundations.Flag.Map.IsSpec f) {a b : ℝ} (h : Z ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) : GaussianFoundations.Flag.map Z f ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b) :=
  inCap_map f h

theorem gap_step_le (Y Z : GaussianFoundations.Flag L) {u u' δ : ℝ} (hδ : 0 ≤ δ) (h : u + δ ≤ u') : δ * GaussianFoundations.exc (step Y u) (step Z u') ≤ dist₁ Y Z := by
  refine le_trans ?_ (gap_le_d1 Y Z)
  rw [← integral_gap_cut]
  refine le_trans ?_ (setIntegral_le_integral (s := Set.Icc (-u') (-u)) (integrable_gap_cut Y Z)
    (.of_forall fun _ => GaussianFoundations.exc_nonneg _ _))
  refine le_trans ?_ (setIntegral_ge_of_const_le (c := GaussianFoundations.exc (step Y u) (step Z u')) measurableSet_Icc (by simp)
    (fun t ht => GaussianFoundations.excess_mono₃ (GaussianFoundations.Flag.antitone Y ht.2) (GaussianFoundations.Flag.antitone Z ht.1)) (integrable_gap_cut Y Z).integrableOn)
  rw [volume_real_Icc_of_le (by linarith), smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (GaussianFoundations.exc_nonneg _ _)

end Step

variable {W : HeightedPlaceSystem} {Ω : Type} [Finite Ω] [Nonempty Ω] {ι : Type} {δ H Δ M M' : ℝ}

theorem exists_cut_ht {Z : W.Flag Ω} (h : W.height Z ≤ .ofReal H) (hδ : 0 < δ) (a : ℝ) :
    ∃ t ∈ Set.Ioo a (a + δ), W.ht (Ω := Ω) (Z t) ≤ .ofReal (H / δ) := by
  have m : Measurable fun t => W.ht (Ω := Ω) (Z t) := by
    borelize (W.L Ω)
    exact (W.height_lowerSemicontinuous Ω).measurable.comp (StronglyMeasurable.measurable (β := W.L Ω) (measurable_cut Z))
  obtain ⟨t, ht, le⟩ := exists_le_setLAverage (μ := volume) (s := Set.Ioo a (a + δ)) (by simpa) (by simp) m.aemeasurable
  refine ⟨t, ht, le.trans ?_⟩
  rw [setLAverage_eq, volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_div_of_pos hδ]
  gcongr
  exact (setLIntegral_le_lintegral _ _).trans h

theorem Mostly.mono {p : ℕ} {P Q : W.Place → Prop} {H' : ℝ} (h : Mostly W p M H P) (pos : 0 < M') (le : M' ≤ M)
    (z : H' = 0 → H = 0) (i : ∀ ω, W.char ω = p → P ω → Q ω) : Mostly W p M' H' Q :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans (by gcongr), h.2.2.1 ∘ z, fun ω a b => i ω b (h.2.2.2 ω a b)⟩

theorem Mostly.and {p : ℕ} {P Q : W.Place → Prop} (h : Mostly W p M H P) (h' : Mostly W p M H Q) (pos : 0 < M) :
    Mostly W p (M / 2) H fun ω => P ω ∧ Q ω := by
  obtain ⟨E, a, b, c, d⟩ := h
  obtain ⟨E', a', b', c', d'⟩ := h'
  refine ⟨E ∪ E', a.union a', (measure_union_le _ _).trans ((add_le_add b b').trans ?_), fun z => by simp [c z, c' z],
    fun ω n e => ⟨d ω (n ∘ .inl) e, d' ω (n ∘ .inr) e⟩⟩
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp; norm_num))

theorem mostly_le {p : ℕ} {e : W.Place → ℝ} {x ε : ℝ} (m : Measurable e) (hΔ : 0 < Δ) (hx : 0 < x)
    (int : ∫⁻ ω, .ofReal (Δ * e ω) ∂W.above p ≤ .ofReal (Δ * x * ε)) (z : H = 0 → ∀ ω, e ω = 0) :
    Mostly W p ε⁻¹ H fun ω => e ω ≤ x := by
  refine ⟨{ω | x < e ω}, measurableSet_lt measurable_const m, ?_, fun h => by simp [z h, hx.not_gt], fun ω h _ => not_lt.1 h⟩
  have := (mul_meas_ge_le_lintegral (μ := W.above p) (m.const_mul Δ).ennreal_ofReal (.ofReal (Δ * x))).trans int
  rw [ENNReal.ofReal_mul (p := Δ * x) (by positivity), ENNReal.mul_le_mul_iff_right (by simp; positivity) (by simp)] at this
  rw [inv_inv]
  exact (measure_mono fun ω (h : x < e ω) => ENNReal.ofReal_le_ofReal (by gcongr)).trans this

namespace Stage
variable {G : Type} [Group G] [Fintype G] {r : GalQ →* G} {A : Finset ℕ} {cost : ℝ} (S : Stage W Ω r A cost)
  {T k : S.V} {ω : W.Place}

theorem slot (hT : S.Left T) (hk : S.Left k) (le : k ≤ T) : Slot S.right T k := ⟨le, S.indep hT, S.indep hk⟩

theorem slotAt (ω : W.Place) (hΔ : 0 < Δ) (hT : S.Left T) (hk : S.Left k) (le : k ≤ T) :
    Slot (S.rightAt ω Δ) (S.sp ω Δ T) (S.sp ω Δ k) := ⟨(S.sp ω Δ).mono le, S.indepAt ω hΔ hT, S.indepAt ω hΔ hk⟩

theorem sp_cond_right_eq_cond_rightAt (ω : W.Place) (hΔ : 0 < Δ) (hT : S.Left T) (hk : S.Left k) (le : k ≤ T) (X : W.L Ω) :
    S.sp ω Δ (cond S.right T k X) = cond (S.rightAt ω Δ) (S.sp ω Δ T) (S.sp ω Δ k) ((W.red ω Δ).sub X) :=
  (S.slot hT hk le).map_cond (S.grade ω hΔ) ((W.red ω Δ).grade Ω) (S.right_stability ω hΔ) (S.slotAt ω hΔ hT hk le) X

theorem rk_sp_of_pos (hΔ : 0 < Δ) (X : S.V) : GaussianFoundations.rk (S.sp ω Δ X) = GaussianFoundations.rk X := (S.grade ω hΔ).rk_eq X

theorem exc_sp_le_of_pos (hΔ : 0 < Δ) (X Y : S.V) : GaussianFoundations.exc (S.sp ω Δ X) (S.sp ω Δ Y) ≤ GaussianFoundations.exc X Y :=
  (S.grade ω hΔ).exc_map_map_le X Y

theorem exc_sp_eq_of_le (hΔ : 0 < Δ) (le : k ≤ T) : GaussianFoundations.exc (S.sp ω Δ T) (S.sp ω Δ k) = GaussianFoundations.exc T k := by
  rw [GaussianFoundations.excess_of_ge₂ ((S.sp ω Δ).mono le), GaussianFoundations.excess_of_ge₂ le, S.rk_sp_of_pos hΔ, S.rk_sp_of_pos hΔ]

def loss (Δ : ℝ) (X Y : S.V) (ω : W.Place) : ℝ := GaussianFoundations.rk (S.sp ω Δ X ⊓ S.sp ω Δ Y) - GaussianFoundations.rk (X ⊓ Y)

theorem loss_eq (hΔ : 0 < Δ) (X Y : S.V) : S.loss Δ X Y ω = GaussianFoundations.exc (S.sp ω Δ X ⊓ S.sp ω Δ Y) (S.sp ω Δ (X ⊓ Y)) := by
  rw [GaussianFoundations.excess_of_ge₂ ((S.sp ω Δ).inf_le _ _), S.rk_sp_of_pos hΔ, loss]

theorem loss_nonneg (hΔ : 0 < Δ) (X Y : S.V) (ω) : 0 ≤ S.loss Δ X Y ω := S.loss_eq hΔ X Y ▸ GaussianFoundations.exc_nonneg _ _

theorem measurable_loss (hΔ : 0 < Δ) (X Y : S.V) : Measurable (S.loss Δ X Y) := (S.measurable X Y hΔ).sub_const _

theorem exists_loss (p : Nat.Primes) (hΔ : 0 < Δ) (s : Finset ι) (X : ι → S.V) :
    ∃ e : W.Place → ℝ, Measurable e ∧ S.ht (s.inf X) + ∫⁻ ω, .ofReal (Δ * e ω) ∂W.above p ≤ ∑ i ∈ s, S.ht (X i) ∧
      (∑ i ∈ s, S.ht (X i) = 0 → ∀ ω, e ω = 0) ∧ ∀ ω (g : GaussianFoundations.Flag.Map S.V S.V), GaussianFoundations.Flag.Map.IsEmb g →
      (∀ X Y, GaussianFoundations.rk (S.sp ω Δ (g X) ⊓ S.sp ω Δ (g Y)) = GaussianFoundations.rk (S.sp ω Δ X ⊓ S.sp ω Δ Y)) →
      GaussianFoundations.exc (s.inf fun i => S.sp ω Δ (g (X i))) (S.sp ω Δ (g (s.inf X))) ≤ e ω := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, measurable_const, by simp [S.ht_top], by simp, fun ω g hg _ => by simp⟩
  | cons i s hi ih =>
    obtain ⟨e, m, int, z, h⟩ := ih
    simp only [inf_cons, sum_cons]
    refine ⟨fun ω => e ω + S.loss Δ (X i) (s.inf X) ω, m.add (S.measurable_loss hΔ _ _), ?_, fun h0 ω => ?_, fun ω g hg k => ?_⟩
    · have : ∫⁻ ω, .ofReal (Δ * (e ω + S.loss Δ (X i) (s.inf X) ω)) ∂W.above p ≤
          ∫⁻ ω, .ofReal (Δ * S.loss Δ (X i) (s.inf X) ω) ∂W.above p + ∫⁻ ω, .ofReal (Δ * e ω) ∂W.above p := by
        rw [← lintegral_add_right _ (m.const_mul Δ).ennreal_ofReal]
        exact lintegral_mono fun ω => by rw [add_comm, mul_add]; exact ENNReal.ofReal_add_le
      grw [this, ← int, ← add_assoc, ← add_assoc]
      gcongr ?_ + _
      exact S.det p _ _ hΔ
    · rw [add_eq_zero] at h0
      have := S.neutral ω hΔ h0.1 (nonpos_iff_eq_zero.1 ((le_self_add.trans int).trans h0.2.le))
      simp [z h0.2, loss, this]
    · have a := S.loss_eq (ω := ω) hΔ (g (X i)) (g (s.inf X))
      rw [loss, k, ← hg.inf, hg.rk_eq] at a
      exact (GaussianFoundations.excess_triangle₄ _ (S.sp ω Δ (g (X i)) ⊓ S.sp ω Δ (g (s.inf X))) _).trans
        (add_le_add ((FiniteCoverTheory.Flags.exc_inf_inf_le ..).trans (h ω g hg k)) a.ge)

structure Curves (s : Finset ι) (μ : ι → ℝ) (T : ι → ℝ → S.V) (C : ι → W.Flag Ω) (H : ℝ) : Prop where
  H0 : 0 ≤ H
  nonneg : ∀ i ∈ s, 0 ≤ μ i
  sum : ∑ i ∈ s, μ i = 1
  left : ∀ i ∈ s, ∀ u, S.Left (T i u)
  anti : ∀ i ∈ s, Antitone (T i)
  rank : ∀ i ∈ s, ∀ u ≥ 0, 1 - μ i * u ≤ GaussianFoundations.rk (T i u)
  ht : ∀ i ∈ s, ∀ u ≤ 1, S.ht (T i u) ≤ .ofReal (μ i * H)
  cap (i) : C i ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)
  height (i) : W.height (C i) ≤ .ofReal H

structure Sections (s : Finset ι) (μ : ι → ℝ) (T : ι → ℝ → S.V) (C : ι → W.Flag Ω) (H δ : ℝ) (N : S.V) : Prop where
  ht : S.ht N ≤ .ofReal (2 * H / δ ^ 2)
  corank : 1 - GaussianFoundations.rk N ≤ ∑ i ∈ s, μ i * -GaussianFoundations.Flag.mean (C i)
  le : ∀ i ∈ s, ∀ u > 0, N ≤ cond S.right ⊤ (T i u) (step (C i) (u + 4 * δ))

namespace Curves
variable {S} {s : Finset ι} {μ : ι → ℝ} {T : ι → ℝ → S.V} {C : ι → W.Flag Ω} (h : S.Curves s μ T C H) {m : ℕ}
  (hδ : 0 < δ) (hm : m * δ = 1)
include h hδ hm

theorem sections {u : ι → ℕ → ℝ} (mono : ∀ i, Monotone (u i)) (hu : ∀ i (t : ℕ), (t + 1) * δ ≤ u i t ∧ u i t ≤ (t + 4) * δ)
    (low : ∀ i t, W.ht (step (C i) (u i t)) ≤ .ofReal (H / δ)) :
    let X (x : ι × ℕ) := cond S.right ⊤ (T x.1 ((x.2 + 1 : ℕ) * δ)) (step (C x.1) (u x.1 x.2))
    ∑ x ∈ s ×ˢ range m, S.ht (X x) ≤ .ofReal (2 * H / δ ^ 2) ∧ S.Sections s μ T C H δ ((s ×ˢ range m).inf X) := by
  intro X
  have H0 := h.H0
  have hts : ∑ x ∈ s ×ˢ range m, S.ht (X x) ≤ .ofReal (2 * H / δ ^ 2) := by
    have e : 2 * H / δ ^ 2 = ∑ x ∈ s ×ˢ range m, μ x.1 * (2 * H / δ) := by
      simp only [sum_product, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← sum_mul, h.sum]
      rw [eq_inv_of_mul_eq_one_left hm]; field_simp
    rw [e, ENNReal.ofReal_sum_of_nonneg fun x hx => by have := h.nonneg _ (mem_product.1 hx).1; positivity]
    refine sum_le_sum fun ⟨i, t⟩ hx => ?_
    obtain ⟨hi, ht⟩ := mem_product.1 hx
    have μ0 := h.nonneg i hi
    have le : (t + 1 : ℕ) * δ ≤ 1 := hm ▸ by gcongr; exact mem_range.1 ht
    have δ1 : δ ≤ 1 := le_trans (le_mul_of_one_le_left hδ.le (by simp)) le
    have rk : 1 - GaussianFoundations.rk (T i ((t + 1 : ℕ) * δ)) ≤ μ i := by
      linarith [h.rank i hi ((t + 1 : ℕ) * δ) (by positivity), mul_le_of_le_one_right μ0 le]
    simp only [X, cond, top_inf_eq]
    refine (S.ht_cond (h.left i hi _) (ne_top_of_le_ne_top (by simp) (low i t))).trans ?_
    grw [h.ht i hi _ le, rk, low i t, ← ENNReal.ofReal_mul μ0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc]
    nlinarith [le_div_self H0 hδ δ1]
  refine ⟨hts, ?_, ?_, fun i hi x hx => ?_⟩
  · obtain ⟨e, -, int, -⟩ := S.exists_loss ⟨2, Nat.prime_two⟩ one_pos (s ×ˢ range m) X
    exact (le_self_add.trans int).trans hts
  · rw [← S.total_eq, ← len_top, ← GaussianFoundations.excess_of_ge₂ le_top, inf_product_left]
    refine (gap_le_sum ..).trans (sum_le_sum fun i hi => ?_)
    refine (gap_stair (T := fun t => T i (t * δ)) (X := fun t => step (C i) (u i t)) (μ := μ i * δ) (W.total_eq Ω)
      (fun t => S.slot S.left_top (h.left i hi _) le_top) (fun a b l => h.anti i hi (by gcongr))
      ((step_mono _).comp (mono i)) (fun t => ?_) m).trans ?_
    · rw [GaussianFoundations.excess_of_ge₂ le_top, len_top, S.total_eq]
      linarith [h.rank i hi (t * δ) (by positivity)]
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (sum_tail_le (W.total_eq Ω) (h.cap i) hδ.le (fun t => (hu i t).1) m) (h.nonneg i hi)
  · rcases le_or_gt 1 x with big | small
    · simp [cond, step_top (h.cap i) (show 1 ≤ x + 4 * δ by linarith)]
    obtain ⟨t, l, r⟩ : ∃ t : ℕ, t * δ ≤ x ∧ x < (t + 1) * δ :=
      ⟨_, (le_div_iff₀ hδ).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one _)⟩
    have : (t : ℝ) < m := by nlinarith
    exact (inf_le (b := (i, t)) (mem_product.2 ⟨hi, mem_range.2 (mod_cast this)⟩)).trans
      (cond_mono (h.anti i hi (by simpa using r.le)) (step_mono _ (by linarith [(hu i t).2])))

theorem exists_sections : ∃ N N', S.Sections s μ T C H δ N ∧ S.Sections s μ T C H δ N' ∧ ∀ (p : Nat.Primes), ∀ Δ > 0,
    2 * H / δ ^ 2 ≤ Δ * δ * M⁻¹ → Mostly W p M H fun ω => ∀ (γ : Ω ≃ Ω) (g : GaussianFoundations.Flag.Map S.V S.V), GaussianFoundations.Flag.Map.IsEmb g →
      (∀ T, S.Left T → g T = T) → (∀ X, g (S.right X) = S.right (W.map γ X)) →
      (∀ X Y, GaussianFoundations.rk (S.sp ω Δ (g X) ⊓ S.sp ω Δ (g Y)) = GaussianFoundations.rk (S.sp ω Δ X ⊓ S.sp ω Δ Y)) →
      GaussianFoundations.exc (S.sp ω Δ N) (S.sp ω Δ (g N')) ≤ (∑ i ∈ s, μ i * distOneAt W ω Δ (C i) (W.move γ (C i))) / δ ^ 2 + δ := by
  have ex (i) (t : ℕ) : ∃ u, (t + 1) * δ ≤ u ∧ u ≤ (t + 2) * δ ∧ W.ht (step (C i) u) ≤ .ofReal (H / δ) := by
    obtain ⟨x, ⟨a, b⟩, c⟩ := exists_cut_ht (h.height i) hδ (-((t + 2) * δ))
    exact ⟨-x, by linarith, by linarith, by rwa [step, neg_neg]⟩
  choose u l r low using ex
  have mono (i) : Monotone (u i) := monotone_nat_of_le_succ fun t => by
    have := l i (t + 1); push_cast at this; linarith [r i t]
  have l2 (i) (t : ℕ) : (t + 3) * δ ≤ u i (t + 2) := by have := l i (t + 2); push_cast at this; linarith
  obtain ⟨-, hN⟩ := h.sections hδ hm mono (fun i t => ⟨l i t, by linarith [r i t]⟩) low
  obtain ⟨hts, hN'⟩ := h.sections hδ hm (u := fun i t => u i (t + 2)) (fun i a b l => mono i (by omega))
    (fun i t => ⟨by linarith [l2 i t], by have := r i (t + 2); push_cast at this; linarith⟩) fun i t => low i _
  refine ⟨_, _, hN, hN', fun p Δ hΔ small => ?_⟩
  set X := fun x : ι × ℕ => cond S.right ⊤ (T x.1 ((x.2 + 1 : ℕ) * δ)) (step (C x.1) (u x.1 (x.2 + 2)))
  obtain ⟨e, me, int, z, he⟩ := S.exists_loss p hΔ (s ×ˢ range m) X
  obtain ⟨E, a, b, c, d⟩ := mostly_le (H := H) me hΔ hδ (((le_add_self.trans int).trans hts).trans (ENNReal.ofReal_le_ofReal small))
    fun h0 => z (nonpos_iff_eq_zero.1 (hts.trans (by simp [h0])))
  refine ⟨E, a, by simpa using b, c, fun ω n hω γ g hg fix right keep => ?_⟩
  refine (GaussianFoundations.excess_triangle₄ _ _ _).trans (add_le_add ?_ ((he ω g hg keep).trans (d ω n hω)))
  have e : (∑ i ∈ s, μ i * distOneAt W ω Δ (C i) (W.move γ (C i))) / δ ^ 2 =
      ∑ x ∈ s ×ˢ range m, μ x.1 * (distOneAt W ω Δ (C x.1) (W.move γ (C x.1)) / δ) := by
    simp only [sum_product, sum_const, card_range, nsmul_eq_mul, sum_div, eq_inv_of_mul_eq_one_left hm]
    exact sum_congr rfl fun i _ => by field_simp
  refine e ▸ (gap_le_sum ..).trans (sum_le_sum fun ⟨i, t⟩ hx => ?_)
  obtain ⟨hi, ht⟩ := mem_product.1 hx
  have le : (t + 1 : ℕ) * δ ≤ 1 := hm ▸ by gcongr; exact mem_range.1 ht
  have L := h.left i hi ((t + 1 : ℕ) * δ)
  have gX : g (X (i, t)) = cond S.right ⊤ (T i ((t + 1 : ℕ) * δ)) (step (W.move γ (C i)) (u i (t + 2))) := by
    simp only [X, cond, top_inf_eq, hg.sup, fix _ L, right, W.move_eq γ, step_push (W.embed_map γ).toIsSpec, System.coe_mapM]
  have sf (Z : W.Flag Ω) (x : ℝ) : step ((W.red ω Δ).flag Z) x = (W.red ω Δ).sub (step Z x) := by
    rw [System.Hom.flag_eq_map]; exact step_push ((W.red ω Δ).grade Ω) Z x
  refine (FiniteCoverTheory.Flags.excess_mono_left ((S.sp ω Δ).mono (inf_le hx)) _).trans ?_
  rw [gX, S.sp_cond_right_eq_cond_rightAt ω hΔ S.left_top L le_top, S.sp_cond_right_eq_cond_rightAt ω hΔ S.left_top L le_top, (S.slotAt ω hΔ S.left_top L le_top).gap_cond,
    S.exc_sp_eq_of_le hΔ le_top, GaussianFoundations.excess_of_ge₂ le_top, len_top, S.total_eq, ← sf, ← sf]
  refine mul_le_mul ?_ ((le_div_iff₀' hδ).2 (gap_step_le _ _ hδ.le (by linarith [r i t, l2 i t]))) (GaussianFoundations.exc_nonneg _ _) (h.nonneg i hi)
  linarith [h.rank i hi ((t + 1 : ℕ) * δ) (by positivity), mul_le_of_le_one_right (h.nonneg i hi) le]

end Curves
end Stage
end ShtukaTheory.Scaling
