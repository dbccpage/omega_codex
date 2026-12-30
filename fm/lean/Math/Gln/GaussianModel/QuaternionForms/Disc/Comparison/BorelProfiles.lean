import Gln.GaussianModel.QuaternionForms.Statement.Discs
import Gln.GaussianModel.QuaternionForms.Disc.Group.Theorems

noncomputable section
namespace QuaternionForms.DiscComparison
open Set Function Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {B C P Q : D → ℝ}

theorem isProfile (P : Profile D) : IsProfile P := ⟨P.continuous.measurable, P.nonneg, P.exists_bound.imp fun _ => And.right, P.compact⟩

namespace IsProfile

theorem exists_le (h : IsProfile P) : ∃ Q : Profile D, P ≤ Q := by
  obtain ⟨b, l⟩ := h.bounded
  obtain ⟨Q, e, -⟩ := Profile.exists_bump h.compact isOpen_univ (subset_univ _)
  refine ⟨b • Q, fun σ => ?_⟩
  by_cases m : σ ∈ tsupport P
  · simp [e σ m, l]
  · exact (image_eq_zero_of_notMem_tsupport m).trans_le (Profile.nonneg ..)

theorem of_le (m : Measurable P) (n : ∀ σ, 0 ≤ P σ) (Q : Profile D) (l : ∀ σ, P σ ≤ Q σ) : IsProfile P :=
  ⟨m, n, Q.exists_bound.imp fun _ h σ => (l σ).trans (h.2 σ), Q.compact.mono fun σ h e => h ((e ▸ l σ).antisymm (n σ))⟩

theorem add (h : IsProfile P) (k : IsProfile Q) : IsProfile (P + Q) := let ⟨A, a⟩ := h.exists_le; let ⟨B, b⟩ := k.exists_le
  of_le (h.1.add k.1) (fun σ => add_nonneg (h.2 σ) (k.2 σ)) (A + B) (add_le_add a b)

theorem sup (h : IsProfile P) (k : IsProfile Q) : IsProfile (P ⊔ Q) := let ⟨A, a⟩ := h.exists_le; let ⟨B, b⟩ := k.exists_le
  of_le (h.1.max k.1) (fun σ => le_sup_of_le_left (h.2 σ)) (A ⊔ B) (sup_le_sup a b)

theorem smul (h : IsProfile P) {t : ℝ} (p : 0 ≤ t) : IsProfile (t • P) := let ⟨A, a⟩ := h.exists_le
  of_le (h.1.const_mul t) (fun σ => mul_nonneg p (h.2 σ)) (t • A) fun σ => by simpa [p] using mul_le_mul_of_nonneg_left (a σ) p

theorem shift (h : IsProfile P) (τ : D) : IsProfile (shift P τ) := let ⟨A, a⟩ := h.exists_le
  of_le (h.1.comp (measurable_mul_const _)) (fun _ => h.2 _) (A.shift τ) fun _ => a _

theorem adj (h : IsProfile P) : IsProfile (adjointProfile P) := let ⟨A, a⟩ := h.exists_le
  of_le (continuous_expMap₂.measurable.inv.mul (h.1.comp measurable_inv)) (fun σ => mul_nonneg (by simp) (h.2 σ⁻¹)) A.adj
    fun σ => by simpa [DiscComparison.adjointProfile] using a σ⁻¹

end IsProfile

def excess (P Q : D → ℝ) : ℝ≥0∞ := ∫⁻ σ, .ofReal (P σ - Q σ) ∂haar D

theorem excess_eq_zero (l : P ≤ Q) : excess P Q = 0 := by simp [excess, fun σ => ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 (l σ))]

theorem excess_le {P' Q' : D → ℝ} (h : IsProfile P) (k : IsProfile Q) (l : ∀ σ, P' σ - Q' σ ≤ max (P σ - Q σ) 0 + max (B σ - C σ) 0) :
    excess P' Q' ≤ excess P Q + excess B C :=
  (lintegral_mono fun σ => by simpa using (ENNReal.ofReal_le_ofReal (l σ)).trans ENNReal.ofReal_add_le).trans_eq
    (lintegral_add_left (h.1.sub k.1).ennreal_ofReal _)

theorem excess_triangle (h : IsProfile P) (k : IsProfile Q) (C) : excess P C ≤ excess P Q + excess Q C := excess_le h k (by grind)
theorem excess_shift (τ : D) : excess (shift P τ) (shift Q τ) = excess P Q := lintegral_mul_right_eq_self (fun σ => .ofReal (P σ - Q σ)) _
theorem excess_coe (P Q : Profile D) : excess P Q = .ofReal (P - Q).mass := by simp [← Profile.lintegral_haar, excess]

structure Approx (Q : ℕ → Profile D) (P : D → ℝ) : Prop where
  below : Tendsto (fun n => excess P (Q n)) atTop (𝓝 0)
  above : Tendsto (fun n => excess (Q n) P) atTop (𝓝 0)

theorem squeeze {f g : ℕ → ℝ≥0∞} (h : Tendsto g atTop (𝓝 0)) (l : ∀ n, f n ≤ g n) : Tendsto f atTop (𝓝 0) := tendsto_nhds_bot_mono' h l

theorem IsProfile.exists_approx (h : IsProfile P) : ∃ Q, Approx Q P ∧ Approx (fun n => (Q n).adj) (DiscComparison.adjointProfile P) := by
  let μ := (haar D).withDensity fun σ => .ofReal (1 + expo σ)
  have : IsLocallyFiniteMeasure μ := .withDensity_ofReal (by fun_prop)
  obtain ⟨A, l⟩ := h.exists_le
  have i : Integrable P μ := (A.integrable μ).mono' h.1.aestronglyMeasurable (.of_forall fun σ => (abs_of_nonneg (h.2 σ)).trans_le (l σ))
  choose g k l c _ using fun n : ℕ => i.exists_hasCompactSupport_lintegral_sub_le (ε := (n : ℝ≥0∞)⁻¹) (by simp)
  have t {w : D → ℝ} {f : ℕ → D → ℝ} (p : ∀ σ, w σ ∈ Icc 0 (1 + expo σ)) (q : ∀ n σ, f n σ ≤ |P σ - g n σ|) :
      Tendsto (fun n => ∫⁻ σ, .ofReal (w σ * f n σ) ∂haar D) atTop (𝓝 0) := squeeze ENNReal.tendsto_inv_nat_nhds_zero fun n => by
    refine le_trans ?_ (l n)
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop) (by simp)]
    refine lintegral_mono fun σ => ?_
    rw [ENNReal.ofReal_mul (p σ).1, Pi.mul_apply, Real.enorm_eq_ofReal_abs]; grw [(p σ).2, q]
  have a n σ : P σ - Profile.of (g n) σ ≤ |P σ - g n σ| := by rw [Profile.of_apply (c n) (k n)]; grind
  have b n σ : Profile.of (g n) σ - P σ ≤ |P σ - g n σ| := by rw [Profile.of_apply (c n) (k n)]; have := h.2 σ; grind
  have e (P Q : D → ℝ) : excess (DiscComparison.adjointProfile P) (DiscComparison.adjointProfile Q) = ∫⁻ σ, .ofReal (expo σ * (P σ - Q σ)) ∂haar D := by
    rw [excess, ← lintegral_inv_eq_self]; simp [DiscComparison.adjointProfile, mul_sub]
  have d (Q : Profile D) : ⇑Q.adj = DiscComparison.adjointProfile Q := funext fun _ => Q.adj_apply
  exact ⟨fun n => .of (g n), ⟨by simpa [excess] using t (w := 1) (by simp) a, by simpa [excess] using t (w := 1) (by simp) b⟩,
    by simpa only [d, e] using t (w := expo) (by simp) a, by simpa only [d, e] using t (w := expo) (by simp) b⟩

theorem inside_of_fits {B C P : Profile D} (h : B.FitsInside C P) : Inside (composite B C) P := by
  obtain ⟨δ, p, V, m, h⟩ := Profile.fitsInside_iff.1 h
  refine ⟨δ, p, V, m, fun ρ l α a β b => le_sub_iff_add_le.1 (csSup_le (nonempty_iff_ne_empty.2 fun e => ?_) ?_)⟩
  · rw [composite, e] at l; simp at l
  · rintro _ ⟨σ, τ, rfl, p, q, rfl⟩; linarith [h σ τ p q α a β b, inv_mul_eq_div (expo σ) (C τ)]

theorem exists_envelope (h : ∃ b, ∀ σ, P σ ≤ b) {Ω : D × D → Prop} (k : ∀ σ, ∀ᶠ p in 𝓝 (σ, σ), Ω p) :
    ∃ f : C(D, ℝ), ∀ σ, P σ ≤ f σ ∧ ∀ b < f σ, ∃ τ, Ω (σ, τ) ∧ b < P τ := by
  let := TopologicalSpace.metrizableSpaceMetric D
  refine exists_continuous_forall_mem_convex_of_local_const (t := fun σ => {r | P σ ≤ r ∧ ∀ b < r, ∃ τ, Ω (σ, τ) ∧ b < P τ})
    (fun σ => OrdConnected.convex ⟨fun _ p _ q _ r => ⟨p.1.trans r.1, fun b l => q.2 b (l.trans_le r.2)⟩⟩) fun σ => ?_
  obtain ⟨V, m, s⟩ := mem_prod_self_iff.1 (nhds_prod_eq.ge (k σ))
  refine ⟨sSup (P '' V), mem_of_superset m fun τ n => ⟨le_csSup (h.imp fun _ l => forall_mem_image.2 fun _ _ => l _) ⟨τ, n, rfl⟩, fun b l => ?_⟩⟩
  obtain ⟨_, ⟨ρ, r, rfl⟩, l⟩ := exists_lt_of_lt_csSup (s := P '' V) ⟨_, τ, n, rfl⟩ l
  exact ⟨ρ, s (mk_mem_prod n r), l⟩

theorem exists_fits (b : IsProfile B) (c : IsProfile C) (p : IsProfile P) (h : Inside (composite B C) P) :
    ∃ B' C' P' : Profile D, B'.Fits C' P' ∧ B ≤ B' ∧ C ≤ C' ∧ P' ≤ P := by
  obtain ⟨δ, d, V, m, h⟩ := h
  have le {σ τ} (p : 0 < B σ) (q : 0 < C τ) : B σ + (expo σ)⁻¹ * C τ ≤ composite B C (σ * τ) := by
    obtain ⟨B', b⟩ := b.exists_le
    obtain ⟨C', c⟩ := c.exists_le
    obtain ⟨Q, f⟩ := B'.exists_fitsInside C'
    refine le_csSup ⟨Q (σ * τ), ?_⟩ ⟨σ, τ, rfl, p, q, rfl⟩
    rintro _ ⟨σ, τ, e, p, q, rfl⟩
    grw [← e, ← f.fits σ τ (p.trans_le (b σ)) (q.trans_le (c τ)), b σ, c τ, inv_mul_eq_div]; simp
  obtain ⟨W', m, mul⟩ := exists_nhds_one_split m
  obtain ⟨W, n, s, k⟩ := local_compact_nhds m
  obtain ⟨M, l⟩ := c.bounded
  have near {f : D × D → D} (c : Continuous f) {σ} (e : f (σ, σ) = 1) : ∀ᶠ p in 𝓝 (σ, σ), f p ∈ W := c.tendsto' _ _ e n
  obtain ⟨f, F⟩ := exists_envelope b.bounded (Ω := fun p => p.1 * p.2⁻¹ ∈ W ∧ |(expo p.1)⁻¹ - (expo p.2)⁻¹| * M < δ / 3) fun σ =>
    (near (by fun_prop) (by simp)).and (ContinuousAt.eventually_lt (by fun_prop (disch := simp)) continuousAt_const (by simpa))
  obtain ⟨g, G⟩ := exists_envelope c.bounded (Ω := fun p => p.2⁻¹ * p.1 ∈ W) fun σ => near (by fun_prop) (by simp)
  obtain ⟨q, H⟩ := exists_envelope (P := -P) ⟨0, by simp [p.2]⟩ (Ω := fun p => p.2 * p.1⁻¹ ∈ W) fun σ => near (by fun_prop) (by simp)
  have f0 σ := (b.2 σ).trans (F σ).1
  have g0 σ := (c.2 σ).trans (G σ).1
  have ql σ : max (-q σ) 0 ≤ P σ := max_le (neg_le.1 (H σ).1) (p.2 σ)
  refine ⟨⟨f, f.2, f0, .of_support_subset_isCompact (k.mul b.compact) fun σ n => ?_⟩, ⟨g, g.2, g0, .of_support_subset_isCompact (IsCompact.mul c.compact k) fun σ n => ?_⟩,
    ⟨fun σ => max (-q σ) 0, by fun_prop, by simp, p.compact.mono fun σ h e => h (((ql σ).trans e.le).antisymm (by simp))⟩,
    fun σ τ (x : 0 < f σ) (y : 0 < g τ) => ?_, fun σ => (F σ).1, fun σ => (G σ).1, ql⟩
  · obtain ⟨τ, w, l⟩ := (F σ).2 0 ((f0 σ).lt_of_ne' n); exact ⟨_, w.1, τ, subset_tsupport _ l.ne', by simp⟩
  · obtain ⟨τ, w, l⟩ := (G σ).2 0 ((g0 σ).lt_of_ne' n); exact ⟨τ, subset_tsupport _ l.ne', _, w, by simp⟩
  refine le_max_of_le_left (le_neg.1 (not_lt.1 fun (z : -(f σ + g τ / expo σ) < _) => ?_))
  obtain ⟨σ', u, x⟩ := (F σ).2 (max 0 (f σ - δ / 3)) (by simp [x, d])
  obtain ⟨τ', v, y⟩ := (G τ).2 (max 0 (g τ - expo σ * (δ / 3))) (by simp [y, d])
  obtain ⟨ρ, w, z⟩ := (H _).2 _ z
  rw [max_lt_iff] at x y
  have a := h _ ((add_pos x.1 (mul_pos (by simp) y.1)).trans_le (le x.1 y.1)) _ (mul _ (s w) _ (s u.1)) _ (mul _ (s v) _ (mem_of_mem_nhds m))
  rw [show ρ * (σ * τ)⁻¹ * (σ * σ'⁻¹) * (σ' * τ') * (τ'⁻¹ * τ * 1) = ρ by group] at a
  have e := mul_le_mul_of_nonneg_left y.2.le (inv_nonneg.2 (expPosition_nonneg σ))
  rw [mul_sub, inv_mul_cancel_left₀ (by simp)] at e
  rw [Pi.neg_apply, ← inv_mul_eq_div] at z
  linarith [le x.1 y.1, x.2, u.2, mul_le_mul (le_abs_self ((expo σ)⁻¹ - (expo σ')⁻¹)) (l τ') (c.2 _) (abs_nonneg _)]

end QuaternionForms.DiscComparison
