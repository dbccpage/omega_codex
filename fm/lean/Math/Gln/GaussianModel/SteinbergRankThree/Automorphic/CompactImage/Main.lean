import Gln.GaussianModel.SteinbergRankThree.Automorphic.CompactImage.Equidistribution
import Gln.GaussianModel.SteinbergRankThree.Automorphic.CompactImage.MeanSquareConcentration
import Gln.GaussianModel.SteinbergRankThree.Automorphic.CompactImage.SpectralTriples

noncomputable section
namespace SteinbergRankThree.Analysis.Image
open Filter Topology Finset MeasureTheory Polynomial
variable {F G V : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] (W : Weil F G)

section
variable {f : Bohr G → ℝ} (c : Continuous f) (k : ∀ x g, f (x⁻¹ * g * x) = f g) (pos : 0 ≤ f)
include c k pos

theorem eq_zero_of_most (h : ∀ ε > 0, ∀ᶠ v in most F, f (bohr (W.Fr v)) ≤ ε) (g) : f g = 0 := by
  obtain ⟨C, b⟩ := c.bounded_above_of_compact_support (.of_compactSpace _)
  refine by_contra fun n => (c.integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _) pos n).ne' ((hasMean_class W c k).unique
    (hasMean_of_most (fun _ => b _) (NormedAddGroup.tendsto_nhds_zero.2 fun ε p => (h _ (half_pos p)).mono fun v l => ?_)))
  rw [Real.norm_of_nonneg (pos _)]; linarith

theorem most_of_ae (n : ∀ᵐ g ∂haar G, 0 < f g) {P : Place F → Prop} (h : ∀ ε > 0, ∀ᶠ v in most F, ε < f (bohr (W.Fr v)) → P v) : ∀ᶠ v in most F, P v := by
  refine eventually_most.2 (hasMean_zero_of_le fun ε p => ?_)
  have t : Tendsto (fun T : ℝ => ∫ g, Real.exp (1 - T * f g) ∂haar G) atTop (𝓝 (∫ _, 0 ∂haar G)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp 1) (.of_forall fun _ => by fun_prop)
      ((eventually_ge_atTop 0).mono fun T p => .of_forall fun g => by simpa using mul_nonneg p (pos g)) (by simp)
      (n.mono fun g p => Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ 1 (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const p))))
  obtain ⟨T, q, l⟩ := ((eventually_gt_atTop 0).and (t.eventually_le_const (u := ε) (by simpa))).exists
  refine ⟨_, _, (hasMean_class W (f := fun g => Real.exp (1 - T * f g)) (by fun_prop) (by simp [k])).add (eventually_most.1 (h (1 / T) (by positivity))),
    by simpa, .of_forall fun v => ?_⟩
  by_cases a : P v
  · simp [a, Real.exp_nonneg]
  by_cases b : T⁻¹ < f (bohr (W.Fr v))
  · simp [a, b, Real.exp_nonneg]
  simpa [a, b] using (le_div_iff₀' (b := 1) q).1 (by simpa using b)

end

theorem mean_square {d} [NeZero d] {f : G → ℂ} (h : IsChar d f) : ∃ m ≥ 1, HasMean (fun v => ‖f (W.Fr v)‖ ^ 2) m := by
  have k := h.mul h.star
  have e g : ((f * star f) g).re = ‖f g‖ ^ 2 := by simp [Complex.sq_norm, Complex.normSq_apply]
  obtain ⟨n, r⟩ := Covers.residue_char W k 0
  obtain ⟨m, p, a⟩ := exists_mean_pos W (T := f * star f) (g := 1) (Submodule.subset_span ⟨_, k⟩) (fun g => e g ▸ sq_nonneg _) (by rw [e, h.map_one]; simp [NeZero.ne d])
  obtain rfl := a.unique (hasMean_of_residue (fun _ => k.norm_le _) r).re
  exact ⟨_, Nat.one_le_cast.2 (Nat.cast_pos.1 p), a.of_eq (fun _ => e _) rfl⟩

variable [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V] (τ : Rep (Bohr G) V) (big : (τ.centre : Set (Bohr G)) ∉ 𝓝 1)
include big

theorem most_of_apart {P : Place F → Prop}
    (h : ∀ ε > 0, ∀ᶠ v in most F, ∀ x ∈ eig (τ (bohr (W.Fr v))), ∀ y ∈ eig (τ (bohr (W.Fr v))), ε < ‖x - y‖ → P v) : ∀ᶠ v in most F, P v := by
  have := τ.continuous
  obtain ⟨f, c, k, pos, le⟩ := τ.exists_gauge (fun _ (t : Circle) => X - C (t : ℂ)) (fun _ _ => rfl) (by simp; fun_prop)
  have mem g (z : f g ≤ 0) : g ∈ τ.centre := ((le g 0 le_rfl).1 z).elim fun t e => ⟨t, ContinuousLinearMap.ext fun v =>
    mem_space.1 (le_space (W := ⊤) (τ.normal g) (by simp) (fun y v _ a b => by simpa [sub_eq_zero] using e y (mem_eig.2 ⟨v, a, b⟩)) trivial)⟩
  refine most_of_ae W c k pos (by_contra fun n => big (mem_of_superset (Measure.div_mem_nhds_one_of_haar_pos (haar G) {g | f g ≤ 0}
    (isClosed_le c continuous_const).measurableSet (pos_iff_ne_zero.2 (by simpa [ae_iff] using n))) ?_)) fun ε p => (h ε p).mono fun v h l => ?_
  · rintro _ ⟨x, a, y, b, rfl⟩; exact div_mem (mem x a) (mem y b)
  obtain ⟨y, m⟩ := spectrum.nonempty (τ (bohr (W.Fr v)))
  rw [mem_spectrum] at m
  exact by_contra fun n => l.not_ge ((le _ ε p.le).2 ⟨⟨y, mem_sphere_zero_iff_norm.2 (τ.norm_eig m)⟩, fun x i => by simpa using mt (h x i y m) n⟩)

theorem exists_near_char (irr : τ.Irreducible) {w : Bohr G → ℂ} (c : IsChar 1 w) {α : Place F → Fin 3 → ℂ} (det : ∀ᶠ v in most F, ∏ i, α v i = w (bohr (W.Fr v)))
    (h : ∀ δ > 0, ∀ᶠ v in most F, ∀ z ∈ eig (τ (bohr (W.Fr v))), ∃ i, ‖z - α v i‖ ≤ δ) :
    ∃ f, IsChar 3 f ∧ Tendsto (fun v => ‖∑ i, α v i - f (bohr (W.Fr v))‖) (most F) (𝓝 0) := by
  have near ε (p : 0 < ε) : ∀ᶠ v in most F, let k := bohr (W.Fr v); ∃ x ∈ eig (τ k), ∃ y ∈ eig (τ k), x ≠ y ∧
      ‖∑ i, α v i - (x + y + w k / (x * y))‖ < ε ∧ ∀ z ∈ eig (τ k), ‖(z - x) * (z - y) * (z - w k / (x * y))‖ ≤ ε := most_of_apart W τ big fun η q => by
    obtain ⟨δ, r, s, t, u⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 / 6 ∧ 28 * δ < ε ∧ δ + δ ≤ η := ⟨min (1 / 6) (min (ε / 29) (η / 2)), by positivity, min_le_left ..,
      by grw [min_le_right, min_le_left]; linarith, by grw [min_le_right, min_le_right]; linarith⟩
    filter_upwards [h δ r, det] with v h e x m y n l
    obtain ⟨i, a⟩ := h x m; obtain ⟨j, b⟩ := h y n
    obtain ⟨a, b⟩ := near_triple e (c.norm_eq _) (τ.norm_eig m) (τ.norm_eig n)
      (fun e => l.not_ge (by simpa [e] using (norm_sub_le_of_le a b).trans u)) a b s
    exact ⟨x, m, y, n, norm_sub_pos_iff.1 (q.trans l), a.trans_lt t, fun z m => (h z m).elim fun i l => (b z i (τ.norm_eig m) l).trans t.le⟩
  have := τ.continuous; have := c.continuous
  obtain ⟨f, cont, k, pos, le⟩ := τ.exists_gauge (fun k (t : Circle × Circle) => (X - C (t.1 : ℂ)) * (X - C (t.2 : ℂ)) * (X - C (w k / (t.1 * t.2))))
    (fun g k => by rw [← c.map_conj k g⁻¹, inv_inv]) (by simp only [map_mul, map_sub, aeval_X, aeval_C]; fun_prop (disch := simp))
  have zero := eq_zero_of_most W cont k pos fun ε p => (near ε p).mono fun v ⟨x, m, y, n, _, _, h⟩ => (le _ ε p.le).2
    ⟨(⟨x, mem_sphere_zero_iff_norm.2 (τ.norm_eig m)⟩, ⟨y, mem_sphere_zero_iff_norm.2 (τ.norm_eig n)⟩), by simpa using h⟩
  obtain ⟨f, char, e⟩ := τ.exists_char irr big c fun k => ((le k 0 le_rfl).1 (zero k).le).elim fun ⟨x, y⟩ h =>
    ⟨{(x : ℂ), (y : ℂ), w k / (x * y)}, rfl, by simp [← mul_assoc, mul_div_cancel₀], by simpa [-norm_mul, -Complex.norm_mul, sub_eq_zero, or_assoc] using h⟩
  exact ⟨f, char, NormedAddGroup.tendsto_nhds_zero.2 fun ε p => (near ε p).mono fun v ⟨x, m, y, n, d, l, _⟩ => by rwa [norm_norm, e _ x m y n d]⟩

end Image

open Image Filter in
instance hasImage (F : Type) [Field F] [NumberField F] [HasRankin F] : HasImage F where
  out {G} _ _ _ _ _ W d ρ S A ω p det near := by
    obtain ⟨σ, e⟩ := exists_extend ρ
    obtain ⟨V, _, _, _, _, τ, irr, sub⟩ := Rep.exists_part σ p
    by_cases big : (τ.centre : Set (Bohr G)) ∈ nhds 1
    · obtain ⟨n, p, χ, c, h⟩ := τ.exists_power big
      exact .inl ⟨n, p, _, c.comp bohr.1 bohr.2, fun g => (h (bohr g)).imp fun z h => ⟨e g ▸ sub _ z h.1, h.2⟩⟩
    obtain ⟨χ, c, value⟩ := W.hecke ω
    obtain ⟨w, c, ext⟩ := char_extend c
    obtain ⟨f, h, t⟩ := exists_near_char W τ big irr c (α := A.α) (most_le ((det.and value).mono fun v h => by simp [ext, h])) fun δ p =>
      (eventually_most (p := fun v => ¬∃ z ∈ spectrum ℂ (ρ (W.Fr v)).1, ∀ i, δ ≤ ‖z - A.α v i‖) |>.2 (by simpa only [not_not] using near δ p)).mono
        fun v n z m => by contrapose! n; exact ⟨z, e _ ▸ sub _ z m, fun i => (n i).le⟩
    have k : IsChar 3 fun g => f (bohr g) := h.comp bohr.1 bohr.2
    obtain ⟨m, one, mean⟩ := mean_square W k
    have := tight A (fun _ => h.norm_le _) mean one t
    exact .inr ⟨_, k, this⟩

end SteinbergRankThree.Analysis
