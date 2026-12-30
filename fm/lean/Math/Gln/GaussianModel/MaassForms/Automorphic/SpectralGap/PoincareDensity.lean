import Gln.GaussianModel.MaassForms.Adelic.CuspSpace
import Gln.GaussianModel.MaassForms.Automorphic.SpectralGap.PoincareSeries

noncomputable section
namespace Maass.Automorphic.Gap
open Adelic Function MeasureTheory Set
open scoped MatrixGroups Pointwise RealInnerProductSpace
variable {ℓ : ℕ} [Fact ℓ.Prime] {M : ℕ} {φ : G ℓ → ℝ} {f : Edges ℓ → ℝ}

theorem exists_seed {O : Set (G ℓ)} (o : IsOpen O) (m : 1 ∈ O) :
    ∃ M φ, Seed M φ ∧ (∀ v ∈ V ℓ M, ∀ g, φ (g * v) = φ g) ∧ φ 1 ≠ 0 ∧ ∀ g, φ g ≠ 0 → 0 ≤ φ g ∧ g ∈ O := by
  classical
  obtain ⟨χ, s, -, e, l⟩ := exists_smooth_bump isCompact_singleton o (singleton_subset_iff.2 m)
  obtain ⟨M, d, i⟩ := s.exists_level
  let W := (Subgroup.prod ⊤ (principal ℓ M)).map (real.noncommCoprod fin commute_real_fin)
  have o : IsOpen (W : Set (G ℓ)) := isOpenMap_real_mul_fin _ (isOpen_univ.prod (isOpen_principal fun e => d (e ▸ dvd_zero ℓ)))
  have w : V ℓ M ≤ W := fun _ ⟨v, a, b⟩ => ⟨(1, v), ⟨trivial, a⟩, by simpa⟩
  refine ⟨M, indicator W χ, ⟨d, IsClopen.continuous_indicator ⟨W.isClosed_of_isOpen o, o⟩ s.continuous,
    s.compact.mono (by simp), fun v a g => ?_, fun n => ?_⟩, fun v a g => ?_, by simp [e], fun g n => ?_⟩
  · simp [indicator_apply, mul_mem_cancel_left (w a), i v a]
  · obtain ⟨x, a, rfl⟩ := mem_of_indicator_ne_zero n
    exact ⟨_, ⟨_, a.2, rfl⟩, _, commute_real_fin _ _⟩
  · simp [indicator_apply, mul_mem_cancel_right (w a), i v a]
  · exact ⟨indicator_nonneg (fun g _ => χ.nonneg g) g, l (subset_tsupport _ (indicator_apply_ne_zero.1 n).2)⟩

theorem Seed.translate (h : Seed M φ) (r) : Seed M fun g => φ (g * real r) := by
  refine ⟨h.not_dvd, h.continuous.comp (by fun_prop), h.compact.comp_homeomorph (.mulRight _),
    fun v m g => by rw [mul_assoc, h.invariant v m], fun n => ?_⟩
  obtain ⟨v, m, s, e⟩ := h.support n
  exact ⟨v, m, s * r⁻¹, by simp [← mul_assoc, ← e]⟩

def smear (φ : G ℓ → ℝ) (f : Edges ℓ → ℝ) (x : Edges ℓ) : ℝ := ∫ g, φ g * f (g • x)

theorem smear_mk (φ f) (x : G ℓ) : smear φ f (x : Edges ℓ) = ∫ g, φ (g * x⁻¹) * f (g : G ℓ) := by
  rw [smear, ← integral_mul_right_eq_self _ x⁻¹]; simp

theorem Seed.continuous_smear (h : Seed M φ) (i : Integrable f) : Continuous fun x : G ℓ => smear φ f x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨K, k, n⟩ := exists_compact_mem_nhds x
  have c := h.compact.isCompact.mul k; have := h.continuous
  simp only [smear_mk]
  exact (continuousOn_integral_bilinear_of_locally_integrable_of_compact_support (ContinuousLinearMap.mul ℝ ℝ).flip
    (f := fun x g => φ (g * x⁻¹)) c (by fun_prop) (fun x g m n => by_contra fun e => n ⟨_, subset_tsupport _ e, x, m, by simp⟩)
    ((locallyIntegrable_comp_mk _ i).integrableOn_isCompact c)).continuousAt n

theorem Seed.integral_twist (h : Seed M φ) (i : Integrable f) (k) : ∫ g, twist M k φ g * f (g : G ℓ) =
    ∫ y in (0 : ℝ)..1, smear φ f (real (upper (M * -y)) : G ℓ) * phase (k * y) := by
  obtain ⟨K, c, z⟩ := h.exists_compact
  obtain ⟨B, b⟩ := h.compact.exists_bound_of_continuous h.continuous
  have j := locallyIntegrable_comp_mk _ i; have := h.continuous
  have e (y : ℝ) : (real (ℓ := ℓ) (upper (M * -y)))⁻¹ = real (upper (M * y)) := inv_eq_of_mul_eq_one_left (by simp [← map_mul, ← upper_add])
  simp only [twist, smear_mk, e, intervalIntegral.integral_of_le zero_le_one, ← integral_complex_ofReal, ← integral_mul_const]
  rw [integral_integral_swap]
  · congr! 4; push_cast; ring
  refine ((((j.integrableOn_isCompact c).integrable_indicator c.measurableSet).norm.const_mul B).comp_fst _).mono'
    (.mul (Continuous.aestronglyMeasurable (by fun_prop)) (Complex.continuous_ofReal.comp_aestronglyMeasurable j.aestronglyMeasurable.comp_fst)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with ⟨g, y⟩ m
  by_cases l : g ∈ K
  · simpa [l] using mul_le_mul_of_nonneg_right (b _) (norm_nonneg (f g))
  · simp [l, z g l y (Icc_subset_uIcc (Ioc_subset_Icc_self m))]

theorem Seed.integral_twist_le (h : Seed M φ) (k) : ∃ K, ∀ (f : Edges ℓ → ℝ) C, 0 ≤ C → Continuous f → (∃ B, ∀ x, ‖f x‖ ≤ B) →
    (∀ v ∈ V ℓ M, ∀ g : G ℓ, f ↑(v * g) = f g) → Decays M f C → ‖∫ g, twist M k φ g * f (g : G ℓ)‖ ≤ K * C := by
  obtain ⟨K, l⟩ := h.compact_real.isCompact.bddAbove_image (f := (size · ^ (-1 / 20 : ℝ)))
    (.rpow_const (by unfold size; fun_prop) fun r _ => .inl (size_pos r).ne')
  refine ⟨(∫ g, ‖φ g‖) * K, fun f C _ c ⟨B, b⟩ v d => ?_⟩
  have i : Integrable φ := h.continuous.integrable_of_hasCompactSupport h.compact
  have := h.continuous; have := h.neZero
  rw [h.integral_twist (.of_bound c.aestronglyMeasurable B (.of_forall b))]
  simp only [smear, intervalIntegral.integral_of_le zero_le_one, ← integral_complex_ofReal, ← integral_mul_const]
  rw [← integral_integral_swap (((i.norm.mul_const B).comp_fst _).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun (g, y) => by simpa using mul_le_mul_of_nonneg_left (b _) (norm_nonneg (φ g))))]
  refine norm_integral_le_of_norm_le (by fun_prop) (.of_forall fun g => ?_)
  by_cases z : φ g = 0
  · simp [z]
  simp only [Complex.ofReal_mul, mul_assoc, intervalIntegral.integral_const_mul, norm_mul, Complex.norm_real, ← intervalIntegral.integral_of_le zero_le_one]
  gcongr
  obtain ⟨u, m, r, rfl⟩ := h.support z
  have p := periodic_horocycle (F := fun g : G ℓ => f g) v (fun γ m g => by rw [QuotientGroup.mk_mul_of_mem _ m]) (V_le_U m) r
  grw [← l ⟨r, subset_tsupport _ (by rwa [h.invariant u m] at z), rfl⟩]
  simpa [mul_assoc, mul_comm C] using ((d u (V_le_U m) r).affine (neg_ne_zero.2 (NeZero.ne (M : ℝ))) 0).integral_le (by fun_prop)
    (fun y => by simpa [mul_add, mul_sub, sub_eq_add_neg] using p.sub_eq (-y)) k

theorem eq_of_unipotent {F : SL(2, ℝ) → ℝ} {c : ℝ} (n : c ≠ 0) (a : ∀ r x, F (r * upper x) = F r) (b : ∀ r, F (r * lower c) = F r) (r) :
    F r = F 1 := by
  have k r t : F (r * lower t) = F r := by
    obtain rfl | z := eq_or_ne t 0
    · simp
    have e : lower t = upper (2 / t - 1 / c) * lower c * upper ((t - 2 * c) / c ^ 2) * lower c * upper (2 / t - 1 / c) := by
      ext i j; simp only [Matrix.SpecialLinearGroup.coe_mul]
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
    simp only [e, ← mul_assoc, a, b]
  obtain ⟨x, u⟩ := exists_isUnit_field (det_entries r)
  obtain ⟨p, q, s, rfl⟩ := exists_unipotents r u
  rw [a, k, a, ← k 1, one_mul]

theorem exists_twist {F : L2 ℓ} (z : ∫ x, F x = 0) (n : F ≠ 0) : ∃ M φ k, Seed M φ ∧ k ≠ 0 ∧ ∫ g, twist M k φ g * F (g : G ℓ) ≠ 0 := by
  by_contra! o
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have := Lp.instContinuousSMulDomMulAct (M := G ℓ) (X := Edges ℓ) (E := ℝ) (μ := volume) (p := 2)
  have c : Continuous fun g : G ℓ => ⟪F, DomMulAct.mk g • F⟫ := continuous_const.inner (DomMulAct.continuous_mk.smul continuous_const)
  obtain ⟨M, φ, h, v, one, pos⟩ := exists_seed (isOpen_lt (continuous_const (y := 0)) c) (by simp [sq_pos_iff, n])
  have := h.neZero
  have l : ∀ v ∈ V ℓ M, ∀ g : G ℓ, smear φ F ↑(v * g) = smear φ F g := fun u m g => by
    simp only [smear_mk, mul_inv_rev, ← mul_assoc, v _ (inv_mem m)]
  have e : ∀ γ ∈ Γe ℓ, ∀ g : G ℓ, smear φ F ↑(g * γ) = smear φ F g := fun γ m g => by rw [QuotientGroup.mk_mul_of_mem _ m]
  have i : Integrable F := (Lp.memLp F).integrable one_le_two
  have a r := eq_of_coeff_eq_zero (u := fun y => smear φ F (real (r * upper (M * -y)) : G ℓ))
    (Complex.continuous_ofReal.comp ((h.continuous_smear i).comp (by fun_prop)))
    (fun y => by simpa only [neg_add', one_mul, Complex.ofReal_inj] using 
      (periodic_horocycle (F := fun g : G ℓ => smear φ F g) l e (one_mem _) r).sub_eq (-y)) fun k n => by
      rw [← o M _ k (h.translate r⁻¹) n, (h.translate r⁻¹).integral_twist i]; simp [smear_mk, mul_assoc]
  have b := eq_of_unipotent (F := fun r => smear φ F (real r : G ℓ)) (NeZero.ne (M * ℓ : ℝ))
    (fun r x => by simpa [mul_div_cancel₀ _ (NeZero.ne (M : ℝ))] using a r (-(x / M)))
    fun r => by simpa using apply_mul_int (F := fun g : G ℓ => smear φ F g) l e (one_mem _) r (δ := lower (M * ℓ)) (by simp) (by simp)
  have k : ∀ x, smear φ F x = smear φ F (real 1 : G ℓ) := QuotientGroup.forall_mk.2 fun g => by
    obtain ⟨u, p, r, γ, q, rfl⟩ := exists_level_real (NeZero.ne M) g
    rw [e γ q, l u p, b]
  have p : 0 < ∫ g, φ g * ⟪F, DomMulAct.mk g • F⟫ :=
    (h.continuous.mul c).integral_pos_of_hasCompactSupport_nonneg_nonzero h.compact.mul_right
      (fun g => (eq_or_ne (φ g) 0).elim (by simp +contextual) fun n => mul_nonneg (pos g n).1 (pos g n).2.le) (mul_ne_zero one (pos 1 one).2.ne')
  have t (g : G ℓ) : ⟪F, DomMulAct.mk g • F⟫ = ∫ x, F (g • x) * F x :=
    integral_congr_ae ((DomMulAct.smul_Lp_ae_eq (.mk g) F).mono fun x e => by simp only [e]; simp)
  simp only [t, ← integral_const_mul, ← mul_assoc] at p
  rw [integral_integral_swap] at p
  · generalize smear φ F (real 1 : G ℓ) = s at k
    unfold smear at k; simp [integral_mul_const, k, integral_const_mul, z] at p
  have j := (h.continuous.integrable_of_hasCompactSupport (μ := volume) h.compact).norm.mul_prod (Lp.memLp F).integrable_sq
  have s := (continuous_smul (M := G ℓ) (X := Edges ℓ)).measurable
  have m := (Lp.stronglyMeasurable F).measurable
  refine (j.add (((MeasurePreserving.id volume).skew_product (g := fun (u : G ℓ) (x : Edges ℓ) => u • x) s
    (.of_forall fun u => (measurePreserving_smul u volume).map_eq)).integrable_comp_of_integrable j)).mono'
    (((h.continuous.measurable.comp measurable_fst).mul (m.comp s)).mul (m.comp measurable_snd)).aestronglyMeasurable (.of_forall fun (g, x) => ?_)
  have : |F (g • x)| * |F x| ≤ |F x| ^ 2 + |F (g • x)| ^ 2 := by nlinarith [sq_nonneg (|F (g • x)| - |F x|)]
  simpa [mul_assoc, mul_add] using mul_le_mul_of_nonneg_left this (abs_nonneg (φ g))

end Maass.Automorphic.Gap
