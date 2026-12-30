import Gln.GaussianModel.MaassForms.Descent.Ideals.CompactSets

namespace Maass.Descent.Ideals.View
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Places MeasureTheory Filter Topology Set

variable {G : HaarGroup} {k₀ R : Lin} [Tensor k₀] [Complete k₀] [Tensor R] {𝒯 : Tame G k₀ R} (V : View 𝒯) {K : Set G} {J J' : V.Ω.Place → ℝ}

theorem exists_support (ψ : Profile G) : ∃ K, IsCompact K ∧ ∀ᵐ p, V.ord ψ p = 0 ∨ p ∈ V.above K :=
  ⟨_, ψ.hasCompactSupport.image (map_continuous V.e), (ae_hasValues V.W V.rational ψ).mono fun _ h => h.imp_right fun ⟨g, a, b⟩ =>
    ⟨g, ⟨_, ⟨g, subset_tsupport _ a.ne', rfl⟩, by simp⟩, b⟩⟩

theorem exists_part (c : IsCompact K) (φ ψ : Profile G) : ∃ K', IsCompact K' ∧ ∀ᵐ p, p ∈ V.above K' ↔ p ∈ V.above K ∧ V.ord φ p ≤ V.ord ψ p := by
  have k (φ : Profile G) := ((φ.about V.x).continuous_orbit V.x).comp (map_continuous V.e.symm)
  refine ⟨_, c.inter_right (isClosed_le (k φ) (k ψ)), ?_⟩
  filter_upwards [ae_proportional V.W (V.rational.div φ) (V.rational.div ψ), ae_order_pos V.W (V.rational.div φ)] with p a b
  have (g : G) (h : HasValues V.v p (V.pt g)) : V.ord φ p ≤ V.ord ψ p ↔ φ.about V.x (V.pt g) ≤ ψ.about V.x (V.pt g) := by
    obtain ⟨w, n, e, e'⟩ := a _ (V.rational_pt g) h
    rw [Scene.ord, Scene.ord, e, e']
    refine ⟨fun l => not_lt.1 fun o => ?_, fun _ => by gcongr⟩
    have z := (Divisor.nonneg ..).trans_lt o
    exact l.not_gt (mul_lt_mul_of_pos_left o (pos_of_mul_pos_left (e ▸ b _ z h) z.le))
  simp only [mem_above]
  exact ⟨fun ⟨g, m, h⟩ => ⟨⟨g, m.1, h⟩, (this g h).2 m.2⟩, fun ⟨⟨g, m, h⟩, l⟩ => ⟨g, ⟨m, (this g h).1 l⟩, h⟩⟩

structure OnOrbit (J : V.Ω.Place → ℝ) : Prop extends IsIdeal J where
  near : ∀ ε > 0, ∃ ψ, ∫ p, |J p - V.ord ψ p| ≤ ε

theorem onOrbit_ord (ψ) : V.OnOrbit (V.ord ψ) := ⟨V.isIdeal ψ, fun _ q => ⟨ψ, by simpa using q.le⟩⟩

theorem onOrbit_of_rational (r : IsRational V.ρ J) (c : IsCompact K) (s : ∀ p ∉ V.above K, J p = 0) : V.OnOrbit J := by
  obtain ⟨I, -, t⟩ := r
  refine ⟨⟨t.1, t.2⟩, fun ε q => ?_⟩
  obtain ⟨ψ, one, -⟩ := exists_profile (c.image (map_continuous V.e.symm)) isOpen_univ (subset_univ _)
  obtain ⟨A, l, b⟩ := exists_near_divisor V.W (V.rational.div ψ) t
    (.of_forall fun p => (em' _).imp (s p) fun ⟨g, m, k⟩ => ⟨_, by linarith [one g m, ψ.le_about g V.x], k⟩) q
  obtain ⟨φ, rfl⟩ := A.exists_about (l.trans (ψ.support_about V.x))
  exact ⟨φ, b⟩

namespace OnOrbit
variable {V} (h : V.OnOrbit J) (h' : V.OnOrbit J') {c : ℝ}
include h

theorem mul (p : 0 < c) : V.OnOrbit fun p => c * J p := by
  refine ⟨h.1.mul p.le, fun ε q => (h.near _ (div_pos q p)).elim fun ψ l => ⟨c • ψ, le_of_eq_of_le ?_ ((le_div_iff₀' p).1 l)⟩⟩
  rw [← integral_const_mul]
  exact integral_congr_ae ((V.ord_smul p.le ψ).mono fun _ e => by simp only [e, ← mul_sub, abs_mul, abs_of_pos p])

include h'

theorem integral_pos_le (l : ∀ K, IsCompact K → ∫ p in V.above K, J p - J' p ≤ c) : ∫ p, max (J p - J' p) 0 ≤ c := by
  refine le_of_forall_pos_le_add fun ε q => ?_
  obtain ⟨φ, a⟩ := h.near _ (half_pos q)
  obtain ⟨ψ, b⟩ := h'.near _ (half_pos q)
  obtain ⟨K₀, k, s⟩ := V.exists_support φ
  obtain ⟨K, k, e⟩ := V.exists_part k ψ φ
  have m := (V.isClosed_above k).measurableSet
  have d := h.integrable.sub h'.integrable
  have i := (h.integrable.sub (V.isIdeal φ).1).abs
  have j := (h'.integrable.sub (V.isIdeal ψ).1).abs
  refine (integral_mono_ae d.pos_part ((d.indicator m).add (i.add j)) ?_).trans ?_
  · filter_upwards [s, e, (V.isIdeal ψ).2] with p s e (n : 0 ≤ V.ord ψ p)
    classical simp only [Pi.add_apply, Pi.sub_apply, indicator_apply]
    grind
  · rw [integral_add' (d.indicator m) (i.add j), integral_add' i j, integral_indicator m]
    exact add_le_add (l K k) (add_halves ε ▸ add_le_add a b)

theorem integral_abs_le (l : ∀ K, IsCompact K → |(∫ p in V.above K, J p) - ∫ p in V.above K, J' p| ≤ c) : ∫ p, |J p - J' p| ≤ 2 * c := by
  have i := h.integrable; have j := h'.integrable
  have a := h.integral_pos_le h' fun K k => (integral_sub i.restrict j.restrict).trans_le (abs_sub_le_iff.1 (l K k)).1
  have b := h'.integral_pos_le h fun K k => (integral_sub j.restrict i.restrict).trans_le (abs_sub_le_iff.1 (l K k)).2
  refine le_of_eq_of_le (.trans ?_ (integral_add (i.sub j).pos_part (j.sub i).pos_part)) (two_mul c ▸ add_le_add a b)
  simp only [Pi.sub_apply, ← max_zero_add_max_neg_zero_eq_abs_self, neg_sub]

theorem ae_eq (e : ∀ K, IsCompact K → ∫ p in V.above K, J p = ∫ p in V.above K, J' p) : J =ᵐ[volume] J' :=
  ((integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (h.integrable.sub h'.integrable).abs).1
    (le_antisymm (mul_zero (2 : ℝ) ▸ h.integral_abs_le h' fun K k => by simp [e K k]) (by positivity))).mono fun _ => eq_of_abs_sub_eq_zero

end OnOrbit

theorem setIntegral_above (ψ : Profile G) (c : IsCompact K) : ∫ p in V.above K, V.ord ψ p = ∫ g in V.e ⁻¹' (V.pt ⁻¹' (V.pt '' K)), ψ g := by
  refine (setIntegral_placesAt V.W V.rational ψ (c.image (map_continuous V.e.symm))).trans ?_
  simp only [image_image, preimage_preimage, pt, ContinuousMulEquiv.symm_apply_apply]; rfl

end Maass.Descent.Ideals.View
