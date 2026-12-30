import Gln.GaussianModel.MaassForms.Line.Sites.Equidistribution

noncomputable section
namespace Maass.Line
open Adelic Filter Topology MeasureTheory Matrix
open scoped Pointwise
attribute [-simp] Matrix.GeneralLinearGroup.fin_two_smul Padic.eq_padicNorm
variable {ℓ : ℕ} [Fact ℓ.Prime] (g h : GL (Fin 2) (𝔸 ℓ))

instance : (volume : Measure (Plane ℓ)).Regular := Measure.regular_of_isAddLeftInvariant isCompact_closure_square
  ⟨fun _ => (2⁻¹, 0), interior_mono subset_closure (mem_interior_iff_mem_nhds.2 (set_pi_mem_nhds Set.finite_univ fun _ _ =>
    prod_mem_nhds (Ico_mem_nhds (by norm_num) (by norm_num)) (isOpen_Zhat.mem_nhds (zero_mem _))))⟩ isCompact_closure_square.measure_ne_top

theorem modulus_pos : 0 < modulus g := distribHaarChar_pos (A := Plane ℓ) (g := g)

theorem volume_smul (s : Set (Plane ℓ)) : volume (g • s) = .ofReal (modulus g) * volume s := by
  rw [← distribHaarChar_mul]; exact congrArg (· * _) ENNReal.ofReal_coe_nnreal.symm

theorem map_smul_volume : volume.map (g • · : Plane ℓ → Plane ℓ) = ENNReal.ofReal (modulus g)⁻¹ • volume := Measure.ext fun s m => by
  rw [Measure.map_apply (continuous_const_smul g).measurable m, Set.preimage_smul, volume_smul, map_inv]; rfl

theorem integral_comp_smul (f : Plane ℓ → ℝ) : ∫ u, f (g • u) = (∫ u, f u) / modulus g := by
  refine ((Homeomorph.smul g).measurableEmbedding.integral_map f).symm.trans ?_
  change ∫ u, f u ∂volume.map (g • ·) = _
  rw [map_smul_volume, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.2 (modulus_pos g)).le, smul_eq_mul, inv_mul_eq_div]

variable {g} in
theorem measurePreserving_of_modulus (e : modulus g = 1) : MeasurePreserving (g • · : Plane ℓ → Plane ℓ) :=
  ⟨(continuous_const_smul g).measurable, by simp [map_smul_volume, e]⟩

omit [Fact ℓ.Prime] in
theorem scalar_smul (x : (𝔸 ℓ)ˣ) (u : Plane ℓ) (i) : (GeneralLinearGroup.scalar (Fin 2) x • u) i = x * u i := mulVec_diagonal ..

private theorem modulus_sq : modulus g ^ 2 = modulus (GeneralLinearGroup.scalar _ g.det) := by
  obtain ⟨s, e⟩ := exists_sq_eq g
  have : modulus s.toGL = 1 := congrArg NNReal.toReal (character_eq_one ((distribHaarChar (Plane ℓ)).comp SpecialLinearGroup.toGL) s)
  rw [← map_pow, show g ^ 2 = GeneralLinearGroup.scalar _ g.det * s.toGL from Units.ext (e.trans (smul_eq_diagonal_mul ..)), map_mul, this, mul_one]

private theorem modulus_unit (x : (𝔸 ℓ)ˣ) (h : ∀ p, ‖ev p x.1.2‖ = 1) : modulus (GeneralLinearGroup.scalar _ x) = |x.1.1| ^ 2 := by
  have e : (GeneralLinearGroup.scalar (Fin 2) x)⁻¹ • square ℓ = .pi .univ fun _ => ((x.1.1 * ·) ⁻¹' .Ico 0 1) ×ˢ Zhat ℓ := by
    ext u; rw [Set.mem_inv_smul_set_iff, mem_square, Set.mem_univ_pi]
    exact forall_congr' fun i => by rw [scalar_smul]; exact and_congr .rfl (by simp [mem_Zhat, mem_box_one, h])
  have := congrArg ENNReal.toReal (volume_smul (GeneralLinearGroup.scalar _ x)⁻¹ (square ℓ))
  rw [e, volume_pi_pi, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_preimage_mul_left (a := x.1.1) (x.isUnit.map (RingHom.fst ..)).ne_zero] at this
  simpa [(modulus_pos _).le] using this.symm

private theorem modulus_rat (q : ℚˣ) (h : ‖(q.1 : ℚ_[ℓ])‖ = 1) : modulus (GeneralLinearGroup.scalar _ (q.map (algebraMap ℚ (𝔸 ℓ)).toMonoidHom)) = 1 := by
  set g := GeneralLinearGroup.scalar (Fin 2) (q.map (algebraMap ℚ (𝔸 ℓ)).toMonoidHom)
  obtain ⟨D, e⟩ : ∃ D : Div ℓ, D.mass = 1 := exists_profile_mass (Shift ℓ) zero_le_one
  have t (D : Div ℓ) := tendsto_sum_sites (continuous_div D) (hasCompactSupport_div D) tendsto_id fun _ => 0
  have := tendsto_nhds_unique (t (pull g D)) ((t D).congr fun r => ?_)
  · simpa [integral_comp_smul, ← mass_div, e] using this
  · rw [← finsum_comp_equiv (MulAction.toPerm q)]; congr 2 with a
    refine finsum_congr_Prop (by simp [mem_disc, Units.smul_def, h]) fun _ => congrArg D (funext fun i => ?_)
    rw [zero_add, zero_add, scalar_smul]; exact map_mul (algebraMap ℚ (𝔸 ℓ)) q.1 (a i)

variable {g} in
theorem modulus_of_norm {q : ℚ} (h : ‖(q : ℚ_[ℓ])‖ = 1) (e : ∀ p, ‖ev p g.1.det.2‖ = ‖(q : ℚ_[p])‖) : modulus g = |g.1.det.1 / q| := by
  have z : q ≠ 0 := by rintro rfl; simp at h
  have := modulus_unit (g.det * (Units.mk0 _ (inv_ne_zero z)).map (algebraMap ℚ (𝔸 ℓ)).toMonoidHom) (by simp [e, z, -Units.coe_map_inv])
  rw [map_mul, map_mul, modulus_rat _ (by simpa), mul_one, ← modulus_sq, sq_eq_sq₀ (modulus_pos g).le (abs_nonneg _)] at this
  simpa [div_eq_mul_inv] using this

variable {g} in
theorem modulus_of_integral (a : g.1.det.2 ∈ Zhat ℓ) (b : g⁻¹.1.det.2 ∈ Zhat ℓ) : modulus g = |g.1.det.1| := by
  refine (modulus_of_norm (q := 1) (by simp) fun p => (a p).antisymm ?_).trans (by simp)
  have : g.1.det * g⁻¹.1.det = 1 := by rw [← det_mul, g.mul_inv, det_one]
  refine le_trans ?_ (mul_le_of_le_one_right (norm_nonneg _) (mem_box_one.1 b p))
  rw [← norm_mul, ← map_mul, ← Prod.snd_mul, this]; simp

@[fun_prop] theorem continuous_modulus : Continuous (modulus (ℓ := ℓ)) := by
  have c : Continuous fun g : GL (Fin 2) (𝔸 ℓ) => g.1.det := Units.continuous_val.matrix_det
  have n := (isOpen_Zhat.preimage c.snd).mem_nhds (x := 1) (by simp)
  refine continuous_of_continuousAt_one _ (c.fst.abs.continuousAt.congr ?_)
  filter_upwards [n, inv_mem_nhds_one _ n] with g a b using (modulus_of_integral a b).symm

theorem product_formula {q : ℚ} (z : q ≠ 0) : |(q : ℝ)| * ‖(q : ℚ_[ℓ])‖ * ∏ᶠ p : Away ℓ, ‖(q : ℚ_[p])‖ = 1 := by
  let f : ℚ →*₀ ℝ :=
    { toFun q := |(q : ℝ)| * ‖(q : ℚ_[ℓ])‖ * ∏ᶠ p : Away ℓ, ‖(q : ℚ_[p])‖
      map_zero' := by simp
      map_one' := by simp
      map_mul' a b := by
        by_cases x : a = 0; · simp [x]
        by_cases y : b = 0; · simp [y]
        simp only [Rat.cast_mul, norm_mul, abs_mul]
        rw [finprod_mul_distrib (eventually_norm_ratCast x) (eventually_norm_ratCast y)]; ring }
  have (n : ℕ) (z : n ≠ 0) : f n = 1 := by
    induction n using induction_on_primes with
    | zero => contradiction
    | one => simp
    | prime_mul p n h ih =>
      rw [Nat.cast_mul, map_mul, ih (right_ne_zero_of_mul z), mul_one]
      have k (r : ℕ) [Fact r.Prime] (n : r ≠ p) : ‖(p : ℚ_[r])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out h).2 n)
      have := Fact.mk h
      obtain rfl | e := eq_or_ne p ℓ
      · simp [f, norm_prime_away, h.ne_zero]
      · have := finprod_eq_single (fun r : Away ℓ => ‖(p : ℚ_[r])‖) ⟨p, h, e⟩ fun r n => k r (Subtype.coe_ne_coe.2 n)
        simp [f, this, k ℓ e.symm, h.ne_zero]
  have e : f q.num = f q.num.natAbs := by obtain e | e := abs_choice q.num <;> rw [Nat.cast_natAbs, e]; simp [f]
  change f q = 1
  rw [← q.num_div_den, map_div₀, e, this _ (by simpa), this _ q.den_nz, div_one]

theorem modulus_eq : modulus g = |g.1.det.1| * ∏ᶠ p : Away ℓ, ‖ev p g.1.det.2‖ := by
  obtain ⟨q, z, h, (e : ∀ p, ‖ev p g.1.det.2‖ = _)⟩ := exists_mul_unit (g.det.map (MonoidHom.snd ..))
  have := product_formula (ℓ := ℓ) z.ne'
  rw [modulus_of_norm h e, funext e, eq_inv_of_mul_eq_one_right this, h, mul_one, abs_div, div_eq_mul_inv]

variable {g} in
theorem modulus_of_det {q : ℚ} (e : g.1.det = algebraMap ℚ _ q) : modulus g = ‖(q : ℚ_[ℓ])‖⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [modulus_eq, e, mul_right_comm]
  exact product_formula fun z => g.det.ne_zero (e.trans (by rw [z, map_zero]))

variable {g} in
theorem modulus_of_det_one (e : g.1.det = 1) : modulus g = 1 := (modulus_of_det (e.trans (map_one _).symm)).trans (by simp)

variable {g} in
theorem modulus_of_natCast {n : ℕ} (e : g.1 = n) : modulus g = ‖(n : ℚ_[ℓ])‖⁻¹ ^ 2 :=
  (modulus_of_det (q := n ^ 2) (by rw [e, map_pow, map_natCast, ← diagonal_natCast]; simp)).trans (by simp)

variable {g} in
theorem modulus_of_prime (e : g.1 = ℓ) : modulus g = ℓ ^ 2 := by simp [modulus_of_natCast e]
variable {g} in
theorem modulus_of_away {p : Away ℓ} (e : g.1 = p.1) : modulus g = 1 := by
  simp [modulus_of_natCast e, Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out p.2.1).2 p.2.2.symm)]

theorem modulus_ratGL (γ : GL (Fin 2) ℚ) : modulus (rationalAdelicGL (ℓ := ℓ) γ) = ‖(γ.1.det : ℚ_[ℓ])‖⁻¹ := modulus_of_det (RingHom.map_det ..).symm
theorem modulus_ratUnitDetSubgroup_eq_one (g : AdelicGLRationalDet ℓ) : modulus g.1 = 1 := let ⟨_, h, e⟩ := g.2; by rw [modulus_of_det e, h, inv_one]
theorem modulus_realGL (t : GL (Fin 2) ℝ) : modulus (realGL (ℓ := ℓ) t) = |t.1.det| := by simp [modulus_eq]

theorem modulus_finGL {M} {u : GL (Fin 2) (Af ℓ)} (m : u ∈ DiagonalModLevelUnits ℓ M) : modulus (finiteAdelicGL u) = 1 := by
  have {u} (m : u ∈ DiagonalModLevelUnits ℓ M) : (finiteAdelicGL u).1.det.2 ∈ Zhat ℓ := by
    obtain ⟨a, b, c, d⟩ := m.1
    rw [coe_finiteAdelicGL, det_pairMat, det_fin_two u.1]; exact sub_mem (mul_mem a d) (mul_mem (box_le_Zhat b) (box_le_Zhat c))
  rw [modulus_of_integral (this m) (map_inv finiteAdelicGL u ▸ this (inv_mem m))]; simp

@[simp] theorem mass_pull (D : Div ℓ) : (pull g D).mass = D.mass / modulus g := by simp only [mass_div, pull_apply, integral_comp_smul]
@[simp] theorem mass_pullProfile (α : Profile (Shift ℓ)) : (pullProfile g α).mass = α.mass / modulus g := mass_pull g α

end Maass.Line
