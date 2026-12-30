import Gln.Results.AllFields.MaassForms.SlashAction

set_option autoImplicit false

open NumberField Filter Complex Function MeasureTheory
open NumberField.mixedEmbedding (normAtPlace latticeBasis mixedSpaceOfRealSpace)
open UpperHalfPlane hiding I
open scoped Classical MatrixGroups Topology ContDiff

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Half
open AutomorphicRepresentation (InfiniteAdeleSpace)
open FlathDecomposition (RealPlace ComplexPlace)

abbrev v₀ : InfinitePlace ℚ := Rat.infinitePlace
abbrev w₀ : RealPlace ℚ := ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩
theorem eq_w₀ (w : RealPlace ℚ) : w = w₀ := Subsingleton.elim _ _
theorem no_complex (w : ComplexPlace ℚ) : False :=
  InfinitePlace.not_isReal_iff_isComplex.2 w.2 (Subsingleton.elim v₀ w.1 ▸ Rat.isReal_infinitePlace)

def ρ : InfiniteAdeleSpace ℚ →+* ℝ := (Pi.evalRingHom (fun _ : RealPlace ℚ => ℝ) w₀).comp (RingHom.fst _ _)
theorem ρ_rat (x : ℚ) : ρ (mixedEmbedding ℚ x) = x := eq_ratCast (ρ.comp (mixedEmbedding ℚ)) x
theorem ρ_inj : Injective ρ := fun _ _ h => Prod.ext (funext fun w => (eq_w₀ w).symm ▸ h) (funext fun w => (no_complex w).elim)
theorem norm_ρ (x : InfiniteAdeleSpace ℚ) : normAtPlace v₀ x = |ρ x| := mixedEmbedding.normAtPlace_apply_of_isReal Rat.isReal_infinitePlace x
theorem ρ_arch (g : GL (Fin 2) ℚ) (i j) : ρ (arch g i j) = g i j := ρ_rat _
theorem ρ_det (g : GL (Fin 2) ℚ) : ρ (arch g).val.det = g.val.det := by
  simp only [Matrix.det_fin_two, map_sub, map_mul, ρ_arch, Rat.cast_sub, Rat.cast_mul]
theorem positive_iff (g : GL (Fin 2) ℚ) : Positive (arch g) ↔ 0 < g.val.det := by
  rw [← Rat.cast_pos (K := ℝ), ← ρ_det]
  exact ⟨fun h => h w₀, fun h w => (eq_w₀ w).symm ▸ h⟩
theorem int_surj (x : 𝓞 ℚ) : ∃ n : ℤ, x = n := ⟨Rat.ringOfIntegersEquiv x, Rat.ringOfIntegersEquiv.injective (by simp)⟩

def L : Pt ℚ ≃L[ℝ] ℂ := LinearEquiv.toContinuousLinearEquiv
  { toFun p := ⟨ρ p.1, p.2 v₀⟩
    invFun z := ((fun _ => z.re, 0), fun _ => z.im)
    map_add' _ _ := rfl
    map_smul' c p := Complex.ext (Complex.smul_re c ⟨ρ p.1, p.2 v₀⟩).symm (Complex.smul_im c ⟨ρ p.1, p.2 v₀⟩).symm
    left_inv _ := Prod.ext (ρ_inj rfl) (funext fun w => Subsingleton.elim v₀ w ▸ rfl)
    right_inv _ := rfl }
theorem L_re (p : Pt ℚ) : (L p).re = ρ p.1 := rfl
theorem L_im (p : Pt ℚ) : (L p).im = p.2 v₀ := rfl
theorem L_add (p : Pt ℚ) (x : InfiniteAdeleSpace ℚ) : L (p + (x, 0)) = L p + ρ x := map_add L _ _
theorem mem_upper {p : Pt ℚ} : p ∈ upper ↔ 0 < (L p).im := ⟨fun h => h v₀, fun h w => Subsingleton.elim v₀ w ▸ h⟩
theorem add_upper {p : Pt ℚ} {x : InfiniteAdeleSpace ℚ} : p + (x, 0) ∈ upper ↔ p ∈ upper := by simp [upper]
theorem isOpen_upper : IsOpen (upper (F := ℚ)) := by
  rw [show upper = L ⁻¹' {z : ℂ | 0 < z.im} from Set.ext fun _ => mem_upper]
  exact isOpen_half.preimage L.continuous

section
variable (g : GL (Fin 2) ℚ) (p : Pt ℚ)
theorem den_eq : den (arch g) p v₀ = normSq (g 1 0 * L p + g 1 1) := by
  simp only [den, norm_ρ, mul_pow, sq_abs, map_add, map_mul, ρ_arch]
  simp [normSq_apply, L_re, L_im]
  ring

theorem act_eq (pos : 0 < g.val.det) : L (act (arch g) p) = (g 0 0 * L p + g 0 1) / (g 1 0 * L p + g 1 1) := by
  have s (x) : ρ (star x) = ρ x := rfl
  have m (y) : ρ (mixedSpaceOfRealSpace y) = y v₀ := rfl
  apply Complex.ext
  · simp only [L_re, act, map_add, map_mul, s, m, ρ_arch, Pi.inv_apply, Pi.pow_apply, den_eq, div_re]
    simp [L_re, L_im]
    ring
  · simp only [L_im, act, norm_ρ, ρ_det, den_eq, div_im, abs_of_pos (Rat.cast_pos (K := ℝ).2 pos)]
    simp [L_re, L_im, Matrix.det_fin_two]
    ring

theorem act_off (h : p ∉ upper) : act (arch g) p ∉ upper := fun a =>
  (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mixedEmbedding.normAtPlace_nonneg _ _) (not_lt.1 (mt mem_upper.2 h)))
    (den_eq g p ▸ normSq_nonneg _)).not_gt (a v₀)

theorem slash_eq (k : ℤ) (F : Pt ℚ → ℂ) : slash (fun _ => k) F (arch g) p =
    ((g 1 0 * L p + g 1 1) / ‖(g 1 0 * L p + g 1 1 : ℂ)‖) ^ (-k) * F (act (arch g) p) := by
  have e : ((ρ (arch g 1 0 * p.1 + arch g 1 1) : ℝ) + (ρ (arch g 1 0) * p.2 v₀ : ℝ) * I : ℂ) = g 1 0 * L p + g 1 1 := by
    simp only [map_add, map_mul, ρ_arch]
    apply Complex.ext <;> simp [L_re, L_im]
  rw [slash, Fintype.prod_subsingleton _ w₀, Complex.norm_def, ← den_eq, ← e]
  rfl
end

variable {k : ℤ} {f : ℍ → ℂ} {t : ℚ}

def fam (f : ℍ → ℂ) (t : ℚ) (p : Pt ℚ) : ℂ := if p ∈ upper then f (ofComplex (L p / t)) else 0

theorem family_eq (𝔞 : Ideals ℚ) : family f 𝔞 = fam f (FractionalIdeal.absNorm 𝔞.val) := funext fun p => by
  rw [fam, ← re_add_im (L p)]
  rfl

theorem im_aff (z : ℂ) (r e s : ℚ) : ((r * z + e) / s).im = r * z.im / s := by
  rw [← ofReal_ratCast s, div_ofReal_im]
  simp

theorem fam_apply (pos : 0 < t) {p : Pt ℚ} {z : ℍ} (h : L p / t = z) : p ∈ upper ∧ fam f t p = f z ∧ p.2 v₀ = t * z.im := by
  have t0 : (0 : ℝ) < t := Rat.cast_pos.2 pos
  have y : p.2 v₀ = t * z.im := by
    rw [← coe_im, ← h, ← ofReal_ratCast, div_ofReal_im, L_im, mul_div_cancel₀ _ t0.ne']
  have u : p ∈ upper := mem_upper.2 ((mul_pos t0 z.im_pos).trans_eq y.symm)
  exact ⟨u, by rw [fam, ite_eq_left u, h, ofComplex_apply], y⟩

theorem exists_point (pos : 0 < t) {p : Pt ℚ} (h : p ∈ upper) : ∃ z : ℍ, L p / t = z :=
  ⟨⟨L p / t, by rw [← ofReal_ratCast, div_ofReal_im]; exact div_pos (mem_upper.1 h) (Rat.cast_pos.2 pos)⟩, rfl⟩

theorem point_one (z : ℍ) : L (L.symm z) / (1 : ℚ) = z := by simp

theorem slash_fam (g : GL (Fin 2) ℚ) (γ : SL(2, ℤ)) {r e s : ℚ} (pos : 0 < t) (r0 : 0 < r) (s0 : 0 < s) (a : g 0 0 = γ 0 0 * r) (b : g 0 1 = γ 0 0 * e + γ 0 1 * s)
    (c : t * g 1 0 = γ 1 0 * r) (d : t * g 1 1 = γ 1 0 * e + γ 1 1 * s) (p : Pt ℚ) :
    slash (fun _ => k) (fam f t) (arch g) p = if p ∈ upper then S k f γ (ofComplex ((r * L p + e) / s)) else 0 := by
  rw [slash_eq]
  split_ifs with u
  swap
  · rw [fam, ite_eq_right (act_off g p u), mul_zero]
  have one : (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 : ℚ) = 1 := by exact_mod_cast (Matrix.det_fin_two γ.1).symm.trans γ.2
  have det : 0 < g.val.det := pos_of_mul_pos_left (b := t) (by
    rw [Matrix.det_fin_two]
    exact (mul_pos r0 s0).trans_eq (by rw [a, b]; linear_combination -(r * s) * one - (γ 0 0 * r) * d + (γ 0 0 * e + γ 0 1 * s) * c)) pos.le
  have w0 : 0 < ((r * L p + e) / s).im := im_aff _ r e s ▸ div_pos (mul_pos (Rat.cast_pos.2 r0) (mem_upper.1 u)) (Rat.cast_pos.2 s0)
  obtain ⟨w, hw⟩ : ∃ w : ℍ, (r * L p + e) / s = w := ⟨⟨_, w0⟩, rfl⟩
  have t1 : (t : ℂ) ≠ 0 := Rat.cast_ne_zero.2 pos.ne'
  have s1 : (s : ℂ) ≠ 0 := Rat.cast_ne_zero.2 s0.ne'
  have c' : (t * g 1 0 : ℂ) = γ 1 0 * r := by exact_mod_cast c
  have d' : (t * g 1 1 : ℂ) = γ 1 0 * e + γ 1 1 * s := by exact_mod_cast d
  have hw' := (div_eq_iff s1).1 hw
  have num : (g 0 0 * L p + g 0 1 : ℂ) = s * (γ 0 0 * w + γ 0 1) := by
    rw [a, b]
    push_cast
    linear_combination (γ 0 0 : ℂ) * hw'
  have dn : (g 1 0 * L p + g 1 1 : ℂ) = ((s / t : ℝ) : ℂ) * (γ 1 0 * w + γ 1 1) := by
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff t1]
    linear_combination L p * c' + d' + (γ 1 0 : ℂ) * hw'
  have q : (0 : ℝ) < s / t := div_pos (Rat.cast_pos.2 s0) (Rat.cast_pos.2 pos)
  have pt : L (act (arch g) p) / t = (γ • w : ℍ) := by
    have := den_ne γ w
    rw [act_eq g p det, num, dn, coe_specialLinearGroup_apply]
    simp only [eq_intCast]
    push_cast
    field_simp
  rw [(fam_apply pos pt).2.1, hw, ofComplex_apply, S, phase, dn, norm_mul, Complex.norm_real, Real.norm_of_nonneg q.le, ofReal_mul,
    mul_div_mul_left _ _ (ofReal_ne_zero.2 q.ne')]

def A (pos : 0 < t) : Pt ℚ ≃L[ℝ] ℂ :=
  L.trans (LinearEquiv.smulOfNeZero ℝ ℂ (t : ℝ)⁻¹ (inv_ne_zero (Rat.cast_ne_zero.2 pos.ne'))).toContinuousLinearEquiv
theorem A_smul (pos : 0 < t) (p : Pt ℚ) : A pos p = (t : ℝ)⁻¹ • L p := rfl
theorem A_div (pos : 0 < t) (p : Pt ℚ) : A pos p = L p / t := by
  rw [A_smul, real_smul, ofReal_inv, ofReal_ratCast, inv_mul_eq_div]

theorem fam_near (pos : 0 < t) {p : Pt ℚ} (h : p ∈ upper) : fam f t =ᶠ[𝓝 p] (f ∘ ofComplex) ∘ A pos :=
  eventually_of_mem (isOpen_upper.mem_nhds h) fun x hx => by rw [fam, ite_eq_left hx, comp_apply, comp_apply, A_div]

theorem smooth_iff (pos : 0 < t) : ContDiffOn ℝ ∞ (fam f t) upper ↔ ContDiffOn ℝ ∞ (f ∘ ofComplex) {z : ℂ | 0 < z.im} := by
  refine ⟨fun h z hz => ?_, fun h p hp => ?_⟩
  · have u : (A pos).symm z ∈ upper := (fam_apply (f := f) pos (z := ⟨z, hz⟩) ((A_div pos _).symm.trans ((A pos).apply_symm_apply z))).1
    exact ((A pos).contDiffAt_comp_iff.1 ((h.contDiffAt (isOpen_upper.mem_nhds u)).congr_of_eventuallyEq (fam_near pos u).symm)).contDiffWithinAt
  · obtain ⟨z, hz⟩ := exists_point pos hp
    have : ContDiffAt ℝ ∞ (f ∘ ofComplex) (A pos p) := by
      rw [A_div, hz]
      exact h.contDiffAt (isOpen_half.mem_nhds z.im_pos)
    exact ((this.comp p (A pos).contDiff.contDiffAt).congr_of_eventuallyEq (fam_near pos hp)).contDiffWithinAt

theorem along_near (B : Pt ℚ ≃L[ℝ] ℂ) {F : Pt ℚ → ℂ} {G : ℂ → ℂ} {p : Pt ℚ} (h : F =ᶠ[𝓝 p] G ∘ B) (x y) : along x y F =ᶠ[𝓝 p] D (B (x, y)) G ∘ B :=
  (h.fderiv (𝕜 := ℝ)).mono fun q e => by
    rw [along, e, B.comp_right_fderiv]
    rfl

theorem laplace_eq (pos : 0 < t) (h : ContDiffOn ℝ ∞ (f ∘ ofComplex) {z : ℂ | 0 < z.im}) {p : Pt ℚ} {z : ℍ} (e : L p / t = z) :
    let X := along (F := ℚ) (Pi.single w₀ 1, 0) 0; let Y := along (F := ℚ) 0 (Pi.single v₀ 1);
    -(p.2 v₀ : ℂ) ^ 2 * (X (X (fam f t)) p + Y (Y (fam f t)) p) + I * k * p.2 v₀ * X (fam f t) p =
      -(z.im : ℂ) ^ 2 * Laplacian.laplacian (f ∘ ofComplex) (z : ℂ) + I * k * z.im * fderiv ℝ (f ∘ ofComplex) z 1 := by
  intro X Y
  obtain ⟨u, -, y⟩ := fam_apply (f := f) pos e
  have n := fam_near (f := f) pos u
  have c : ContDiffAt ℝ ∞ (f ∘ ofComplex) (z : ℂ) := h.contDiffAt (isOpen_half.mem_nhds z.im_pos)
  have l1 : L ((Pi.single w₀ 1, 0), 0) = 1 := Complex.ext (Pi.single_eq_same (M := fun _ => ℝ) w₀ 1) rfl
  have l2 : L (0, Pi.single v₀ 1) = I := Complex.ext rfl (Pi.single_eq_same (M := fun _ => ℝ) v₀ 1)
  have t1 : (t : ℂ) ≠ 0 := Rat.cast_ne_zero.2 pos.ne'
  have z1 : A pos p = z := (A_div pos p).trans e
  have a : X (fam f t) p = _ := (along_near _ n _ _).eq_of_nhds
  have b : X (X (fam f t)) p = _ := (along_near _ (along_near _ n _ _) _ _).eq_of_nhds
  have d : Y (Y (fam f t)) p = _ := (along_near _ (along_near _ n _ _) _ _).eq_of_nhds
  rw [comp_apply, z1, A_smul, l1] at a b
  rw [comp_apply, z1, A_smul, l2] at d
  rw [a, b, d, lap_eq c, DD c, DD c, DD c, DD c, D, y]
  simp only [map_smul, _root_.smul_apply]
  simp only [real_smul]
  push_cast
  field_simp

theorem fam_growth (pos : 0 < t) {C : ℝ} {m : ℕ} (h : ∀ z : ℍ, ‖f z‖ ≤ C * max z.im (1 / z.im) ^ m) (p : Pt ℚ) :
    ‖fam f t p‖ ≤ |C| * (t + (t : ℝ)⁻¹) ^ m * (1 + ‖p‖ + ‖p.2⁻¹‖) ^ m := by
  have t0 : (0 : ℝ) < t := Rat.cast_pos.2 pos
  by_cases u : p ∈ upper
  swap
  · rw [fam, ite_eq_right u, norm_zero]
    positivity
  obtain ⟨z, e⟩ := exists_point pos u
  obtain ⟨-, v, y⟩ := fam_apply (f := f) pos e
  have a : t * z.im ≤ ‖p‖ := y.ge.trans ((Real.le_norm_self _).trans ((norm_le_pi_norm p.2 v₀).trans (norm_snd_le p)))
  have b : (t * z.im)⁻¹ ≤ ‖p.2⁻¹‖ := y ▸ (Real.le_norm_self _).trans (norm_le_pi_norm p.2⁻¹ v₀)
  have z0 := z.im_pos
  have n1 := norm_nonneg p
  have n2 := norm_nonneg p.2⁻¹
  have i0 := inv_pos.2 t0
  rw [v, mul_assoc, ← mul_pow]
  refine (h z).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (le_max_of_le_left z0.le) (max_le ?_ ?_) m) (by positivity) (abs_nonneg C))
  · calc z.im = (t : ℝ)⁻¹ * (t * z.im) := by field_simp
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  · calc 1 / z.im = t * (t * z.im)⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

theorem meanZero_iff {u : ℝ → ℂ} (c : Continuous u) : (MeanZero fun x : Unit → InfiniteAdeleSpace ℚ => u (ρ (x ()))) ↔ Mean u := by
  refine exists_congr fun M => and_congr_right fun M0 => ?_
  have per : (∀ (b : Unit → 𝓞 ℚ) (x : Unit → InfiniteAdeleSpace ℚ), u (ρ ((x + fun i => mixedEmbedding ℚ (M * b i)) ())) = u (ρ (x ()))) ↔ Periodic u M := by
    simp only [Pi.add_apply, map_add, ρ_rat]
    have r (s : ℝ) : ρ (fun _ => s, 0) = s := rfl
    refine ⟨fun h s => by simpa [r] using h 1 fun _ => (fun _ => s, 0), fun h b x => ?_⟩
    obtain ⟨n, e⟩ := int_surj (b ())
    simpa [e, mul_comm] using h.int_mul n (ρ (x ()))
  refine (and_congr_left' per).trans (and_congr_right fun p => ?_)
  obtain ⟨_⟩ : Nonempty (Unique (Module.Free.ChooseBasisIndex ℤ (𝓞 ℚ))) := by
    rw [← Fintype.card_eq_one_iff_nonempty_unique, ← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank, Module.finrank_self]
  let T : (Unit → InfiniteAdeleSpace ℚ) ≃L[ℝ] ℝ :=
    ((LinearEquiv.funUnique Unit ℝ _).trans ((latticeBasis ℚ).equivFun.trans (LinearEquiv.funUnique _ ℝ ℝ))).toContinuousLinearEquiv
  have hT (x) : T x = (latticeBasis ℚ).repr (x ()) default := rfl
  obtain ⟨n, e⟩ := int_surj (RingOfIntegers.basis ℚ default)
  have hn : ρ (latticeBasis ℚ default) = n := by
    rw [mixedEmbedding.latticeBasis_apply, ρ_rat, integralBasis_apply, e]
    simp
  have n0 : (n : ℝ) ≠ 0 := hn ▸ (map_ne_zero_iff ρ ρ_inj).2 ((latticeBasis ℚ).ne_zero default)
  have c0 : (n : ℝ) * M ≠ 0 := mul_ne_zero n0 (Nat.cast_ne_zero.2 M0)
  have val (x : Unit → InfiniteAdeleSpace ℚ) : ρ ((M • x) ()) = T x * (n * M) := by
    have := (latticeBasis ℚ).sum_repr (x ())
    rw [Fintype.sum_subsingleton _ default] at this
    have r : ρ (x ()) = T x * ρ (latticeBasis ℚ default) := (congrArg ρ this).symm
    rw [Pi.smul_apply, map_nsmul, r, hn, nsmul_eq_mul]
    ring
  have dom : (Set.univ.pi fun _ : Unit => ZSpan.fundamentalDomain (latticeBasis ℚ)) = T ⁻¹' Set.Ico 0 1 := Set.ext fun x =>
    ⟨fun h => h () trivial default, fun h _ _ i => Subsingleton.elim default i ▸ h⟩
  have ch := T.toHomeomorph.measurableEmbedding.setIntegral_map (μ := volume) (fun y => u (y * (n * M))) (Set.Ico 0 1)
  have ha := Measure.isAddLeftInvariant_eq_smul (Measure.map T volume) volume
  have h0 := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (Measure.map T volume) volume
  simp only [val, dom]
  refine (Eq.congr_left ch.symm).trans ?_
  rw [ContinuousLinearEquiv.coe_toHomeomorph, ha, Measure.restrict_smul, integral_smul_nnreal_measure, smul_eq_zero_iff_right h0.ne', integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_mul_right u c0, zero_mul, one_mul, mean_mul c p,
    smul_eq_zero_iff_right (inv_ne_zero c0), mul_eq_zero_iff_left (by exact_mod_cast n0)]

end MainClauses.ArithmeticGeometry.Congruence.Half
