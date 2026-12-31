import Gln.GaussianModel.MaassForms.Adelic.CuspSpace

noncomputable section
namespace Maass.Automorphic.Lift
open Adelic UpperHalfPlane Filter Topology MeasureTheory Set CongruenceSubgroup Matrix
open scoped MatrixGroups NNReal Pointwise

theorem eq_smul_volume (ν : Measure ℍ) [IsFiniteMeasureOnCompacts ν] (h : ∀ r : SL(2, ℝ), ν.map (r • ·) = ν) : ∃ c : ℝ≥0, ν = c • volume := by
  let _ : Mul ℍ := ⟨fun z w => ⟨z.re + z.im * w, by simpa using mul_pos z.im_pos w.im_pos⟩⟩
  let _ : One ℍ := ⟨I⟩
  let _ : Inv ℍ := ⟨fun z => ⟨(.I - z.re) / z.im, by simpa using z.im_pos⟩⟩
  have m (z w : ℍ) : ((z * w : ℍ) : ℂ) = (z : ℂ).re + (z : ℂ).im * w := rfl
  have o : ((1 : ℍ) : ℂ) = .I := rfl
  have i (z : ℍ) : ((z⁻¹ : ℍ) : ℂ) = (.I - z.re) / z.im := rfl
  let _ : Group ℍ := .ofLeftAxioms (fun a b c => by ext; simp only [m]; simp; ring) (fun a => by ext; simp only [m, o]; simp)
    fun a => by ext; simp only [m, o, i]; apply Complex.ext <;> simp [a.im_ne_zero]; ring
  have : ContinuousMul ℍ := ⟨.upperHalfPlaneMk (by fun_prop) _⟩
  have : ContinuousInv ℍ := ⟨.upperHalfPlaneMk (.div₀ (by fun_prop) (by fun_prop) fun z => by simp [z.im_ne_zero]) _⟩
  have : IsTopologicalGroup ℍ := {}
  have l (ν : Measure ℍ) (h : ∀ r : SL(2, ℝ), ν.map (r • ·) = ν) : ν.IsMulLeftInvariant := ⟨fun z => by
    convert h z.toSL2R using 3 with w
    have s : (z.im : ℂ) = √z.im * √z.im := mod_cast (Real.mul_self_sqrt z.im_pos.le).symm
    have n : (√z.im : ℂ) ≠ 0 := mod_cast (by positivity : √z.im ≠ 0)
    ext; simp [m, coe_specialLinearGroup_apply, s]; field_simp; ring⟩
  have := l ν h
  have := l volume fun r => (measurePreserving_smul (SpecialLinearGroup.mapGL ℝ r) volume).map_eq
  have : NeZero (volume : Measure ℍ) := ⟨fun z => by
    rw [volume_def, withDensity_eq_zero_iff (Measurable.aemeasurable (by fun_prop))] at z
    have k : (volume.comap UpperHalfPlane.coe) univ = 0 := by simpa [EventuallyEq, ae_iff, ← NNReal.coe_eq_zero, im_ne_zero] using z
    rw [measurableEmbedding_coe.comap_apply, image_univ] at k
    exact isOpenEmbedding_coe.isOpen_range.measure_ne_zero _ (range_nonempty _) k⟩
  have : (volume : Measure ℍ).IsHaarMeasure := {}
  exact ⟨_, Measure.isMulLeftInvariant_eq_smul ν volume⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {M : ℕ}

def atReal : GL (Fin 2) (𝔸 ℓ) →* GL (Fin 2) ℝ := GeneralLinearGroup.map (RingHom.fst _ _)

scoped instance : MulAction (G ℓ) ℍ := .compHom ℍ (M := Equiv.Perm ℍ) (N := G ℓ) <|
  QuotientGroup.lift _ ((MulAction.toPermHom _ ℍ).comp (atReal.comp (AdelicGLRationalDet ℓ).subtype)) fun g (m : g.1 ∈ Subgroup.center _) => by
    obtain ⟨u, e⟩ := GeneralLinearGroup.center_eq_range_scalar.le m
    ext1 z
    simp [← e, atReal, GeneralLinearGroup.map_scalar]

theorem cls_smul (g : AdelicGLRationalDet ℓ) (z : ℍ) : cls g • z = atReal g.1 • z := rfl

@[simp] theorem real_smul (r) (z : ℍ) : real (ℓ := ℓ) r • z = r • z := congrArg (· • z) (Units.ext rfl : atReal _ = SpecialLinearGroup.mapGL ℝ r)

@[simp] theorem fin_smul (u) (z : ℍ) : fin (ℓ := ℓ) u • z = z := (congrArg (· • z) (Units.ext rfl : atReal (slToAdelicGL (pairSL (1, u))).1 = 1)).trans (one_smul _ _)

@[simp] theorem int_smul (γ : SL(2, ℤ)) (z : ℍ) : rat (intSLToRationalGL (ℓ := ℓ) γ) • z = γ • z := by rw [rat_int, mul_smul, fin_smul, real_smul]; rfl

theorem conj_smul (h) (g : G ℓ) (z : ℍ) : Adelic.conj (finiteAdelicGL h) g • z = g • z := by
  obtain ⟨g, rfl⟩ := cls_surjective g
  have : atReal (finiteAdelicGL h) = 1 := Units.ext rfl
  simp [conj_cls, cls_smul, this]

scoped instance : ContinuousSMul (G ℓ) ℍ := ⟨(isOpenQuotientMap_cls.prodMap .id).continuous_comp_iff.1 <|
  have : Continuous (atReal (ℓ := ℓ)) := Units.continuous_map (continuous_id.matrix_map continuous_fst)
  show Continuous fun p : AdelicGLRationalDet ℓ × ℍ => atReal p.1.1 • p.2 by fun_prop⟩

theorem level_smul {B C u} (m : u ∈ level ℓ B C) (z : ℍ) : u • z = z := by obtain ⟨u, -, rfl⟩ := m; exact fin_smul u z

variable (ℓ M) in
def part : Subgroup (G ℓ) where
  carrier := {g | ∃ r, ∃ u ∈ level ℓ 1 M, real r * u = g}
  one_mem' := ⟨1, 1, one_mem _, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨r, u, a, rfl⟩ ⟨s, v, b, rfl⟩
    exact ⟨r * s, u * v, mul_mem a b, by rw [map_mul, (commute_real_level a s).mul_mul_mul_comm]⟩
  inv_mem' := by rintro _ ⟨r, u, a, rfl⟩; exact ⟨r⁻¹, u⁻¹, inv_mem a, by rw [map_inv, (commute_real_level a r).mul_inv]⟩

theorem real_mem (r) : real r ∈ part ℓ M := ⟨r, 1, one_mem _, mul_one _⟩

theorem level_le : level ℓ 1 M ≤ part ℓ M := fun u m => ⟨1, u, m, by simp⟩

theorem U_le : U ℓ M ≤ level ℓ 1 M := level_anti (one_dvd _) dvd_rfl

omit [Fact ℓ.Prime] in
theorem ne_zero (n : ¬ℓ ∣ M) : M ≠ 0 := by rintro rfl; simp at n

theorem isOpen_part (n : ¬ℓ ∣ M) : IsOpen (part ℓ M : Set (G ℓ)) :=
  (part ℓ M).isOpen_of_mem_nhds (g := 1) (mem_of_superset ((isOpen_real_mul_U (ne_zero n) isOpen_univ).mem_nhds ⟨_, ⟨1, trivial, rfl⟩, 1, one_mem _, by simp⟩)
    (by rintro _ ⟨_, ⟨r, -, rfl⟩, u, m, rfl⟩; exact ⟨r, u, U_le m, rfl⟩))

theorem isClopen_part (n : ¬ℓ ∣ M) : IsClopen (part ℓ M : Set (G ℓ)) := ⟨Subgroup.isClosed_of_isOpen _ (isOpen_part n), isOpen_part n⟩

theorem isCompact_part (n : ¬ℓ ∣ M) {s : Set ℍ} (c : IsCompact s) : IsCompact ((· • I) ⁻¹' s ∩ (part ℓ M : Set (G ℓ))) :=
  (((isProperMap_smul_I.isCompact_preimage c).image continuous_real).mul (isCompact_level (B := 1) (C := M))).of_isClosed_subset
    ((c.isClosed.preimage (by fun_prop)).inter (isClopen_part n).1) (by
      rintro _ ⟨a, r, u, m, rfl⟩
      exact ⟨_, ⟨r, by simpa [mul_smul, level_smul m] using a, rfl⟩, u, m, rfl⟩)

theorem exists_part (n : ¬ℓ ∣ M) (x : Edges ℓ) : ∃ g ∈ part ℓ M, ↑g = x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨u, a, r, γ, b, rfl⟩ := exists_level_real (ne_zero n) g
  exact ⟨_, mul_mem (level_le (U_le (V_le_U a))) (real_mem r), (QuotientGroup.mk_mul_of_mem _ b).symm⟩

theorem mem_Gamma0 {γ : SL(2, ℤ)} : γ ∈ Gamma0 M ↔ (M : ℤ) ∣ γ 1 0 := by rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem mem_Gamma0_mul (n : ¬ℓ ∣ M) {γ : SL(2, ℤ)} : γ ∈ Gamma0 (M * ℓ) ↔ γ ∈ Gamma0 M ∧ rat (intSLToRationalGL γ) ∈ Γe ℓ := by
  rw [mem_Gamma0, mem_Gamma0, rat_int_mem_Γe, Nat.cast_mul]
  exact ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩, fun h => ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 n).symm.isCoprime.mul_dvd h.1 h.2⟩

theorem int_mem_part (n : ¬ℓ ∣ M) {γ} (m : γ ∈ Gamma0 M) : rat (intSLToRationalGL γ) ∈ part ℓ M :=
  ⟨_, _, (fin_int_mem_level (Nat.Prime.not_dvd_one Fact.out) n).2 ⟨one_dvd _, mem_Gamma0.1 m⟩, (rat_int γ).symm⟩

theorem exists_int_of_mem (n : ¬ℓ ∣ M) {g} (a : g ∈ part ℓ M) (b : g ∈ Γe ℓ) : ∃ γ ∈ Gamma0 (M * ℓ), rat (intSLToRationalGL γ) = g := by
  obtain ⟨r, _, m, rfl⟩ := a
  obtain ⟨u, o, rfl⟩ := mem_level.1 (level_anti dvd_rfl (one_dvd M) m)
  obtain ⟨γ, rfl, e⟩ := (real_mul_fin_mem_Γv o).1 (Γe_le false b)
  rw [e] at m
  rw [e, ← rat_int] at b ⊢
  exact ⟨γ, (mem_Gamma0_mul n).2 ⟨mem_Gamma0.2 ((fin_int_mem_level (Nat.Prime.not_dvd_one Fact.out) n).1 m).2, b⟩, rfl⟩

theorem exists_density (n : ¬ℓ ∣ M) : ∃ c : ℝ≥0, c ≠ 0 ∧ MeasurePreserving (· • I) (volume.restrict (part ℓ M : Set (G ℓ))) (c • volume) := by
  have m : Measurable fun g : G ℓ => g • I := Continuous.measurable (by fun_prop)
  let ν := (volume.restrict (part ℓ M : Set (G ℓ))).map (· • I)
  have e {s} (h : MeasurableSet s) : ν s = volume ((· • I) ⁻¹' s ∩ (part ℓ M : Set (G ℓ))) := by rw [Measure.map_apply m h, Measure.restrict_apply (m h)]
  have : IsFiniteMeasureOnCompacts ν := ⟨fun s c => (e c.measurableSet).trans_lt (isCompact_part n c).measure_lt_top⟩
  obtain ⟨c, k⟩ := eq_smul_volume ν fun r => by
    have p := (measurePreserving_mul_left volume (real r)).restrict_preimage (isOpen_part n).measurableSet
    rw [show (real r * ·) ⁻¹' (part ℓ M : Set (G ℓ)) = part ℓ M from Set.ext fun _ => mul_mem_cancel_left (real_mem r)] at p
    rw [Measure.map_map (continuous_const_smul r).measurable m]
    simpa [Function.comp_def, mul_smul] using ((m.measurePreserving _).comp p).map_eq
  refine ⟨c, ?_, m, k⟩
  rintro rfl
  exact (isOpen_part n).measure_ne_zero volume ⟨1, one_mem _⟩ (by simpa [k] using (e .univ).symm)

end Maass.Automorphic.Lift
