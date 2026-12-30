import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.CocompactLattice
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Defs

noncomputable section
namespace SteinbergForms.Analysis.Standard
open NumberField GaussianFoundations.Ideles Filter Set
open MeasureTheory hiding integral
open scoped Pointwise NNReal ENNReal

variable [Datum]

abbrev AlgebraAdeles := Alg D (Adele F)

scoped instance algVolume : MeasureSpace AlgebraAdeles := ⟨Measure.addHaar⟩
scoped instance : (volume : Measure AlgebraAdeles).IsAddHaarMeasure := inferInstanceAs (Measure.addHaar (G := AlgebraAdeles)).IsAddHaarMeasure
scoped instance (priority := high) unitsBorel : MeasurableSpace AlgebraAdelesˣ := borel _
scoped instance (priority := high) : BorelSpace AlgebraAdelesˣ := ⟨rfl⟩
scoped instance unitsVolume : MeasureSpace AlgebraAdelesˣ := ⟨Measure.haar⟩
scoped instance : (volume : Measure AlgebraAdelesˣ).IsHaarMeasure := inferInstanceAs (Measure.haar (G := AlgebraAdelesˣ)).IsHaarMeasure

abbrev det : AlgebraAdelesˣ →* Idele F := unitReducedNorm
abbrev rational : Dˣ →* AlgebraAdelesˣ := Alg.unitOf _
abbrev scalar : Idele F →* AlgebraAdelesˣ := central

def size : AlgebraAdelesˣ →* ℝ := inorm.comp det

theorem size_pos (g) : 0 < size g := inorm_pos _
@[fun_prop] theorem continuous_size : Continuous size := continuous_inorm.comp continuous_unitNrd
theorem det_rational (δ : Dˣ) : det (rational δ) = diag (Units.map baseReducedNorm δ) := Units.ext (reducedNorm_of₂ _)
@[simp] theorem size_rational (δ : Dˣ) : size (rational δ) = 1 := by simp only [size, MonoidHom.comp_apply, det_rational, inorm_diag]
theorem scalar_comm (z g) : scalar z * g = g * scalar z := Units.ext (Algebra.commutes _ _)

@[simp] theorem size_scalar (z) : size (scalar z) = inorm z ^ n := by
  rw [← map_pow]; exact congrArg inorm (Units.ext (reducedNorm_algebraMap₅ _))

def ray (t : ℝ) : AlgebraAdelesˣ := scalar (realIdele F (-(t / n)))

@[simp] theorem size_ray (t) : size (ray t) = Real.exp t := by
  rw [ray, size_scalar, inorm_realIdele, ← Real.exp_nat_mul]; congr 1; field_simp

theorem ray_add (s t) : ray (s + t) = ray s * ray t := by simp only [ray, add_div, neg_add, realIdele_add, map_mul]
theorem ray_comm (t g) : ray t * g = g * ray t := scalar_comm _ _
@[fun_prop] theorem continuous_ray : Continuous ray := by unfold ray; fun_prop

def flat (g : AlgebraAdelesˣ) : AlgebraAdelesˣ := g * (ray (Real.log (size g)))⁻¹

@[simp] theorem size_flat (g) : size (flat g) = 1 := by simp [flat, Real.exp_log (size_pos g), (size_pos g).ne']
theorem ray_flat (g) : ray (Real.log (size g)) * flat g = g := by simp [ray_comm, flat]
theorem flat_rational (δ g) : flat (rational δ * g) = rational δ * flat g := by simp [flat, mul_assoc]

@[fun_prop] theorem continuous_flat : Continuous flat :=
  continuous_id.mul (continuous_ray.comp (continuous_size.log fun g => (size_pos g).ne')).inv

def full : AlgebraAdeles ≃+* Full D := .ofBijective (Alg.map (Away.projₐ ∅)) ⟨fun x y e => (Alg.basis D _).ext_elem fun i => by
  simpa using congr(Away.adele ((Alg.basis D FullAdeleRing).repr $e i)), fun y => ⟨Alg.coords.symm (Away.adele <| Alg.coords y ·), Alg.coords.injective <| funext fun i => by
    rw [Alg.coords_apply, Alg.repr_map, ← Alg.coords_apply]; simp⟩⟩

theorem full_apply (x) : full x = Alg.map (Away.projₐ ∅) x := rfl
theorem continuous_full : Continuous full := Alg.continuous_map Away.continuous_proj

theorem continuous_full_symm : Continuous full.symm := Alg.coords.comp_continuous_iff.1 <| continuous_pi fun i =>
  (Away.continuous_adele.comp ((continuous_apply i).comp (Alg.coords (B := D) (R := FullAdeleRing)).continuous)).congr <|
    full.surjective.forall.2 fun x => by simp only [Function.comp, full.symm_apply_apply]; simp [full_apply, Alg.coords_apply]

def fullUnits : AlgebraAdelesˣ ≃ₜ* (Full D)ˣ := ⟨Units.mapEquiv full.toMulEquiv, Units.continuous_map continuous_full, Units.continuous_map continuous_full_symm⟩

theorem val_fullUnits (g) : (fullUnits g).1 = full g := rfl

theorem modulus_fullUnits (g) : modulus (fullUnits g) = size g := congrArg inorm <| Units.ext <| by
  simp [Away.val_idele, FullAdeleRing.idem, val_fullUnits, full_apply]

theorem fujisaki : ∃ C : Set AlgebraAdelesˣ, IsCompact C ∧ ∀ g, ∃ δ, flat (rational δ * g) ∈ C := by
  obtain ⟨C, c, h⟩ := Full.cocompact_units (B := D)
  refine ⟨fullUnits ⁻¹' C, fullUnits.toHomeomorph.isCompact_preimage.2 c, fun g => (h _ ((modulus_fullUnits _).trans (size_flat g))).imp fun δ m => ?_⟩
  rwa [mem_preimage, flat_rational, map_mul, show fullUnits (rational δ) = Alg.unitOf _ δ from Units.ext (Alg.map_of ..)]

theorem exists_cover : ∃ C : Set AlgebraAdelesˣ, IsCompact C ∧ ∀ g, ∃ δ t, ∃ k ∈ C, rational δ * (ray t * k) = g :=
  fujisaki.imp fun C h => ⟨h.1, fun g => have ⟨δ, m⟩ := h.2 g; ⟨δ⁻¹, _, _, m, by rw [ray_flat]; simp⟩⟩

theorem bounded_of_periodic {f : AlgebraAdelesˣ → ℝ} (b : ∀ C, IsCompact C → BddAbove (f '' C)) (l : ∀ δ g, f (rational δ * g) = f g)
    (z : ∀ z g, f (scalar z * g) = f g) : ∃ B, ∀ g, f g ≤ B := by
  obtain ⟨C, c, h⟩ := exists_cover
  refine (b C c).imp fun B u g => ?_
  obtain ⟨δ, t, k, m, rfl⟩ := h g
  rw [l, ray, z]; exact u ⟨k, m, rfl⟩

theorem integral_mul (x y : AlgebraAdelesˣ) (f : AlgebraAdeles → ℂ) : ∫ a, f (x * a * y) = ((size (x * y) : ℂ) ^ n)⁻¹ * ∫ a, f a := by
  let e : AlgebraAdeles ≃ₜ Full D := ⟨full, continuous_full, continuous_full_symm⟩
  have : (volume.map e.symm).IsAddHaarMeasure := full.symm.toAddEquiv.isAddHaarMeasure_map volume continuous_full_symm continuous_full
  obtain ⟨c, k⟩ : ∃ c : ℝ≥0∞, ∀ s, volume s = c * volume (e '' s) := ⟨(volume : Measure AlgebraAdeles).addHaarScalarFactor (volume.map e.symm), fun s => by
    rw [← e.preimage_symm, ← e.symm.measurableEmbedding.map_apply]; exact congr($(Measure.isAddLeftInvariant_eq_smul volume (volume.map e.symm)) s)⟩
  let l : AlgebraAdeles ≃ₜ AlgebraAdeles := ⟨x.mulLeft.trans y.mulRight, (continuous_const_mul x.1).mul_const y.1, (continuous_mul_const y⁻¹.1).const_mul x⁻¹.1⟩
  have : volume.map l = ENNReal.ofReal (size (x * y) ^ n)⁻¹ • volume := Measure.ext fun s _ => by
    have : e '' (l ⁻¹' s) = ((fullUnits x⁻¹).1 * ·) '' ((· * (fullUnits y⁻¹).1) '' (e '' s)) := by
      simp only [← l.image_symm, image_image]
      exact image_congr fun a _ => (map_mul full x⁻¹.1 (a * y⁻¹.1)).trans (congrArg _ (map_mul full ..))
    rw [l.measurableEmbedding.map_apply, k, this, Addr.volume_mul_left, Addr.volume_mul_right, modulus_fullUnits, modulus_fullUnits, Measure.smul_apply, k, smul_eq_mul,
      ← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (pow_pos (size_pos _) _).le, mul_left_comm]
    simp only [map_inv, map_mul, mul_pow, mul_inv, inv_pow]
  refine (l.measurableEmbedding.integral_map f).symm.trans ?_
  rw [this, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.2 (pow_pos (size_pos _) n)).le, Complex.real_smul]
  simp only [Complex.ofReal_inv, Complex.ofReal_pow]

instance right : (volume : Measure AlgebraAdelesˣ).IsMulRightInvariant := ⟨fun g => Measure.ext fun s _ => by
  have e (g : AlgebraAdelesˣ) (s) : volume ((· * g⁻¹) '' s) = volume.map (· * g) s := by rw [(measurableEmbedding_mulRight g).map_apply]; simp
  have := measure_image_of_central volume (fun (h : (Full D)ˣ) (x : AlgebraAdelesˣ) => x * (fullUnits.symm h)⁻¹)
    (continuous_snd.mul (fullUnits.symm.continuous.comp continuous_fst).inv) (by simp) (by simp [mul_assoc])
    (fun h => ⟨_, fun s => (e _ s).trans congr($(Measure.isMulLeftInvariant_eq_smul (volume.map (· * fullUnits.symm h)) volume) s)⟩) 0 (fun z s => by
      have (x : AlgebraAdelesˣ) : x * fullUnits.symm (central z) = fullUnits.symm (central z) * x := fullUnits.injective <| by
        simpa using Units.ext (Algebra.commutes _ _).symm
      rw [e]; simp only [this, map_mul_left_eq_self]; simp) (fullUnits g) s
  rw [e] at this; simpa using this⟩

instance : (volume : Measure AlgebraAdelesˣ).IsInvInvariant := SteinbergRankThree.Haar.isInvInvariant _

theorem exists_volume_eq : ∃ c : ℝ≥0, c ≠ 0 ∧ (volume : Measure AlgebraAdeles) = c • volume.map (Alg.coords (B := D) (R := Adele F)).symm :=
  have : (volume : Measure (Fin (n ^ 2) → Adele F)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ => (volume : Measure (Adele F))
  have := (Alg.coords (B := D) (R := Adele F)).symm.isAddHaarMeasure_map volume
  ⟨_, (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne', Measure.isAddLeftInvariant_eq_smul _ _⟩

theorem finite_rational {C : Set AlgebraAdelesˣ} (c : IsCompact C) : (rational ⁻¹' C).Finite :=
  ((Finite.pi fun i => finite_of_isCompact <| c.image <| (continuous_apply i).comp <|
    (Alg.coords (B := D) (R := Adele F)).continuous.comp Units.continuous_val).preimage ((basisD D).equivFun.injective.comp Units.val_injective).injOn).subset
      fun δ m i _ => ⟨_, m, by simp [Alg.coords_apply]⟩

theorem rational_injective : Function.Injective rational := fun a b h => Units.ext <| (basisD D).ext_elem fun i =>
  AdeleRing.algebraMap_injective (𝓞 F) F <| by simpa using congrArg (fun g : AlgebraAdelesˣ => (Alg.basis D (Adele F)).repr g.1 i) h

instance : Countable rational.range := rational.rangeRestrict_surjective.countable

theorem exists_domain : ∃ s C, IsCompact C ∧ s ⊆ flat ⁻¹' C ∧ MeasurableSet s ∧ ∀ g : AlgebraAdelesˣ, ∃! δ : rational.range, δ • g ∈ s := by
  obtain ⟨C, c, h⟩ := fujisaki
  obtain ⟨e, m, i⟩ : ∃ e : AlgebraAdelesˣ → ℝ, Measurable e ∧ e.Injective :=
    have ⟨e, m, i⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated AlgebraAdelesˣ
    have ⟨f, k⟩ := exists_measurableEmbedding_real (ℕ → Bool)
    ⟨_, k.measurable.comp m, k.injective.comp i⟩
  have k : Measurable (flat · ∈ C) := measurable_mem.2 (c.isClosed.preimage continuous_flat).measurableSet
  refine ⟨{g | flat g ∈ C ∧ ∀ δ : rational.range, flat (δ * g) ∈ C → e g ≤ e (δ * g)}, C, c, fun _ => And.left, measurableSet_setOfPred.2 <|
    k.and <| .forall fun δ => (k.comp (measurable_const_mul _)).imp (m.le' (m.comp (measurable_const_mul _))), fun g => ?_⟩
  obtain ⟨δ, a, b⟩ := exists_min_image {δ | flat (rational δ * g) ∈ C} (fun δ => e (rational δ * g))
    ((finite_rational (c.image (continuous_mul_const (flat g)⁻¹))).subset fun δ m => ⟨_, m, by simp [flat_rational]⟩) (h g)
  have b (ε : rational.range) : flat (ε * g) ∈ C → e (rational δ * g) ≤ e (ε * g) := by obtain ⟨_, ε, rfl⟩ := ε; exact b ε
  let d : rational.range := ⟨_, δ, rfl⟩
  refine ⟨d, ⟨a, fun ε => by simpa [Subgroup.smul_def, mul_assoc, d] using b (ε * d)⟩, fun ε n =>
    Subtype.ext (mul_right_cancel (b := g) (i ((b ε n.1).antisymm' ?_)))⟩
  simpa [Subgroup.smul_def, mul_assoc, d, show flat (rational δ * g) ∈ C from a] using n.2 (d * ε⁻¹)

theorem integral_eq_zero {u : AlgebraAdelesˣ → ℂ} (i : Integrable u) (h : ∀ g, HasSum (fun δ => u (rational δ * g)) 0) : ∫ g, u g = 0 := by
  obtain ⟨s, -, -, -, m, e⟩ := exists_domain
  have d : IsFundamentalDomain rational.range s := .mk' m.nullMeasurableSet e
  rw [d.integral_eq_tsum'' u i, ← integral_tsum (f := fun (δ : rational.range) g => u (δ • g))
    (fun δ => (i.comp_mul_left δ.1).1.restrict) (d.lintegral_eq_tsum'' (‖u ·‖ₑ) ▸ i.2.ne)]
  exact integral_eq_zero_of_ae <| .of_forall fun g => ((MonoidHom.ofInjective rational_injective).toEquiv.tsum_eq _).symm.trans (h g).tsum_eq

end SteinbergForms.Analysis.Standard
