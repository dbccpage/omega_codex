import Gln.GaussianModel.SteinbergForms.Definite.Forms.TestFunctionAction

noncomputable section
namespace SteinbergForms.Definite.Forms
open Filter Topology MeasureTheory Crossing IsLattice ComplexConjugate Function

section
variable {Λ X : Type} [Group Λ] [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasureSpace X] [BorelSpace X] [T2Space X] [SecondCountableTopology X] [Countable Λ]
  {d : Λ →* X} [IsLattice d] {f : X → ℂ} (c : Continuous f)
include c

theorem exists_bound (p : Periodic d f) : ∃ B, ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨s, -, k, all⟩ := exists_domain d
  exact (k.exists_bound_of_continuousOn c.continuousOn).imp fun B l x => let ⟨γ, m, _⟩ := all x; p γ x ▸ l _ (subset_closure m)

variable [(volume : Measure X).IsHaarMeasure]

theorem integrable_prob : Integrable f (prob d) :=
  (c.continuousOn.integrableOn_compact (μ := volume) (exists_domain d).choose_spec.2.1 |>.mono_set subset_closure).integrable.smul_measure
    (ENNReal.inv_ne_top.2 ((isFundamentalDomain _).measure_ne_zero (NeZero.ne _)))

theorem eq_zero_of_mean (p : Periodic d f) (z : ∫ x, conj (f x) * f x ∂prob d = 0) (x) : f x = 0 := by
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_eq_zero] at z
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (by simpa using (integrable_prob (d := d) (c.pow 2)).norm)] at z
  replace z : prob d (support f) = 0 := by simpa [EventuallyEq, ae_iff] using! z
  refine by_contra fun ne => c.isOpen_support.measure_ne_zero volume ⟨x, ne⟩ ((isFundamentalDomain d).measure_zero_of_invariant _ ?_ ?_)
  · rintro ⟨_, γ, rfl⟩; ext y
    simp only [Set.mem_smul_set_iff_inv_smul_mem, Subgroup.smul_def, Subgroup.coe_inv, ← map_inv, smul_eq_mul, mem_support, p _ _]
  · rw [prob, Measure.smul_apply, Measure.restrict_apply c.isOpen_support.measurableSet] at z
    exact (mul_eq_zero.1 z).resolve_left fun e => IsProbabilityMeasure.ne_zero (prob d) (by rw [prob, e, zero_smul])

end

variable [Datum] {U : Wide} {e : LeafGroup → ℝ} {f f' : NormOneGroup D FullAdeleRing → ℂ}

def auto : Submodule ℂ ((Full D)ˣ → ℂ) where
  carrier := {φ | IsAuto φ}
  zero_mem' := ⟨continuous_const, fun _ _ => rfl, fun _ _ => rfl⟩
  add_mem' a b := ⟨a.1.add b.1, fun _ _ => congr($(a.2 ..) + $(b.2 ..)), fun _ _ => congr($(a.3 ..) + $(b.3 ..))⟩
  smul_mem' c _ a := ⟨a.1.const_smul c, fun _ _ => congrArg (c * ·) (a.2 ..), fun _ _ => congrArg (c * ·) (a.3 ..)⟩

def shift : (Full D)ˣ →* Module.End ℂ auto where
  toFun h := ⟨⟨fun φ => ⟨(φ.1 <| · * h), φ.2.1.comp (continuous_mul_const _), fun _ _ => by rw [mul_assoc, φ.2.2], fun _ _ => by rw [mul_assoc, φ.2.3]⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  map_one' := LinearMap.ext fun φ => Subtype.ext (funext fun _ => congrArg φ.1 (mul_one _))
  map_mul' _ _ := LinearMap.ext fun φ => Subtype.ext (funext fun _ => congrArg φ.1 (mul_assoc ..).symm)

@[simp] theorem shift_apply (h φ g) : (shift h φ).1 g = φ.1 (g * h) := rfl

def Flat : Subgroup (Full D)ˣ := modulus.ker

theorem Flat.isClosed : IsClosed (Flat : Set (Full D)ˣ) := isClosed_singleton.preimage continuous_modulus

instance : Flat.Normal := MonoidHom.normal_ker _
instance : LocallyCompactSpace Flat := Flat.isClosed.locallyCompactSpace
instance : SecondCountableTopology Flat := IsEmbedding.subtypeVal.secondCountableTopology
instance (priority := high) : MeasurableSpace Flat := borel _
instance (priority := high) : BorelSpace Flat := ⟨rfl⟩
instance : MeasureSpace Flat := ⟨Measure.haar⟩
instance : (volume : Measure Flat).IsHaarMeasure := inferInstanceAs (Measure.haar (G := Flat)).IsHaarMeasure

instance : (volume : Measure Flat).IsMulRightInvariant := SteinbergRankThree.Haar.isMulRightInvariant _ fun g s => by
  have c : Continuous (uncurry fun h => ⇑(MulAut.conjNormal (H := Flat) h)) := .subtype_mk (f := fun x : _ × Flat => x.1 * x.2.1 * x.1⁻¹) (by fun_prop) _
  refine (measure_image_of_central volume _ c (by simp) (by simp) (fun h => SteinbergRankThree.Haar.exists_factor _ (MulAut.conjNormal h) (c.uncurry_left h)
    (by simpa using c.uncurry_left h⁻¹)) 0 (fun z s => ?_) g.1 s).trans (by simp)
  have this (x : Flat) : MulAut.conjNormal (central z) x = x := Subtype.ext (commute_central z x.1).mul_inv_cancel
  simp [this]

def Flat.of : Dˣ →* Flat := (Alg.unitOf FullAdeleRing).codRestrict _ Full.modulus_unitOf

instance : IsLattice Flat.of where
  injective _ _ e := Units.ext ((Alg.of (B := D) FullAdeleRing).injective (congrArg (·.1.1) e))
  finite h := ((Full.finite (h.image (Units.continuous_val.comp continuous_subtype_val))).preimage Units.val_injective.injOn).subset fun _ m => ⟨_, m, rfl⟩
  cocompact := let ⟨_, c, k⟩ := Full.cocompact_units (B := D); ⟨_, Flat.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage c, fun g => k g g.2⟩

theorem Flat.exists_eq (h) : ∃ x : Flat, shift h = shift x.1 := by
  refine ⟨⟨CM.dilate (-(modulus h).log) * h, by simp [Flat, Model.modulus_dilate, Real.exp_neg, Real.exp_log, modulus_pos, (modulus_pos h).ne']⟩, ?_⟩
  ext φ g
  rw [shift_apply, shift_apply, ← mul_assoc, ← Model.dilate_comm, mul_assoc]; exact (φ.2.3 ..).symm

theorem exists_pairing : ∃ B : auto →ₗ⋆[ℂ] auto →ₗ[ℂ] ℂ, (∀ h φ ψ, B (shift h φ) (shift h ψ) = B φ ψ) ∧ ∀ φ, B φ φ = 0 → φ = 0 := by
  have c (φ : auto) : Continuous fun x : Flat => φ.1 x := φ.2.1.comp continuous_subtype_val
  have p (φ : auto) : Periodic Flat.of (φ.1 ·) := fun _ _ => φ.2.2 ..
  have i (φ ψ : auto) : Integrable (fun x : Flat => conj (φ.1 x) * ψ.1 x) (prob Flat.of) := integrable_prob ((c φ).star.mul (c ψ))
  refine ⟨.mk₂'ₛₗ _ _ (fun φ ψ => ∫ x, conj (φ.1 x.1) * ψ.1 x.1 ∂prob Flat.of) (by simp [add_mul, integral_add, i]) (by simp [mul_assoc, integral_const_mul])
    (by simp [mul_add, integral_add, i]) (fun c => by simp [mul_left_comm _ c, integral_const_mul]), fun h φ ψ => ?_, fun φ z => Subtype.ext (funext fun h => ?_)⟩
  all_goals obtain ⟨x, e⟩ := Flat.exists_eq h
  · rw [e]; exact Periodic.integral_mul_right (f := fun x : Flat => conj (φ.1 x) * ψ.1 x) (fun γ x => congrArg₂ (conj · * ·) (p φ γ x) (p ψ γ x)) x
  · exact .trans (by simpa using congr(($e φ).1 1)) (eq_zero_of_mean (c φ) (p φ) z x)

def conv (e : LeafGroup → ℝ) (f : NormOneGroup D FullAdeleRing → ℂ) (x : NormOneGroup D FullAdeleRing) : ℂ := ∫ g, e (Full.toGc g) * f (x * g)

def IsPeriodic (f : NormOneGroup D FullAdeleRing → ℂ) : Prop := Continuous f ∧ Periodic (NormOneGroup.of (B := D) FullAdeleRing) f

namespace IsPeriodic
variable (p : IsPeriodic f) (i : Integrable e)
include p i

theorem integrable (x) : Integrable fun g => e (Full.toGc g) * f (x * g) :=
  let ⟨_, l⟩ := exists_bound p.1 p.2
  (integrable_toGc i).ofReal.mul_bdd (p.1.comp (continuous_const_mul x)).aestronglyMeasurable (.of_forall fun _ => l _)

protected theorem conv : IsPeriodic (conv e f) := by
  obtain ⟨B, l⟩ := exists_bound p.1 p.2
  exact ⟨continuous_of_dominated (fun x => (p.integrable i x).1) (fun _ => .of_forall fun _ => norm_mul_le_of_le (Complex.norm_real _).le (l _))
    ((integrable_toGc i).norm.mul_const B) (.of_forall fun _ => continuous_const.mul (p.1.comp (continuous_mul_const _))), fun _ _ => by simp only [conv, mul_assoc, p.2 _ _]⟩

theorem conv_add (q : IsPeriodic f') : conv e (f + f') = conv e f + conv e f' := funext fun x => by
  simpa only [conv, Pi.add_apply, mul_add] using integral_add (p.integrable i x) (q.integrable i x)

theorem mean_conv (q : IsPeriodic f') : ∫ x, f x * conv e f' x ∂prob (NormOneGroup.of (B := D) FullAdeleRing) = ∫ g, e (Full.toGc g) * ∫ x, f x * f' (x * g) ∂prob (NormOneGroup.of (B := D) FullAdeleRing) := by
  obtain ⟨A, a⟩ := exists_bound p.1 p.2
  obtain ⟨B, b⟩ := exists_bound q.1 q.2
  simp only [conv, ← integral_const_mul, mul_left_comm (f _)]
  exact integral_integral_swap ((((integrable_toGc i).ofReal (𝕜 := ℂ)).comp_snd (prob (NormOneGroup.of (B := D) FullAdeleRing))).mul_bdd ((p.1.comp continuous_fst).mul (q.1.comp continuous_mul)).aestronglyMeasurable
    (.of_forall fun _ => norm_mul_le_of_le (a _) (b _)))

end IsPeriodic

theorem conv_smul (c : ℂ) : conv e (c • f) = c • conv e f := funext fun _ => by simp [conv, mul_left_comm _ c, integral_const_mul]

theorem mem_image (i : Integrable e) : f ∈ image e ↔ ∃ f', IsPeriodic f' ∧ conv e f' = f := by
  refine ⟨fun m => ?_, fun ⟨_, p, e⟩ => Submodule.subset_span ⟨_, p.1, p.2, e⟩⟩
  induction m using Submodule.span_induction with
  | mem _ m => exact m.imp fun _ => and_assoc.2
  | zero => exact ⟨0, ⟨continuous_const, fun _ _ => rfl⟩, funext fun _ => by simp [conv]⟩
  | add _ _ _ _ a b =>
    obtain ⟨⟨_, p, rfl⟩, _, q, rfl⟩ := And.intro a b
    exact ⟨_, ⟨p.1.add q.1, fun γ x => congr($(p.2 γ x) + $(q.2 γ x))⟩, p.conv_add i q⟩
  | smul c _ _ a =>
    obtain ⟨_, p, rfl⟩ := a
    exact ⟨_, ⟨p.1.const_smul c, fun γ x => congr(c * $(p.2 γ x))⟩, conv_smul c⟩

theorem isPeriodic (i : Integrable e) (m : f ∈ image e) : IsPeriodic f := let ⟨_, p, e⟩ := (mem_image i).1 m; e ▸ p.conv i

theorem exists_conv (t : IsTest U e) (m : f ∈ image e) : ∃ f' ∈ image e, conv e f' = f := by
  have i := t.isFinite.integrable
  have := t.finite
  let L : Module.End ℂ (image e) := ⟨⟨fun f => ⟨conv e f, (mem_image i).2 ⟨_, isPeriodic i f.2, rfl⟩⟩,
    fun a b => Subtype.ext ((isPeriodic i a.2).conv_add i (isPeriodic i b.2))⟩, fun c _ => Subtype.ext (conv_smul c)⟩
  refine (L.surjective_of_injective ((injective_iff_map_eq_zero L).2 fun ⟨f, m⟩ z => ?_) ⟨f, m⟩).elim fun f e => ⟨f, f.2, congrArg Subtype.val e⟩
  have p := isPeriodic i m
  have q : IsPeriodic fun x => conj (f x) := ⟨p.1.star, fun γ x => congrArg conj (p.2 γ x)⟩
  obtain ⟨φ, r, eq⟩ := (mem_image i).1 m
  replace z (x) : conv e (fun x => conj (f x)) x = 0 := by simpa [L, conv, ← integral_conj] using congr(conj (($z).1 x))
  refine Subtype.ext (funext (eq_zero_of_mean p.1 p.2 ?_))
  have a := q.mean_conv i r
  have b := r.mean_conv i q
  simp only [eq, z, mul_zero, integral_zero] at a b
  rw [a, b, ← integral_inv_eq_self]
  refine integral_congr_ae (.of_forall fun g => congrArg₂ _ (by rw [map_inv, t.symm]) ?_)
  rw [← Periodic.integral_mul_right (fun _ _ => by simp only [mul_assoc, p.2 _ _, r.2 _ _]) g]; simp only [mul_inv_cancel_right, mul_comm]

end SteinbergForms.Definite.Forms
