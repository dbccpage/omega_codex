import Gln.GaussianModel.MaassForms.TwoLegs.Ideles.AdeleMatrices
import Gln.GaussianModel.MaassForms.TwoLegs.Frobenius.IdeleClassCharacters

noncomputable section
namespace Maass.Legs.AutomorphicFormDictionary
open GaussianFoundations Line Adelic NumberField NumberField.mixedEmbedding Matrix Filter Topology
open GaussianFoundations.Ideles (Place Idele Adele arch withArch pnorm inorm)
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] {Q : Quadratic ℓ E} {F : Type} [Field F] [NumberField F] (D : AutomorphicFormDictionary Q F)
variable {t : Q.ideles} {a : (𝔸 ℓ)ˣ}

variable (F ℓ) in
def Classes : Type := Cl F ⧸ Frobenius.units F ℓ

instance : CommGroup (Classes ℓ F) := QuotientGroup.Quotient.commGroup _
instance : TopologicalSpace (Classes ℓ F) := QuotientGroup.instTopologicalSpace _
instance : IsTopologicalGroup (Classes ℓ F) := QuotientGroup.instIsTopologicalGroup _
instance : LocallyCompactSpace (Classes ℓ F) := QuotientGroup.instLocallyCompactSpace _
instance : T3Space (Classes ℓ F) := QuotientGroup.instT3Space (hN := Frobenius.isCompact_units.isClosed) _

variable (ℓ) in
def toClasses : Cl F →ₜ* Classes ℓ F := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩

omit [Fact ℓ.Prime] in
theorem toClasses_eq_one {c : Cl F} : toClasses ℓ c = 1 ↔ c ∈ unitsAt F ℓ := QuotientGroup.eq_one_iff c

def inverseIdeleClass : Q.ideles →ₜ* Classes ℓ F := ⟨.mk' (fun t => (toClasses ℓ (D.idele t : Cl F))⁻¹) fun _ _ => by
    rw [map_mul, QuotientGroup.mk_mul, map_mul, mul_inv],
  ((map_continuous (toClasses ℓ)).comp (QuotientGroup.continuous_mk.comp D.continuous_idele)).inv⟩

theorem inverseIdeleClass_apply (t) : D.inverseIdeleClass t = (toClasses ℓ (D.idele t : Cl F))⁻¹ := rfl

theorem surjective_inverseIdeleClass : Function.Surjective D.inverseIdeleClass := fun c => by
  obtain ⟨c, rfl⟩ : ∃ x, toClasses ℓ x = c := QuotientGroup.mk_surjective c
  obtain ⟨t, u, m, rfl⟩ := D.exists_idele c
  exact ⟨t⁻¹, by rw [map_inv, inverseIdeleClass_apply, inv_inv, map_mul, toClasses_eq_one.2 m, mul_one]⟩

theorem isOpenMap_inverseIdeleClass : IsOpenMap D.inverseIdeleClass := by
  have : SigmaCompactSpace Q.ideles := IsClosed.sigmaCompactSpace (s := {t : GL (Fin 2) (𝔸 ℓ) | t.1 * Q.matrix _ = Q.matrix _ * t.1})
    (isClosed_eq (by fun_prop) (by fun_prop))
  exact D.inverseIdeleClass.toMonoidHom.isOpenMap_of_sigmaCompact D.surjective_inverseIdeleClass D.inverseIdeleClass.continuous

theorem inverseIdeleClass_eq_one : D.inverseIdeleClass t = 1 ↔ ∃ γ ∈ RationalGLUnitDet ℓ, t.1 = rationalAdelicGL γ := by
  have z {u} (h : u ∈ unitsAt F ℓ) : Ideles.pos u = 0 := Ideles.pos_of_U (Frobenius.units_le h)
  rw [inverseIdeleClass_apply, inv_eq_one, toClasses_eq_one]
  refine ⟨fun h => ?_, fun ⟨γ, h, e⟩ => ?_⟩
  · obtain ⟨γ, e⟩ := D.class_eq_iff.1 ⟨0, _, h, by rw [zpow_zero, one_mul]⟩
    have := Ideles.inorm_eq_exp (D.idele t)
    rw [z h, inorm_idele, e, modulus_ratGL, neg_zero, Real.exp_zero, inv_eq_one] at this
    exact ⟨γ, this, e⟩
  · obtain ⟨m, u, k, c⟩ := D.class_eq_iff.2 ⟨γ, e⟩
    have := congrArg Ideles.pos c
    rw [pos_idele, e, modulus_ratGL, mem_rationalGLUnitDet.1 h, Ideles.pos_mul, Ideles.pos_zpow, pos_π, z k] at this
    obtain rfl : m = 0 := by simpa [-Real.log_eq_zero, (Real.log_pos (x := ℓ) (mod_cast (Fact.out : ℓ.Prime).one_lt)).ne'] using this
    rwa [c, zpow_zero, one_mul]

variable (Q) in
def scalar : (𝔸 ℓ)ˣ →ₜ* Q.ideles := ⟨(Units.map (algebraMap (𝔸 ℓ) (Matrix (Fin 2) (Fin 2) (𝔸 ℓ))).toMonoidHom).codRestrict _ fun _ => Algebra.commutes ..,
  (Units.continuous_map (continuous_algebraMap ..)).subtype_mk _⟩

theorem coe_scalar (a) : (scalar Q a).1.1 = a.1 • 1 := Algebra.algebraMap_eq_smul_one _

def ofScalar : (𝔸 ℓ)ˣ →ₜ* Classes ℓ F := D.inverseIdeleClass.comp (scalar Q)

theorem ofScalar_eq_one : D.ofScalar a = 1 ↔ ∃ q : ℚ, ‖(q : ℚ_[ℓ])‖ = 1 ∧ a.1 = algebraMap ℚ _ q := by
  refine (D.inverseIdeleClass_eq_one (t := scalar Q a)).trans ⟨fun ⟨γ, h, e⟩ => ?_, fun ⟨q, h, e⟩ => ?_⟩
  · have e := congrArg Units.val e
    rw [coe_scalar, coe_rationalAdelicGL] at e
    have k : a.1 = algebraMap ℚ _ (γ.1 0 0) := by simpa [-Prod.algebraMap_apply] using congrFun₂ e 0 0
    have : γ.1.det = γ.1 0 0 ^ 2 := (algebraMap ℚ (𝔸 ℓ)).injective (by rw [RingHom.map_det, RingHom.mapMatrix_apply, ← e, map_pow, ← k]; simp)
    rw [mem_rationalGLUnitDet, this, Rat.cast_pow, norm_pow, pow_eq_one_iff_of_nonneg (_root_.norm_nonneg _) two_ne_zero] at h
    exact ⟨_, h, k⟩
  · refine ⟨_, (RationalGLUnitDet.mk (ℓ := ℓ) (q • 1) (by simp [h])).2, Units.ext ?_⟩
    rw [coe_scalar, coe_rationalAdelicGL, RationalGLUnitDet.coe_mk, e, smul_one_eq_diagonal, smul_one_eq_diagonal, diagonal_map (map_zero _)]

theorem exists_norm : ∃ n : Classes ℓ F →ₜ* Classes ℓ F, ∀ t, n (D.inverseIdeleClass t) = D.ofScalar t.1.det := by
  have e := D.inverseIdeleClass.toMonoidHom.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv D.surjective_inverseIdeleClass)
    ⟨D.ofScalar.toMonoidHom.comp (GeneralLinearGroup.det.comp Q.ideles.subtype), fun t h => by
      obtain ⟨γ, h, e⟩ := D.inverseIdeleClass_eq_one.1 h
      exact D.ofScalar_eq_one.2 ⟨_, h, by rw [RingHom.map_det]; exact congrArg (·.1.det) e⟩⟩
  refine ⟨⟨_, (D.isOpenMap_inverseIdeleClass.isQuotientMap D.inverseIdeleClass.continuous D.surjective_inverseIdeleClass).continuous_iff.2 ?_⟩, e⟩
  exact (D.ofScalar.continuous.comp (GeneralLinearGroup.continuous_det.comp continuous_subtype_val)).congr fun t => (e t).symm

variable (ℓ) in
def unitGroup : Subgroup (Af ℓ)ˣ where
  carrier := {u | ∀ p, ‖ev p u.1‖ = 1}
  one_mem' := by simp
  mul_mem' h k p := by simp [h p, k p]
  inv_mem' h p := by simp [h p]

instance : CompactSpace (unitGroup ℓ) := isCompact_iff_compactSpace.1 <|
  (Submonoid.units_isCompact (S := (Zhat ℓ).toSubmonoid) isCompact_Zhat).of_isClosed_subset
    (show IsClosed {u : (Af ℓ)ˣ | ∀ p, ‖ev p u.1‖ = 1} by rw [Set.ofPred_forall]; exact isClosed_iInter fun p => isClosed_eq (by fun_prop) continuous_const)
    fun u h => ⟨mem_box_one.2 fun p => (h p).le, mem_box_one.2 fun p => ((unitGroup ℓ).inv_mem h p).le⟩

variable (ℓ) in
def ofUnit : unitGroup ℓ →ₜ* (𝔸 ℓ)ˣ :=
  ⟨(Units.map (.inr _ _)).comp (Subgroup.subtype _), (Units.continuous_map (continuous_const.prodMk continuous_id)).comp continuous_subtype_val⟩

variable (ℓ) in
def expUnit (s : ℝ) : (𝔸 ℓ)ˣ := .mkOfMulEqOne (Real.exp s, 1) (Real.exp (-s), 1) (by simp [← Real.exp_add])

omit [Fact ℓ.Prime] in
@[simp] theorem coe_ofUnit (u) : (ofUnit ℓ u).1 = (1, u.1.1) := rfl
omit [Fact ℓ.Prime] in
@[simp] theorem coe_expUnit (s) : (expUnit ℓ s).1 = (Real.exp s, 1) := rfl

variable (ℓ) in
def ofPos (Z : Flow) : Z →ₜ* (𝔸 ℓ)ˣ := ⟨.mk' (fun z => expUnit ℓ (Z.pos z)) fun _ _ => Units.ext (by simp [Real.exp_add]),
  Units.continuous_iff.2 ⟨Z.continuous_pos.rexp.prodMk continuous_const, Z.continuous_pos.neg.rexp.prodMk continuous_const⟩⟩

omit [Fact ℓ.Prime] in
theorem ofPos_apply {Z : Flow} (z) : ofPos ℓ Z z = expUnit ℓ (Z.pos z) := rfl

theorem isClosedEmbedding_ofUnit : IsClosedEmbedding (D.ofScalar.comp (ofUnit ℓ)) :=
  (map_continuous _).isClosedEmbedding <| (injective_iff_map_eq_one _).2 fun u h => by
    obtain ⟨q, -, e⟩ := D.ofScalar_eq_one.1 h
    obtain rfl : 1 = q := Rat.cast_injective (α := ℝ) (Rat.cast_one.trans (congrArg Prod.fst e))
    exact Subtype.ext (Units.ext (congrArg Prod.snd (e.trans (map_one _))))

end Maass.Legs.AutomorphicFormDictionary
