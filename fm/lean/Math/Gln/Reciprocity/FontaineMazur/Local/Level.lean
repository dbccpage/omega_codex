import Gln.Reciprocity.FontaineMazur.Primes.AbsoluteFrobenius

noncomputable section

open IntermediateField

namespace FontaineMazurTheory.Local

variable {Ω : Type} [Field Ω] [CharZero Ω]

variable (Ω) in
abbrev Level := OpenNormalSubgroup Gal(Ω/ℚ)

namespace Level

variable (N : Level Ω)

def Fixed : Type := fixedField N.toSubgroup

instance : Field N.Fixed := inferInstanceAs (Field (fixedField N.toSubgroup))
instance : CharZero N.Fixed := inferInstanceAs (CharZero (fixedField N.toSubgroup))
instance : Algebra N.Fixed Ω := inferInstanceAs (Algebra (fixedField N.toSubgroup) Ω)

def equiv : N.Fixed ≃+* fixedField N.toSubgroup := .refl _

theorem mem_range {x : Ω} : x ∈ Set.range (algebraMap N.Fixed Ω) ↔ ∀ g ∈ N, g x = x :=
  ⟨fun ⟨y, e⟩ g hg => e ▸ (N.equiv y).2 ⟨g, hg⟩, fun h => ⟨⟨x, fun g => h g g.2⟩, rfl⟩⟩

variable [IsGalois ℚ Ω]

theorem fixingSubgroup_eq : (fixedField N.toSubgroup).fixingSubgroup = N.toSubgroup :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨N.toSubgroup, N.toOpenSubgroup.isClosed⟩

instance : NumberField N.Fixed := by
  have := (InfiniteGalois.isOpen_iff_finite (fixedField N.toSubgroup)).1 (by rw [fixingSubgroup_eq]; exact N.isOpen)
  exact NumberField.of_module_finite ℚ (fixedField N.toSubgroup)

instance : IsGalois ℚ N.Fixed := by
  have := (InfiniteGalois.normal_iff_isGalois (fixedField N.toSubgroup)).1 (by rw [fixingSubgroup_eq]; infer_instance)
  exact this

abbrev res : Gal(Ω/ℚ) →* Gal(N.Fixed/ℚ) := AlgEquiv.restrictNormalHom N.Fixed

theorem res_surjective : Function.Surjective N.res := AlgEquiv.restrictNormalHom_surjective Ω

omit [IsGalois ℚ Ω] in
theorem _root_.FontaineMazurTheory.Local.restrict_eq_one_iff {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] [Algebra F Ω]
    {g : Gal(Ω/ℚ)} : AlgEquiv.restrictNormalHom F g = 1 ↔ ∀ x, g (algebraMap F Ω x) = algebraMap F Ω x := by
  simp only [AlgEquiv.ext_iff, ← g.restrictNormal_commutes, (algebraMap F Ω).injective.eq_iff]
  rfl

@[simp] theorem res_eq_one {g : Gal(Ω/ℚ)} : N.res g = 1 ↔ g ∈ N := by
  rw [restrict_eq_one_iff]
  exact SetLike.ext_iff.1 N.fixingSubgroup_eq g

theorem ker_res : N.res.ker = N.toSubgroup := SetLike.ext fun _ => N.res_eq_one

theorem continuous_res : Continuous N.res :=
  continuous_of_tendsto_nhds_one _ <| tendsto_const_nhds.congr' <|
    Filter.eventually_of_mem (N.isOpen.mem_nhds N.one_mem) fun _ h => (N.res_eq_one.2 h).symm

theorem finrank_eq : Module.finrank ℚ N.Fixed = N.toSubgroup.index := by
  rw [← N.ker_res, Subgroup.index_ker, MonoidHom.range_eq_top.2 N.res_surjective, Subgroup.card_top,
    IsGalois.card_aut_eq_finrank]

variable (Ω) (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] [Algebra F Ω]

omit [IsGalois ℚ Ω] in
theorem ker_restrict : (AlgEquiv.restrictNormalHom F : Gal(Ω/ℚ) →* _).ker =
    (IsScalarTower.toAlgHom ℚ F Ω).fieldRange.fixingSubgroup := by
  ext g
  simp [restrict_eq_one_iff]

def ofField : Level Ω where
  toSubgroup := (AlgEquiv.restrictNormalHom F).ker
  isOpen' := by
    have : FiniteDimensional ℚ (IsScalarTower.toAlgHom ℚ F Ω).fieldRange :=
      (IsScalarTower.toAlgHom ℚ F Ω).toLinearMap.finiteDimensional_range
    rw [ker_restrict]
    exact fixingSubgroup_isOpen _

omit [IsGalois ℚ Ω] in
@[simp] theorem mem_ofField {g : Gal(Ω/ℚ)} : g ∈ ofField Ω F ↔ AlgEquiv.restrictNormalHom F g = 1 := Iff.rfl

theorem exists_equiv : ∃ e : F ≃+* (ofField Ω F).Fixed, ∀ x, algebraMap _ Ω (e x) = algebraMap F Ω x := by
  have eq : (IsScalarTower.toAlgHom ℚ F Ω).fieldRange = fixedField (ofField Ω F).toSubgroup := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (AlgHom.fieldRange _), ← ker_restrict]; rfl
  exact ⟨((AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom ℚ F Ω)).trans (equivOfEq eq)).toRingEquiv, fun _ => rfl⟩

end Level

end FontaineMazurTheory.Local
