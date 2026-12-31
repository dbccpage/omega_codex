import Gln.Functoriality.SmallRank.PadicGroups.GL4.GenerationByDoubleCoset
import Gln.Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.ReductionSystems
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.Statement
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.Degrees
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.ClosedSubschemeCriterion
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.DedekindStatement
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryHeckeMaps.ValuativeExtension
import Gln.Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.GeometricData02
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.UniformisedVarieties
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HeckeMaps
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.Functoriality.SmallRank.Schemes.ProjectiveSpace.ProjectiveLineGluing
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel
namespace ExtremeTypeIsogenySplitting
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS orderActionOnPoints Ord IsIsog isogOf_holds lieEx_holds)
open _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.SpecialisationMapLemmas
section alg
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W)

theorem ideal_eq_top_of_unitAt_mem {I : Ideal O} {w : W} {b : O} {n : ℕ} (h1 : (L.l : O) ^ n ∈ I) (h2 : (1 - L.e w) ^ n ∈ I)
    (h3 : b ∈ I) (hb : L.IsUnitAtPlace w b) : I = ⊤ := by
  by_contra hI
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  have p1 : (L.l : O) ∈ m := hm.isPrime.mem_of_pow_mem _ (hIm h1)
  have p2 : 1 - L.e w ∈ m := hm.isPrime.mem_of_pow_mem _ (hIm h2)
  obtain ⟨c, b', e⟩ := L.split w b
  have hl : ¬ (L.l : ℤ) ∣ c := fun ⟨d, hd⟩ => hb (d * L.e w + b') (by rw [e, hd]; push_cast; ring)
  obtain ⟨u, v, huv⟩ := ((Nat.prime_iff_prime_int.1 L.prime).irreducible.coprime_iff_not_dvd).2 hl
  have p3 : (c : O) * L.e w ∈ m := by
    have : (c : O) * L.e w = b * L.e w - (L.l : O) * b' := by rw [e]; ring
    rw [this]
    exact m.sub_mem (m.mul_mem_right _ (hIm h3)) (m.mul_mem_right _ p1)
  have p4 : (c : O) ∈ m := by
    have : (c : O) = (c : O) * L.e w + (c : O) * (1 - L.e w) := by ring
    rw [this]
    exact m.add_mem p3 (m.mul_mem_left _ p2)
  have p5 : (1 : O) ∈ m := by
    have : (1 : O) = (u : O) * (L.l : O) + (v : O) * (c : O) := by
      have := congrArg (Int.cast : ℤ → O) huv
      push_cast at this
      exact this.symm
    rw [this]
    exact m.add_mem (m.mul_mem_left _ p1) (m.mul_mem_left _ p4)
  exact hm.ne_top ((Ideal.eq_top_iff_one _).2 p5)

theorem two_top {I : Ideal O} {w w' : W} {n : ℕ} (hw : w ≠ w') (h1 : (L.l : O) ^ n ∈ I)
    (h2 : (1 - L.e w) ^ n ∈ I) (h3 : (1 - L.e w') ^ n ∈ I) : I = ⊤ := by
  by_contra hI
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  have p1 : (L.l : O) ∈ m := hm.isPrime.mem_of_pow_mem _ (hIm h1)
  have p2 : 1 - L.e w ∈ m := hm.isPrime.mem_of_pow_mem _ (hIm h2)
  have p3 : 1 - L.e w' ∈ m := hm.isPrime.mem_of_pow_mem _ (hIm h3)
  obtain ⟨c, e⟩ := L.e_orth w w' hw
  have p5 : (1 : O) ∈ m := by
    have : (1 : O) = (1 - L.e w) + L.e w * (1 - L.e w') + (L.l : O) * c := by rw [← e]; ring
    rw [this]
    exact m.add_mem (m.add_mem p2 (m.mul_mem_left _ p3)) (m.mul_mem_right _ p1)
  exact hm.ne_top ((Ideal.eq_top_iff_one _).2 p5)

variable {R : Type} [CommRing R] {g : ℕ} {Y : AbS R g} (i : O →+* End Y) {S : SmallScheme₄} {t : S ⟶ Sp R}

theorem act_add (a b : O) (x : Y.Pt t) : orderActionOnPoints i (a + b) x = orderActionOnPoints i a x + orderActionOnPoints i b x := by
  show Hom.app (End.h (i (a + b))) t x = _
  rw [map_add]
  exact Hom.add_app _ _ _ _

theorem act_mul (a b : O) (x : Y.Pt t) : orderActionOnPoints i (a * b) x = orderActionOnPoints i a (orderActionOnPoints i b x) := by
  show Hom.app (End.h (i (a * b))) t x = _
  rw [map_mul]
  exact Hom.comp_app _ _ _ _

theorem act_nat (n : ℕ) (x : Y.Pt t) : orderActionOnPoints i (n : O) x = n • x := by
  show Hom.app (End.h (i (n : O))) t x = _
  rw [map_natCast, ← nsmul_one]
  exact (_root_.UnitaryShimuraModels.HeckeRelationCalculus.app_nsmul_hom n (Hom.id Y) t x).trans (by rw [_root_.UnitaryShimuraModels.HeckeRelationCalculus.hom_app_id])

theorem act_zero (x : Y.Pt t) : orderActionOnPoints i 0 x = 0 := by
  have := act_nat i 0 x
  simpa using this

theorem act_z (b : O) : orderActionOnPoints i b (0 : Y.Pt t) = 0 := map_zero (Hom.app (End.h (i b)) t)

theorem power_mem_aux {a : O} {b c : ℕ} {I : Ideal O} (h : a ^ b ∈ I) (hc : b ≤ c) : a ^ c ∈ I := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hc
  rw [pow_add]
  exact I.mul_mem_right _ h

def annPt (x : Y.Pt t) : Ideal O where
  carrier := {b | orderActionOnPoints i b x = 0}
  add_mem' := fun {a b} ha hb => by
    show orderActionOnPoints i (a + b) x = 0
    rw [act_add, show orderActionOnPoints i a x = 0 from ha, show orderActionOnPoints i b x = 0 from hb, add_zero]
  zero_mem' := act_zero i x
  smul_mem' := fun c b hb => by
    show orderActionOnPoints i (c * b) x = 0
    rw [act_mul, show orderActionOnPoints i b x = 0 from hb, act_z]

theorem ann_act (b : O) (x : Y.Pt t) : annPt i x ≤ annPt i (orderActionOnPoints i b x) := fun c hc => by
  show orderActionOnPoints i c (orderActionOnPoints i b x) = 0
  rw [← act_mul, mul_comm, act_mul, show orderActionOnPoints i c x = 0 from hc, act_z]

theorem eq_zero_of_ann (x : Y.Pt t) (h : annPt i x = ⊤) : x = 0 := by
  have h1 : orderActionOnPoints i 1 x = 0 := by
    have : (1 : O) ∈ annPt i x := h ▸ Submodule.mem_top
    exact this
  have := act_nat i 1 x
  rw [Nat.cast_one, one_smul] at this
  rwa [this] at h1

variable {g : ℕ} {X : AbelianSchemeWithAction O R g} {w w' : W}

theorem exists_pow_mem_annihilator_of_primaryAt {x : X.X.Pt t} (h : L.IsPrimaryPoint X w x) :
    ∃ n, (L.l : O) ^ n ∈ annPt X.i x ∧ (1 - L.e w) ^ n ∈ annPt X.i x := by
  obtain ⟨n, h1, h2⟩ := h
  refine ⟨n, ?_, h2⟩
  show orderActionOnPoints X.i _ x = 0
  rw [← Nat.cast_pow, act_nat, h1]

theorem primaryAt_of_pow_mem_annihilator {x : X.X.Pt t} {n : ℕ} (h1 : (L.l : O) ^ n ∈ annPt X.i x) (h2 : (1 - L.e w) ^ n ∈ annPt X.i x) :
    L.IsPrimaryPoint X w x := by
  refine ⟨n, ?_, h2⟩
  have : orderActionOnPoints X.i _ x = 0 := h1
  rwa [← Nat.cast_pow, act_nat] at this

theorem primaryAt_sub_point {x y : X.X.Pt t} (hx : L.IsPrimaryPoint X w x) (hy : L.IsPrimaryPoint X w y) : L.IsPrimaryPoint X w (x - y) := by
  obtain ⟨n, h1, h2⟩ := exists_pow_mem_annihilator_of_primaryAt L hx
  obtain ⟨n', h3, h4⟩ := exists_pow_mem_annihilator_of_primaryAt L hy
  have key : annPt X.i x ⊓ annPt X.i y ≤ annPt X.i (x - y) := fun c hc => by
    show Hom.app _ _ (x - y) = 0
    rw [map_sub]
    have e1 : orderActionOnPoints X.i c x = 0 := hc.1
    have e2 : orderActionOnPoints X.i c y = 0 := hc.2
    exact sub_eq_zero.2 (e1.trans e2.symm)
  exact primaryAt_of_pow_mem_annihilator L (n := max n n') (key ⟨power_mem_aux h1 (le_max_left _ _), power_mem_aux h3 (le_max_right _ _)⟩)
    (key ⟨power_mem_aux h2 (le_max_left _ _), power_mem_aux h4 (le_max_right _ _)⟩)

theorem split_zero {d f : X.X.Pt t} {b : O} (hd : L.IsPrimaryPoint X w d) (hf : L.IsPrimaryPoint X w' f) (hw : w ≠ w')
    (hb : orderActionOnPoints X.i b (d - f) = 0) (hu : L.IsUnitAtPlace w b) : d = 0 := by
  obtain ⟨n, h1, h2⟩ := exists_pow_mem_annihilator_of_primaryAt L hd
  obtain ⟨n', h3, h4⟩ := exists_pow_mem_annihilator_of_primaryAt L hf
  have e : orderActionOnPoints X.i b d = orderActionOnPoints X.i b f := by
    have : Hom.app _ _ (d - f) = 0 := hb
    rw [map_sub] at this
    exact sub_eq_zero.1 this
  have h5 : annPt X.i (orderActionOnPoints X.i b d) = ⊤ := two_top L (n := max n n') hw
    (ann_act X.i b d (power_mem_aux h1 (le_max_left _ _))) (ann_act X.i b d (power_mem_aux h2 (le_max_left _ _)))
    (e ▸ ann_act X.i b f (power_mem_aux h4 (le_max_right _ _)))
  have h6 : b ∈ annPt X.i d := eq_zero_of_ann X.i _ h5
  exact eq_zero_of_ann X.i d (ideal_eq_top_of_unitAt_mem L h1 h2 h6 hu)
end alg
end ExtremeTypeIsogenySplitting
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel
namespace SpecializationMapInjectivity
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS orderActionOnPoints Ord IsIsog isogOf_holds lieEx_holds)
open _root_.MiddleDegreeVanishing.IsogenyTorsionLift (IsGenericFibrePoint IsSpecialFibrePoint eq_of_isGenericFibrePoint_left isGenericFibrePoint_unique specMap_subtype_comp_algebraMap specMap_residue_comp_algebraMap map_eq_zero_of_isSpecialFibrePoint_zero isSpecialFibrePoint_of_eq isSpecialFibrePoint_unique specialisationOfPoints_spec specialisationOfPoints tors_lift)
open _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.SpecialisationMapLemmas ExtremeTypeIsogenySplitting
open _root_.IwahoriModel.SG (Dat InfiniteLevelPoint PointModel₂ PELLocalDataAtPlace)
variable {k : Type} [Field k] [NumberField k] {D : _root_.IwahoriModel.SG.Dat k} {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω}
  {s : 𝓞 k →+* Ω} {T : Type} [CommRing T] [Algebra T 𝒪] {t : ℕ} {p : InfiniteLevelPoint D s}
  (M : _root_.IwahoriModel.SG.PointModel₂ (algebraMap T 𝒪) t p)

theorem lift_y (y : D.V) : ∃ a, _root_.MiddleDegreeVanishing.IsogenyTorsionLift.IsGenericFibrePoint M.gA a (p.μ.η y) ∧ IsSpecialFibrePoint M.gv a (M.sp y) := by
  obtain ⟨z, h1, h2, h3⟩ := M.specialisation_spec y
  exact ⟨⟨z, h1⟩, h2, h3⟩

theorem genericFibre_zero : _root_.MiddleDegreeVanishing.IsogenyTorsionLift.IsGenericFibrePoint M.gA (0 : M.u.X.P 𝒪) (0 : p.X.P Ω) := _root_.UnitaryShimuraModels.SpecialisationMapLemmas.IsRestrictionOfPoint.zero M.bc (specMap_subtype_comp_algebraMap 𝒪 T)
theorem reduction_zero₂ : IsSpecialFibrePoint M.gv (0 : M.u.X.P 𝒪) (0 : M.v.X.P (ResidueField 𝒪)) := _root_.UnitaryShimuraModels.SpecialisationMapLemmas.IsRestrictionOfPoint.zero M.bcv.1 (specMap_residue_comp_algebraMap 𝒪 T)

theorem specialisation_smul (b : D.O) (y : D.V) : M.sp (b • y) = _root_.UnitaryShimuraModels.orderActionOnPoints M.v.i b (M.sp y) := by
  obtain ⟨a, h1, h2⟩ := lift_y M y
  obtain ⟨a', h3, h4⟩ := lift_y M (b • y)
  have h5 : _root_.MiddleDegreeVanishing.IsogenyTorsionLift.IsGenericFibrePoint M.gA (_root_.UnitaryShimuraModels.orderActionOnPoints M.u.i b a) (p.μ.η (b • y)) := by
    rw [p.μ.lin]
    exact _root_.UnitaryShimuraModels.SpecialisationMapLemmas.IsRestrictionOfPoint.hom (M.lin b) h1
  exact isSpecialFibrePoint_unique M.bcv.1 h4 (isSpecialFibrePoint_of_eq (eq_of_isGenericFibrePoint_left h3 h5) (_root_.UnitaryShimuraModels.SpecialisationMapLemmas.IsRestrictionOfPoint.hom (M.bcv.2.1 b) h2))

theorem specialisation_eq_zero_of_mem_lattice (y : D.V) (hy : y ∈ D.Λ) : M.sp y = 0 := by
  obtain ⟨a, h1, h2⟩ := lift_y M y
  rw [(p.μ.ker y).2 hy] at h1
  exact isSpecialFibrePoint_unique M.bcv.1 h2 (isSpecialFibrePoint_of_eq (eq_of_isGenericFibrePoint_left h1 (genericFibre_zero M)) (reduction_zero₂ M))

theorem exists_specialisation_eq_of_torsion [IsNoetherianRing T] [IsLocalRing T] [IsAlgClosed Ω] (n : ℕ) (x : M.v.X.P (ResidueField 𝒪))
    (hn : 0 < n) (hx : n • x = 0) : ∃ y, n • y ∈ D.Λ ∧ M.sp y = x := by
  obtain ⟨a, h1, h2⟩ := tors_lift M.bcv.1 x n hn hx
  obtain ⟨x', hx'⟩ := _root_.UnitaryShimuraModels.SpecialisationMapLemmas.IsRestrictionOfPoint.ex (t' := spm (algebraMap Ω Ω)) M.bc (specMap_subtype_comp_algebraMap 𝒪 T) a
  have h3 : _root_.MiddleDegreeVanishing.IsogenyTorsionLift.IsGenericFibrePoint M.gA (n • a) (n • x') := IsRestrictionOfPoint.nsmul M.bc (specMap_subtype_comp_algebraMap 𝒪 T) hx' n
  rw [h1] at h3
  have h4 : n • x' = 0 := isGenericFibrePoint_unique M.bc h3 (genericFibre_zero M)
  obtain ⟨y, hy⟩ := p.μ.surj x' n hn h4
  obtain ⟨a', h5, h6⟩ := lift_y M y
  have h7 : a' = a := eq_of_isGenericFibrePoint_left h5 (by rw [hy]; exact hx')
  exact ⟨y, (p.μ.ker _).1 (by rw [map_nsmul, hy, h4]), isSpecialFibrePoint_unique M.bcv.1 h6 (isSpecialFibrePoint_of_eq h7 h2)⟩

theorem isDerivative_nsmul_id {R : Type} [CommRing R] {g : ℕ} {X : AbS R g} (d : X.Lie) (n : ℕ) :
    Lie.IsDifferentialOf d d (n • Hom.id X) ((n : R) • LinearMap.id) := by
  intro T' _ _ I h a v
  rw [_root_.UnitaryShimuraModels.HeckeRelationCalculus.app_nsmul_hom, _root_.UnitaryShimuraModels.HeckeRelationCalculus.hom_app_id, ← map_nsmul]
  congr 1
  rw [LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul, TensorProduct.tmul_smul]

theorem mem_lattice_of_specialisation_eq_zero [IsNoetherianRing T] [IsLocalRing T] [IsLocalHom (algebraMap T 𝒪)] (n : ℕ) (y : D.V)
    (hn : (n : ResidueField 𝒪) ≠ 0) (h1 : n • y ∈ D.Λ) (h0 : M.sp y = 0) : y ∈ D.Λ := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hu : IsUnit (n : T) := by
    have h2 : IsUnit (n : 𝒪) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
      simpa using hn
    refine isUnit_of_map_unit (algebraMap T 𝒪) _ ?_
    simpa using h2
  obtain ⟨⟨d⟩, -⟩ := lieEx_holds T _ M.u.X
  have hi : IsIsog (n • Hom.id M.u.X) :=
    (isogOf_holds T _ _ _ (n • Hom.id M.u.X) (Hom.id M.u.X) n hpos (Hom.comp_nsmul_id _ n |>.trans (by rfl))).1
  have hb : Function.Bijective ((n : T) • LinearMap.id : d.V →ₗ[T] d.V) := by
    obtain ⟨u, hu⟩ := hu
    rw [← hu]
    exact MulAction.bijective u
  obtain ⟨a, h2, h3⟩ := lift_y M y
  have h4 : Hom.app (n • Hom.id M.u.X) _ a = 0 := by
    rw [_root_.UnitaryShimuraModels.HeckeRelationCalculus.app_nsmul_hom, _root_.UnitaryShimuraModels.HeckeRelationCalculus.hom_app_id]
    have h5 : _root_.MiddleDegreeVanishing.IsogenyTorsionLift.IsGenericFibrePoint M.gA (n • a) (n • p.μ.η y) := IsRestrictionOfPoint.nsmul M.bc (specMap_subtype_comp_algebraMap 𝒪 T) h2 n
    rw [← map_nsmul, (p.μ.ker _).2 h1] at h5
    exact eq_of_isGenericFibrePoint_left h5 (genericFibre_zero M)
  rw [h0] at h3
  have h5 := map_eq_zero_of_isSpecialFibrePoint_zero M.bcv.1 h3
  have h6 : a = 0 := ker_inj d d _ hi _ (isDerivative_nsmul_id d n) hb _ a h4 h5
  rw [h6] at h2
  exact (p.μ.ker y).1 (isGenericFibrePoint_unique M.bc h2 (genericFibre_zero M))

variable {E : Type} [Field E] [NumberField E] {u : AutomorphyLiftingStatement.Pl E}

theorem isPrimaryPointsMarking_specialisation (L : SplitPlaceIdempotents D.O D.I) {w w' : D.I} (hw : w ≠ w') (ιa ιb : VLf u →+ D.V) (Vo : Submodule ℚ D.V)
    (hd : ∀ y, ∃ a b, ∃ z ∈ Vo, y = ιa a + ιb b + z)
    (hm : ∀ a b, ∀ z ∈ Vo, ιa a + ιb b + z ∈ D.Λ ↔ _root_.IwahoriModel.IsIntegralLocalVector a ∧ _root_.IwahoriModel.IsIntegralLocalVector b ∧ z ∈ D.Λ)
    (pa : ∀ a, ∃ n : ℕ, L.l ^ n • ιa a ∈ D.Λ ∧ (1 - L.e w) ^ n • ιa a ∈ D.Λ)
    (pb : ∀ a, ∃ n : ℕ, L.l ^ n • ιb a ∈ D.Λ ∧ (1 - L.e w') ^ n • ιb a ∈ D.Λ)
    (off : ∀ z ∈ Vo, ∃ b : D.O, L.IsUnitAtPlace w b ∧ b • z ∈ D.Λ) [IsNoetherianRing T] [IsLocalRing T] [IsAlgClosed Ω] :
    IsPrimaryPointsMarking L w M.v.ob (M.sp.comp ιa) := by
  have hz : ∀ (ι : VLf u →+ D.V) (w₀ : D.I), (∀ a, ∃ n : ℕ, L.l ^ n • ι a ∈ D.Λ ∧ (1 - L.e w₀) ^ n • ι a ∈ D.Λ) →
      ∀ a, L.IsPrimaryPoint M.v.ob w₀ (M.sp (ι a)) := fun ι w₀ h a => by
    obtain ⟨n, h1, h2⟩ := h a
    refine ⟨n, ?_, ?_⟩
    · rw [← map_nsmul]; exact _root_.IwahoriModel.SpecializationMapInjectivity.specialisation_eq_zero_of_mem_lattice M _ h1
    · rw [← specialisation_smul]; exact _root_.IwahoriModel.SpecializationMapInjectivity.specialisation_eq_zero_of_mem_lattice M _ h2
  have hi : ∀ y : VLf u, IsIntegralLocalVector y → ιa y ∈ D.Λ := fun y hy => by
    have h0 : _root_.IwahoriModel.IsIntegralLocalVector (0 : VLf u) := fun i => by simp
    have := (hm y 0 0 Vo.zero_mem).2 ⟨hy, h0, D.Λ.zero_mem⟩
    simpa using this
  refine ⟨fun y hy => _root_.IwahoriModel.SpecializationMapInjectivity.specialisation_eq_zero_of_mem_lattice M _ (hi y hy), hz ιa w pa, fun n x hx hn => ?_⟩
  obtain ⟨y₀, h1, h2⟩ := exists_specialisation_eq_of_torsion M (L.l ^ n) x (pow_pos L.prime.pos n) hn
  obtain ⟨a, b, z, hzV, rfl⟩ := hd y₀
  have h3 : ιa (L.l ^ n • a) + ιb (L.l ^ n • b) + L.l ^ n • z ∈ D.Λ := by
    rw [map_nsmul, map_nsmul, ← smul_add, ← smul_add]
    exact h1
  have h4 := (hm _ _ _ (nsmul_mem hzV _)).1 h3
  refine ⟨a, h4.1, ?_⟩
  obtain ⟨c, hc, hcz⟩ := off z hzV
  have h6 := split_zero (X := M.v.ob) (d := x - M.sp (ιa a)) (f := M.sp (ιb b)) (b := c) L (primaryAt_sub_point L hx (hz ιa w pa a))
    (hz ιb w' pb b) hw (by
      have e : x - M.sp (ιa a) - M.sp (ιb b) = M.sp z := by
        rw [← h2, map_add, map_add]; abel
      rw [e, ← specialisation_smul]
      exact _root_.IwahoriModel.SpecializationMapInjectivity.specialisation_eq_zero_of_mem_lattice M _ hcz) hc
  exact (sub_eq_zero.1 h6).symm
end SpecializationMapInjectivity
namespace SG
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS orderActionOnPoints)
open _root_.MiddleDegreeVanishing.IsogenyTorsionLift (IsGenericFibrePoint IsSpecialFibrePoint eq_of_isGenericFibrePoint_left isGenericFibrePoint_unique specMap_subtype_comp_algebraMap specMap_residue_comp_algebraMap map_eq_zero_of_isSpecialFibrePoint_zero isSpecialFibrePoint_of_eq isSpecialFibrePoint_unique specialisationOfPoints_spec specialisationOfPoints tors_lift)
open _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.SpecialisationMapLemmas SpecializationMapInjectivity

theorem specializationMapSurjective_holds : SpecializationMapOntoTorsion := by
  intro k _ _ D Ω _ _ _ s 𝒪 T _ _ _ ρ _ t p
  letI : Algebra T 𝒪 := ρ.toAlgebra
  haveI : IsLocalHom (algebraMap T 𝒪) := ‹IsLocalHom ρ›
  refine ⟨fun x gA v gv hb hv => ?_, fun M => ?_⟩
  · have hb' : _root_.UnitaryShimuraModels.AbS.IsBC (𝒪.subtype.comp (algebraMap T 𝒪)) x.X p.X gA := hb
    have hv' : _root_.UnitaryShimuraModels.AbS.IsBC ((residue 𝒪).comp (algebraMap T 𝒪)) x.X v.X gv := hv.1
    refine ⟨(specialisationOfPoints hb' hv').comp p.μ.η, fun y => ?_, fun sp' h => ?_⟩
    · obtain ⟨a, h1, h2⟩ := specialisationOfPoints_spec hb' hv' (p.μ.η y)
      exact ⟨a.1, a.2, h1, h2⟩
    · refine _root_.AddMonoidHom.ext fun y => ?_
      obtain ⟨z, z1, z2, z3⟩ := h y
      obtain ⟨a, h1, h2⟩ := specialisationOfPoints_spec hb' hv' (p.μ.η y)
      have h3 : _root_.MiddleDegreeVanishing.IsogenyTorsionLift.IsGenericFibrePoint gA (⟨z, z1⟩ : x.X.P 𝒪) (p.μ.η y) := z2
      have h4 : IsSpecialFibrePoint gv (⟨z, z1⟩ : x.X.P 𝒪) (sp' y) := z3
      exact isSpecialFibrePoint_unique hv' h4 (isSpecialFibrePoint_of_eq (eq_of_isGenericFibrePoint_left h3 h1) h2)
  · refine ⟨specialisation_smul M, _root_.IwahoriModel.SpecializationMapInjectivity.specialisation_eq_zero_of_mem_lattice M, fun n x hn hx => exists_specialisation_eq_of_torsion M n x hn hx, fun n y hn h1 h0 => mem_lattice_of_specialisation_eq_zero M n y hn h1 h0,
      fun L j E _ _ u lw => ⟨?_, ?_⟩⟩
    · exact isPrimaryPointsMarking_specialisation M L (L.c_ne j).symm lw.ι₁ lw.ι₂ lw.Vo lw.dec lw.mem lw.pr₁ lw.pr₂
        fun z hz => (lw.off z hz).imp fun b hb => ⟨hb.1, hb.2.2⟩
    · refine isPrimaryPointsMarking_specialisation M L (L.c_ne j) lw.ι₂ lw.ι₁ lw.Vo (fun y => ?_) (fun a b z hz => ?_) lw.pr₂ lw.pr₁
        fun z hz => (lw.off z hz).imp fun b hb => ⟨hb.2.1, hb.2.2⟩
      · obtain ⟨a, b, z, hz, e⟩ := lw.dec y
        exact ⟨b, a, z, hz, by rw [e, add_comm (lw.ι₁ a)]⟩
      · rw [add_comm (lw.ι₂ a), lw.mem b a z hz]
        tauto
end SG
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing GoodReductionJacobian
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel
namespace IsogenyAtPlaceDescent
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS orderActionOnPoints Ord IsIsog IsOrderLinearHom HasQuasiInverse factor_holds)
open _root_.MiddleDegreeVanishing.AbelianSchemeIsogenyKernel (specMap_algebraMap_tower isog_ker ker_le)
open _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.SpecialisationMapLemmas _root_.UnitaryShimuraModels.Cl
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {T : Type} [CommRing T] {Ω : Type} [Field Ω] [Algebra T Ω] {g : ℕ}

theorem isLinearQuasiInvertible_mul_primePow {R : Type} [CommRing R] (X : AbelianSchemeWithAction O R g) (r : ℕ) : IsLinearQuasiInvertible (X := X) (Y := X) (L.mul X r) :=
  ⟨fun b => by rw [Hom.comp_nsmul_id, Hom.nsmul_id_comp],
    Hom.id X.X, L.l ^ r, pow_pos L.prime.pos r, by rw [Hom.comp_nsmul_id]⟩

section
variable {X : AbelianSchemeWithAction O T g} {X' : AbelianSchemeWithAction O Ω g} {a : X'.X.A ⟶ X.X.A}

theorem eq_zero_of_related_of_eq_zero (hX : IsBC (algebraMap T Ω) X.X X'.X a) (A : Type) [CommRing A] [Algebra T A] [Algebra Ω A]
    [IsScalarTower T Ω A] {x : X.X.P A} {x' : X'.X.P A} (h : IsRestrictionOfPoint a (𝟙 _) x x') (h0 : x = 0) : x' = 0 := by
  subst h0
  exact IsRestrictionOfPoint.uniq hX h (IsRestrictionOfPoint.zero hX (specMap_algebraMap_tower A))

theorem primaryAt_of_related (hX : IsActionBaseChange (algebraMap T Ω) X X' a) {w : W} (A : Type) [CommRing A] [Algebra T A] [Algebra Ω A]
    [IsScalarTower T Ω A] {x : X.X.P A} {x' : X'.X.P A} (h : IsRestrictionOfPoint a (𝟙 _) x x') (hp : L.IsPrimaryPoint X w x) : L.IsPrimaryPoint X' w x' := by
  obtain ⟨n, h1, h2⟩ := hp
  exact ⟨n, eq_zero_of_related_of_eq_zero hX.bc A (IsRestrictionOfPoint.nsmul hX.bc (specMap_algebraMap_tower A) h _) h1, eq_zero_of_related_of_eq_zero hX.bc A (IsRestrictionOfPoint.hom (hX.lin _) h) h2⟩
end

variable {X Y₁ Y₂ : AbelianSchemeWithAction O T g} {X' Y₁' Y₂' : AbelianSchemeWithAction O Ω g} {a : X'.X.A ⟶ X.X.A} {b₁ : Y₁'.X.A ⟶ Y₁.X.A}
  {b₂ : Y₂'.X.A ⟶ Y₂.X.A}

theorem dvdAt_of_dvdAt_baseChange [IsNoetherianRing T] [IsLocalRing T] (K : LocalIsogenyCalculus) (hX : IsActionBaseChange (algebraMap T Ω) X X' a)
    (h₁ : IsActionBaseChange (algebraMap T Ω) Y₁ Y₁' b₁) (h₂ : IsActionBaseChange (algebraMap T Ω) Y₂ Y₂' b₂)
    (hσ : Function.Injective (algebraMap T Ω)) {w : W} {f₁ : Hom X.X Y₁.X} {f₂ : Hom X.X Y₂.X}
    {f₁' : Hom X'.X Y₁'.X} {f₂' : Hom X'.X Y₂'.X} (e₁ : Hom.m f₁' ≫ b₁ = a ≫ Hom.m f₁)
    (e₂ : Hom.m f₂' ≫ b₂ = a ≫ Hom.m f₂) (q₁ : IsLinearQuasiInvertible f₁) (l₂ : IsOrderLinearHom X.i Y₂.i f₂) (hd : L.DividesAtPlace w f₁' f₂') :
    L.DividesAtPlace w f₁ f₂ := by
  have hB := (K.bc O W L g T Ω (algebraMap T Ω)).2 X Y₁ Y₂ X' Y₁' Y₂' a b₁ b₂ hX h₁ h₂
  have hB₂ := (K.bc O W L g T Ω (algebraMap T Ω)).2 X Y₂ Y₁ X' Y₂' Y₁' a b₂ b₁ hX h₂ h₁
  have q₁' : IsLinearQuasiInvertible f₁' := (hB.2.2 f₁ f₁' e₁).2.1 q₁
  have l₂' : IsOrderLinearHom X'.i Y₂'.i f₂' := (hB₂.2.2 f₂ f₂' e₂).1 l₂
  have c1 := (K.dv O W L g T).2.2.2.2.2 w X Y₁ Y₂ f₁ f₂ q₁ l₂
  have c2 := (K.dv O W L g Ω).2.2.2.2.2 w X' Y₁' Y₂' f₁' f₂' q₁' l₂'
  obtain ⟨d, hg⟩ := (K.dg O W L g T w X Y₁ X f₁ q₁).1
  refine c1.1.2 fun B _ _ x hx => ⟨?_, hx.2⟩
  refine ker_le hX.bc h₂.bc hg e₂ hσ (fun A _ _ _ _ x x' hr hS => ?_) B x hx
  have h3 : Hom.app f₁' _ x' = 0 := eq_zero_of_related_of_eq_zero (X := ⟨Y₁.X, Y₁.i⟩) (X' := ⟨Y₁'.X, Y₁'.i⟩) h₁.bc A (IsRestrictionOfPoint.hom e₁ hr) hS.1
  exact ((c2.1.1 hd) A x' ⟨h3, primaryAt_of_related L hX A hr hS.2⟩).1

variable {X Y : AbelianSchemeWithAction O T g} {X' Y' : AbelianSchemeWithAction O Ω g} {a : X'.X.A ⟶ X.X.A} {b : Y'.X.A ⟶ Y.X.A}

theorem isogenyAt_of_baseChange_of_multiplier [IsNoetherianRing T] [IsLocalRing T] (K : LocalIsogenyCalculus) (hX : IsActionBaseChange (algebraMap T Ω) X X' a)
    (hY : IsActionBaseChange (algebraMap T Ω) Y Y' b) (hσ : Function.Injective (algebraMap T Ω)) {w : W} {r t : ℕ} (ht : 0 < t)
    {c : Pic X.X.A} {d : Pic Y.X.A} {c' : Pic X'.X.A} {d' : Pic Y'.X.A} (hP : IsPol X c t) {f : Hom X.X Y.X}
    {f' : Hom X'.X Y'.X} (e : Hom.m f' ≫ b = a ≫ Hom.m f) (hf : L.AtW w r c' d' f')
    (hM : Mult c d f (L.l ^ (2 * r))) : L.AtW w r c d f := by
  have hl : IsOrderLinearHom X.i Y.i f := fun β => _root_.UnitaryShimuraModels.IntegralPointsContraction.desc_eq hX.bc (Or.inr hσ) (by
    simp only [Hom.comp_m]
    rw [← reassoc_of% (hX.lin β), ← e, ← reassoc_of% e, ← hY.lin, reassoc_of% _root_.UnitaryShimuraModels.Lvc.isOrderLinearHom_iff.1 hf.lin β])
  have hpos : 0 < L.l ^ (2 * r) := pow_pos L.prime.pos _
  have hk : ∀ (T' : Type) [CommRing T'] [Algebra T T'] (x : X.X.P T'), Hom.app f _ x = 0 →
      (t * L.l ^ (2 * r)) • x = 0 := fun T' _ _ x hx => by
    rw [mul_smul]
    refine hP.ker T' _ fun T'' ψ y => ?_
    rw [map_nsmul, bil_nsmul_left, ← hM, Hom.app_res, hx, map_zero, bil_zero_left]
  have hi : IsIsog f := isog_ker f _ (Nat.mul_pos ht hpos) hk
  obtain ⟨d₀, ho⟩ := ord_ker f hi
  obtain ⟨f'', hq⟩ := hf.qi
  have hqi : ∃ f₀ : Hom Y.X X.X, Hom.comp f₀ f = L.mul X (2 * r) := by
    obtain ⟨χ, hχ, -⟩ := factor_holds T g g g X.X Y.X X.X f (L.mul X (2 * r)) hi fun B _ _ x hx =>
      ker_le hX.bc hX.bc ho (_root_.UnitaryShimuraModels.IntegralPointsContraction.baseChange_nsmul_id_comm hX.bc _) hσ (fun A _ _ _ _ x x' hr hS => by
        have h3 : Hom.app f' _ x' = 0 := eq_zero_of_related_of_eq_zero (X := Y) (X' := Y') hY.bc A (IsRestrictionOfPoint.hom e hr) hS
        have h4 := Hom.comp_app f'' f' _ x'
        rw [hq, h3, map_zero] at h4
        exact h4) B x hx
    exact ⟨χ, hχ⟩
  have hQ : IsLinearQuasiInvertible f := ⟨hl, by obtain ⟨f₀, h0⟩ := hqi; exact ⟨f₀, _, hpos, h0⟩⟩
  refine ⟨hl, hqi, hM, fun u h1 h2 => ⟨?_, ?_⟩⟩
  · exact dvdAt_of_dvdAt_baseChange L K hX hY hX hσ e (_root_.UnitaryShimuraModels.IntegralPointsContraction.baseChange_nsmul_id_comm hX.bc _) hQ (isLinearQuasiInvertible_mul_primePow L X r).1 (hf.off u h1 h2).1
  · exact dvdAt_of_dvdAt_baseChange L K hX hX hY hσ (_root_.UnitaryShimuraModels.IntegralPointsContraction.baseChange_nsmul_id_comm hX.bc _) e (isLinearQuasiInvertible_mul_primePow L X r) hl (hf.off u h1 h2).2

theorem isogenyAt_congr_class {R : Type} [CommRing R] {X Y : AbelianSchemeWithAction O R g} {w : W} {r : ℕ} {c c₂ : Pic X.X.A} {d d₂ : Pic Y.X.A}
    {f : Hom X.X Y.X} (h : L.AtW w r c d f) (hc : c - c₂ ∈ Loc X.X.f) (hd : d - d₂ ∈ Loc Y.X.f) :
    L.AtW w r c₂ d₂ f := by
  refine ⟨h.lin, h.qi, fun S s x y => ?_, h.off⟩
  have h1 := bil_of_mem_loc hc x y
  have h2 := bil_of_mem_loc hd (Hom.app f s x) (Hom.app f s y)
  rw [bil_sub, sub_eq_zero] at h1 h2
  rw [← h2, ← h1]
  exact h.mult S s x y
end IsogenyAtPlaceDescent
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField GoodReductionJacobian
open scoped TensorProduct Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace IwahoriModel
namespace MultiplierDescentReduction
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS orderActionOnPoints Ord IsIsog IsOrderLinearHom HasQuasiInverse)
open _root_.MiddleDegreeVanishing.IsogenyTorsionLift (IsGenericFibrePoint IsSpecialFibrePoint eq_of_isGenericFibrePoint_left isSpecialFibrePoint_of_eq isSpecialFibrePoint_unique)
open _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.SpecialisationMapLemmas _root_.UnitaryShimuraModels.Cl _root_.UnitaryShimuraModels.IntegralPointsContraction SpecializationMapInjectivity IsogenyAtPlaceDescent
open _root_.IwahoriModel.SG (Dat InfiniteLevelPoint PointModel₂ PELLocalDataAtPlace)
section
variable {T Ω : Type} [CommRing T] [CommRing Ω] {σ : T →+* Ω} {g : ℕ} {X Y : AbS T g} {X' Y' : AbS Ω g}
  {a : X'.A ⟶ X.A} {b : Y'.A ⟶ Y.A}

theorem mumford_pullback_eq_of_multiplier {φ' : Hom X' Y'} {c₀ : Pic X'.A} {d₀ : Pic Y'.A} {m : ℕ} (hM : Mult c₀ d₀ φ' m) :
    mum (pbc (Hom.m φ') d₀) = mum (m • c₀) := by
  rw [mum, mum, bil_picPullback_eq_bil_app, hM, bil_nsmul]

theorem mult_desc (hX : IsBC σ X X' a) (hY : IsBC σ Y Y' b) {φ : Hom X Y} {φ' : Hom X' Y'}
    (e : Hom.m φ' ≫ b = a ≫ Hom.m φ) {c : Pic X.A} {d : Pic Y.A} {c₀ : Pic X'.A} {d₀ : Pic Y'.A} {t m : ℕ}
    (hc : pbc a c - t • c₀ ∈ Loc X'.f) (hd : pbc b d - t • d₀ ∈ Loc Y'.f) (hσ : Function.Injective σ)
    (hM : Mult c₀ d₀ φ' m) : Mult c d φ m := by
  have h1 := mumford_pullback_eq_of_multiplier hM
  have h2 : mum (pbc a (pbc (Hom.m φ) d)) = mum (pbc a (m • c)) := by
    have h3 := mum_pbc_nsmul_pbc_hom hY.pb.w e hd 1
    have h4 := mum_pbc_nsmul hc m
    rw [one_smul, one_smul] at h3
    rw [h3, h4, map_nsmul, mumford_nsmul, h1, ← mumford_nsmul, smul_comm]
  have h3 := mum_eq_of_mum_pbc_eq_of_injective hX hσ h2
  intro S s x y
  rw [← bil_picPullback_eq_bil_app, ← picPullback_pair_mum_eq_bil, h3, picPullback_pair_mum_eq_bil, bil_nsmul]
end
theorem isLinearQuasiInvertible_of_isogenyAt {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W) {R : Type} [CommRing R]
    {g : ℕ} {X Y : AbelianSchemeWithAction O R g} {w : W} {r : ℕ} {c : Pic X.X.A} {d : Pic Y.X.A} {f : Hom X.X Y.X}
    (h : L.AtW w r c d f) : IsLinearQuasiInvertible f :=
  ⟨h.lin, by obtain ⟨f₀, h0⟩ := h.qi; exact ⟨f₀, L.l ^ (2 * r), pow_pos L.prime.pos _, h0⟩⟩

section
variable {O : Type} [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents O W) {T Ω κ : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T] [Field Ω] [Algebra T Ω] [Field κ]
  {τ : T →+* κ} {g : ℕ} {X Y : AbelianSchemeWithAction O T g} {X' Y' : AbelianSchemeWithAction O Ω g} {Xv Yv : AbelianSchemeWithAction O κ g} {a : X'.X.A ⟶ X.X.A}
  {b : Y'.X.A ⟶ Y.X.A} {av : Xv.X.A ⟶ X.X.A} {bv : Yv.X.A ⟶ Y.X.A} {f : Hom X.X Y.X} {f' : Hom X'.X Y'.X}
  {fv : Hom Xv.X Yv.X}

theorem dvdAt_mul_reduction (K : LocalIsogenyCalculus) (hX : IsActionBaseChange (algebraMap T Ω) X X' a) (hY : IsActionBaseChange (algebraMap T Ω) Y Y' b)
    (hXv : IsActionBaseChange τ X Xv av) (hYv : IsActionBaseChange τ Y Yv bv) (hσ : Function.Injective (algebraMap T Ω))
    (e1 : Hom.m f' ≫ b = a ≫ Hom.m f) (e2 : Hom.m fv ≫ bv = av ≫ Hom.m f) (hQ : IsLinearQuasiInvertible f) {w : W} {r : ℕ}
    (h : L.DividesAtPlace w f' (L.mul X' r)) : L.DividesAtPlace w fv (L.mul Xv r) :=
  ((((K.bc O W L g T κ τ).2 X Y X Xv Yv Xv av bv av hXv hYv hXv).2.2 f fv e2).2.2.2.2.2 w (L.mul X r) (L.mul Xv r)
    (baseChange_nsmul_id_comm hXv.bc _)).1 (dvdAt_of_dvdAt_baseChange L K hX hY hX hσ e1 (baseChange_nsmul_id_comm hX.bc _) hQ (isLinearQuasiInvertible_mul_primePow L _ r).1 h)

theorem degreeAt_reduction (K : LocalIsogenyCalculus) (hX : IsActionBaseChange (algebraMap T Ω) X X' a) (hY : IsActionBaseChange (algebraMap T Ω) Y Y' b)
    (hXv : IsActionBaseChange τ X Xv av) (hYv : IsActionBaseChange τ Y Yv bv) (e1 : Hom.m f' ≫ b = a ≫ Hom.m f)
    (e2 : Hom.m fv ≫ bv = av ≫ Hom.m f) (hQ : IsLinearQuasiInvertible f) (hQ' : IsLinearQuasiInvertible f') {w : W} {d : ℕ} (h : L.HasKernelDegreeAtPlace w f' d) :
    L.HasKernelDegreeAtPlace w fv d := by
  obtain ⟨d₀, hd⟩ := (K.dg O W L g T w X Y X f hQ).1
  have h1 := (((K.bc O W L g T Ω (algebraMap T Ω)).2 X Y X X' Y' X' a b a hX hY hX).2.2 f f' e1).2.2.2.1 w d₀
    inferInstance hd
  have h2 := (K.dg O W L g Ω w X' Y' X' f' hQ').2.1 d₀ d h1 h
  rw [h2] at hd
  exact (((K.bc O W L g T κ τ).2 X Y X Xv Yv Xv av bv av hXv hYv hXv).2.2 f fv e2).2.2.2.1 w d inferInstance hd

theorem isogenyAt_reduction (K : LocalIsogenyCalculus) (hX : IsActionBaseChange τ X Xv av) (hY : IsActionBaseChange τ Y Yv bv) (e : Hom.m fv ≫ bv = av ≫ Hom.m f) {w : W}
    {r : ℕ} {c : Pic X.X.A} {d : Pic Y.X.A} {c' : Pic Xv.X.A} {d' : Pic Yv.X.A} (h : L.AtW w r c d f)
    (hc : pbc av c - c' ∈ Loc Xv.X.f) (hd : pbc bv d - d' ∈ Loc Yv.X.f) : L.AtW w r c' d' fv :=
  isogenyAt_congr_class L ((((K.bc O W L g T κ τ).2 X Y X Xv Yv Xv av bv av hX hY hX).2.2 f fv e).2.2.2.2.1 w r _ _ h) hc hd
end

section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] {𝒪 : ValuationSubring Ω}
  {s : 𝓞 k →+* Ω} {T : Type} [CommRing T] {t : ℕ} {p p' : InfiniteLevelPoint D s}

theorem loc_gen {ρ : T →+* 𝒪} (M : PointModel₂ ρ t p) : pbc M.gA (cl M.u.L M.u.inv) - t • cl p.L p.inv ∈ Loc p.X.f := by
  rw [← cl_tensorPower p.inv _ (invertible_tensorPower p.inv _)]
  exact (lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ M.u.inv _).1 M.pol

theorem loc_red {ρ : T →+* 𝒪} (M : PointModel₂ ρ t p) : pbc M.gv (cl M.u.L M.u.inv) - cl M.v.L M.v.inv ∈ Loc M.v.X.f :=
  (lIso_pb_iff_pbc_cl_sub_cl_mem_Loc _ M.u.inv M.v.inv).1 M.bcv.2.2

theorem hom_apply_specialisation_eq [Algebra T 𝒪] (M : PointModel₂ (algebraMap T 𝒪) t p) (M' : PointModel₂ (algebraMap T 𝒪) t p') {φ : Hom p.X p'.X}
    {φT : Hom M.u.X M'.u.X} {φv : Hom M.v.X M'.v.X} (e1 : Hom.m φ ≫ M'.gA = M.gA ≫ Hom.m φT)
    (e2 : Hom.m φv ≫ M'.gv = M.gv ≫ Hom.m φT) {y y' : D.V} (h : Hom.app φ _ (p.μ.η y) = p'.μ.η y') :
    Hom.app φv _ (M.sp y) = M'.sp y' := by
  obtain ⟨a, h1, h2⟩ := lift_y M y
  obtain ⟨a', h3, h4⟩ := lift_y M' y'
  have h5 : IsGenericFibrePoint M'.gA (Hom.app φT _ a) (Hom.app φ _ (p.μ.η y)) := IsRestrictionOfPoint.hom e1 h1
  rw [h] at h5
  have h6 : IsSpecialFibrePoint M'.gv (Hom.app φT _ a) (Hom.app φv _ (M.sp y)) := IsRestrictionOfPoint.hom e2 h2
  exact isSpecialFibrePoint_unique M'.bcv.1 h6 (isSpecialFibrePoint_of_eq (eq_of_isGenericFibrePoint_left h5 h3) h4)
end
end MultiplierDescentReduction
namespace SG
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS orderActionOnPoints Ord IsIsog IsOrderLinearHom HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.SpecialisationMapLemmas _root_.UnitaryShimuraModels.Cl _root_.UnitaryShimuraModels.IntegralPointsContraction IsogenyAtPlaceDescent MultiplierDescentReduction

theorem isogenyReductionCommonRing_of_charZero (K : LocalIsogenyCalculus) (po : PolOf) (io : IsogenyAttachedCharZero) : IsogenyReductionCommonRing := by
  intro k _ _ D L j E _ _ u lw Ω _ _ _ s 𝒪 T _ _ _ ρ _ t p p' M M' δ r φ φT φv hinj hl ht hrel hbnd hφ e1 e2
  letI a1 : Algebra T Ω := (𝒪.subtype.comp ρ).toAlgebra
  have hσ : Function.Injective (algebraMap T Ω) := Subtype.val_injective.comp hinj
  have hX : IsActionBaseChange (algebraMap T Ω) M.u.ob p.toPObj.ob M.gA := ⟨M.bc, M.lin⟩
  have hY : IsActionBaseChange (algebraMap T Ω) M'.u.ob p'.toPObj.ob M'.gA := ⟨M'.bc, M'.lin⟩
  have hXv : IsActionBaseChange ((residue 𝒪).comp ρ) M.u.ob M.v.ob M.gv := ⟨M.bcv.1, M.bcv.2.1⟩
  have hYv : IsActionBaseChange ((residue 𝒪).comp ρ) M'.u.ob M'.v.ob M'.gv := ⟨M'.bcv.1, M'.bcv.2.1⟩
  have hR := (io k D L j E u lw Ω s p p' δ r hrel hbnd).2 φ hφ
  have hM : Mult M.u.cl M'.u.cl φT (L.l ^ (2 * r)) :=
    mult_desc M.bc M'.bc e1 (loc_gen M) (loc_gen M') hσ hR.atPlace₃.mult
  have hA := isogenyAt_of_baseChange_of_multiplier L K hX hY hσ ht ((po k D t T).1 M.u) e1 hR.atPlace₃ hM
  have hQ : IsLinearQuasiInvertible (X := M.u.ob) (Y := M'.u.ob) φT := isLinearQuasiInvertible_of_isogenyAt L hA
  have hQ' : IsLinearQuasiInvertible (X := p.toPObj.ob) (Y := p'.toPObj.ob) φ := isLinearQuasiInvertible_of_isogenyAt L hR.atPlace₃
  have hsp : ∀ y, Hom.app φv _ (M.sp (lw.inc δ • y)) = M'.sp (L.l ^ r • y) := fun y => by
    letI a2 : Algebra T 𝒪 := ρ.toAlgebra
    exact hom_apply_specialisation_eq (𝒪 := 𝒪) M M' e1 e2 (hφ y)
  refine ⟨hsp, hA, ⟨isogenyAt_reduction L K hXv hYv e2 hA (loc_red M) (loc_red M'), fun y => ?_, fun y => ?_,
    fun h => dvdAt_mul_reduction L K hX hY hXv hYv hσ e1 e2 hQ (hR.dv h), fun h => dvdAt_mul_reduction L K hX hY hXv hYv hσ e1 e2 hQ (hR.divisorCondition h),
    fun a h => ⟨degreeAt_reduction L K hX hY hXv hYv e1 e2 hQ hQ' (hR.dg a h).1, degreeAt_reduction L K hX hY hXv hYv e1 e2 hQ hQ' (hR.dg a h).2⟩⟩⟩
  · show Hom.app φv _ (M.sp (lw.ι₁ (δ.val.mulVec y))) = L.l ^ r • M'.sp (lw.ι₁ y)
    rw [← lw.inc₁, hsp, map_nsmul]
  · show Hom.app φv _ (M.sp (lw.ι₂ ((δ⁻¹.val)ᵀ.mulVec y))) = L.l ^ r • M'.sp (lw.ι₂ y)
    rw [← lw.inc₂, hsp, map_nsmul]
end SG
end IwahoriModel
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
namespace SpecMapAffineFactorization
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open _root_.IwahoriModel.SG

theorem specMap_comp₂₀ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spm (g.comp f) = spm g ≫ spm f := by
  simp only [spm, CommRingCat.ofHom_comp, Spec.map_comp]

theorem specMap_injective_ringHom₂ {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : spm f = spm g) : f = g := by
  have := Spec.map_injective h
  exact CommRingCat.hom_ext_iff.1 this |> fun e => by simpa using e

theorem ring_loc₀ {B V T₀ : Type} [CommRing B] [CommRing V] [IsLocalRing V] [CommRing T₀] [IsLocalRing T₀] [IsNoetherianRing T₀]
    [Algebra B T₀] (ψ : B →+* V) (M : Submonoid B) [IsLocalization M T₀] (hM : ∀ b, b ∈ M ↔ IsUnit (ψ b)) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsNoetherianRing T) (_ : IsLocalRing T) (ρ : T →+* V) (_ : IsLocalHom ρ)
      (π : B →+* T), Function.Injective ρ ∧ ρ.comp π = ψ ∧ ∀ t, ∃ b b', IsUnit (ψ b') ∧ ρ t * ψ b' = ψ b := by
  have hg : ∀ y : M, IsUnit (ψ y) := fun y => (hM _).1 y.2
  let ψ₀ : T₀ →+* V := IsLocalization.lift hg
  have hs : ∀ (a : B) (s : M), ψ₀ (IsLocalization.mk' T₀ a s) * ψ s = ψ a := fun a s => by
    rw [mul_comm]
    exact ((IsLocalization.lift_mk'_spec _ _ _ _).1 rfl).symm
  have : Nontrivial (T₀ ⧸ RingHom.ker ψ₀) := Ideal.Quotient.nontrivial_iff.2 (RingHom.ker_ne_top ψ₀)
  have : IsLocalRing (T₀ ⧸ RingHom.ker ψ₀) := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hloc : IsLocalHom (RingHom.kerLift ψ₀) := ⟨fun t ht => by
    obtain ⟨t₀, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq M t₀
    have h1 : IsUnit (ψ₀ (IsLocalization.mk' T₀ a s)) := ht
    have h2 : IsUnit (ψ a) := by rw [← hs]; exact h1.mul (hg s)
    have h5 : IsUnit (algebraMap B T₀ a) := IsLocalization.map_units T₀ (⟨a, (hM a).2 h2⟩ : M)
    rw [← IsLocalization.mk'_spec T₀ a s] at h5
    exact (isUnit_of_mul_isUnit_left h5).map (Ideal.Quotient.mk _)⟩
  refine ⟨T₀ ⧸ RingHom.ker ψ₀, inferInstance, inferInstance, inferInstance, RingHom.kerLift ψ₀, hloc,
    (Ideal.Quotient.mk _).comp (algebraMap B T₀), RingHom.kerLift_injective _, ?_, fun t => ?_⟩
  · ext b
    exact IsLocalization.lift_eq hg b
  · obtain ⟨t₀, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq M t₀
    exact ⟨a, s, hg s, hs a s⟩

theorem ring_loc {B V : Type} [CommRing B] [IsNoetherianRing B] [CommRing V] [IsLocalRing V] (ψ : B →+* V) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsNoetherianRing T) (_ : IsLocalRing T) (ρ : T →+* V) (_ : IsLocalHom ρ)
      (π : B →+* T), Function.Injective ρ ∧ ρ.comp π = ψ ∧ ∀ t, ∃ b b', IsUnit (ψ b') ∧ ρ t * ψ b' = ψ b := by
  have : ((maximalIdeal V).comap ψ).IsPrime := Ideal.comap_isPrime _ _
  have : IsNoetherianRing (Localization.AtPrime ((maximalIdeal V).comap ψ)) :=
    IsLocalization.isNoetherianRing ((maximalIdeal V).comap ψ).primeCompl _ inferInstance
  refine ring_loc₀ (T₀ := Localization.AtPrime ((maximalIdeal V).comap ψ)) ψ ((maximalIdeal V).comap ψ).primeCompl fun b => ?_
  show ¬ ψ b ∈ maximalIdeal V ↔ _
  rw [mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem valuedInNumberField_of_finiteType {O₀ B Ω : Type} [Field Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} [CommRing O₀] [CommRing B]
    (hΩ : Algebra.IsAlgebraic ℚ Ω) (r : O₀ →+* 𝒪) (hr : ValuedInNumberField r) (b : O₀ →+* B) (hb : b.FiniteType) (ψ : B →+* 𝒪)
    (h : ψ.comp b = r) : ValuedInNumberField ψ := by
  obtain ⟨K₀, hf, hK⟩ := hr
  letI := b.toAlgebra
  obtain ⟨S, hS⟩ := (show Algebra.FiniteType O₀ B from hb).out
  let Sf : Set Ω := (fun x => (ψ x : Ω)) '' (S : Set B)
  have : Finite Sf := (S.finite_toSet.image _).to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ Sf) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (hΩ.isAlgebraic x).isIntegral
  refine ⟨K₀ ⊔ IntermediateField.adjoin ℚ Sf, inferInstance, fun x => ?_⟩
  have hx : x ∈ Algebra.adjoin O₀ (S : Set B) := by rw [hS]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact (le_sup_right : _ ≤ K₀ ⊔ _) (IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩)
  | algebraMap a =>
    have : ψ (algebraMap O₀ B a) = r a := by rw [← h]; rfl
    rw [this]
    exact (le_sup_left : K₀ ≤ _) (hK a)
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | mul x y _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2

theorem factor_aff {V O : Type} [CommRing V] [IsLocalRing V] [CommRing O] {Y : SmallScheme₄} (h : Y ⟶ Sp O)
    [LocallyOfFiniteType h] [IsNoetherianRing O] (y : Sp V ⟶ Y) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsNoetherianRing B) (b : O →+* B) (ψ : B →+* V) (e : Sp B ⟶ Y),
      b.FiniteType ∧ spm ψ ≫ e = y ∧ e ≫ h = spm b := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := y (closedPoint V)) (U := ⊤) trivial
  have H : Set.range y ⊆ Set.range hU.fromSpec := by
    rw [IsAffineOpen.range_fromSpec]
    rintro _ ⟨p, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint p).map y.continuous).mem_open U.isOpen hx
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian h
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  refine ⟨Γ(Y, U), inferInstance, inferInstance, ((Scheme.ΓSpecIso (.of O)).inv ≫ h.appLE ⊤ U le_top).hom,
    (Spec.preimage (IsOpenImmersion.lift hU.fromSpec y H)).hom, hU.fromSpec, ?_, ?_, UnitaryShimuraModels.ShimuraModelExistence.fromSpec_f h hU⟩
  · have h1 := h.finiteType_appLE (isAffineOpen_top _) hU le_top
    have h2 : ((Scheme.ΓSpecIso (.of O)).inv).hom.FiniteType := RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of O)).symm.commRingCatIsoToRingEquiv.surjective
    exact h1.comp h2
  · refine Eq.trans ?_ (IsOpenImmersion.lift_fac hU.fromSpec y H)
    congr 1
    exact Spec.map_preimage _

theorem loc_ex {O₀ Ω : Type} [Field Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} [CommRing O₀] [IsNoetherianRing O₀]
    (hΩ : Algebra.IsAlgebraic ℚ Ω) (r : O₀ →+* 𝒪) (hr : ValuedInNumberField r) {Y : SmallScheme₄} (h : Y ⟶ Sp O₀) [LocallyOfFiniteType h]
    (y : Sp 𝒪 ⟶ Y) (hy : y ≫ h = spm r) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsNoetherianRing T) (_ : IsLocalRing T) (ρ : T →+* 𝒪) (_ : IsLocalHom ρ)
      (sT : O₀ →+* T) (yT : Sp T ⟶ Y), Function.Injective ρ ∧ ValuedInNumberField ρ ∧ ρ.comp sT = r ∧ spm ρ ≫ yT = y ∧ yT ≫ h = spm sT := by
  obtain ⟨B, _, _, b, ψ, e, hb, he, hh⟩ := factor_aff h y
  have hc : ψ.comp b = r := specMap_injective_ringHom₂ (by rw [specMap_comp₂₀, ← hh, ← hy, ← he, Category.assoc])
  obtain ⟨K, hf, hK⟩ := valuedInNumberField_of_finiteType hΩ r hr b hb ψ hc
  obtain ⟨T, iT, nT, lT, ρ, hl, π, hi, hρ, hu⟩ := ring_loc ψ
  refine ⟨T, iT, nT, lT, ρ, hl, π.comp b, spm π ≫ e, hi, ⟨K, hf, fun t => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨a, a', h1, h2⟩ := hu t
    have h3 : (ψ a' : Ω) ≠ 0 := fun e0 => h1.ne_zero (Subtype.ext e0)
    have h4 : (ρ t : Ω) * ψ a' = ψ a := congrArg Subtype.val h2
    rw [eq_div_of_mul_eq h3 h4]
    exact div_mem (hK a) (hK a')
  · rw [← RingHom.comp_assoc, hρ, hc]
  · rw [← Category.assoc, ← specMap_comp₂₀, hρ, he]
  · rw [Category.assoc, hh, ← specMap_comp₂₀]
end SpecMapAffineFactorization
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace UnitaryVanishing
open IwahoriModel (Rank)
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open IwahoriModel.IsogenyCorrespondence (Cy)
open IwahoriModel.IsogenyCorrespondence.SpecMapAffineFactorization (loc_ex specMap_comp₂₀)

theorem dvrPoint_of : IntegralPointFromDVR := by
  intro c C f _ y hy
  obtain ⟨T, _, _, _, ρ, _, sT, yT, -, ⟨K, hK, hKx⟩, hρ, hy', hf⟩ := loc_ex c.algQ c.r c.nf f y hy
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible c.O₀
  have h0 : c.r ϖ ≠ 0 := (map_ne_zero_iff _ c.rinj).2 hϖ.ne_zero
  have h1 : c.r ϖ ∈ maximalIdeal c.𝒪 := (map_mem_nonunits_iff c.r ϖ).2 hϖ.not_isUnit
  have h2 : ((c.r ϖ : c.𝒪) : c.Ω) ∈ K := by rw [← hρ]; exact hKx _
  obtain ⟨T', _, hd, hv, r₀, hl, hinj, hrg⟩ := ValuationSubringNumberFieldDvr.exists_dvr_inter_numberField c.𝒪 K _ h0 h1 h2
  have hm : ∀ t, ρ t ∈ r₀.range := fun t => hrg _ (hKx t)
  let e := RingEquiv.ofBijective r₀.rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), RingHom.rangeRestrict_surjective r₀⟩
  let φ : T →+* T' := (e.symm : r₀.range →+* T').comp (ρ.codRestrict r₀.range hm)
  have hφ : r₀.comp φ = ρ := RingHom.ext fun t => congrArg Subtype.val (e.apply_symm_apply ⟨ρ t, hm t⟩)
  refine ⟨T', inferInstance, hd, hv, r₀, φ.comp sT, spm φ ≫ yT, hl, hinj, ?_, ?_, ?_⟩
  · rw [← RingHom.comp_assoc, hφ, hρ]
  · rw [← Category.assoc, ← specMap_comp₂₀, hφ, hy']
  · rw [Category.assoc, hf, ← specMap_comp₂₀]

end UnitaryVanishing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel.SG
theorem flatCorrValuativeProper_of_compactification (hP : MiddleDegreeVanishing.HeckeCorrespondence.PropCrit) (hC : UniformisedCompactification.Cmp) : FlatCorrValuativeProper :=
  fun R _ _ _ X X' C f f' _ _ _ c c' h hq hl hfin hfl H => DerivedPatching.ClosureProperBaseChange.isProper_of_finite_lift_of_flat_of_ext hP hC R X X' C f f' c c' h hq hl hfin hfl H
end IwahoriModel.SG
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

namespace ModelQuasiProjectiveFiniteType
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
theorem quasiProjective_structureMap {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) : IsFiniteOverQuasiProjective S.f := by
  obtain ⟨m, M, h, j, hh, hj, hq, e⟩ := S.qp
  have := S.cl
  exact ⟨m, M, S.c ≫ h, j, inferInstance, hj, hq, by rw [Category.assoc, e]⟩
theorem fin_f {i : Lev D} {R : Type} [CommRing R] {s₀ : 𝓞 k →+* R} (S : Sh i s₀) :
    LocallyOfFiniteType S.f ∧ QuasiCompact S.f ∧ IsSeparated S.f :=
  ⟨(HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj (quasiProjective_structureMap S)).1, ShimuraModelExistence.of_qproj _ (quasiProjective_structureMap S), (HeckeMaps.locallyOfFiniteType_and_isSeparated_of_qProj (quasiProjective_structureMap S)).2⟩
end ModelQuasiProjectiveFiniteType

theorem heckeMapExtends_of (cp : FlatCorrValuativeProper) (hc : HeckeGraphClosureMono) : HeckeMapExtends := by
  intro k _ _ D i i' δ R _ _ _ K _ _ _ s₀ S S' SK S'K jM j jM' j' aK hd _ _ _
  obtain ⟨-, -, -, -, -, -, ⟨hpb, -, -⟩, ⟨hpb', -, -⟩, ⟨ha1, -⟩, -⟩ := id hd
  obtain ⟨hl, hq, hs⟩ := ModelQuasiProjectiveFiniteType.fin_f S
  obtain ⟨hl', hq', hs'⟩ := ModelQuasiProjectiveFiniteType.fin_f S'
  obtain ⟨-, -, hsK'⟩ := ModelQuasiProjectiveFiniteType.fin_f SK
  have h₁ : j' ≫ S'.f = (aK ≫ j) ≫ S.f := by
    rw [hpb'.w, Category.assoc aK j S.f, hpb.w, ← Category.assoc aK, ha1]
  have h₂ : pullback.lift j' (aK ≫ j) h₁ ≫ pullback.fst S'.f S.f ≫ S'.f = S'K.f ≫ spm (algebraMap R K) := by
    rw [pullback.lift_fst_assoc, hpb'.w]
  have hg := graphClosed_holds R K S'.X S.X S'K.X SK.X S'.f S.f S'K.f SK.f j' j aK hpb' hpb hsK' ha1 h₁ h₂
  obtain ⟨Z, c, jZ, hcl, hjc, hZpb, hfl⟩ := (clos_holds R K).1 (pullback S'.f S.f) S'K.X
    (pullback.fst S'.f S.f ≫ S'.f) S'K.f (pullback.lift j' (aK ≫ j) h₁) h₂ hg
  have e1 : jZ ≫ c ≫ pullback.fst S'.f S.f = j' := by rw [← Category.assoc, hjc, pullback.lift_fst]
  have e2 : jZ ≫ c ≫ pullback.snd S'.f S.f = aK ≫ j := by rw [← Category.assoc, hjc, pullback.lift_snd]
  obtain ⟨hmo, hdvr⟩ := hc k D i i' δ R K s₀ S S' SK S'K jM j jM' j' aK Z c jZ hd hcl e1 e2 hZpb hfl
  have hw : (c ≫ pullback.snd S'.f S.f) ≫ S.f = (c ≫ pullback.fst S'.f S.f) ≫ S'.f := by
    simp only [Category.assoc, pullback.condition]
  have hsym : pullback.lift _ _ hw = c ≫ (pullbackSymmetry S'.f S.f).hom := by
    apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
      pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd]
  have hpr : IsProper (c ≫ pullback.fst S'.f S.f) := cp R S'.X S.X Z S'.f S.f _ _ hw (ModelQuasiProjectiveFiniteType.quasiProjective_structureMap S) hl
    (by rw [hsym]; infer_instance) (by simpa only [Category.assoc] using hfl)
    (fun T L _ _ _ _ _ _ _ x z s hx hs hz => by
      simpa only [Category.assoc] using hdvr T L x z s hx hs (by simpa only [Category.assoc] using hz))
  have hI : IsIso (c ≫ pullback.fst S'.f S.f) :=
    properMonoIso_holds R K S'.X S'K.X Z S'.f S'K.f j' _ jZ hpb' S'.flat hpr hmo e1
  have e3 : j' ≫ inv (c ≫ pullback.fst S'.f S.f) = jZ := by
    rw [← e1, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨inv (c ≫ pullback.fst S'.f S.f) ≫ c ≫ pullback.snd S'.f S.f, ?_, ?_⟩
  · simp only [Category.assoc, ← pullback.condition]
    rw [← Category.assoc c, IsIso.inv_hom_id_assoc]
  · rw [← Category.assoc, e3, e2]

theorem heckeMapExtends_of_graphClosure (hc : HeckeGraphClosureMono) (hC : UniformisedCompactification.Cmp) : HeckeMapExtends :=
  heckeMapExtends_of (flatCorrValuativeProper_of_compactification MiddleDegreeVanishing.HeckeCorrespondence.propCrit hC) hc

end IwahoriModel.SG
end
end
