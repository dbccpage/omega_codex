import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.Statement
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.IsogenyReduction
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.EndomorphismBaseChange
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.DiscreteValuationCompletion
import Gln.Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.GraphClosureQuasiFinite
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.FlatClosure
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliBaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.AdmissibleGeometricPoints
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Correspondences.LocalTheorem
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.UnitaryShimuraModels.Cl
namespace AdmissibleIsogenyQuasiInverse
variable {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k}

theorem isPolarisation_object_class {t : ℕ} {T : Type} [CommRing T] (x : PObj D t T) : IsPol x.ob x.cl t where
  ros b S s p q := by
    have h := (_root_.UnitaryShimuraModels.Md.rosati_iff_isRosatiFamily x.i x.inv).1 x.ros (star b) S s p q
    rw [star_star] at h
    exact h.symm
  ker T' _ _ p h := (x.ker T' p).1 ((inK_iff_pairing_eq_zero x.inv p).2 fun T'' ψ y => by
    rw [bil_comm]; exact h T'' ψ y)

theorem mult_of_same {t : ℕ} {T : Type} [CommRing T] (x y : PObj D t T) (φ : Hom x.X y.X) (m : ℕ)
    (h : SameCl x.X (pb (Hom.m φ) y.L) (tp x.L m)) : Mult x.cl y.cl φ m := by
  intro S s p q
  have := (sameCl_iff (invertible_pullback _ y.inv) (invertible_tensorPower x.inv m)).1 h S s p q
  rwa [cl_pullback₂ _ y.inv, bil_picPullback_eq_bil_app, cl_tensorPower x.inv, bil_nsmul] at this

variable {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {i : IwahoriModel.SG.Lev D}

theorem bilinear_levelMap_eq_nsmul {p : InfiniteLevelPoint D s} {u : NaiveModuliObject i Ω} {θ : Hom p.X u.X}
    (h : LocallyIsomorphicOnBase p.X (pb (Hom.m θ) u.u.pol) (tp p.L i.t)) {S : SmallScheme₄} {t : S ⟶ Sp Ω} (x y : p.X.Pt t) :
    bil (pcl u) (Hom.app θ t x) (Hom.app θ t y) = i.t • bil p.cl x y := by
  have sc := (_root_.UnitaryShimuraModels.Done.clCalc Ω D.g D.g p.X p.X).2.1 _ _ (invertible_pullback _ u.u.pol_isInvertible) (invertible_tensorPower p.inv _) h
  have := (sameCl_iff (invertible_pullback _ u.u.pol_isInvertible) (invertible_tensorPower p.inv _)).1 sc S t x y
  have h3 : bil (pbc (Hom.m θ) (pcl u)) x y = bil (cl (tp p.L i.t) (invertible_tensorPower p.inv _)) x y := this
  rw [bil_picPullback_eq_bil_app, cl_tensorPower p.inv, bil_nsmul] at h3
  exact h3

theorem exists_quasiInverse_of_level_of_multiplier (hI : IsogMult) {p p' : InfiniteLevelPoint D s} {u u' : NaiveModuliObject i Ω} (hu : IsImageAtLevel i p u) (hu' : IsImageAtLevel i p' u')
    {φ : Hom u.X u'.X} {m : ℕ} (hm : 0 < m) (hM : Mult (pcl u) (pcl u') φ m) :
    ∃ ψ : Hom u'.X u.X, Hom.comp ψ φ = m • Hom.id u.X := by
  obtain ⟨θ, iθ, -, lθ, -⟩ := hu
  obtain ⟨θ', iθ', -, lθ', -⟩ := hu'
  haveI := iθ; haveI := iθ'
  obtain ⟨χ, hχ⟩ := _root_.UnitaryShimuraModels.SpecialisationMapLemmas.ex_inv θ'
  have h1 : Hom.comp θ' χ = Hom.id u'.X := Hom.ext' (by change Hom.m χ ≫ Hom.m θ' = 𝟙 _; rw [hχ]; simp)
  let φ₀ : Hom p.X p'.X := Hom.comp χ (Hom.comp φ θ)
  have h2 : ∀ {S : SmallScheme₄} {t : S ⟶ Sp Ω} (x : p.X.Pt t), Hom.app θ' t (Hom.app φ₀ t x) = Hom.app φ t (Hom.app θ t x) := by
    intro S t x
    rw [← Hom.comp_app]
    change Hom.app (Hom.comp θ' (Hom.comp χ (Hom.comp φ θ))) t x = _
    rw [← Hom.comp_assoc, h1, Hom.id_comp, Hom.comp_app]
  have hs : SameCl p.X (pb (Hom.m φ₀) p'.L) (tp p.L m) := by
    refine ((_root_.UnitaryShimuraModels.Done.clCalc Ω D.g D.g p.X p.X).2.2.2.1 _ _ i.t (invertible_pullback _ p'.inv) (invertible_tensorPower p.inv _)
      (by have := i.ht; omega)).1 ?_
    rw [sameCl_iff (invertible_tensorPower (invertible_pullback _ p'.inv) _) (invertible_tensorPower (invertible_tensorPower p.inv _) _)]
    intro S t x y
    rw [cl_tensorPower (invertible_pullback _ p'.inv), cl_tensorPower (invertible_tensorPower p.inv _), cl_tensorPower p.inv, cl_pullback₂ _ p'.inv, bil_nsmul, bil_nsmul, bil_nsmul,
      bil_picPullback_eq_bil_app]
    have e1 := bilinear_levelMap_eq_nsmul lθ' (Hom.app φ₀ t x) (Hom.app φ₀ t y)
    rw [h2, h2, hM, bilinear_levelMap_eq_nsmul lθ] at e1
    rw [← e1, smul_comm]
  obtain ⟨ψ₀, h3⟩ := hI D.O Ω D.g p.ob p'.ob p.cl p'.cl 1 m φ₀ one_pos hm (isPolarisation_object_class p.toPObj)
    (mult_of_same p.toPObj p'.toPObj φ₀ m hs)
  refine ⟨Hom.comp θ (Hom.comp ψ₀ χ), Hom.ext' ?_⟩
  rw [← cancel_epi (Hom.m θ)]
  have h4 : Hom.comp (Hom.comp (Hom.comp θ (Hom.comp ψ₀ χ)) φ) θ = Hom.comp (m • Hom.id u.X) θ := by
    rw [Hom.nsmul_id_comp, Hom.comp_assoc, Hom.comp_assoc, Hom.comp_assoc]
    change Hom.comp θ (Hom.comp ψ₀ φ₀) = _
    rw [h3, one_mul, Hom.comp_nsmul_id]
  exact congrArg Hom.m h4

end AdmissibleIsogenyQuasiInverse
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq)
open _root_.MiddleDegreeVanishing.HeckeCorrespondence.FlatClosureLegs (Q leg₁ leg₂ mapH w₁ w₂)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.UnitaryShimuraModels.Cl
namespace IsogenyDataBaseChange
section
variable {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} {i i' : IwahoriModel.SG.Lev D} {R : Type} [CommRing R]

theorem levelObjectBaseChange_refl {T : Type} [CommRing T] (u : NaiveModuliObject i T) : IsBaseChangeUpToLocallyTrivial (RingHom.id T) u u (𝟙 _) := by
  have h := _root_.UnitaryShimuraModels.Md.PolarisedLocalBaseChange.refl u.u
  exact ⟨h.bc, fun _ => by simp, (locIso_iff u.u.f (invertible_pullback _ u.u.pol_isInvertible) u.u.pol_isInvertible).2 h.li, h.P,
    fun _ => by rw [AbS.specMap_id₁₀]; simp⟩

theorem isogenyCondition_baseChange {P : ObjectHomProperty i i' R} (hP : P.Closed) {T A : Type} [CommRing T] [IsNoetherianRing T] [CommRing A]
    (s : R →+* T) {u : NaiveModuliObject i T} {u' : NaiveModuliObject i' T} {φ : Hom u.X u'.X} (h : P T s u u' φ) (σ : T →+* A)
    {v : NaiveModuliObject i A} {v' : NaiveModuliObject i' A} {g : v.X.A ⟶ u.X.A} {g' : v'.X.A ⟶ u'.X.A} {φ' : Hom v.X v'.X}
    (h1 : IsBaseChangeUpToLocallyTrivial σ u v g) (h2 : IsBaseChangeUpToLocallyTrivial σ u' v' g') (h3 : Hom.m φ' ≫ g' = g ≫ Hom.m φ) : P A (σ.comp s) v v' φ' := by
  obtain ⟨J, hJ⟩ := hP T s u u' φ
  have h0 := (hJ T (RingHom.id T) u u' (𝟙 _) (𝟙 _) φ (levelObjectBaseChange_refl u) (levelObjectBaseChange_refl u') (by simp)).1
    (by rwa [RingHom.id_comp])
  refine (hJ A σ v v' g g' φ' h1 h2 h3).2 (h0.trans fun x hx => ?_)
  have : x = 0 := hx
  rw [this]; exact map_zero σ
end

theorem ringHom_eq_of_specMap_eq₃ {A B : Type} [CommRing A] [CommRing B] {s s' : A →+* B} (e : spm s = spm s') : s = s' := by
  have := Spec.map_injective e
  exact congrArg CommRingCat.Hom.hom this

variable (c : Cx) {w : c.D.I} (H0 : HomTripleScheme c.S.toMod c.S.toMod (ClosedIsogenyConditions.P0 (R := c.O₀) c.L w))

abbrev PulledBackHomScheme : SmallScheme₄ := Q H0.a₂ H0.a₁ c.S.c
abbrev qH : PulledBackHomScheme c H0 ⟶ H0.H := mapH H0.a₂ H0.a₁ c.S.c
abbrev qS : PulledBackHomScheme c H0 ⟶ c.S.X := leg₂ H0.a₂ H0.a₁ c.S.c
abbrev qT : PulledBackHomScheme c H0 ⟶ c.S.X := leg₁ H0.a₂ H0.a₁ c.S.c

theorem target_comp_structureMap_eq_source_comp : qT c H0 ≫ c.S.f = qS c H0 ≫ c.S.f := by
  change qT c H0 ≫ c.S.c ≫ c.S.π = qS c H0 ≫ c.S.c ≫ c.S.π
  rw [← Category.assoc, ← Category.assoc, ← w₁, ← w₂, Category.assoc, Category.assoc, H0.ov]

def Dta {T : Type} [CommRing T] [IsNoetherianRing T] (y : Sp T ⟶ PulledBackHomScheme c H0) (s : c.O₀ →+* T) (u u' : NaiveModuliObject c.i T)
    (φ : Hom u.X u'.X) : Prop :=
  c.IsObjectAtPoint s (y ≫ qS c H0) u ∧ c.IsObjectAtPoint s (y ≫ qT c H0) u' ∧ ∃ h, y ≫ qH c H0 = H0.pt s φ h

variable {c H0}

theorem data_ex (ob : ObjAt) {T : Type} [CommRing T] [IsNoetherianRing T] (y : Sp T ⟶ PulledBackHomScheme c H0) :
    ∃ s u u' φ, Dta c H0 y s u u' φ := by
  let s : c.O₀ →+* T := (Spec.preimage ((y ≫ qS c H0) ≫ c.S.f)).hom
  have hs : (y ≫ qS c H0) ≫ c.S.f = spm s := (Spec.map_preimage _).symm
  obtain ⟨u, hu⟩ := (ob c).1 T s (y ≫ qS c H0) hs
  obtain ⟨u', hu'⟩ := (ob c).1 T s (y ≫ qT c H0) (by rw [Category.assoc, target_comp_structureMap_eq_source_comp, ← Category.assoc, hs])
  obtain ⟨φ, h, e⟩ := H0.surj s u u' (y ≫ qH c H0) (by rw [Category.assoc, w₂, ← Category.assoc]; exact hu)
    (by rw [Category.assoc, w₁, ← Category.assoc]; exact hu')
  exact ⟨s, u, u', φ, hu, hu', h, e.symm⟩

variable {T A : Type} [CommRing T] [IsNoetherianRing T] [CommRing A] [IsNoetherianRing A]
  {y : Sp T ⟶ PulledBackHomScheme c H0} {s : c.O₀ →+* T} {u u' : NaiveModuliObject c.i T} {φ : Hom u.X u'.X}

theorem isogenyData_baseChange (ob : ObjAt) (hP : (ClosedIsogenyConditions.P0 (i := c.i) (R := c.O₀) c.L w).Closed) (hd : Dta c H0 y s u u' φ)
    (σ : T →+* A) {v v' : NaiveModuliObject c.i A} {g : v.X.A ⟶ u.X.A} {g' : v'.X.A ⟶ u'.X.A} {φ' : Hom v.X v'.X}
    (h1 : IsBaseChangeUpToLocallyTrivial σ u v g) (h2 : IsBaseChangeUpToLocallyTrivial σ u' v' g') (h3 : Hom.m φ' ≫ g' = g ≫ Hom.m φ) :
    Dta c H0 (spm σ ≫ y) (σ.comp s) v v' φ' := by
  obtain ⟨a₂, a₁, h, e⟩ := hd
  have hp := isogenyCondition_baseChange hP s h σ h1 h2 h3
  refine ⟨?_, ?_, hp, ?_⟩
  · rw [Category.assoc]; exact ((ob c).2.2.1 T A s σ _ u v a₂).2 ⟨g, h1⟩
  · rw [Category.assoc]; exact ((ob c).2.2.1 T A s σ _ u' v' a₁).2 ⟨g', h2⟩
  · rw [Category.assoc, e]; exact (H0.bc s σ φ φ' h hp g g' h1 h2 h3).symm

theorem isogenyData_compatible (ob : ObjAt) (hP : (ClosedIsogenyConditions.P0 (i := c.i) (R := c.O₀) c.L w).Closed) (hd : Dta c H0 y s u u' φ)
    (σ : T →+* A) {v v' : NaiveModuliObject c.i A} {φ' : Hom v.X v'.X} (hd' : Dta c H0 (spm σ ≫ y) (σ.comp s) v v' φ') :
    ∃ g g', IsBaseChangeUpToLocallyTrivial σ u v g ∧ IsBaseChangeUpToLocallyTrivial σ u' v' g' ∧ Hom.m φ' ≫ g' = g ≫ Hom.m φ := by
  obtain ⟨g, h1⟩ := ((ob c).2.2.1 T A s σ _ u v hd.1).1 (by rw [← Category.assoc]; exact hd'.1)
  obtain ⟨g', h2⟩ := ((ob c).2.2.1 T A s σ _ u' v' hd.2.1).1 (by rw [← Category.assoc]; exact hd'.2.1)
  obtain ⟨b, hb⟩ := _root_.UnitaryShimuraModels.bcHom_holds T A σ c.D.g c.D.g u.X v.X g u'.X v'.X g' h1.1 h2.1
  obtain ⟨-, -, p₂, e₂⟩ := isogenyData_baseChange ob hP hd σ h1 h2 (hb φ).1
  obtain ⟨-, -, p₁, e₁⟩ := hd'
  have := H0.inj (σ.comp s) _ _ p₂ p₁ (e₂.symm.trans e₁)
  exact ⟨g, g', h1, h2, by rw [← this]; exact (hb φ).1⟩

theorem data_s (ob : ObjAt) {s' : c.O₀ →+* T} {v v' : NaiveModuliObject c.i T} {φ' : Hom v.X v'.X} (hd : Dta c H0 y s u u' φ)
    (hd' : Dta c H0 y s' v v' φ') : s = s' :=
  ringHom_eq_of_specMap_eq₃ (((ob c).2.1 T s _ u hd.1).symm.trans ((ob c).2.1 T s' _ v hd'.1))

theorem data_pol (ob : ObjAt) (hd : Dta c H0 y s u u' φ) :
    IsPol (toAbelianSchemeWithAction u) (pcl u) c.i.t ∧ IsPol (toAbelianSchemeWithAction u') (pcl u') c.i.t :=
  ⟨((ob c).2.2.2.1 T s _ u hd.1).2.2, ((ob c).2.2.2.1 T s _ u' hd.2.1).2.2⟩

theorem isogenyData_isLinearQuasiInvertible (ob : ObjAt) (im : IsogMult) (hd : Dta c H0 y s u u' φ) : IsLinearQuasiInvertible (X := toAbelianSchemeWithAction u) (Y := toAbelianSchemeWithAction u') φ := by
  obtain ⟨-, -, h, -⟩ := id hd
  obtain ⟨ψ, e⟩ := im c.D.O T c.D.g (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction u') (pcl u) (pcl u') c.i.t (c.L.l ^ 2) φ
    (by have := c.i.ht; omega) (pow_pos c.L.prime.pos 2) (data_pol ob hd).1 h.2.1
  exact ⟨h.1, ψ, _, Nat.mul_pos (by have := c.i.ht; omega) (pow_pos c.L.prime.pos 2), e⟩

theorem isogenyData_degreeAt_baseChange (K : LocalIsogenyCalculus) (ob : ObjAt) (hP : (ClosedIsogenyConditions.P0 (i := c.i) (R := c.O₀) c.L w).Closed)
    (hd : Dta c H0 y s u u' φ) (σ : T →+* A) [Nontrivial A] {v v' : NaiveModuliObject c.i A} {φ' : Hom v.X v'.X}
    (hd' : Dta c H0 (spm σ ≫ y) (σ.comp s) v v' φ') (x : c.D.I) (d : ℕ)
    (h : c.L.HasKernelDegreeAtPlace x (X := toAbelianSchemeWithAction u) (Y := u'.X) φ d) : c.L.HasKernelDegreeAtPlace x (X := toAbelianSchemeWithAction v) (Y := v'.X) φ' d := by
  obtain ⟨g, g', h1, h2, h3⟩ := isogenyData_compatible ob hP hd σ hd'
  have o₁ : IsActionBaseChange σ (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction v) g := ⟨h1.1, h1.2.1⟩
  have o₂ : IsActionBaseChange σ (toAbelianSchemeWithAction u') (toAbelianSchemeWithAction v') g' := ⟨h2.1, h2.2.1⟩
  exact (((K.bc c.D.O c.D.I c.L c.D.g T A σ).2 _ _ _ _ _ _ _ _ _ o₁ o₂ o₁).2.2 φ φ' h3).2.2.2.1 x d inferInstance h

end IsogenyDataBaseChange
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.UnitaryShimuraModels.Cl IsogenyDataBaseChange
namespace TypeLocusSpecializationStable
variable (c : Cx) {w : c.D.I} (H0 : HomTripleScheme c.S.toMod c.S.toMod (ClosedIsogenyConditions.P0 (R := c.O₀) c.L w)) (j : ℕ)

def Good {T : Type} [CommRing T] [IsNoetherianRing T] (y : Sp T ⟶ PulledBackHomScheme c H0) : Prop :=
  ∀ s u u' φ, Dta c H0 y s u u' φ →
    c.L.HasKernelDegreeAtPlace w (X := toAbelianSchemeWithAction u) (Y := u'.X) φ (2 * Rank.r - j) ∧ c.L.HasKernelDegreeAtPlace (c.L.c w) (X := toAbelianSchemeWithAction u) (Y := u'.X) φ (2 * Rank.r + j)

variable {c H0 j}

theorem isogenyData_structureMap_eq_comp {T A : Type} [CommRing T] [IsNoetherianRing T] [CommRing A] [IsNoetherianRing A] (ob : ObjAt)
    {y : Sp T ⟶ PulledBackHomScheme c H0} {s : c.O₀ →+* T} {u u' : NaiveModuliObject c.i T} {φ : Hom u.X u'.X} (hd : Dta c H0 y s u u' φ)
    (σ : T →+* A) {s' : c.O₀ →+* A} {v v' : NaiveModuliObject c.i A} {φ' : Hom v.X v'.X}
    (hd' : Dta c H0 (spm σ ≫ y) s' v v' φ') : s' = σ.comp s := by
  refine ringHom_eq_of_specMap_eq₃ ?_
  rw [← (ob c).2.1 A s' _ v hd'.1, AbS.specMap_comp₂₈, ← (ob c).2.1 T s _ u hd.1]
  simp only [Category.assoc]

theorem good_iff (K : LocalIsogenyCalculus) (ob : ObjAt) (im : IsogMult) (hP : (ClosedIsogenyConditions.P0 (i := c.i) (R := c.O₀) c.L w).Closed)
    {T A : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T] [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (y : Sp T ⟶ PulledBackHomScheme c H0) (σ : T →+* A) : Good c H0 j (spm σ ≫ y) ↔ Good c H0 j y := by
  constructor
  · intro hg s u u' φ hd
    obtain ⟨s', v, v', φ', hd'⟩ := data_ex ob (spm σ ≫ y)
    obtain rfl := isogenyData_structureMap_eq_comp ob hd σ hd'
    have q := isogenyData_isLinearQuasiInvertible ob im hd
    have q' := isogenyData_isLinearQuasiInvertible ob im hd'
    obtain ⟨a₁, a₂⟩ := hg _ _ _ _ hd'
    have key : ∀ (x : c.D.I) (d : ℕ), c.L.HasKernelDegreeAtPlace x (X := toAbelianSchemeWithAction v) (Y := v'.X) φ' d →
        c.L.HasKernelDegreeAtPlace x (X := toAbelianSchemeWithAction u) (Y := u'.X) φ d := fun x d h => by
      obtain ⟨e, he⟩ := (K.dg c.D.O c.D.I c.L c.D.g T x (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction u') (toAbelianSchemeWithAction u') φ q).1
      have := isogenyData_degreeAt_baseChange K ob hP hd σ hd' x e he
      obtain rfl := (K.dg c.D.O c.D.I c.L c.D.g A x (toAbelianSchemeWithAction v) (toAbelianSchemeWithAction v') (toAbelianSchemeWithAction v') φ' q').2.1 _ _ this h
      exact he
    exact ⟨key _ _ a₁, key _ _ a₂⟩
  · intro hg s' v v' φ' hd'
    obtain ⟨s, u, u', φ, hd⟩ := data_ex ob y
    obtain rfl := isogenyData_structureMap_eq_comp ob hd σ hd'
    obtain ⟨a₁, a₂⟩ := hg _ _ _ _ hd
    exact ⟨isogenyData_degreeAt_baseChange K ob hP hd σ hd' _ _ a₁, isogenyData_degreeAt_baseChange K ob hP hd σ hd' _ _ a₂⟩

variable (c H0 j) in
def pointsOfType [IsLocallyNoetherian (PulledBackHomScheme c H0)] : Set (PulledBackHomScheme c H0) :=
  {q | Good c H0 j (MiddleDegreeVanishing.HeckeCorrespondence.StalkMapsSpecialization.toX (PulledBackHomScheme c H0) q)}

variable [IsLocallyNoetherian (PulledBackHomScheme c H0)]

theorem isogenyConditionSet_stable (K : LocalIsogenyCalculus) (ob : ObjAt) (im : IsogMult) (hP : (ClosedIsogenyConditions.P0 (i := c.i) (R := c.O₀) c.L w).Closed)
    (a b : PulledBackHomScheme c H0) (h : a ⤳ b) : a ∈ pointsOfType c H0 j ↔ b ∈ pointsOfType c H0 j := by
  obtain ⟨σ, e⟩ := MiddleDegreeVanishing.HeckeCorrespondence.StalkMapsSpecialization.exists_stalk_hom_of_specializes h
  change Good c H0 j _ ↔ Good c H0 j _
  rw [← e]
  exact good_iff K ob im hP _ σ

theorem good_pt (K : LocalIsogenyCalculus) (ob : ObjAt) (im : IsogMult) (hP : (ClosedIsogenyConditions.P0 (i := c.i) (R := c.O₀) c.L w).Closed)
    {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (y : Sp T ⟶ PulledBackHomScheme c H0) :
    Good c H0 j y ↔ y.base (closedPoint T) ∈ pointsOfType c H0 j := by
  obtain ⟨σ, e⟩ := MiddleDegreeVanishing.HeckeCorrespondence.StalkMapsSpecialization.exists_stalk_hom_of_isLocalRing y
  change _ ↔ Good c H0 j _
  rw [← good_iff K ob im hP _ σ, e]

end TypeLocusSpecializationStable
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq)
open _root_.MiddleDegreeVanishing.HeckeCorrespondence.FlatClosureLegs (lift)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.UnitaryShimuraModels.Cl IsogenyDataBaseChange TypeLocusSpecializationStable
namespace QuasiInverseOnCharts

def Charts {R : Type} [CommRing R] {C : SmallScheme₄} (f : C ⟶ Sp R) : Prop :=
  ∀ U : C.Opens, IsAffineOpen U → ∃ (T₀ : Type) (_ : CommRing T₀) (_ : IsNoetherianRing T₀) (sU : R →+* T₀)
    (e : Sp T₀ ⟶ C), e ≫ f = spm sU ∧ (∀ (T : Type) [CommRing T] (x : Sp T ⟶ C), ⊤ ≤ x ⁻¹ᵁ U →
      ∃ ψ : T₀ →+* T, x = spm ψ ≫ e) ∧
    ∀ b : T₀, b ≠ 0 → ∃ (κ : Type) (_ : Field κ) (φ : T₀ →+* κ), φ b ≠ 0 ∧ Function.Injective (φ.comp sU)

theorem charts_of {R : Type} [CommRing R] [IsDomain R] {C : SmallScheme₄} [IsReduced C] [IsLocallyNoetherian C] (f : C ⟶ Sp R)
    (hinj : ∀ U : C.Opens, IsAffineOpen U → Function.Injective (algebraMap Γ(C, U)
      (Localization (Submonoid.map (((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top).hom)
        (nonZeroDivisors R))))) : Charts f := by
  intro U hU
  have : IsNoetherianRing Γ(C, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  set ρ := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appLE ⊤ U le_top).hom
  refine ⟨Γ(C, U), inferInstance, inferInstance, ρ, hU.fromSpec, _root_.UnitaryShimuraModels.ShimuraModelExistence.fromSpec_f f hU, fun T _ x hx => ?_,
    fun b hb => ?_⟩
  · have H : Set.range x ⊆ Set.range hU.fromSpec := by
      rw [IsAffineOpen.range_fromSpec]; rintro _ ⟨p, rfl⟩; exact hx (show p ∈ (⊤ : (Sp T).Opens) from trivial)
    refine ⟨(Spec.preimage (IsOpenImmersion.lift hU.fromSpec x H)).hom,
      (IsOpenImmersion.lift_fac hU.fromSpec x H).symm.trans ?_⟩
    congr 1
    exact (Spec.map_preimage _).symm
  · set M := Submonoid.map ρ (nonZeroDivisors R)
    set L := Localization M
    have hf' : algebraMap Γ(C, U) L b ≠ 0 := fun h => hb (hinj U hU (by rw [h, map_zero]))
    have hred : _root_.IsReduced L := isReduced_localizationPreserves M L inferInstance
    obtain ⟨J, hJ, hfJ⟩ : ∃ J : Ideal L, J.IsPrime ∧ algebraMap Γ(C, U) L b ∉ J := by
      by_contra hne
      push Not at hne
      exact hf' (IsReduced.eq_zero _ (nilpotent_iff_mem_prime.2 hne))
    refine ⟨FractionRing (L ⧸ J), inferInstance,
      (algebraMap (L ⧸ J) _).comp ((Ideal.Quotient.mk J).comp (algebraMap Γ(C, U) L)), ?_, ?_⟩
    · intro h
      apply hfJ
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact IsFractionRing.injective (L ⧸ J) (FractionRing (L ⧸ J)) (by rw [map_zero]; exact h)
    · rw [injective_iff_map_eq_zero]
      intro r hr
      by_contra hr0
      have hu : IsUnit (algebraMap Γ(C, U) L (ρ r)) :=
        IsLocalization.map_units L ⟨ρ r, Submonoid.mem_map_of_mem _ (mem_nonZeroDivisors_of_ne_zero hr0)⟩
      exact ((hu.map (Ideal.Quotient.mk J)).map (algebraMap (L ⧸ J) (FractionRing (L ⧸ J)))).ne_zero hr

variable {c : Cx} {w : c.D.I} {H0 : HomTripleScheme c.S.toMod c.S.toMod (ClosedIsogenyConditions.P0 (R := c.O₀) c.L w)}

theorem exists_quasiInverse_of_isAlgClosed (lv : LevelStructureCalculus) (im : IsogMult) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    {y : Sp Ω ⟶ PulledBackHomScheme c H0} {s : c.O₀ →+* Ω} {u u' : NaiveModuliObject c.i Ω} {φ : Hom u.X u'.X} (hd : Dta c H0 y s u u' φ)
    (hs : Function.Injective s) : ∃ ψ : Hom u'.X u.X, Hom.comp ψ φ = c.L.l ^ 2 • Hom.id u.X := by
  have hdis : IsUnit ((s.comp c.s₀) c.D.dis) := c.ok.2.2.map s
  obtain ⟨p, hp⟩ := ((lv c.k c.D Ω (s.comp c.s₀) c.i hdis).1 u).1 ((c.S.adm s u hs).1 ⟨_, hd.1⟩)
  obtain ⟨p', hp'⟩ := ((lv c.k c.D Ω (s.comp c.s₀) c.i hdis).1 u').1 ((c.S.adm s u' hs).1 ⟨_, hd.2.1⟩)
  obtain ⟨-, -, h, -⟩ := hd
  exact AdmissibleIsogenyQuasiInverse.exists_quasiInverse_of_level_of_multiplier im hp hp' (pow_pos c.L.prime.pos 2) h.2.1

theorem quasiInverse_on_chart (ob : ObjAt) (lv : LevelStructureCalculus) (im : IsogMult) (ql : QuasiInverseIsLocal)
    (hP : (ClosedIsogenyConditions.P0 (i := c.i) (R := c.O₀) c.L w).Closed) {B : Type} [CommRing B] [IsNoetherianRing B]
    {y : Sp B ⟶ PulledBackHomScheme c H0} {s : c.O₀ →+* B} {u u' : NaiveModuliObject c.i B} {φ : Hom u.X u'.X} (hd : Dta c H0 y s u u' φ)
    (hf : ∀ b : B, b ≠ 0 → ∃ (κ : Type) (_ : Field κ) (ρ : B →+* κ), ρ b ≠ 0 ∧ Function.Injective (ρ.comp s)) :
    ∃ ψ : Hom u'.X u.X, Hom.comp ψ φ = c.L.l ^ 2 • Hom.id u.X := by
  obtain ⟨ψ₀, n, hn, hψ⟩ := (isogenyData_isLinearQuasiInvertible ob im hd).2
  refine ql B c.D.g u.X u'.X φ ψ₀ n (c.L.l ^ 2) hn hψ fun b hb => ?_
  obtain ⟨κ, _, ρ, hρ, hinj⟩ := hf b hb
  have : CharZero κ := _root_.UnitaryShimuraModels.ShimuraModelExistence.charZero_of_inj _ hinj
  let σ : B →+* AlgebraicClosure κ := (algebraMap κ (AlgebraicClosure κ)).comp ρ
  obtain ⟨s', v, v', φ', hd'⟩ := data_ex ob (spm σ ≫ y)
  obtain rfl := TypeLocusSpecializationStable.isogenyData_structureMap_eq_comp ob hd σ hd'
  obtain ⟨ψ', e⟩ := exists_quasiInverse_of_isAlgClosed lv im hd' ((algebraMap κ (AlgebraicClosure κ)).injective.comp hinj)
  obtain ⟨g, g', h1, h2, h3⟩ := isogenyData_compatible ob hP hd σ hd'
  exact ⟨AlgebraicClosure κ, inferInstance, σ, v.X, v'.X, g, g', φ', ψ',
    fun h => hρ ((algebraMap κ (AlgebraicClosure κ)).injective (by rw [map_zero]; exact h)), h1.1, h2.1, h3, e⟩

theorem quasiInverse_of_quasiInverseIsLocal (ob : ObjAt) (lv : LevelStructureCalculus) (im : IsogMult) (ql : QuasiInverseIsLocal)
    (hP : (ClosedIsogenyConditions.P0 (i := c.i) (R := c.O₀) c.L w).Closed) {C : SmallScheme₄} (cC : C ⟶ PulledBackHomScheme c H0)
    (hA : Charts (cC ≫ qS c H0 ≫ c.S.f)) {T : Type} [CommRing T] [IsNoetherianRing T] {z : Sp T ⟶ C}
    {s : c.O₀ →+* T} {u u' : NaiveModuliObject c.i T} {φ : Hom u.X u'.X} (hd : Dta c H0 (z ≫ cC) s u u' φ) :
    ∃ ψ : Hom u'.X u.X, Hom.comp ψ φ = c.L.l ^ 2 • Hom.id u.X := by
  obtain ⟨ψ₀, n, hn, hψ⟩ := (isogenyData_isLinearQuasiInvertible ob im hd).2
  refine ql T c.D.g u.X u'.X φ ψ₀ n (c.L.l ^ 2) hn hψ fun x hx => ?_
  obtain ⟨m, hm, hxm⟩ : ∃ (m : Ideal T) (_ : m.IsMaximal), algebraMap T (Localization.AtPrime m) x ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hx (eq_zero_of_localization x fun J hJ => hne J hJ)
  let A := Localization.AtPrime m
  let σ : T →+* A := algebraMap T A
  let q : C := (spm σ ≫ z).base (closedPoint A)
  obtain ⟨U, hU, hq, -⟩ := exists_isAffineOpen_mem_and_subset (x := q) (U := ⊤) trivial
  obtain ⟨T₀, _, _, sU, e, he, hfac, hpts⟩ := hA U hU
  obtain ⟨ρ, hρ⟩ := hfac A (spm σ ≫ z) fun p _ =>
    ((specializes_closedPoint (R := A) p).map (spm σ ≫ z).continuous).mem_open U.isOpen hq
  obtain ⟨s', v, v', φ', hd'⟩ := data_ex ob (spm σ ≫ z ≫ cC)
  obtain rfl := TypeLocusSpecializationStable.isogenyData_structureMap_eq_comp ob hd σ hd'
  obtain ⟨s₀, e₀, e₀', φ₀, hd₀⟩ := data_ex ob (e ≫ cC)
  obtain rfl : s₀ = sU := ringHom_eq_of_specMap_eq₃ (((ob c).2.1 T₀ s₀ _ e₀ hd₀.1).symm.trans (by simpa only [Category.assoc] using he))
  obtain ⟨ψ_B, hψB⟩ := quasiInverse_on_chart ob lv im ql hP hd₀ hpts
  have eq1 : spm σ ≫ z ≫ cC = spm ρ ≫ e ≫ cC := by rw [← Category.assoc, hρ, Category.assoc]
  rw [eq1] at hd'
  have es := TypeLocusSpecializationStable.isogenyData_structureMap_eq_comp ob hd₀ ρ hd'
  rw [es] at hd'
  obtain ⟨g, g', h1, h2, h3⟩ := isogenyData_compatible ob hP hd₀ ρ hd'
  obtain ⟨b, hb⟩ := _root_.UnitaryShimuraModels.bcHom_holds T₀ A ρ c.D.g c.D.g e₀'.X v'.X g' e₀.X v.X g h2.1 h1.1
  obtain ⟨b₂, hb₂⟩ := _root_.UnitaryShimuraModels.bcHom_holds T₀ A ρ c.D.g c.D.g e₀.X v.X g e₀.X v.X g h1.1 h1.1
  have hψ' : Hom.comp (b ψ_B) φ' = c.L.l ^ 2 • Hom.id v.X := by
    rw [(hb₂ (c.L.l ^ 2 • Hom.id e₀.X)).2 (Hom.comp (b ψ_B) φ') ?_,
      (hb₂ (c.L.l ^ 2 • Hom.id e₀.X)).2 _ (ClosedIsogenyConditions.baseChange_nsmul_id h1.1 _)]
    change (Hom.m φ' ≫ Hom.m (b ψ_B)) ≫ g = g ≫ Hom.m (c.L.l ^ 2 • Hom.id e₀.X)
    rw [Category.assoc, (hb ψ_B).1, ← Category.assoc, h3, Category.assoc, ← hψB]
    rfl
  rw [← eq1, ← es] at hd'
  obtain ⟨a₁, a₂, k1, k2, k3⟩ := isogenyData_compatible ob hP hd σ hd'
  exact ⟨A, inferInstance, σ, v.X, v'.X, a₁, a₂, φ', b ψ_B, hxm, k1.1, k2.1, k3, hψ'⟩

end QuasiInverseOnCharts
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints KEq)
open _root_.MiddleDegreeVanishing.HeckeCorrespondence.FlatClosureLegs (fin_lift leg_qc lift lift_leg₁ lift_leg₂ lift_comp_iteratedPullbackProjection w₁ w₂)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG _root_.UnitaryShimuraModels.Cl IsogenyDataBaseChange TypeLocusSpecializationStable QuasiInverseOnCharts
namespace PointIsogenyRepresentation
variable {c : Cx} {w : c.D.I} {H0 : HomTripleScheme c.S.toMod c.S.toMod (ClosedIsogenyConditions.P0 (R := c.O₀) c.L w)} {C : SmallScheme₄}

variable (c H0) in
def CorrespondencePointData (cC : C ⟶ PulledBackHomScheme c H0) {T : Type} [CommRing T] (s : c.O₀ →+* T) (z : Sp T ⟶ C) (u u' : NaiveModuliObject c.i T)
    (φ : Hom u.X u'.X) : Prop :=
  c.IsObjectAtPoint s (z ≫ cC ≫ qS c H0) u ∧ c.IsObjectAtPoint s (z ≫ cC ≫ qT c H0) u' ∧
    ∀ [IsNoetherianRing T], ∃ h, (z ≫ cC) ≫ qH c H0 = H0.pt s φ h

variable {cC : C ⟶ PulledBackHomScheme c H0} {T : Type} [CommRing T] {s : c.O₀ →+* T} {z : Sp T ⟶ C} {u u' : NaiveModuliObject c.i T}
  {φ : Hom u.X u'.X}

theorem isogenyData_of_correspondencePointData [IsNoetherianRing T] (h : CorrespondencePointData c H0 cC s z u u' φ) : Dta c H0 (z ≫ cC) s u u' φ := by
  refine ⟨?_, ?_, h.2.2⟩
  · rw [Category.assoc]; exact h.1
  · rw [Category.assoc]; exact h.2.1

theorem correspondencePointData_of_isogenyData [IsNoetherianRing T] (h : Dta c H0 (z ≫ cC) s u u' φ) : CorrespondencePointData c H0 cC s z u u' φ := by
  refine ⟨?_, ?_, fun {_} => ?_⟩
  · rw [← Category.assoc]; exact h.1
  · rw [← Category.assoc]; exact h.2.1
  · obtain ⟨p, e⟩ := h.2.2
    exact ⟨p, e⟩

theorem isogenyAt_correspondencePointData (K : LocalIsogenyCalculus) (ob : ObjAt) (lv : LevelStructureCalculus) (im : IsogMult) (ql : QuasiInverseIsLocal)
    (hP : (ClosedIsogenyConditions.P0 (i := c.i) (R := c.O₀) c.L w).Closed) (hA : Charts (cC ≫ qS c H0 ≫ c.S.f))
    [IsNoetherianRing T] (h : Dta c H0 (z ≫ cC) s u u' φ) :
    c.L.AtW w 1 (X := toAbelianSchemeWithAction u) (Y := toAbelianSchemeWithAction u') (pcl u) (pcl u') φ ∧ Lvl c.L.l u u' φ ∧
      c.L.DividesAtPlace (c.L.c w) (X := toAbelianSchemeWithAction u) (Y₁ := toAbelianSchemeWithAction u) (Y₂ := toAbelianSchemeWithAction u') (c.L.mul (toAbelianSchemeWithAction u) 1) φ ∧
      c.L.DividesAtPlace w (X := toAbelianSchemeWithAction u) (Y₁ := toAbelianSchemeWithAction u') (Y₂ := toAbelianSchemeWithAction u) φ (c.L.mul (toAbelianSchemeWithAction u) 1) := by
  obtain ⟨ψ, e⟩ := quasiInverse_of_quasiInverseIsLocal ob lv im ql hP cC hA h
  obtain ⟨p₁, p₂⟩ := data_pol ob h
  obtain ⟨-, -, ⟨lin, mult, lvl, kl⟩, -⟩ := h
  obtain ⟨a, d₁, d₂⟩ := CorrespondenceLocalIsogeny.atPlace_and_divides_of_kills c.L K c.ht p₁ p₂ lin mult e w kl
  exact ⟨a, lvl, d₁, d₂⟩

end PointIsogenyRepresentation

open PointIsogenyRepresentation in
theorem correspondence_exists_of_inputs (K : LocalIsogenyCalculus) (hr : HomRep) (mc : MultiplierConditionClosed₂) (kc : KillsKernelIsClosed) (ob : ObjAt) (im : IsogMult) (lv : LevelStructureCalculus)
    (ao : IsogenyAtPlaceIffClosedConditions) (ql : QuasiInverseIsLocal) : HeckeCorrespondenceExists := by
  intro c w j _
  have hP := ClosedIsogenyConditions.p0_closed (i := c.i) (R := c.O₀) mc kc c.L w
  obtain ⟨H0⟩ := hr c.k c.D c.i c.i c.O₀ c.S.toMod c.S.toMod (c.L.l ^ 2) (ClosedIsogenyConditions.P0 c.L w)
    (pow_pos c.L.prime.pos 2) rfl c.ok.1 c.ok.1 c.ok.2.1 hP fun _ _ _ _ _ _ h => h.2.1
  haveI := H0.fin
  haveI := _root_.UnitaryShimuraModels.ShimuraModelExistence.of_qproj c.S.π c.S.qp
  haveI := _root_.UnitaryShimuraModels.ShimuraModelExistence.locallyOfFiniteType_of_qProj c.S.π c.S.qp
  haveI : IsClosedImmersion c.S.c := c.S.cl
  obtain ⟨qc, lt⟩ := leg_qc H0.a₂ H0.a₁ c.S.c c.S.π H0.ov
  haveI : QuasiCompact (qS c H0 ≫ c.S.f) := qc
  haveI : LocallyOfFiniteType (qS c H0 ≫ c.S.f) := lt
  haveI : IsLocallyNoetherian (PulledBackHomScheme c H0) := LocallyOfFiniteType.isLocallyNoetherian (qS c H0 ≫ c.S.f)
  obtain ⟨C, cC, hcl, hfl, hred, hG, hlift, -, hinj⟩ := MiddleDegreeVanishing.HeckeCorrespondence.StalkMapsSpecialization.closure_ex (qS c H0 ≫ c.S.f) (pointsOfType c H0 j)
    (isogenyConditionSet_stable K ob im hP)
  haveI := hcl
  haveI := hred
  haveI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (cC ≫ qS c H0 ≫ c.S.f)
  have hA : Charts (cC ≫ qS c H0 ≫ c.S.f) := charts_of _ hinj
  have hov : (cC ≫ qT c H0) ≫ c.S.f = (cC ≫ qS c H0) ≫ c.S.f := by
    rw [Category.assoc, Category.assoc, target_comp_structureMap_eq_source_comp]
  refine ⟨⟨C, cC ≫ qT c H0, cC ≫ qS c H0, hov, ?_, ?_, hred,
    fun {T} _ s z u u' φ => CorrespondencePointData c H0 cC s z u u' φ, fun h => h.1, fun h => h.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · haveI := fin_lift H0.a₂ H0.a₁ c.S.c c.S.π H0.ov (target_comp_structureMap_eq_source_comp c H0)
    have e : pullback.lift _ _ hov = cC ≫ pullback.lift _ _ (target_comp_structureMap_eq_source_comp c H0) := pullback.hom_ext
      (by rw [pullback.lift_fst, Category.assoc, pullback.lift_fst])
      (by rw [pullback.lift_snd, Category.assoc, pullback.lift_snd])
    rw [e]; infer_instance
  · rw [Category.assoc]; exact hfl
  · intro T _ _ s z u u' a₂ a₁
    obtain ⟨φ, h, e⟩ := H0.surj s u u' ((z ≫ cC) ≫ qH c H0)
      (by rw [Category.assoc, w₂]; simpa only [Category.assoc] using (show (z ≫ cC ≫ qS c H0) ≫ c.S.c = c.S.pt s u from a₂))
      (by rw [Category.assoc, w₁]; simpa only [Category.assoc] using (show (z ≫ cC ≫ qT c H0) ≫ c.S.c = c.S.pt s u' from a₁))
    exact ⟨φ, a₂, a₁, fun {_} => ⟨h, e.symm⟩⟩
  · intro T _ _ s z z' u u' φ φ' h h'
    obtain ⟨p, e⟩ := isogenyData_of_correspondencePointData h |>.2.2
    obtain ⟨p', e'⟩ := isogenyData_of_correspondencePointData h' |>.2.2
    constructor
    · rintro rfl
      exact H0.inj s φ φ' p p' (e.symm.trans e')
    · rintro rfl
      refine (cancel_mono (cC ≫ qH c H0)).1 ?_
      rw [← Category.assoc, ← Category.assoc, e, e']
  · intro T T' _ _ _ _ s σ z u u' φ v v' φ' g g' h n n' e
    refine correspondencePointData_of_isogenyData ?_
    rw [Category.assoc]
    exact isogenyData_baseChange ob hP (isogenyData_of_correspondencePointData h) σ n n' e
  · intro T _ _ s z u u' φ h
    obtain ⟨a, l, d, -⟩ := isogenyAt_correspondencePointData K ob lv im ql hP hA (isogenyData_of_correspondencePointData h)
    exact ⟨a, l, d⟩
  · intro T _ _ _ s z u u' φ h
    have hd := isogenyData_of_correspondencePointData h
    obtain ⟨a, l, -, d⟩ := isogenyAt_correspondencePointData K ob lv im ql hP hA hd
    obtain ⟨g₁, g₂⟩ := (good_pt K ob im hP (z ≫ cC)).2 (hG _) s u u' φ hd
    exact ⟨⟨a, d, g₁, g₂⟩, l⟩
  · intro Ω _ _ _ s x x' u u' φ hs a₂ a₁ ⟨hT, hl⟩
    have pp₁ := ((ob c).2.2.2.1 Ω s x u a₂).2.2
    have pp₂ := ((ob c).2.2.2.1 Ω s x' u' a₁).2.2
    have hp : ClosedIsogenyConditions.P0 c.L w Ω s u u' φ := ⟨hT.lin, hT.mult, hl,
      (ao c.D.O c.D.I c.L c.D.g Ω w c.i.t (toAbelianSchemeWithAction u) (toAbelianSchemeWithAction u') (pcl u) (pcl u') φ c.ht pp₁ pp₂).2 j hT⟩
    let yQ : Sp Ω ⟶ PulledBackHomScheme c H0 := lift (H0.pt s φ hp) x x' ((H0.pt₂ s φ hp).trans a₂.symm)
      ((H0.pt₁ s φ hp).trans a₁.symm)
    have hd : Dta c H0 yQ s u u' φ := by
      refine ⟨?_, ?_, hp, lift_comp_iteratedPullbackProjection _ _ _ _ _⟩
      · rw [show yQ ≫ qS c H0 = x from lift_leg₂ _ _ _ _ _]; exact a₂
      · rw [show yQ ≫ qT c H0 = x' from lift_leg₁ _ _ _ _ _]; exact a₁
    have hg : Good c H0 j yQ := fun s₁ v v' φ₁ hd' => by
      obtain rfl := data_s ob hd hd'
      have hd'' : Dta c H0 (spm (RingHom.id Ω) ≫ yQ) ((RingHom.id Ω).comp s) v v' φ₁ := by
        rw [AbS.specMap_id₁₀, Category.id_comp, RingHom.id_comp]; exact hd'
      exact ⟨isogenyData_degreeAt_baseChange K ob hP hd _ hd'' _ _ hT.dg, isogenyData_degreeAt_baseChange K ob hP hd _ hd'' _ _ hT.dgc⟩
    obtain ⟨z, hz⟩ := hlift Ω yQ s hs (by
      rw [← Category.assoc, show yQ ≫ qS c H0 = x from lift_leg₂ _ _ _ _ _]; exact (ob c).2.1 Ω s x u a₂)
      ((good_pt K ob im hP yQ).1 hg)
    exact ⟨z, correspondencePointData_of_isogenyData (by rw [hz]; exact hd)⟩

end IwahoriModel.IsogenyCorrespondence
end
end
