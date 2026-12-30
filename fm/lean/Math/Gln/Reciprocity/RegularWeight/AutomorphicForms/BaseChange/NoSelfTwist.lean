import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SplitInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.HeckeCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.Signs
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.SymmetricSquarePoles
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ResidualFields
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.QuadraticCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeilCharactersSupports
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.FiniteOrderTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.RamifiedCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.LiftingTheorems
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.SplitSupercuspidal
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.SphericalCriterion
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.CountingPlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.NormCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriCongruence.SplitBaseChange
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.SphericityStatement
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.SchurTwistCharacter
section schur
variable {m l : ℕ} [Fact l.Prime]

theorem schur (hm : 0 < m) {H : Subgroup G} {r : Rep m (Ql l)} (hI : Irr H r) (X : Matrix (Fin m) (Fin m) (Ql l))
    (hc : ∀ h ∈ H, X * (r h).val = (r h).val * X) : ∃ c : Ql l, X = c • (1 : Matrix (Fin m) (Fin m) (Ql l)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨c, hc'⟩ := Module.End.exists_eigenvalue (Matrix.toLin' X)
  refine ⟨c, ?_⟩
  let V : Submodule (Ql l) (Fin m → Ql l) := Module.End.eigenspace (Matrix.toLin' X) c
  have mem : ∀ v, v ∈ V ↔ X *ᵥ v = c • v := fun v => by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  have inv : ∀ h ∈ H, ∀ v ∈ V, (r h).val *ᵥ v ∈ V := by
    intro h hh v hv
    rw [mem] at hv ⊢
    rw [Matrix.mulVec_mulVec, hc h hh, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rcases hI V inv with h0 | h1
  · exfalso
    obtain ⟨v, hv⟩ := hc'.exists_hasEigenvector
    have m' : v ∈ V := (mem v).2 (by rw [← Matrix.toLin'_apply]; exact hv.apply_eq_smul)
    rw [h0] at m'
    exact hv.2 ((Submodule.mem_bot _).1 m')
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    have : v ∈ V := h1 ▸ Submodule.mem_top
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, (mem v).1 this, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem gen_tw (r : Rep m (Ol l)) (θ : G → (Ol l)ˣ) (g : G) :
    (gen (TensorProductLifting.tw r θ) g).val = (((θ g : Ol l) : Ql l)) • (gen r g).val := by
  ext i j
  simp only [gen, TensorProductLifting.tw, Matrix.GeneralLinearGroup.map_apply, Units.val_mul, TensorProductLifting.diagonalCharacters_val₂,
    Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  rfl

theorem tw_triv (hm : 0 < m) {E E' : Fld} {r : Rep m (Ol l)} {θ : G → (Ol l)ˣ} (hI : Irr (Gal E') (gen r))
    (h1 : ∀ h ∈ Gal E', θ h = 1) (hiso : Iso (Gal E) (gen r) (gen (TensorProductLifting.tw r θ))) (hle : Gal E' ≤ Gal E) :
    ∀ g ∈ Gal E, θ g = 1 := by
  obtain ⟨X, hX⟩ := hiso
  have key : ∀ g ∈ Gal E, X.val * (gen r g).val = (((θ g : Ol l) : Ql l)) • ((gen r g).val * X.val) := by
    intro g hg
    have e := congrArg Units.val (hX g hg)
    rw [gen_tw, Units.val_mul, Units.val_mul] at e
    rw [← Matrix.smul_mul, e, Matrix.mul_assoc (X.val * _), ← Units.val_mul X⁻¹ X, inv_mul_cancel,
      Units.val_one, Matrix.mul_one]
  obtain ⟨c, hc⟩ := schur hm hI X.val fun h hh => by
    have := key h (hle hh)
    simpa only [h1 h hh, Units.val_one, OneMemClass.coe_one, one_smul] using this
  intro g hg
  have e := key g hg
  rw [hc, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul] at e
  have c0 : c ≠ 0 := by
    rintro rfl
    have := X.val_inv
    rw [hc, zero_smul, Matrix.zero_mul] at this
    have : (0 : Matrix (Fin m) (Fin m) (Ql l)) ⟨0, hm⟩ ⟨0, hm⟩ = (1 : Matrix (Fin m) (Fin m) (Ql l)) ⟨0, hm⟩ ⟨0, hm⟩ :=
      by rw [this]
    simp at this
  have A0 : (gen r g).val ≠ 0 := by
    intro z
    have := (gen r g).val_inv
    rw [z, Matrix.zero_mul] at this
    have : (0 : Matrix (Fin m) (Fin m) (Ql l)) ⟨0, hm⟩ ⟨0, hm⟩ = (1 : Matrix (Fin m) (Fin m) (Ql l)) ⟨0, hm⟩ ⟨0, hm⟩ :=
      by rw [this]
    simp at this
  have e2 : (c - (((θ g : Ol l) : Ql l)) * c) • (gen r g).val = 0 := by rw [sub_smul, e, sub_self]
  rcases smul_eq_zero.1 e2 with h | h
  · have : ((θ g : Ol l) : Ql l) = 1 := by
      have h' : c * (1 - ((θ g : Ol l) : Ql l)) = 0 := by rw [mul_sub, mul_one, mul_comm]; exact h
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd h'' c0
      · exact (sub_eq_zero.1 h'').symm
    exact Units.ext (Subtype.ext (by simpa using this))
  · exact absurd h A0

end schur
section chars
open AutomorphicRepresentationsGL (CycExt Hecke IsArt)

theorem chi_of {E E' : Fld} [NumberField E] [NumberField E'] {d : ℕ} {s σ η} (C : CycExt E E' d s σ η) :
    ∃ χ : Gal E →* ℂˣ, Continuous χ ∧ IsArt χ η ∧ (∀ g, χ g = 1 ↔ (g : G) ∈ Gal E') ∧
      ∀ j : ℕ, 0 < j → j < d → χ ⟨s, C.mem⟩ ^ j ≠ 1 := by
  obtain ⟨χ, hk, ha⟩ := C.eta
  obtain ⟨ξ, hξ, hs⟩ := C.hom
  have op : IsOpen ((Gal E' : Set G)) := IntermediateField.fixingSubgroup_isOpen E'
  refine ⟨χ, BaseChangeAndInduction.LocalBaseChange₃.cont_of_ker χ ?_, ha, hk, fun j j0 jd e => ?_⟩
  · have : {g : Gal E | χ g = 1} = Subtype.val ⁻¹' (Gal E' : Set G) := by
      ext g; simp [hk]
    rw [this]
    exact op.preimage continuous_subtype_val
  · rw [← map_pow, hk] at e
    have e2 := (hξ _).2 e
    rw [map_pow, hs, ← ofAdd_nsmul, nsmul_one] at e2
    have : ((j : ℕ) : ZMod d) = 0 := by simpa using e2
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd j0 this) (by omega)

variable {l : ℕ} [Fact l.Prime]

theorem mem_of_pow {x : Ql l} {d : ℕ} (hd : 0 < d) (hx : x ^ d = 1) : x ∈ Ol l := by
  rw [Valuation.mem_valuationSubring_iff]
  have : Valued.v x ^ d = 1 := by rw [← map_pow, hx, map_one]
  exact ((pow_eq_one_iff_of_nonneg zero_le hd.ne').1 this).le

def rootOfUnityUnit (x : Ql l) {d : ℕ} (hd : 0 < d) (hx : x ^ d = 1) : (Ol l)ˣ where
  val := ⟨x, mem_of_pow hd hx⟩
  inv := ⟨x⁻¹, mem_of_pow hd (by rw [inv_pow, hx, inv_one])⟩
  val_inv := Subtype.ext (mul_inv_cancel₀ fun h => by
    have h' : x = 0 := h
    rw [h', zero_pow hd.ne'] at hx; exact zero_ne_one hx)
  inv_val := Subtype.ext (inv_mul_cancel₀ fun h => by
    have h' : x = 0 := h
    rw [h', zero_pow hd.ne'] at hx; exact zero_ne_one hx)

theorem rootOfUnityUnit_val (x : Ql l) {d : ℕ} (hd : 0 < d) (hx : x ^ d = 1) : ((rootOfUnityUnit x hd hx : Ol l) : Ql l) = x := rfl

variable {E : Fld} [NumberField E]

def theta (ι : Ql l ≃+* ℂ) (χ : Gal E →* ℂˣ) {d : ℕ} (hd : 0 < d) (hp : ∀ g, χ g ^ d = 1) : G → (Ol l)ˣ :=
  fun g => if h : g ∈ Gal E then rootOfUnityUnit (ι.symm (χ ⟨g, h⟩)) hd (by rw [← map_pow, ← Units.val_pow_eq_pow_val, hp,
    Units.val_one, map_one]) else 1

theorem th_val (ι : Ql l ≃+* ℂ) (χ : Gal E →* ℂˣ) {d : ℕ} (hd : 0 < d) (hp : ∀ g, χ g ^ d = 1) {g : G}
    (hg : g ∈ Gal E) : ((theta ι χ hd hp g : Ol l) : Ql l) = ι.symm (χ ⟨g, hg⟩) := by
  simp only [theta, dif_pos hg, rootOfUnityUnit_val]

theorem th_eq (ι : Ql l ≃+* ℂ) (χ : Gal E →* ℂˣ) {d : ℕ} (hd : 0 < d) (hp : ∀ g, χ g ^ d = 1) {g : G}
    (hg : g ∈ Gal E) (hc : χ ⟨g, hg⟩ = 1) : theta ι χ hd hp g = 1 :=
  Units.ext (Subtype.ext (by rw [th_val ι χ hd hp hg, hc]; simp))

theorem th_hom (ι : Ql l ≃+* ℂ) (χ : Gal E →* ℂˣ) {d : ℕ} (hd : 0 < d) (hp : ∀ g, χ g ^ d = 1) :
    IsHom (Gal E) (theta ι χ hd hp) := fun a ha b hb => Units.ext (Subtype.ext (by
  rw [Units.val_mul, Subring.coe_mul, th_val ι χ hd hp (mul_mem ha hb), th_val ι χ hd hp ha, th_val ι χ hd hp hb,
    ← map_mul, ← Units.val_mul, ← map_mul]
  rfl))

theorem theta_pow_val (ι : Ql l ≃+* ℂ) (χ : Gal E →* ℂˣ) {d : ℕ} (hd : 0 < d) (hp : ∀ g, χ g ^ d = 1) (j : ℕ) (g : G) :
    (((theta ι χ hd hp g ^ j : (Ol l)ˣ) : Ol l) : Ql l) = ((theta ι χ hd hp g : Ol l) : Ql l) ^ j := by
  rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow]

theorem isCh_theta_pow (ι : Ql l ≃+* ℂ) {E' : Fld} [NumberField E'] (χ : Gal E →* ℂˣ) {d : ℕ} (hd : 0 < d)
    (hp : ∀ g, χ g ^ d = 1) (hk : ∀ g, χ g = 1 ↔ (g : G) ∈ Gal E') (j : ℕ) :
    TensorProductLifting.IsCh (Gal E) fun g => theta ι χ hd hp g ^ j := by
  have hh := th_hom ι χ hd hp
  refine ⟨fun a ha b hb => by dsimp only; rw [hh a ha b hb, mul_pow], TensorProductLifting.cont_of_ker (N := E') (fun a ha b hb => by
    rw [hh a ha b hb, mul_pow]) inferInstance fun g hg hg' => ?_⟩
  rw [th_eq ι χ hd hp hg ((hk _).2 hg'), one_pow]

theorem rc_theta (ι : Ql l ≃+* ℂ) {E' : Fld} [NumberField E'] {χ : Gal E →* ℂˣ} {η : Hecke E} (hc : Continuous χ)
    (ha : IsArt χ η) {d : ℕ} (hd : 0 < d) (hp : ∀ g, χ g ^ d = 1) (hk : ∀ g, χ g = 1 ↔ (g : G) ∈ Gal E') :
    AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke ι η fun g => ((theta ι χ hd hp g : Ol l) : Ql l) := by
  have hh := th_hom ι χ hd hp
  have c := (isCh_theta_pow ι χ hd hp hk 1).2
  simp only [pow_one] at c
  refine ⟨⟨fun a ha b hb => by dsimp only; rw [hh a ha b hb, Units.val_mul, Subring.coe_mul], ?_, c⟩,
    fun P hP _ w => ?_⟩
  · dsimp only; rw [th_val ι χ hd hp (one_mem _)]
    simp only [map_one, RingEquiv.symm_apply_eq] 
    exact congrArg Units.val (map_one χ)
  · have m : (w : G) ∈ Gal E := (WeilDeligneTheory.weilGroup_le_loc w.2).2
    dsimp only
    rw [th_val ι χ hd hp m, RingEquiv.apply_symm_apply]
    exact congrArg Units.val (LocalLanglandsCorrespondence.bct.eta_val hc ha hP w).symm

theorem exists_attached_character_pow [NumberField.IsCMField E] {E' : Fld} [NumberField E'] {d : ℕ} {s σ η} (C : CycExt E E' d s σ η)
    (hd : d.Prime) (ι : Ql l ≃+* ℂ) (j : ℕ) (hj0 : 0 < j) (hjd : j < d) :
    ∃ θ : G → (Ol l)ˣ, PolarisedDeformation.IsAttachedIntegerExponent (η.pow j).cusp ι 0 (PolarisedDeformation.c1 θ) ∧ (∀ g ∈ Gal E', θ g = 1) ∧ ∃ g ∈ Gal E, θ g ≠ 1 := by
  obtain ⟨χ, hc, ha, hk, hs⟩ := chi_of C
  have hp : ∀ g, χ g ^ d = 1 := fun g => by
    rw [← map_pow]
    exact (hk _).2 (AutomorphicRepresentationsGL.SymmetricSquarePoles.CycExt.pw C g g.2)
  have d0 := hd.pos
  refine ⟨fun g => theta ι χ d0 hp g ^ j, PolarisedDeformation.quotientKrullDim.attached_of_heckeCharacter ι 0 _ (μ := fun g => ((theta ι χ d0 hp g : Ol l) : Ql l) ^ j)
    (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => isCh_theta_pow ι χ d0 hp hk j) (Crystallinity.CrystallineWeightTwist.rc_pow (rc_theta ι hc ha d0 hp hk) j)
    (fun g _ => by rw [zpow_zero, mul_one, theta_pow_val]), fun g hg => ?_, ⟨s, C.mem, fun e => ?_⟩⟩
  · have hg' : g ∈ Gal E := Gal_anti C.le hg
    show theta ι χ d0 hp g ^ j = 1
    rw [th_eq ι χ d0 hp hg' ((hk _).2 hg), one_pow]
  · have e2 := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) e
    simp only [theta_pow_val, th_val ι χ d0 hp C.mem, Units.val_one, OneMemClass.coe_one] at e2
    apply hs j hj0 hjd
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    apply ι.symm.injective
    rw [map_pow, e2, map_one]

end chars
end EichlerShimuraIwahori.SchurTwistCharacter
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedVariables false
attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace EichlerShimuraIwahori.SolubleChainIrreducibility
section step
open AutomorphicRepresentationsGL (CycExt Hecke Cusp)
open AutomorphicTensorProduct (cf)
variable {l : ℕ} [Fact l.Prime]

theorem irr_mono {m : ℕ} {H H' : Subgroup G} {r : Rep m (Ql l)} (h : Irr H r) (le : H ≤ H') : Irr H' r :=
  fun V hV => h V fun g hg v hv => hV g (le hg) v hv

theorem ne_tw {E E' : Fld} [NumberField E] [NumberField.IsCMField E] [NumberField E'] {d : ℕ} {s σ η}
    (C : CycExt E E' d s σ η) (hd : d.Prime) {m : ℕ} (hm : 0 < m) {π : Cusp E (Fin m)} (un : π.Unitary)
    {ι : Ql l ≃+* ℂ} {e : ℤ} {r : Rep m (Ol l)} (att : PolarisedDeformation.IsAttachedIntegerExponent π ι e r) (hI : Irr (Gal E') (gen r))
    (j : ℕ) (hj0 : 0 < j) (hjd : j < d) : cf (π.tw (η.pow j)) hm ≠ cf π hm := by
  intro h
  have h' : π.tw (η.pow j) = π := eq_of_heq (Sigma.mk.inj_iff.1 (Subtype.ext_iff.1 h)).2
  obtain ⟨θ, aθ, h1, g, hg, hne⟩ := SchurTwistCharacter.exists_attached_character_pow C hd ι j hj0 hjd
  obtain ⟨P₀, hP₀⟩ := Ideal.exists_maximal Zb
  have a2 := DworkFamily.FiniteOrderTwist.attached_twist_heckeChar (K := E) CyclicBaseChange.Top.inn.glob (PolarisedDeformation.pt E P₀ hP₀).v hm att aθ
  have a3 : PolarisedDeformation.IsAttachedIntegerExponent π ι e (TensorProductLifting.tw r θ) := h' ▸ a2
  have iso := ((AutomorphyLifting.attachedProperties_holds l m E ι π e r hm un att).2.2.2.1 _ a3).2.1 (irr_mono hI (Gal_anti C.le))
  exact hne (SchurTwistCharacter.tw_triv hm hI h1 iso (Gal_anti C.le) g hg)

open BaseChangeAndInduction in
theorem inner_orbit_eq_one {k : Fld} [NumberField k] {m : ℕ} (hm : 0 < m) (π : Cusp k (Fin m)) (η : Hecke k) {d : ℕ} (hd : 0 < d)
    (h : ∀ j : ℕ, 0 < j → j < d → cf (π.tw (η.pow j)) hm ≠ cf π hm) : ipI {cf π hm} (twistOrbitSum η d {cf π hm}) = 1 := by
  have e0 : AutomorphicTensorProduct.twI (η.pow ((0 : ℕ) : ℤ)) {cf π hm} = {cf π hm} := by
    show ({cf (π.tw (η.pow ((0 : ℕ) : ℤ))) hm} : AutomorphicTensorProduct.Isob k) = {cf π hm}
    rw [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_one _ fun _ => by simp [AutomorphicRepresentationsGL.Hecke.pow]]
  rw [ipI, Multiset.map_singleton, Multiset.sum_singleton, twistOrbitSum, Multiset.count_sum']
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [Finset.sum_range_succ', e0, Multiset.count_singleton_self]
  have : ∀ j ∈ Finset.range d', Multiset.count (cf π hm) (AutomorphicTensorProduct.twI (η.pow ((j + 1 : ℕ) : ℤ)) {cf π hm}) = 0 := by
    intro j hj
    show Multiset.count (cf π hm) {cf (π.tw (η.pow ((j + 1 : ℕ) : ℤ))) hm} = 0
    rw [Multiset.count_singleton, if_neg (fun e => h (j + 1) (by omega) (by simp at hj; omega) e.symm)]
  rw [Finset.sum_eq_zero this, zero_add]

open BaseChangeAndInduction UnitaryTraceFormula.RamifiedTwistIsobaric in
theorem step {E E' : Fld} [NumberField E] [NumberField.IsCMField E] [NumberField E'] [NumberField.IsCMField E']
    {d : ℕ} {s σ η} (C : CycExt E E' d s σ η) (hd : d.Prime) {N : ℕ} (hN : 0 < N) {P : Cusp E (Fin N)}
    (rc : P.IsRegularAlgebraicConjSelfDual) {ι : Ql l ≃+* ℂ} {e : ℤ} {r : Rep N (Ol l)} (att : PolarisedDeformation.IsAttachedIntegerExponent P ι e r) (hI : Irr (Gal E') (gen r)) :
    ∃ P' : Cusp E' (Fin N), P'.IsRegularAlgebraicConjSelfDual ∧ (∀ a, P.Wt a → P'.Wt fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl C.le))) ∧
      AutomorphicTensorProduct.WBC C.le {cf P hN} {cf P' hN} := by
  have I : AutomorphicTensorProduct.In := CyclicBaseChange.Top.inn
  have O : TotallyRealFunctoriality.Open := CyclicBaseChange.T.op
  have un : P.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc
  have uA : AutomorphicTensorProduct.Unit {cf P hN} := UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un
  obtain ⟨A', uA', W⟩ := O.bcW E E' C.le (Or.inr inferInstance) (Or.inr inferInstance) {cf P hN} uA
  have hip := (((I.p1 E E' d s σ η C hd {cf P hN} {cf P hN} A' A' uA uA uA' uA').1 W).2.2.1 W)
  rw [inner_orbit_eq_one hN P η hd.pos (ne_tw C hd hN un att hI)] at hip
  obtain ⟨a, rfl⟩ := exists_eq_singleton_of_innerProduct_eq_one hip
  have hr : a.rk = N := (rank_sing a).symm.trans
    ((((I.wops E E' C.le {cf P hN} {cf P hN} {a} {a}).2 W).2.1).trans (UnitarySimilitudeShimura.SupercuspidalBaseChange.rank_one P hN))
  obtain ⟨⟨m, τ⟩, p⟩ := a
  obtain rfl : m = N := hr
  have un' : τ.Unitary := uA' _ (Multiset.mem_singleton_self _)
  have W' : AutomorphicTensorProduct.WBC C.le {cf P hN} {cf τ hN} := W
  obtain ⟨a, ha⟩ := rc.1
  exact ⟨τ, ⟨⟨_, UnitarySimilitudeShimura.SupercuspidalBaseChange.wt_of C I hd hN un un' W' ha⟩, UnitarySimilitudeShimura.SupercuspidalBaseChange.conjugateSelfDual_of_weakBaseChange C I hN un' W' rc.2⟩,
    fun b hb => UnitarySimilitudeShimura.SupercuspidalBaseChange.wt_of C I hd hN un un' W' hb, W'⟩

end step
section chain

theorem comm_sup_ne {Γ : Type} [Group Γ] (N : Subgroup Γ) [N.Normal] (hs : Group.IsSolvable (Γ ⧸ N)) (hne : N ≠ ⊤) :
    ⁅(⊤ : Subgroup Γ), ⊤⁆ ⊔ N ≠ ⊤ := by
  intro h
  let f := QuotientGroup.mk' N
  have sf : Function.Surjective f := QuotientGroup.mk'_surjective N
  have e : ⁅(⊤ : Subgroup (Γ ⧸ N)), ⊤⁆ = (⊤ : Subgroup (Γ ⧸ N)) := by
    have := congrArg (Subgroup.map f) h
    rw [Subgroup.map_sup, Subgroup.map_commutator, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 sf]
      at this
    rwa [show Subgroup.map f N = ⊥ from by
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'], sup_bot_eq] at this
  have d : ∀ n, derivedSeries (Γ ⧸ N) n = (⊤ : Subgroup (Γ ⧸ N)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [derivedSeries_succ, ih, e]
  obtain ⟨n, hn⟩ := (Group.isSolvable_def _).1 hs
  rw [d n] at hn
  apply hne
  rw [eq_top_iff]
  intro x _
  have : (x : Γ ⧸ N) = 1 := by
    have : (x : Γ ⧸ N) ∈ (⊤ : Subgroup (Γ ⧸ N)) := Subgroup.mem_top _
    rw [hn] at this
    exact (Subgroup.mem_bot).1 this
  exact (QuotientGroup.eq_one_iff x).1 this

theorem chain_trans {E E₁ E₂ : Fld} (h1 : CMBaseChange.Chain E E₁) (h2 : CMBaseChange.Chain E₁ E₂) : CMBaseChange.Chain E E₂ := by
  induction h2 with
  | refl => exact h1
  | step E' E'' d s σ η C _ hd ih => exact CMBaseChange.Chain.step E E' E'' d s σ η C ih hd

theorem sol_sub {E L E' : Fld} (h1 : Gal L ≤ Gal E) [n : ((Gal E').subgroupOf (Gal E)).Normal]
    [n' : ((Gal E').subgroupOf (Gal L)).Normal] (hs : Group.IsSolvable (Gal E ⧸ (Gal E').subgroupOf (Gal E))) :
    Group.IsSolvable (Gal L ⧸ (Gal E').subgroupOf (Gal L)) := by
  let i : Gal L →* Gal E := Subgroup.inclusion h1
  let f := QuotientGroup.map ((Gal E').subgroupOf (Gal L)) ((Gal E').subgroupOf (Gal E)) i fun x hx => hx
  refine Group.isSolvable_of_isSolvable_injective (f := f) fun a b e => ?_
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  have e' := (QuotientGroup.eq).1 e
  exact (QuotientGroup.eq).2 e'

theorem chain_of_sol : ∀ (n : ℕ) (E E' : Fld), (Gal E').relIndex (Gal E) = n → SolStep E E' → CMBaseChange.Chain E E' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E E' hn ⟨le, fd, nN, hs⟩
  have : FiniteDimensional ℚ E' := fd
  have := BaseChangeAndInduction.Q.fin_idx E'
  have hf : (Gal E').relIndex (Gal E) ≠ 0 := by
    have := Subgroup.isFiniteRelIndex_of_finiteIndex (H := Gal E') (K := Gal E)
    exact Subgroup.relIndex_ne_zero
  let N := (Gal E').subgroupOf (Gal E)
  by_cases hN : N = ⊤
  · have : Gal E ≤ Gal E' := fun g hg => by
      have : (⟨g, hg⟩ : Gal E) ∈ N := hN ▸ Subgroup.mem_top _
      exact this
    rw [le_antisymm le (CMBaseChange.gal_le_gal_iff.1 this)]
    exact CMBaseChange.Chain.refl _
  have hC := comm_sup_ne N hs hN
  let H : Subgroup G := (⁅(⊤ : Subgroup (Gal E)), ⊤⁆ ⊔ N).map (Gal E).subtype
  have hEH : Gal E' ≤ H := fun g hg => ⟨⟨g, Gal_anti le hg⟩, Subgroup.mem_sup_right hg, rfl⟩
  have hHE : H ≤ Gal E := fun g ⟨x, _, e⟩ => e ▸ x.2
  obtain ⟨L, hL, eL⟩ := CMBaseChange.exists_subfield_gal_eq H hEH
  have fL : FiniteDimensional ℚ L :=
    .of_injective (IntermediateField.inclusion hL).toLinearMap (RingHom.injective _)
  have lL : E ≤ L := CMBaseChange.gal_le_gal_iff.1 (eL ▸ hHE)
  have hcomm : ∀ a ∈ Gal E, ∀ b ∈ Gal E, a * b * a⁻¹ * b⁻¹ ∈ H := by
    intro a ha b hb
    have m : ((⟨a, ha⟩ : ↥(Gal E)) * ⟨b, hb⟩ * (⟨a, ha⟩ : ↥(Gal E))⁻¹ * (⟨b, hb⟩ : ↥(Gal E))⁻¹) ∈
        ⁅(⊤ : Subgroup (Gal E)), (⊤ : Subgroup (Gal E))⁆ := by
      have := Subgroup.commutator_mem_commutator (Subgroup.mem_top (⟨a, ha⟩ : ↥(Gal E)))
        (Subgroup.mem_top (⟨b, hb⟩ : ↥(Gal E)))
      rwa [commutatorElement_def] at this
    exact Subgroup.mem_map.2 ⟨_, Subgroup.mem_sup_left m, rfl⟩
  have c1 : CMBaseChange.Chain E L := CMBaseChange.chain_of_commutator_mem_gal (L := L) (fun a ha b hb => eL ▸ hcomm a ha b hb) L lL le_rfl
  have nN' : ((Gal E').subgroupOf (Gal L)).Normal := ⟨fun a ha g => by
    have := nN.conj_mem ⟨a, Gal_anti lL a.2⟩ ha ⟨g, Gal_anti lL g.2⟩
    exact this⟩
  have sL : SolStep L E' := ⟨hL, fd, nN', sol_sub (Gal_anti lL) hs⟩
  have mul := Subgroup.relIndex_mul_relIndex _ _ _ (Gal_anti hL) (Gal_anti lL)
  have hne : Gal L ≠ Gal E := fun e => hC (by
    rw [eL] at e
    exact Subgroup.map_injective (Gal E).subtype_injective
      (e.trans (by rw [← MonoidHom.range_eq_map, Subgroup.range_subtype])))
  have two : 2 ≤ (Gal L).relIndex (Gal E) := by
    have h0 : (Gal L).relIndex (Gal E) ≠ 0 := fun e => hf (by rw [← mul, e, mul_zero])
    have h1 : (Gal L).relIndex (Gal E) ≠ 1 := fun e =>
      hne (le_antisymm (Gal_anti lL) (Subgroup.relIndex_eq_one.1 e))
    omega
  have lt : (Gal E').relIndex (Gal L) < n := by
    rw [← hn, ← mul]
    have : 0 < (Gal E').relIndex (Gal L) := Nat.pos_of_ne_zero fun e => hf (by rw [← mul, e, zero_mul])
    nlinarith
  exact chain_trans c1 (ih _ lt L E' rfl sL)

end chain
end EichlerShimuraIwahori.SolubleChainIrreducibility
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace EichlerShimuraIwahori.IntermediateCMFields
section chain
open AutomorphicRepresentationsGL (CycExt Hecke Cusp)
open AutomorphicTensorProduct (cf)
variable {l : ℕ} [Fact l.Prime]

theorem cm_between {k E K : Fld} [NumberField k] [NumberField.IsCMField k] [NumberField E] [NumberField K]
    [NumberField.IsCMField K] (h1 : k ≤ E) (h2 : E ≤ K) : NumberField.IsCMField E := by
  letI := (AutomorphicRepresentationsGL.incl h1).toAlgebra
  have : NumberField.IsTotallyComplex E := CMBaseChange.isTotallyComplex_of_extension (K := k) inferInstance
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.exists_isComplexConjugation₃
  exact CMBaseChange.isCMField_of_complexConjAgreeOn hc fun c' h' x hx => CMBaseChange.complexConjAgreeOn_of_isCMField hc c' h' x (h2 hx)

theorem chain_le {E E' : Fld} (h : CMBaseChange.Chain E E') : E ≤ E' := by
  induction h with
  | refl => exact le_rfl
  | step E' E'' d s σ η C _ hd ih => exact ih.trans C.le

theorem chain_of_isSolubleChain {k K : Fld} (h : EichlerShimuraIwahori.SolubleBaseChangeStatements.IsSolubleChain k K) : CMBaseChange.Chain k K := by
  induction h with
  | refl => exact CMBaseChange.Chain.refl _
  | tail _ s ih => exact SolubleChainIrreducibility.chain_trans ih (SolubleChainIrreducibility.chain_of_sol _ _ _ rfl s)

theorem chain_up {k K : Fld} [NumberField k] [NumberField.IsCMField k] [NumberField K] [NumberField.IsCMField K] {N : ℕ}
    (hN : 0 < N) {ι : Ql l ≃+* ℂ} {e : ℤ} {r : Rep N (Ol l)} (hI : Irr (Gal K) (gen r)) (P : Cusp k (Fin N))
    (c0 : PolarisedDeformation.IsUnitaryConjSelfDual P) (ra0 : P.IsRegularAlgebraic) (a0 : PolarisedDeformation.IsAttachedIntegerExponent P ι e r) {E : Fld} (hc : CMBaseChange.Chain k E) :
    E ≤ K → ∀ [NumberField E], ∃ π : Cusp E (Fin N), PolarisedDeformation.IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ PolarisedDeformation.IsAttachedIntegerExponent π ι e r := by
  induction hc with
  | refl => intro _ _; exact ⟨P, c0, ra0, a0⟩
  | step E' E'' d s σ η C hc hd ih =>
    intro hle _
    obtain ⟨π, c, ra, a⟩ := ih (C.le.trans hle)
    have : NumberField.IsCMField E' := cm_between (chain_le hc) (C.le.trans hle)
    have : NumberField.IsCMField E'' := cm_between ((chain_le hc).trans C.le) hle
    obtain ⟨_, hcj⟩ := c.2
    have rc : π.IsRegularAlgebraicConjSelfDual := ⟨ra, hcj⟩
    obtain ⟨P'', rc'', -, W⟩ := SolubleChainIrreducibility.step C hd hN rc a (SolubleChainIrreducibility.irr_mono hI (Gal_anti hle))
    have a'' := ((AutomorphyLifting.attachedProperties_holds l N E' ι π e r hN c.1 a).1 E'' P'' C.le).1 ⟨C.le, hN, W⟩
    exact ⟨P'', ⟨AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc'', inferInstance, rc''.2⟩, rc''.1, a''⟩

end chain
section frob
open Polynomial
open AutomorphicRepresentationsGL (Cusp)
variable {l : ℕ} [Fact l.Prime]

theorem hp_eq {k : Fld} [NumberField k] {N : ℕ} (hN : 0 < N) (P : Cusp k (Fin N)) (Q : Ideal Zb) (hQ : Q.IsMaximal) :
    UnitaryTraceFormula.NormalizedHeckePolynomial N (PolarisedDeformation.pt k Q hQ).v (AutomorphicTensorProduct.sat (P.loc (PolarisedDeformation.pt k Q hQ).v)) = AutomorphyLifting.E.hp P (AutomorphyLifting.E.hf N) Q hQ := by
  have c : (GaloisComparison.qq k Q : ℝ) = SymplecticTransfer.qv (PolarisedDeformation.pt k Q hQ).v := by
    rw [SymplecticTransfer.qv, Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  have e : ((SymplecticTransfer.qv (PolarisedDeformation.pt k Q hQ).v : ℝ) : ℂ) = ((GaloisComparison.qq k Q : ℕ) : ℂ) := by
    rw [← c]; push_cast; rfl
  have e2 : ((N : ℂ) - 1) / 2 = (((AutomorphyLifting.E.hf N : ℤ) : ℂ) / 2) := by
    simp only [AutomorphyLifting.E.hf]
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hN.ne')]
    ring
  simp only [UnitaryTraceFormula.NormalizedHeckePolynomial, AutomorphyLifting.E.hp, e, e2]

theorem attached_of_frobenius_cofinite {k : Fld} [NumberField k] {N : ℕ} (hN : 0 < N) {ι : Ql l ≃+* ℂ} {P : Cusp k (Fin N)}
    {r : Rep N (Ol l)} (hr : IsRep (Gal k) r)
    (h : ∀ᶠ w in Filter.cofinite, ∀ v : UnitarySimilitudeShimura.Over k w, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)))) :
    AutomorphyLifting.E.IsAttachedHalfExponent P ι (AutomorphyLifting.E.hf N) r := by
  obtain ⟨B1, h1⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance h
  obtain ⟨B2, h2⟩ := PolarisedDeformation.ka.sph_AE P
  refine ⟨hr, B1 ∪ B2, fun Q hQ o => ⟨h2 Q hQ fun p hp => o p (Finset.mem_union_right _ hp), ?_⟩⟩
  have f := h1 Q hQ (fun p hp => o p (Finset.mem_union_left _ hp)) hQ ⟨Q, hQ, rfl⟩
  refine ⟨f.1, fun φ hφ => (f.2 φ hφ).trans ?_⟩
  exact hp_eq hN P Q hQ

end frob
section bc
open AutomorphicRepresentationsGL (Cusp)
open AutomorphicTensorProduct (cf)
variable {l : ℕ} [Fact l.Prime]

theorem exists_soluble_baseChange {k K : Fld} [NumberField k] [NumberField.IsCMField k] [NumberField K] [NumberField.IsCMField K] {N : ℕ}
    (hN : 0 < N) (hev : Even (N - 1)) {ι : Ql l ≃+* ℂ} {r : Rep N (Ol l)} (hch : EichlerShimuraIwahori.SolubleBaseChangeStatements.IsSolubleChain k K)
    (hI : Irr (Gal K) (gen r)) {P : Cusp k (Fin N)} (rc : P.IsRegularAlgebraicConjSelfDual) (att : AutomorphyLifting.E.IsAttachedHalfExponent P ι (AutomorphyLifting.E.hf N) r) :
    ∃ (hle : k ≤ K) (π : Cusp K (Fin N)), PolarisedDeformation.IsUnitaryConjSelfDual π ∧ π.IsRegularAlgebraic ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf N) r ∧
      AutomorphicTensorProduct.Unit {cf π hN} ∧ AutomorphicTensorProduct.WBC hle {cf P hN} {cf π hN} ∧ TotallyRealFunctoriality.IsWeilRestriction {cf P hN} {cf π hN} := by
  obtain ⟨m, hm⟩ := hev
  have e : AutomorphyLifting.E.hf N = 2 * (m : ℤ) := by simp only [AutomorphyLifting.E.hf, hm]; push_cast; ring
  rw [e] at att ⊢
  have a0 : PolarisedDeformation.IsAttachedIntegerExponent P ι m r := (AutomorphyLifting.E.HalfExponentBaseChange.att_two_mul_iff P ι m r).1 att
  have un : P.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc
  have c0 : PolarisedDeformation.IsUnitaryConjSelfDual P := ⟨un, inferInstance, rc.2⟩
  have hc := IntermediateCMFields.chain_of_isSolubleChain hch
  have hle : k ≤ K := IntermediateCMFields.chain_le hc
  obtain ⟨π, c, ra, a⟩ := IntermediateCMFields.chain_up hN hI P c0 rc.1 a0 hc le_rfl
  obtain ⟨h, hn, W⟩ := ((AutomorphyLifting.attachedProperties_holds l N k ι P m r hN un a0).1 K π hle).2 a
  have uA : AutomorphicTensorProduct.Unit {cf P hN} := UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un
  have uA' : AutomorphicTensorProduct.Unit {cf π hN} := UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN c.1
  have W' : AutomorphicTensorProduct.WBC hle {cf P hN} {cf π hN} := W
  refine ⟨hle, π, c, ra, (AutomorphyLifting.E.HalfExponentBaseChange.att_two_mul_iff π ι m r).2 a, uA', W', ?_⟩
  exact ((CyclicBaseChange.T.op.op4.op3.X2' k K hle (Or.inr inferInstance) (Or.inr inferInstance) _ _ uA uA').1 W')

theorem sph_up {k K : Fld} [NumberField k] [NumberField K] (hle : k ≤ K) {N : ℕ} (hN : 0 < N) {P : Cusp k (Fin N)}
    {π : Cusp K (Fin N)} (un : P.Unitary) (X : TotallyRealFunctoriality.IsWeilRestriction {cf P hN} {cf π hN}) (Q : Ideal Zb) (s : PolarisedDeformation.Sph P Q) :
    PolarisedDeformation.Sph π Q := by
  obtain ⟨hQ, s⟩ := s
  refine ⟨hQ, AutomorphicTensorProduct.isobaric_spherical_singleton_iff.1 (ModularityOverCMFields.SphericalOfUnramifiedCharacter₂.sph_up CyclicBaseChange.Top.inn (LocalLanglandsCorrespondence.LocalLanglandsMain.supercuspidalCorrespondenceExists_holds₂ LocalLanglandsCorrespondence.Top.coh) hle (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un) X Q hQ
    (AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s))⟩

end bc
section iw
open AutomorphicRepresentationsGL (Cusp)
open AutomorphicTensorProduct (cf)

theorem dec_conj {k K : Fld} {P P' : Ideal Zb} (hKk : Gal K ≤ Gal k) (hs : Same K P P')
    (hd : Dec P ⊓ Gal k ≤ Gal K) : Dec P' ⊓ Gal k ≤ Gal K := by
  obtain ⟨g, hg, rfl⟩ := hs
  intro x ⟨hx1, hx2⟩
  have h1 : x • g • P = g • P := (MulAction.mem_stabilizer_iff).1 hx1
  have m : g⁻¹ * x * g ∈ Dec P ⊓ Gal k := by
    refine ⟨(MulAction.mem_stabilizer_iff).2 ?_, (Gal k).mul_mem ((Gal k).mul_mem ((Gal k).inv_mem (hKk hg)) hx2) (hKk hg)⟩
    rw [mul_smul, mul_smul, h1, inv_smul_smul]
  have := (Gal K).mul_mem ((Gal K).mul_mem hg (hd m)) ((Gal K).inv_mem hg)
  simpa [mul_assoc] using this

theorem exists_completion_equiv_of_degree_one {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) {w : AutomorphicTensorProduct.Pl k} (v : UnitarySimilitudeShimura.Over k w)
    (hd : Dec v.P ⊓ Gal k ≤ Gal K) : ∃ e, BaseChangeAndInduction.IsSplitCompletionIso (AutomorphicRepresentationsGL.incl h) w (PolarisedDeformation.pt K v.P v.max).v e := by
  set w' := (PolarisedDeformation.pt K v.P v.max).v
  have hu : AutomorphicTensorProduct.und h w' = w := CMBaseChange.und_eq_of_under_eq h v.P w w' v.ov.symm rfl
  have hs : Same K v.P (WeilDeligneTheory.ptV K w').P := TameTaylorWilesSystems.UnitaryFormTowers.same_place_of_liesOver ⟨v.max, rfl⟩ ⟨(WeilDeligneTheory.ptV K w').max, (WeilDeligneTheory.ptV K w').ov⟩
  have hd' := dec_conj (Gal_anti h) hs hd
  have D : (AutomorphicTensorProduct.xv h w w' hu).D ≤ (WeilDeligneTheory.ptV K w').D := fun x hx => ⟨hx.1, hd' hx⟩
  let wT : WeilDeligneTheory.F.PlacesOverHom (AutomorphicRepresentationsGL.incl h) w := ⟨w', AutomorphicTensorProduct.mem_placesAbove_iff_placeUnder_eq.2 hu⟩
  have d := (WeilDeligneTheory.locDeg (AutomorphicTensorProduct.xv_le_ptV h w w' hu) ((WeilDeligneTheory.F.isExt_iff h).2 (WeilDeligneTheory.F.isContinuousExtension_placesOverHom wT))).trans
    (Subgroup.relIndex_eq_one.2 D)
  have hf := WeilDeligneTheory.F.isContinuousExtension_placesOverHom wT
  have surj := AutomorphicTensorProduct.surj_of_finrank_one (WeilDeligneTheory.F.exT wT) d
  exact ⟨RingEquiv.ofBijective _ ⟨(WeilDeligneTheory.F.exT wT).injective, surj⟩, hf.1, hf.2⟩

theorem baseChange_hasIwahoriEigenvector (hL : NonPolarizableAndCovers.IwahoriRefinements) {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) {N : ℕ} (hN : 0 < N)
    {P : Cusp k (Fin N)} {π : Cusp K (Fin N)} (X : TotallyRealFunctoriality.IsWeilRestriction {cf P hN} {cf π hN}) (w : AutomorphicTensorProduct.Pl k) (v : UnitarySimilitudeShimura.Over k w)
    (hd : Dec v.P ⊓ Gal k ≤ Gal K) (α : Fin N → ℂ) (hα : NonPolarizableAndCovers.HasIwahoriEigenvector (P.loc w) α) :
    ∃ α', NonPolarizableAndCovers.HasIwahoriEigenvector (π.loc (PolarisedDeformation.pt K v.P v.max).v) α' ∧ EichlerShimuraIwahori.ms α' = EichlerShimuraIwahori.ms α := by
  have O := CyclicBaseChange.T.op
  have hy : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨O.op4.op3.supercuspidalCorrespondenceExists_holds, CyclicBaseChange.Top.inn, LocalLanglandsCorrespondence.galA, CMBaseChange.galB_holds⟩
  have ex : BaseChangeAndInduction.IsExactAtSplitPlaces h {cf P hN} {cf π hN} :=
    CMBaseChange.exact_baseChange_of_restriction hy O.op4.op3.recT fun _ _ m => TotallyRealModularity.QuadraticExtensionCharacter.bcw O.op4.op3.supercuspidalCorrespondenceExists_holds O.op4.op3.recT X m
  obtain ⟨e, he⟩ := exists_completion_equiv_of_degree_one h v hd
  exact EichlerShimuraIwahori.IwahoriBaseChangeSplitPlace.hasIwahoriEigenvector_split_baseChange hL hN P π ex he hα

end iw
end EichlerShimuraIwahori.IntermediateCMFields
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori

theorem solubleBaseChangeApproximant_of_refinements (hL : NonPolarizableAndCovers.IwahoriRefinements) (hS : EichlerShimuraIwahori.SphericalAfterBaseChange.SphUp) : EichlerShimuraIwahori.SolubleBaseChangeStatements.SolubleBaseChangeApproximant := by
  intro k _ _ p _ ι n P r hA hSC
  obtain ⟨hpr, hodd, hnp, -, rc, hrep, hss, hfr⟩ := hA
  have att := IntermediateCMFields.attached_of_frobenius_cofinite (Nat.succ_pos n) hrep hfr
  obtain ⟨B, hB⟩ := att.2
  have hev : Even (n + 1 - 1) := by
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m, by omega⟩
  obtain ⟨N₀, fN₀, hN₀⟩ := hS k (n + 1) p (Nat.succ_pos n) P (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc) fun u hu => (hSC u hu).2
  refine ⟨B, N₀, fN₀, fun K _ hch hbf hI hloc => ?_⟩
  obtain ⟨_, _⟩ := PolarisedDeformation.fd_cm K hbf.fd
  obtain ⟨hle, π, c, ⟨wt, hwt⟩, a, uA', W, X⟩ := IntermediateCMFields.exists_soluble_baseChange (Nat.succ_pos n) hev hch hI rc att
  exact ⟨wt, π, c, hwt, a, fun Q hQ o => ⟨IntermediateCMFields.sph_up hle (Nat.succ_pos n) (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc) X Q (hB Q hQ o).1,
    fun g hg => (hB Q hQ o).2.1 g ⟨hg.1, Gal_anti hle hg.2⟩⟩, fun Q hQ hp => hN₀ K hle π c.1 X Q hQ hp (hloc Q hQ hp),
    fun w v hd α hα => IntermediateCMFields.baseChange_hasIwahoriEigenvector hL hle (Nat.succ_pos n) X w v hd α hα⟩

end EichlerShimuraIwahori
end
end
