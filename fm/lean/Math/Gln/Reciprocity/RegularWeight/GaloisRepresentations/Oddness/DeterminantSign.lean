import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CuspForms
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.InducedIrreducible
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.Families
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LocalParameters
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.QuadraticSteps
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.MultisetEnumeration
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.GaloisStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.PairingMultiplier
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.Induction
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.TotallyRealCharacters
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.CentralCharacter
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.SegmentsOfCharacters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.SymmetricPairing
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.ConjugateSums
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Oddness.AutomorphicHypotheses
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace DeterminantSign
open AutomorphicRepresentationsGL

theorem zero_not_mem {l : Multiset ℂ} (hC : Multiset.card l = 2) (hN : l.Nodup) (hS : l.map (-·) = l) : (0 : ℂ) ∉ l := by
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 hC
  intro h0
  have hxy : x ≠ y := by
    intro e; subst e; simp at hN
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hS
  rcases Multiset.mem_cons.1 h0 with e | e
  · subst e
    simp only [neg_zero] at hS
    have := (Multiset.cons_inj_right (0 : ℂ)).1 hS
    have e2 : -y = y := Multiset.singleton_inj.1 this
    have : y = 0 := by linear_combination -e2 / 2
    exact hxy this.symm
  · rw [Multiset.mem_singleton] at e
    subst e
    simp only [neg_zero] at hS
    have hm : -x ∈ x ::ₘ ({0} : Multiset ℂ) := hS ▸ Multiset.mem_cons_self _ _
    rcases Multiset.mem_cons.1 hm with e | e
    · exact hxy (by linear_combination -e / 2)
    · exact hxy (by simpa using e)

theorem sign_of (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (w : ℤ) (h0 : ∀ a ∈ φ, a.2 = 0)
    (hA : ∀ z ∈ pz (restrictRealParameterToComplex φ), ∃ m : ℤ, z = (w : ℂ) / 2 - m) (hN : (pz (restrictRealParameterToComplex φ)).Nodup)
    (hS : (pz (restrictRealParameterToComplex φ)).map (-·) = pz (restrictRealParameterToComplex φ)) (hC : Multiset.card (pz (restrictRealParameterToComplex φ)) = 2) :
    (-1 : ℂ) ^ (SymmetricPowerDeduction.detSign φ).val = (-1) ^ (w + 1) := by
  have hz := zero_not_mem hC hN hS
  have hinr : ∀ a ∈ φ, ∃ c : ℕ+ × ℝ, a.1 = .inr c := by
    rintro ⟨c | c, x⟩ ha
    · exfalso
      have hm : (x : ℂ) + c.2 * Complex.I + ((0 : ℤ) : ℂ) / 2 ∈ pz (restrictRealParameterToComplex φ) :=
        Multiset.mem_map.2 ⟨(0, x + c.2 * Complex.I), Multiset.mem_bind.2 ⟨_, ha, by simp⟩, rfl⟩
      obtain ⟨m, hm'⟩ := hA _ hm
      have him := congrArg Complex.im hm'
      have hx : x = 0 := h0 _ ha
      simp at him
      apply hz
      convert hm using 1
      apply Complex.ext <;> simp [hx, him]
    · exact ⟨c, rfl⟩
  have hcard : Multiset.card φ = 1 := by
    have e : Multiset.card (pz (restrictRealParameterToComplex φ)) = 2 * Multiset.card φ := by
      rw [pz, Multiset.card_map, restrictRealParameterToComplex, Multiset.card_bind, Multiset.map_congr rfl (g := fun _ => 2) fun a ha => ?_]
      · simp [mul_comm]
      · obtain ⟨c, hc⟩ := hinr a ha
        rcases a with ⟨c' | c', x⟩
        · simp at hc
        · simp
    omega
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 hcard
  obtain ⟨c, hc⟩ := hinr a (Multiset.mem_singleton_self a)
  rcases a with ⟨c' | c', x⟩
  · simp at hc
  · have hx : x = 0 := h0 _ (Multiset.mem_singleton_self _)
    subst hx
    have hm : ((0 : ℝ) : ℂ) + c'.2 * Complex.I + (((c'.1 : ℕ) : ℤ) : ℂ) / 2 ∈ pz (restrictRealParameterToComplex {(Sum.inr c', (0 : ℝ))}) := by
      simp [pz, restrictRealParameterToComplex]
    obtain ⟨m, hm'⟩ := hA _ hm
    have hre := congrArg Complex.re hm'
    simp at hre
    have hk : ((c'.1 : ℕ) : ℤ) = w - 2 * m := by
      have : ((c'.1 : ℕ) : ℝ) = (w : ℝ) - 2 * m := by linarith
      exact_mod_cast this
    simp only [SymmetricPowerDeduction.detSign, Multiset.map_singleton, Multiset.sum_singleton, Sum.elim_inr]
    rw [show ((c'.1 : ℕ) : ZMod 2) + 1 = ((c'.1 + 1 : ℕ) : ZMod 2) by push_cast; ring, ZMod.val_natCast,
      ← neg_one_pow_eq_pow_mod_two, ← zpow_natCast]
    push_cast
    rw [hk, show w - 2 * m + 1 = (w + 1) + 2 * (-m) by ring, zpow_add₀ (by norm_num), zpow_mul]
    simp

end DeterminantSign
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace DeterminantSign
open St World AutomorphicRepresentationsGL

theorem detA_realPlace_scalar {k : Type} [Field k] [NumberField k] (w : AutomorphicRepresentationsGL.RP k) (z : ℝˣ) :
    adelicDet (jR w (Matrix.GeneralLinearGroup.scalar (Fin 1) z)) = ((Pi.mulSingle w z, 1), 1) := by
  refine Prod.ext (Prod.ext (funext fun v => ?_) (by simp [adelicDet, jR]; rfl)) (by simp [adelicDet, jR])
  by_cases e : v = w
  · subst e; simp [adelicDet, jR]
  · simp [adelicDet, jR, e]

theorem sign_w0 (L : W0.Laws) (hI : AutomorphicRepresentationsGL.T.LocInf) (hP : CyclicBaseChange.TemperedOfCongruentAtInfinity) {F : Fld} [NumberField F] (π : W0.C F) (w : ℤ)
    (hT : IsTotallyReal F) (hrk : W0.rk π = 2) (hal : World.Alg {π} w) (hre : World.Reg {π}) (ω : AutomorphicRepresentationsGL.Hecke F)
    (hω : π.π.1.2.IsCC ω) (v : AutomorphicRepresentationsGL.RP F) : ((ω.re v (-1) : ℂˣ) : ℂ) = (-1) ^ (w + 1) := by
  have nF : Nice F := ⟨inferInstance, Or.inl hT⟩
  obtain ⟨c, j, hjv, -⟩ := AutomorphicRepresentationsGL.exists_conjAt F v.1
  have hreal : (InfinitePlace.mk (j.comp (algebraMap F Qb))).IsReal := hjv ▸ v.2
  have hinf : W0.inf π j = pz (restrictRealParameterToComplex (π.π.1.2.parR v)) := by
    show π.π.1.2.inf (j.comp (algebraMap F Qb)) = _
    rw [AutomorphicRepresentationsGL.Cusp.inf, dif_pos hreal]
    congr 3
    exact Subtype.ext hjv
  have hsym : (W0.inf π j).map (-·) = W0.inf π j := by
    have h1 := (L.ram F nF π w hal).2 j
    have h2 := ((L.bas F nF π).2.2.2.2 j).2 (conjugateEmbedding₂ j) fun x hx => ?_
    · rw [← h1, ← h2]
    · have hr := NumberField.InfinitePlace.isReal_mk_iff.1 hreal
      have := congrArg (fun f : F →+* ℂ => f ⟨x, hx⟩) (NumberField.ComplexEmbedding.isReal_iff.1 hr)
      simp only [NumberField.ComplexEmbedding.conjugate_coe_eq] at this
      exact this.symm
  have hA : ∀ z ∈ W0.inf π j, ∃ m : ℤ, z = (w : ℂ) / 2 - m := fun z hz =>
    hal j z (by rwa [AlmostEverywhereDual.isobaricInfinityType_singleton])
  have hN : (W0.inf π j).Nodup := by
    have := hre j
    rwa [AlmostEverywhereDual.isobaricInfinityType_singleton] at this
  have hC : Multiset.card (W0.inf π j) = 2 := ((L.bas F nF π).2.2.2.2 j).1.trans hrk
  have hTe := hP F (Or.inl hT) π.π ⟨j.comp (algebraMap F Qb), fun a ha b hb => ?_⟩
  · have h0 : ∀ a ∈ π.π.1.2.parR v, a.2 = 0 := hTe.2.1 v
    have e1 := ((hI F π.π.1.1 π.π.1.2).1 v).2.2.2.2 ω hω
    rw [detA_realPlace_scalar] at e1
    rw [hinf] at hA hN hsym hC
    rw [← sign_of _ w h0 hA hN hsym hC, ← e1]
    rfl
  · obtain ⟨z1, hz1, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨z2, hz2, rfl⟩ := Multiset.mem_map.1 hb
    obtain ⟨m1, rfl⟩ := hA z1 hz1
    obtain ⟨m2, rfl⟩ := hA z2 hz2
    exact ⟨m2 - m1, by simp⟩

end DeterminantSign
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace DeterminantSign
open St World AutomorphicRepresentationsGL

def AlgebraicHeckeCharacterGaloisRep : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) [NumberField k] (χ : AutomorphicRepresentationsGL.Hecke k) (a : (k →+* ℂ) → ℤ),
  LocalCoefficients.Alg χ a → ∀ ι : Ql l ≃+* ℂ, ∃ ν, LocalCoefficients.IsRChar ι χ a ν
def AlgebraicOfArchimedeanComponents : Prop := ∀ (k : Fld) [NumberField k] (χ : AutomorphicRepresentationsGL.Hecke k) (a : (k →+* ℂ) → ℤ),
  (∀ (w : AutomorphicRepresentationsGL.RP k) (y : ℝˣ), 0 < (y : ℝ) → (χ.re w y : ℂ) = ((y : ℝ) : ℂ) ^ (-a w.1.embedding)) →
  (∀ (w : AutomorphicRepresentationsGL.CP k) (z : ℂˣ), (χ.co w z : ℂ) =
    (z : ℂ) ^ (-a w.1.embedding) * (starRingEnd ℂ) z ^ (-a (ComplexEmbedding.conjugate w.1.embedding))) → LocalCoefficients.Alg χ a
def PosR : Prop := ∀ (n : ℕ) {H : Type} [Group H] {V : Submodule ℂ (H → ℂ)} {j : Matrix.GeneralLinearGroup (Fin n) ℝ →* H}
  {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} (om : ℝˣ →* ℂ),
  (∀ φ ∈ V, ∀ z g, φ (g * j (Matrix.GeneralLinearGroup.scalar _ z)) = om z * φ g) → AutomorphicRepresentationsGL.HasRealParameter j V φ → ∀ t : ℝ,
    om (Units.mk0 (Real.exp t) (Real.exp_ne_zero t)) = Complex.exp (t * (pz (restrictRealParameterToComplex φ)).sum)
def SatakeProductCentralCharacter : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ) (π : W0.C F) (ω : AutomorphicRepresentationsGL.Hecke F)
  (ν : AbsGaloisRat → (AutomorphyLiftingStatement.Ol p)ˣ), IsTotallyReal F → π.π.1.2.IsCC ω → LocalCoefficients.IsRChar ι ω (fun _ => 0) ν →
  AEv fun P => ∀ f, IsFrob F P f → ι ((ν f⁻¹ : AutomorphyLiftingStatement.Ol p) : Ql p) = (satI {π} P).prod

theorem pz_resRC_map_neg (L : W0.Laws) {F : Fld} [NumberField F] (π : W0.C F) (w : ℤ) (hT : IsTotallyReal F)
    (hal : World.Alg {π} w) (v : AutomorphicRepresentationsGL.RP F) :
    (pz (restrictRealParameterToComplex (π.π.1.2.parR v))).map (-·) = pz (restrictRealParameterToComplex (π.π.1.2.parR v)) := by
  have nF : Nice F := ⟨inferInstance, Or.inl hT⟩
  obtain ⟨c, j, hjv, -⟩ := AutomorphicRepresentationsGL.exists_conjAt F v.1
  have hreal : (InfinitePlace.mk (j.comp (algebraMap F Qb))).IsReal := hjv ▸ v.2
  have hinf : W0.inf π j = pz (restrictRealParameterToComplex (π.π.1.2.parR v)) := by
    show π.π.1.2.inf (j.comp (algebraMap F Qb)) = _
    rw [AutomorphicRepresentationsGL.Cusp.inf, dif_pos hreal]
    congr 3
    exact Subtype.ext hjv
  rw [← hinf]
  have h1 := (L.ram F nF π w hal).2 j
  have h2 := ((L.bas F nF π).2.2.2.2 j).2 (conjugateEmbedding₂ j) fun x hx => ?_
  · rw [← h1, ← h2]
  · have hr := NumberField.InfinitePlace.isReal_mk_iff.1 hreal
    have := congrArg (fun f : F →+* ℂ => f ⟨x, hx⟩) (NumberField.ComplexEmbedding.isReal_iff.1 hr)
    simp only [NumberField.ComplexEmbedding.conjugate_coe_eq] at this
    exact this.symm

theorem sum_zero {l : Multiset ℂ} (h : l.map (-·) = l) : l.sum = 0 := by
  have := congrArg Multiset.sum h
  rw [Multiset.sum_map_neg, Multiset.map_id'] at this
  linear_combination -this / 2

theorem detW0 (L : W0.Laws) (hI : AutomorphicRepresentationsGL.T.LocInf) (hP : CyclicBaseChange.TemperedOfCongruentAtInfinity) (hR : AlgebraicHeckeCharacterGaloisRep) (hAL : AlgebraicOfArchimedeanComponents) (hPos : PosR) (hS : SatakeProductCentralCharacter) :
    RankTwoDeterminantInput W0 := by
  intro p _ F _ ι π w hT hrk hal hre
  obtain ⟨ω, hω⟩ := π.π.1.2.exists_cc
  have hA : LocalCoefficients.Alg ω (fun _ => 0) := hAL F ω _ (fun v y hy => ?_) fun v z =>
    (InfinitePlace.not_isReal_iff_isComplex.2 v.2 (IsTotallyReal.isReal _)).elim
  · obtain ⟨ν, hν⟩ := hR p F ω _ hA ι
    refine ⟨fun g => ((ν g : AutomorphyLiftingStatement.Ol p) : Ql p), hν.rc.1.2.2, hS p F ι π ω ν hT hω hν, fun c hc => ?_⟩
    obtain ⟨φ, hφ⟩ := hc
    have e := hν.re ⟨InfinitePlace.mk (φ.comp (algebraMap F Qb)), IsTotallyReal.isReal _⟩ c ⟨φ, rfl, hφ⟩
    rw [sign_w0 L hI hP π w hT hrk hal hre ω hω] at e
    apply ι.injective
    rw [e]
    simp
  · have hV : ∀ φ ∈ π.π.1.2.1, ∀ z g, φ (g * jR v (Matrix.GeneralLinearGroup.scalar _ z)) =
        ((Units.coeHom ℂ).comp (ω.re v)) z * φ g := fun φ h z g => by
      rw [Loc.jR_scalar_eq_scA_detA, Loc.mul_adelicScalar_comm, hω φ h, detA_realPlace_scalar]
      rfl
    have e := hPos _ _ hV ((((hI F _ π.π.1.2).1 v).1 _).2 rfl) (Real.log y)
    rw [sum_zero (pz_resRC_map_neg L π w hT hal v), mul_zero, Complex.exp_zero,
      show Units.mk0 (Real.exp (Real.log y)) (Real.exp_ne_zero _) = y from Units.ext (Real.exp_log hy)] at e
    simpa using e

end DeterminantSign
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace DeterminantSign
open St World AutomorphicRepresentationsGL

def CcSat : Prop := ∀ (K : Fld) [NumberField K] (n : ℕ) (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (ω : AutomorphicRepresentationsGL.Hecke K)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)), π.IsCC ω → (π.loc v).Sph →
    (ω.loc v (SymplecticTransfer.unif v) : ℂ) = (AutomorphicTensorProduct.sat (π.loc v)).prod ∧
      ∀ u : (AdelicSymplecticBasics.Fv K v)ˣ, ‖(u : AdelicSymplecticBasics.Fv K v)‖ = 1 → ω.loc v u = 1
def InverseFrobeniusUniformiser : Prop := ∀ (k : Fld) [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) (f : AbsGaloisRat), IsFrob k P f →
  ∃ hw : f⁻¹ ∈ (AutomorphicRepresentationsGL.ptk k P hP).W, ∃ u : (AutomorphicRepresentationsGL.ptk k P hP).Kˣ, ‖(u : (AutomorphicRepresentationsGL.ptk k P hP).K)‖ = 1 ∧
    WeilDeligneTheory.weilReciprocityMap (AutomorphicRepresentationsGL.ptk k P hP) ⟨f⁻¹, hw⟩ = SymplecticTransfer.unif (AutomorphicRepresentationsGL.ptk k P hP).v * u

theorem satakeProductCentralCharacter_of (L : W0.Laws) (hC : CcSat) (hR : InverseFrobeniusUniformiser) : SatakeProductCentralCharacter := by
  intro p _ F _ ι π ω ν hT hω hν
  have nF : Nice F := ⟨inferInstance, Or.inl hT⟩
  obtain ⟨B0, hB0⟩ := (L.bas F nF π).2.1
  refine ⟨B0, fun P hP hO f hf => ?_⟩
  obtain ⟨hP', hsp⟩ := hB0 P hP hO
  obtain ⟨hw, u, hu, hrec⟩ := hR F P hP f hf
  have e := hν.loc P hP ⟨f⁻¹, hw⟩
  simp only [neg_zero, zpow_zero, Finset.prod_const_one, mul_one] at e
  have hc := hC F _ π.π.1.2 ω _ hω hsp
  rw [AlmostEverywhereDual.isobaricSatake_singleton]
  show ι ((ν f⁻¹ : AutomorphyLiftingStatement.Ol p) : Ql p) = (if hP : P.IsMaximal then AutomorphicTensorProduct.sat _ else 0).prod
  rw [dif_pos hP]
  erw [e, ι.apply_symm_apply, hrec, map_mul, Units.val_mul, hc.2 u hu, Units.val_one, mul_one]
  exact hc.1

end DeterminantSign
end RegularReciprocity
end
end
section
open scoped NumberField
open NumberField
set_option linter.style.haveILetI false
noncomputable section
namespace RegularReciprocity
namespace NilpotentOfCharpoly
open DworkFamily.St
theorem gal_bot (g : AbsGaloisRat) : g ∈ Gal (⊥ : Fld) := by
  rw [Gal, IntermediateField.fixingSubgroup_bot]; exact Subgroup.mem_top g
theorem dec_le {E : Fld} [NumberField E] {P : Ideal Zb} (hP : P.IsMaximal) (w : IsDedekindDomain.HeightOneSpectrum (𝓞 E))
    (e : P.under (𝓞 E) = w.asIdeal) (hI : Ine P ≤ Gal E) (hq : qN E P = qN ⊥ P) (hgt : 1 < qN ⊥ P) : DecompositionGroupAt P ≤ Gal E := by
  have h : (⊥ : Fld) ≤ E := bot_le
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  haveI : IsScalarTower (⊥ : Fld) E Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : P.IsMaximal := hP
  have d := CharactersWithLocalConditions.dict (⊥ : Fld) E P
  rw [CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal, e] at d
  have f1 : w.asIdeal.inertiaDeg (𝓞 (⊥ : Fld)) = 1 := by
    rw [← BaseChangeAndInduction.Q.fd_eq h w]
    unfold AutomorphicTensorProduct.fd
    rw [← TotallyRealFunctoriality.QuadraticStepLifting.under_tr h e, ← e, Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
      Submodule.cardQuot_apply]
    change Nat.log (qN ⊥ P) (qN E P) = 1
    rw [hq]; simpa using Nat.log_pow hgt 1
  have := d.2.1 ⟨d.1.2 (inf_le_left.trans hI), f1⟩
  exact fun g hg => this ⟨hg, gal_bot g⟩
end NilpotentOfCharpoly
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField Filter Topology
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace NilpotentOfCharpoly
open DworkFamily.St
def DecLe : Prop := ∀ (E : Fld) [NumberField E] (P : Ideal Zb), P.IsMaximal → ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 E),
  P.under (𝓞 E) = w.asIdeal → Ine P ≤ Gal E → qN E P = qN ⊥ P → 1 < qN ⊥ P → DecompositionGroupAt P ≤ Gal E
theorem gal_bot' (g : AbsGaloisRat) : g ∈ Gal (⊥ : Fld) := by
  rw [Gal, IntermediateField.fixingSubgroup_bot]; exact Subgroup.mem_top g
theorem ext_cont {p : ℕ} [Fact p.Prime] {H : Subgroup AbsGaloisRat} (hO : IsOpen (H : Set AbsGaloisRat)) {u : AbsGaloisRat → Ql p}
    (hu : ContinuousOn u H) : ContinuousOn (fun g => if g ∈ H then u g else 0) (Gal ⊥) := by
  classical
  have hC : IsClosed (H : Set AbsGaloisRat) := Subgroup.isClosed_of_isOpen _ hO
  refine Continuous.continuousOn (continuous_iff_continuousAt.2 fun g => ?_)
  by_cases hg : g ∈ H
  · refine (hu.continuousAt (hO.mem_nhds hg)).congr ?_
    filter_upwards [hO.mem_nhds hg] with x hx
    simp [show x ∈ H from hx]
  · refine (continuousAt_const (y := (0 : Ql p))).congr ?_
    filter_upwards [hC.isOpen_compl.mem_nhds hg] with x hx
    simp [show x ∉ H from hx]

theorem almostEverywhere_and_pair {q q' : Ideal Zb → Prop} (h : AEv q) (h' : AEv q') : AEv fun P => q P ∧ q' P := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨B', hB'⟩ := h'
  exact ⟨B ∪ B', fun P hP o => ⟨hB P hP fun x hx => o x (Finset.mem_union_left _ hx),
    hB' P hP fun x hx => o x (Finset.mem_union_right _ hx)⟩⟩
theorem eq_on_gal_of_eq_on_split_frobenius (B : Basic) (hL : UnitaryTraceFormula.PlaceSplittingProperties) (hD : DecLe) {p : ℕ} [Fact p.Prime] {F E₀ : Fld} [NumberField F]
    [IsCMField F] (hE : UnitarySimilitudeShimura.Base F E₀) {u u' : AbsGaloisRat → Ql p} (hu : ContinuousOn u (Gal F)) (hu' : ContinuousOn u' (Gal F))
    (T : Finset ℕ) (h : ∀ (w : AdelicSymplecticBasics.Pl F) (v : UnitarySimilitudeShimura.Over F w), Off T v.P → UnitarySimilitudeShimura.SplitE E₀ w → ∀ φ, IsFrob F v.P φ →
      u φ⁻¹ = u' φ⁻¹) : ∀ g ∈ Gal F, u g = u' g := by
  classical
  have hF : IsFiniteOverRat F := inferInstance
  have hE0 : IsFiniteOverRat E₀ := ((B.gal.1 E₀ F).2.2.2 hF hE.le).1
  haveI : NumberField E₀ := NumberField.mk
  have hO : IsOpen (Gal F : Set AbsGaloisRat) := (B.gal.2.1 F hF).1
  have A1 := (B.frob F hF).2.1
  have A2 := (B.frob E₀ hE0).2.1
  have key : AEv fun P => ∀ f, IsFrob ⊥ P f →
      (fun g => if g ∈ Gal F then u g else 0) f⁻¹ = (fun g => if g ∈ Gal F then u' g else 0) f⁻¹ := by
    obtain ⟨B0, hB0⟩ := almostEverywhere_and_pair A1 A2
    refine ⟨B0 ∪ T, fun P hP o f hf => ?_⟩
    have o1 : Off B0 P := fun x hx => o x (Finset.mem_union_left _ hx)
    have oT : Off T P := fun x hx => o x (Finset.mem_union_right _ hx)
    obtain ⟨⟨-, a1⟩, ⟨a2, -⟩⟩ := hB0 P hP o1
    by_cases hfi : f⁻¹ ∈ Gal F
    · have hf1 : f ∈ Gal F := by simpa using (Gal F).inv_mem hfi
      have r1 : resDeg F P = 1 := Nat.dvd_one.1 (((a1 f hf).2 1).1 (by simpa using hf1))
      have fr : IsFrob F P f := by simpa [r1] using (a1 f hf).1
      obtain ⟨q1, q2, q3, -, q5, -⟩ := (B.frob E₀ hE0).1 P hP
      have r2 : resDeg E₀ P = 1 := Nat.dvd_one.1 (r1 ▸ ((q5 F hF hE.le).1))
      obtain ⟨w, v, hv⟩ := (hL.2.2.1 F).1 P hP
      obtain ⟨w₀, v₀, hv₀⟩ := (hL.2.2.1 E₀).1 P hP
      have e₀ : P.under (𝓞 E₀) = w₀.asIdeal := by rw [v₀.ov, hv₀]
      have hDec : DecompositionGroupAt P ≤ Gal E₀ := hD E₀ P hP w₀ e₀ a2 (by simp [q2, r2]) q1
      subst hv
      have sp : UnitarySimilitudeShimura.SplitE E₀ w := ((hL.2.1 F E₀ w v hE.iq hE.le).1 hDec)
      have := h w v oT sp f fr
      simp only [hfi, if_true]; exact this
    · simp only [hfi, if_false]
  intro g hg
  have := B.dense p ⊥ _ _ inferInstance (ext_cont hO hu) (ext_cont hO hu') key g (gal_bot' g)
  simp only [hg, if_true] at this
  exact this
end NilpotentOfCharpoly
end RegularReciprocity
end
end
section
open scoped NumberField Matrix Classical
open NumberField Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace NilpotentOfCharpoly
def CcP : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (w : Pl F), cP (cP w) = w
theorem mem_placesOver_of_conj_mem {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} {w : Pl F} (h : cP w ∈ UnitaryTraceFormula.ovP F p) : w ∈ UnitaryTraceFormula.ovP F p := by
  have h' : IsCMField.ringOfIntegersComplexConj F (p : 𝓞 F) ∈ w.asIdeal := h
  rwa [map_natCast] at h'
theorem charpoly_eq_of_attached_same_form (B : Basic) (hL : UnitaryTraceFormula.PlaceSplittingProperties) (hD : DecLe) {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
    (ι : Ql p ≃+* ℂ) {E₀ : Fld} (hE : UnitarySimilitudeShimura.Base F E₀) {N : ℕ} (r r' : Rep N (Ol p)) (hr : IsRep (Gal F) r)
    (hr' : IsRep (Gal F) r') (H : Pl F → Polynomial ℂ) (Z : Set (Pl F)) (hZ : Z.Finite)
    (h : ∀ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ Z → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P r (H w))
    (h' : ∀ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ Z → UnitarySimilitudeShimura.SplitE E₀ w → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P r' (H w)) :
    ∀ g ∈ Gal F, (gen r g).val.charpoly = (gen r' g).val.charpoly := by
  obtain ⟨T, -, -, hT⟩ := (hL.2.2.1 F).2.2.2.2 Z hZ
  intro g hg
  ext i
  refine eq_on_gal_of_eq_on_split_frobenius B hL hD hE (u := fun g => (gen r g).val.charpoly.coeff i) (u' := fun g => (gen r' g).val.charpoly.coeff i)
    (continuousOn_charpoly_coeff hr.2 i) (continuousOn_charpoly_coeff hr'.2 i) T (fun w v o sp φ hφ => ?_) g hg
  have hw := hT w v o
  have e := ((h w v hw).2 φ hφ).trans ((h' w v hw sp).2 φ hφ).symm
  exact congrArg (fun q => Polynomial.coeff q i) (Polynomial.map_injective _ ι.injective e)
end NilpotentOfCharpoly
end RegularReciprocity
end
end
section
open scoped NumberField Matrix Classical
open NumberField Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace NilpotentOfCharpoly
theorem iwahoriLocalGlobalSemisimple_core (B : Basic) (hL : UnitaryTraceFormula.PlaceSplittingProperties) (hD : DecLe) (hC : CcP) (h : WeightedShifting.IwahoriCuspGaloisRepresentation) : LocalGlobal₂.IwahoriLocalGlobalSemisimple := by
  intro F _ _ p _ ι E₀ N P wt S r hN hB hBs hS hov hwt hsph hrep hss hfrob w v α hwp hspl hiw hfix
  have hcw : cP w ≠ w := (hL.2.1 F E₀ w v hB.iq hB.le).2 hspl
  have mS' : ∀ x, x ∈ (S.erase w).erase (cP w) ↔ x ≠ cP w ∧ x ≠ w ∧ x ∈ S := fun x => by
    simp only [Finset.mem_erase]
  have hS2 : ∀ x ∈ (S.erase w).erase (cP w), cP x ≠ x ∧ cP x ∈ (S.erase w).erase (cP w) := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := (mS' x).1 hx
    refine ⟨(hS x h3).1, (mS' _).2 ⟨fun e => h2 ?_, fun e => h1 ?_, (hS x h3).2⟩⟩
    · rw [← hC F x, e, hC F w]
    · rw [← hC F x, e]
  have hov2 : UnitaryTraceFormula.ovP F p ⊆ ((S.erase w).erase (cP w) : Set (Pl F)) := fun x hx =>
    (mS' x).2 ⟨fun e => hwp (mem_placesOver_of_conj_mem (e ▸ hx)), fun e => hwp (e ▸ hx), hov hx⟩
  have hwS : w ∉ (S.erase w).erase (cP w) := fun hx => ((mS' w).1 hx).2.1 rfl
  have hsph2 : ∀ x ∉ UnitaryCusps.Face.sPlus ((S.erase w).erase (cP w)) w, (P.loc x).Sph := by
    intro x hx
    apply hsph
    intro hxS
    apply hx
    simp only [UnitaryCusps.Face.sPlus, Finset.mem_insert]
    by_cases a : x = w
    · exact Or.inl a
    by_cases b : x = cP w
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr ((mS' x).2 ⟨b, a, hxS⟩))
  obtain ⟨r', ⟨hr', hss', hat'⟩, hf', hu'⟩ :=
    h F p ι E₀ N P wt ((S.erase w).erase (cP w)) w α hN hB hBs hS2 hov2 hwS hcw hwp hspl hwt hsph2 hiw hfix
  have hZ : ({x | ¬ ∀ o : UnitarySimilitudeShimura.Over F x, UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F o.P r (UnitaryTraceFormula.NormalizedHeckePolynomial N x (AutomorphicTensorProduct.sat (P.loc x)))} ∪
      (UnitaryCusps.Face.sPlus ((S.erase w).erase (cP w)) w : Set (Pl F))).Finite :=
    (Filter.eventually_cofinite.1 hfrob).union (Finset.finite_toSet _)
  have ce := charpoly_eq_of_attached_same_form B hL hD ι hB r r' hrep hr' (fun x => UnitaryTraceFormula.NormalizedHeckePolynomial N x (AutomorphicTensorProduct.sat (P.loc x))) _ hZ
    (fun x o hx => by
      by_contra hn
      exact hx (Or.inl fun ha => hn (ha o)))
    (fun x o hx sp => hat' x o (fun m => hx (Or.inr m)) sp)
  refine ⟨fun φ hφ => ?_, fun s hs => ?_⟩
  · rw [ce _ (inv_mem hφ.1)]
    exact hf' v φ hφ
  · exact isNilpotent_sub_one_of_charpoly_eq (ce s hs.2) (hu' v s hs)
end NilpotentOfCharpoly
end RegularReciprocity
end
end
section
open scoped NumberField Classical Matrix
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace PolarisationSign
open CyclotomicIrreducibleReduction

theorem pol0Of (hS : LocalGlobal₂.ConjugateSelfDualPairingSymmetric) (K : W0.Calc) (hbr : W0.AutomorphyComparison) {k : Kind} (p : ℕ) [Fact p.Prime] {n : ℕ} {F1 : Fld}
    (ι : Ql p ≃+* ℂ) {μ : HTw p} {ρ : Rep p n} (hC1 : IsCMNumberField₂ F1) (hn : 0 < n) (hreg : RegGeom k F1 μ ρ) (hi : Irr F1 ρ)
    (hA : ∃ _ : NumberField F1, St.Aut F1 ι μ ρ)
    (hpair : ∀ c, IsComplexConjugationElement c → ∃ X : GL (Fin n) (Ql p),
      ∀ g ∈ Gal F1, (ρ g).valᵀ * X.val * (ρ (c * g * c)).val = (eps p g)⁻¹ ^ (n - 1) • X.val) : IsSymmetricPairingPolarised F1 ρ := by
  obtain ⟨inst1, hcm1⟩ := hC1
  obtain ⟨_, hA⟩ := hA
  have hN1 : Nice F1 := ⟨inst1, Or.inr hcm1⟩
  obtain ⟨π, w, hMt, hWt⟩ := (hbr p n F1 ι μ ρ (Or.inr hcm1) hn).2 hA
  have e : ∀ j : Qb →+* ℂ, j = ι.toRingHom.comp (ι.symm.toRingHom.comp j) := fun j => by ext x; simp
  have hAlg : World.Alg (W := W0) ({π} : W0.I F1) w := by
    intro j z hz
    rw [e j, hWt] at hz
    obtain ⟨m, -, rfl⟩ := Multiset.mem_map.mp hz
    exact ⟨m, rfl⟩
  have hReg : World.Reg (W := W0) ({π} : W0.I F1) := by
    intro j
    rw [e j, hWt]
    refine (hreg.reg _).1.map fun a b h => ?_
    have h2 : ((a : ℤ) : ℂ) = ((b : ℤ) : ℂ) := by linear_combination -h
    exact_mod_cast h2
  have hisTempered := (((K.a F1 hN1).1 {π}).2.2.2.2.2.1 w hAlg).1
  have hM := (K.m F1 hN1 p ι n {π} w ρ hreg.rep hreg.unr).2 hMt
  have hPolTr : PolTr F1 ι ((n : ℤ) - 1) (fun _ => 1) ρ := by
    intro c hc g hg
    obtain ⟨X, hX⟩ := hpair c hc
    rw [CyclotomicIrreducibleReduction.trc_conj_eq_mul_trc_inv hreg.rep hg X _ (hX g hg)]
    have hn1 : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
    simp [hn1, zpow_neg, zpow_natCast, inv_pow]
  have hSg : IsConstantSignCharacter F1 (fun _ => (1 : ℂˣ)) :=
    ⟨fun _ _ _ _ => (mul_one 1).symm, ⟨F1, CyclotomicIrreducibleReduction.finiteDimensional_field_of_nice hN1, le_rfl, fun _ _ => rfl⟩, fun _ _ _ _ => rfl⟩
  obtain ⟨hw, hPF⟩ := hM.2.2.2.2.2.2.2.2.2 ((n : ℤ) - 1) (fun _ => 1) hSg hn hisTempered hPolTr
  subst hw
  exact hS p F1 ι π n ρ ⟨inst1, hcm1⟩ (by simpa [World.rank] using hM.1) hAlg hReg hPF hreg.rep hreg.unr hi hMt

theorem sign_of (hS : LocalGlobal₂.ConjugateSelfDualPairingSymmetric) (k : Kind) (hL : St.FontaineMazurIrreducible k) (B : Basic) (H : Hodge) (K : W0.Calc) (hbr : W0.AutomorphyComparison)
    (hι : ∀ (p : ℕ) [Fact p.Prime], Nonempty (Ql p ≃+* ℂ)) : St.OddSign k := by
  intro p n _ F _ μ ρ χ0 hF hreg hirr hχ c hc X hX
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  have hN : Nice F := ⟨inferInstance, hF⟩
  obtain ⟨χ, hχm, hχc, hχr, hv1, hXT⟩ := exists_multiplier_of_pairing B.cm hN hn hreg.rep (fun c hc => (hχ c hc).1)
    (fun c c' hc hc' => (hχ c hc).2 c' hc') hc X hX
  obtain ⟨ν, hχ⟩ := multiplier_deRham_of_tensor_summand B H hN hreg (fun c hc => (hXT c hc).2)
  obtain ⟨F1, E, hC1, hfin1, hle, hirr1, hN1, hE, hEF⟩ := exists_ext_irreducible_imaginary_split B p hN hreg.rep hirr
  obtain ⟨ι⟩ := hι p
  have hG1 : Gal F1 ≤ Gal F := (B.gal.1 F F1).1.2 hle
  have hGP : GalP F1 ≤ GalP F := sup_le_sup_right hG1 _
  have hne : ∀ g, eps p g ≠ 0 := fun g => ((B.ab.2 p).2.2.2.1 g g).2
  have hem : ∀ g h, eps p (g * h) = eps p g * eps p h := fun g h => ((B.ab.2 p).2.2.2.1 g h).1
  let ε : AbsGaloisRat → (Ql p)ˣ := fun g => (Units.mk0 (eps p g) (hne g))⁻¹ ^ (n - 1)
  have hεm : ∀ x y, ε (x * y) = ε x * ε y := fun x y => by
    simp only [ε]; rw [← mul_pow, ← mul_inv]; congr 2; exact Units.ext (by simp [hem])
  let χi : AbsGaloisRat → (Ql p)ˣ := fun g => (χ g)⁻¹
  let χ' : AbsGaloisRat → (Ql p)ˣ := fun g => ε g * χi g
  have hεv : ∀ g, (ε g : Ql p) = eps p g ^ (-((n - 1 : ℕ) : ℤ)) := fun g => by
    simp [ε, zpow_neg, zpow_natCast, inv_pow]
  have hεg : Geo .pcr F1 (fun _ => {-(-((n - 1 : ℕ) : ℤ))}) (chRep ε) :=
    (H.twist p).2 F1 F1 _ ε hfin1 le_rfl (fun g _ h _ => hεm g h) (fun g _ => hεv g)
  have hχ1 : Geo .dR F1 ν (chRep χ) := H.res p 1 .dR F F1 ν _ hfin1 hle hχ
  have hχi : Geo .dR F1 (fun j => (ν j).map (- ·)) (chRep χi) := H.dual p 1 .dR F1 ν _ _ hfin1 (isDual_chRep_pointwise_inv _ χ) hχ1
  obtain ⟨ν', hχ'⟩ : ∃ ν', Geo .dR F1 ν' (chRep χ') := ⟨_, by
    rw [show χ' = fun g => ε g * χi g from rfl, chRep_mul_eq_twRep]
    exact (H.twist p).1 1 .dR F1 _ (fun _ => -(-((n - 1 : ℕ) : ℤ))) ε (chRep χi) hfin1 hεg hχi⟩
  have hmul' : ∀ a ∈ GalP F1, ∀ b ∈ GalP F1, χ' (a * b) = χ' a * χ' b := fun x hx y hy => by
    simp only [χ', χi]; rw [hεm, hχm x (hGP hx) y (hGP hy), mul_inv]; ac_rfl
  have hcc' : ∀ c c', IsComplexConjugationElement c → IsComplexConjugationElement c' → χ' c = χ' c' := fun c c' hc hc' => by
    have hec : Units.mk0 (eps p c) (hne c) = Units.mk0 (eps p c') (hne c') :=
      Units.ext (by simp [B.cm.2.2.2.1 p c hc, B.cm.2.2.2.1 p c' hc'])
    simp only [χ', χi, ε, hec, hχc c c' hc hc']
  obtain ⟨θ, b, hθ, hθc⟩ := H.thP p F1 E ν' χ' hC1 hE hEF hmul' hcc' hχ'
  have hg1 : Geo k F1 μ ρ := H.res p n k F F1 μ ρ hfin1 hle (regGeom_iff.1 hreg).1
  let μ' : HTw p := fun j => (μ j).map (· + b j)
  have hreg' : RegGeom k F1 μ' (twRep θ ρ) := regGeom_iff.2 ⟨(H.twist p).1 n k F1 μ b θ ρ hfin1 hθ hg1,
    fun j => (hreg.reg j).1.map (add_left_injective (b j))⟩
  have hirr' : Irr F1 (twRep θ ρ) := ((B.ops p n F1 ρ hfin1 hg1.rep).2.2.1 θ hθ.rep).2.2.2.1 hirr1
  have hpair : ∀ c, IsComplexConjugationElement c → ∃ X : GL (Fin n) (Ql p), ∀ g ∈ Gal F1,
      (twRep θ ρ g).valᵀ * X.val * (twRep θ ρ (c * g * c)).val = (eps p g)⁻¹ ^ (n - 1) • X.val := by
    intro c hc
    obtain ⟨X, hXg⟩ := (hXT c hc).1
    refine ⟨X, fun g hg => ?_⟩
    rw [tw_val, tw_val, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, hXg g (hG1 hg),
      smul_smul, smul_smul]
    congr 1
    have h := congrArg (fun u : (Ql p)ˣ => (u : Ql p)) (hθc c hc g hg)
    simp only [χ', χi, ε, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0] at h
    rw [h, mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), mul_one]
  have hA : ∃ _ : NumberField F1, St.Aut F1 ι μ' (twRep θ ρ) := by
    obtain ⟨inst1, hcm1⟩ := hC1
    exact ⟨inst1, hL p n F1 ι μ' (twRep θ ρ) (Or.inr hcm1) hn hreg' hirr'⟩
  have hP0 := pol0Of hS K hbr p ι hC1 hn hreg' hirr' hA hpair
  have hθrel : ∀ g ∈ Gal F1, (θ g : Ql p) * θ (c * g * c) * χ0 g = (eps p g)⁻¹ ^ (n - 1) := by
    intro g hg
    have h := congrArg (fun u : (Ql p)ˣ => (u : Ql p)) (hθc c hc g hg)
    simp only [χ', χi, ε, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0] at h
    rw [h, ← hv1 g (hG1 hg), mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), mul_one]
  exact sign_final hn hG1 hirr1 (SchurPolarization.cc_conj B.cm hN1 hc) (SchurPolarization.cc_sq B.cm hc) hc X hX hP0 hθrel

end PolarisationSign
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace DeterminantSign
open AutomorphicRepresentationsGL

theorem recF : InverseFrobeniusUniformiser := by
  intro k _ P hP f hf
  have : P.IsMaximal := hP
  haveI : Fact AutomorphicRepresentationsGL.WeilGroupTheorems := ⟨LocalCoefficients.wlf⟩
  have hw : f⁻¹ ∈ (AutomorphicRepresentationsGL.ptk k P hP).W := inv_mem (WeilDeligneTheory.mem_weilGroup_of_isFrob hf)
  obtain ⟨m, u, hu, hr⟩ := SymplecticTransfer.exists_unif_zpow (WeilDeligneTheory.weilReciprocityMap (AutomorphicRepresentationsGL.ptk k P hP) ⟨f⁻¹, hw⟩)
  refine ⟨hw, u, hu, ?_⟩
  have hn := LocalCoefficients.PrincipalSeriesSegments.norm_rec (x := AutomorphicRepresentationsGL.ptk k P hP) ⟨f⁻¹, hw⟩
  have hq := (WeilDeligneTheory.weil.phi (AutomorphicRepresentationsGL.ptk k P hP)).2.2.2
  have h1 : (1 : ℝ) < (AutomorphicRepresentationsGL.ptk k P hP).q := by exact_mod_cast (WeilDeligneTheory.weil.phi (AutomorphicRepresentationsGL.ptk k P hP)).2.2.1
  have hd : WeilDeligneTheory.deg k P f⁻¹ = -1 := by rw [WeilDeligneTheory.deg_inv (WeilDeligneTheory.mem_weilGroup_of_isFrob hf), WeilDeligneTheory.deg_frob hf]
  change _ = _ ^ WeilDeligneTheory.deg k P f⁻¹ at hn
  have hqv : SymplecticTransfer.qv (AutomorphicRepresentationsGL.ptk k P hP).v = ((AutomorphicRepresentationsGL.ptk k P hP).q : ℝ) := by
    rw [SymplecticTransfer.residueCard_eq_card_quotient₂, hq, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [hd, hr, Units.val_mul, norm_mul, hu, mul_one, SymplecticTransfer.norm_unif_zpow, hqv] at hn
  have hm : -m = -1 := zpow_right_injective₀ (by linarith) h1.ne' hn
  rw [hr, show m = 1 by omega, zpow_one]

open AutomorphicComparison (Rp GLv) in
open Matrix in
theorem ccSat : CcSat := by
  intro K _ n π ω v hω hs
  obtain ⟨-, -, hS, hM⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
  obtain ⟨α, hα⟩ := hS.1 hs
  have hc : IsLocalCentralCharacter (π.loc v) (ω.loc v) := (LocalHarmonicAnalysis.locAll.1 K n π v).2.2.2.2.2.1 ω hω
  obtain ⟨y, y0, hy⟩ := hs
  have hu : ∀ u : (AdelicSymplecticBasics.Fv K v)ˣ, ‖u.val‖ = 1 → ω.loc v u = 1 := fun u h => Units.ext (smul_left_injective ℂ y0 (by
    have := hy _ (TotallyRealModularity.CentralCharacterSatake.sc_k v u h)
    rw [hc u] at this
    simpa using this))
  refine ⟨?_, hu⟩
  obtain ⟨hK, -, -, hH⟩ := RamanujanSelberg.hkL K n v
  have hy' : ∀ k ∈ RamanujanSelberg.KO v n, (π.loc v).π k y = y := fun k hk => hy k (hK ▸ hk)
  have key := (hH (SymplecticTransfer.unif v) UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif n le_rfl).2 (π.loc v) α y hα hy'
  rw [TotallyRealModularity.CentralCharacterSatake.dia_eq_scalar] at key
  set T : GLv (Fin n) v := GeneralLinearGroup.scalar (Fin n) (SymplecticTransfer.unif v) with hT
  have orb : MulAction.orbit (RamanujanSelberg.KO v n) ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = {((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n)} := by
    ext h
    simp only [Set.mem_singleton_iff, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨k, rfl⟩
      show ((k.1 * T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = _
      rw [show k.1 * T = T * k.1 from TotallyRealModularity.CentralCharacterSatake.sc_comm _ _]
      exact QuotientGroup.eq.2 (by rw [show (T * k.1)⁻¹ * T = k.1⁻¹ by group]; exact (RamanujanSelberg.KO v n).inv_mem k.2)
    · rintro rfl; exact ⟨1, one_smul _ _⟩
  rw [orb, finsum_mem_singleton] at key
  have hm := (RamanujanSelberg.KO v n).inv_mem (QuotientGroup.eq.1 (QuotientGroup.out_eq' ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n)))
  generalize hO : Quotient.out ((T : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n) = O at key hm
  have e1 : O = T * (O⁻¹ * T)⁻¹ := by group
  rw [e1, map_mul, Module.End.mul_apply, hy' _ hm, hc (SymplecticTransfer.unif v)] at key
  rw [TotallyRealModularity.CentralCharacterSatake.esymm_card_eq_prod₂] at key
  have e2 : (ω.loc v (SymplecticTransfer.unif v) : ℂ) = (ms α).prod := smul_left_injective ℂ y0 (by simpa using key)
  rw [e2, ← hM α hα]
  rfl

theorem rankTwoDeterminantInput_holds : RankTwoDeterminantInput W0 :=
  detW0 w0Laws LocalCoefficients.locInf CyclicBaseChange.Top.pInf (fun l _ k _ χ a h ι => LocalCoefficients.rChar χ a h ι)
    (fun k _ χ a h1 h2 => LocalCoefficients.Gal.alg_of_loc h1 h2) (fun n H _ V j φ om hV h t => LocalCoefficients.Det.parR_pos om hV h t)
    (satakeProductCentralCharacter_of w0Laws ccSat recF)

end DeterminantSign

namespace LocalGlobal₂
theorem twoOf : TwoOf :=
  DeterminantSign.twoOf_of basic (fun l _ => CellEstimates.HeckeCongruences.exists_iota l) (DeterminantSign.autDet_of basic w0Laws w0Calc DeterminantSign.rankTwoDeterminantInput_holds)
end LocalGlobal₂
end RegularReciprocity
end
end
section
open scoped NumberField
open DworkFamily.St NumberField
noncomputable section
namespace RegularReciprocity.LocalGlobal₂
open RegularReciprocity.St

theorem signOf : SignOf := fun hS k hL =>
  PolarisationSign.sign_of hS k hL RegularReciprocity.basic RegularReciprocity.hodge RegularReciprocity.w0Calc (RegularReciprocity.World.brAut W0 RegularReciprocity.basic RegularReciprocity.hodge RegularReciprocity.w0Laws RegularReciprocity.w0Calc)
    (fun p _ => CellEstimates.HeckeCongruences.exists_iota p)

def OddCases (k : St.Kind) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (μ : (Qb →+* Ql p) → Multiset ℤ)
  (ρ : Rep p n), IsTotallyRealOrCM F → RegGeom k F μ ρ → Irr F ρ → PolAny F ρ →
  (Odd n ∨ (n = 2 ∧ IsTotallyReal F) ∨ Module.finrank ℚ F = 1 ∨ (IsCMField F ∧ Module.finrank ℚ F = 2)) → Pol F ρ

theorem oddCases (k : St.Kind) (s : St.OddSign k) (t : St.OddTwo k) : OddCases k :=
  fun p n _ F _ μ ρ hF hg hi hpa hc => PolarisationSign.odd_cases RegularReciprocity.basic k s t p n F μ ρ hF hg hi hpa hc

end RegularReciprocity.LocalGlobal₂

end
end
section
open scoped NumberField
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St

namespace World

theorem redCris2 (W : World) (B : Basic) (H : Hodge) (L : W.Laws) (K : W.Calc) (R : W.Red) (Q : W.QuadBC) :
    W.RedCris2 := RegularReciprocity.CrystallineReduction.redCris2 B L K w0Skel.uniq.1 Q

end World
end RegularReciprocity

end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace NilpotentOfCharpoly
theorem decLe : DecLe := fun E _ P hP w e hI hq hgt => dec_le hP w e hI hq hgt
theorem ccP : CcP := fun F _ _ w => UnitaryLift.conjPlace_conjPlace₆ w
end NilpotentOfCharpoly
theorem LocalGlobal₂.iwahoriLocalGlobalSemisimple_of (h : WeightedShifting.IwahoriCuspGaloisRepresentation) : LocalGlobal₂.IwahoriLocalGlobalSemisimple := NilpotentOfCharpoly.iwahoriLocalGlobalSemisimple_core basic UnitaryTraceFormula.pLC NilpotentOfCharpoly.decLe NilpotentOfCharpoly.ccP h
end RegularReciprocity
end
end
section
namespace RegularReciprocity.AutomorphicGaloisRepresentations

theorem oG : SignApproximation.AttachedIrreducibleRep := oddGaloisRep_of w0Laws

end RegularReciprocity.AutomorphicGaloisRepresentations
end
