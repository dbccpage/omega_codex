import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Gln.Functoriality.SmallRank.Statements.CMFields.QuadraticSteps
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StrongArtin
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
section
open scoped NumberField Classical Pointwise
open NumberField Filter
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace TensorDualLaws
open DworkFamily.St (Fld Zb Qb AbsGaloisRat Off)
open World
def AdmissibleOfTotallyRealOrCM : Prop := ∀ (k : Fld) [NumberField k], TotallyRealFunctoriality.IsTotallyRealOrCM₂ k → SolubleTowers.Adm k
theorem tow (k : Fld) [NumberField k] (h : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k) : SolubleTowers.Tow k ∨ SolubleTowers.IsTowerOverCMField k :=
  h.elim (fun h => .inl ⟨k, inferInstance, 0, h, .refl 0 k⟩) (fun h => .inr ⟨k, inferInstance, 0, h, .refl 0 k⟩)
def dualObject {k : Fld} [NumberField k] (π : W0.C k) : W0.C k := ofF (AutomorphicTensorProduct.cf (toF π).f.dual (toF π).2) (toF_unitary π).dual
open DworkFamily.St (Qb)
theorem tensorProductExists_of_TPu (I : AutomorphicTensorProduct.In) (tp : SolubleTowers.TPu) : W0.TensorProductExists := by
  rintro k ⟨_, hc⟩ A B t
  obtain ⟨T, u, w⟩ := tp k (tow k hc) (toI A) (toI B) (toI_unitary A) (toI_unitary B) ((tempered_iff_temperedAE_toI I A).1 t)
  obtain ⟨T', rfl⟩ := exists_toI_eq_of_unitary T u
  exact ⟨T', (isTen_iff _ _ _).2 w⟩
theorem tensorInfinityType_of_admissible (it : SolubleTowers.InfCharTensorAdmissible) (ad : AdmissibleOfTotallyRealOrCM) : W0.TensorInfinityType := by
  rintro k ⟨_, hc⟩ A B T e j
  have := it k (toI A) (toI B) (toI T) (ad k hc) (toI_unitary A) (toI_unitary B) (toI_unitary T) ((isTen_iff _ _ _).1 e)
    (j.comp (algebraMap k Qb))
  rw [infinityType_eq_bind_toI, infinityType_eq_bind_toI, infinityType_eq_bind_toI]
  exact this
theorem w0_du' (I : AutomorphicTensorProduct.In) (E : BaseChangeAndInduction.LocalExponentBounds) (W : AutomorphicRepresentationsGL.T.WtOps) : W0.LDu := by
  rintro k ⟨_, -⟩ π
  have hn := (toF π).2
  have u := toF_unitary π
  refine ⟨dualObject π, rfl, fun P hP => ⟨?_, fun s => ?_⟩, fun j => ?_⟩
  · rw [sph_iff _ P hP, sph_iff π P hP]
    constructor
    · intro s
      have := (AutomorphicTensorProduct.sat_dual I.glob E hn u.dual s).1
      rwa [AutomorphicRepresentationsGL.Cusp.dual_dual] at this
    · intro s
      exact (AutomorphicTensorProduct.sat_dual I.glob E hn u s).1
  · rw [sat_eq _ P hP, sat_eq π P hP]
    exact (AutomorphicTensorProduct.sat_dual I.glob E hn u ((sph_iff π P hP).1 s)).2
  · rw [inf_eq, inf_eq]
    show (toF π).f.dual.inf _ = _
    have W1 := W k (toF π).rk (toF π).f.dual
    have W2 := W k (toF π).rk (toF π).f
    rw [((W1).1 (j.comp (algebraMap k Qb))).1, ((W2).1 (j.comp (algebraMap k Qb))).1,
      ((W2).1 (j.comp (algebraMap k Qb))).2.2.1]
    simp only [AutomorphicRepresentationsGL.pz, Multiset.map_map, Function.comp]
    exact Multiset.map_congr rfl fun _ _ => by push_cast; ring
end TensorDualLaws
end RegularReciprocity
end
end
section
open scoped NumberField Classical Pointwise
open NumberField
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace ExactBaseChange
open DworkFamily.St (Fld Zb Qb Gal Ine)
open World TensorDualLaws

def InductionDictionary : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) (B : W0.I K) (A : W0.I k),
  World.IsAutomorphicInduction B A → AutomorphicTensorProduct.IsWeakAutomorphicInduction h (toI B) (toI A)
def UnramifiedOfInertiaLe : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k),
  (∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = v.asIdeal → Ine P ⊓ Gal k ≤ Gal k') → AutomorphicTensorProduct.UnrIn h v
def PrimesOverConjugate : Prop := ∀ (k : Fld) (P Q : Ideal Zb), P.IsMaximal → Q.IsMaximal → P.under (𝓞 k) = Q.under (𝓞 k) →
  ∃ g ∈ Gal k, Q = g • P

theorem aix (D : InductionDictionary) (W : SolubleTowers.WXa) (uo : UnramifiedOfInertiaLe) (tp : PrimesOverConjugate) : W0.InductionExactSpherical := by
  intro k K hk hK hkK B A hai P hP H
  obtain ⟨i1, -⟩ := hk
  obtain ⟨i2, -⟩ := hK
  refine (spherical_iff_spherical_toI A P hP).2 (W k K hkK (toI B) (toI A) (pl k P hP) (toI_unitary B) (toI_unitary A) (D k K hkK B A hai) ?_ ?_).1
  · refine uo k K hkK _ fun Q hQ e => ?_
    obtain ⟨g, hg, rfl⟩ := tp k P Q hP hQ (by rw [e, place_asIdeal_eq_under])
    exact (H g hg).1
  · intro w e
    obtain ⟨Q, hQ, eQ⟩ := WeilDeligneTheory.exists_over K w
    have hw : w = pl K Q hQ := IsDedekindDomain.HeightOneSpectrum.ext (by rw [place_asIdeal_eq_under, eQ])
    subst hw
    rw [under_place_eq_place hkK Q hQ] at e
    have e' : P.under (𝓞 k) = Q.under (𝓞 k) := by rw [← place_asIdeal_eq_under P hP, ← place_asIdeal_eq_under Q hQ, e]
    obtain ⟨g, hg, rfl⟩ := tp k P Q hP hQ e'
    exact (spherical_iff_spherical_toI B (g • P) hQ).1 (H g hg).2

end ExactBaseChange
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace ExactBaseChange
open DworkFamily.St (Fld Zb Qb)
open World TensorDualLaws

def TensorProductDictionary : Prop := ∀ (k : Fld) [NumberField k] (A B T : W0.I k), World.IsSatakeTensor₂ A B T → AutomorphicTensorProduct.IsWeakTensorProduct₂ (toI A) (toI B) (toI T)
def DTm : Prop := ∀ (k : Fld) [NumberField k] (A : W0.I k), World.IsTemperedAlmostEverywhere₂ A → CMBaseChange.IsTemperedAlmostEverywhere₃ (toI A)
def TotallyRealOrCMAdmissible : Prop := ∀ (k : Fld) [NumberField k], TotallyRealFunctoriality.IsTotallyRealOrCM₂ k → SolubleTowers.Adm k

theorem tensorExactSpherical_of_dictionaries (D : TensorProductDictionary) (Dm : DTm) (ad : TotallyRealOrCMAdmissible) (tp : SolubleTowers.TemperedAtSphericalPlaces₂) (wt : SolubleTowers.WXt) : W0.TensorExactSpherical := by
  intro k hk A B T tA hT P hP sA sB
  obtain ⟨i1, c1⟩ := hk
  have sA' := (spherical_iff_spherical_toI A P hP).1 sA
  have sB' := (spherical_iff_spherical_toI B P hP).1 sB
  have tp' := tp k (toI A) (ad k c1) (toI_unitary A) (Dm k A tA) _ sA'
  obtain ⟨s, e⟩ := wt k (toI A) (toI B) (toI T) (pl k P hP) (toI_unitary A) (toI_unitary B) (toI_unitary T) (D k A B T hT) tp' sB'
  refine ⟨(spherical_iff_spherical_toI T P hP).2 s, ?_⟩
  rw [satake_eq_satake_toI T P hP, satake_eq_satake_toI A P hP, satake_eq_satake_toI B P hP, e]
  rfl

end ExactBaseChange
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RegularReciprocity
namespace PrimeDegreeCyclicDescent
open DworkFamily.St (Fld Zb Qb AbsGaloisRat)
open World TensorDualLaws
def BaseFieldAdmissible : Prop := ∀ (k : Fld) [NumberField k], TotallyRealFunctoriality.IsTotallyRealOrCM₂ k → SolubleTowers.Adm k
section fin
variable {k : Fld} [NumberField k]
def chr (η : AbsGaloisRat → ℂˣ) (hm : ∀ a ∈ CharactersWithLocalConditions.Gal k, ∀ b ∈ CharactersWithLocalConditions.Gal k, η (a * b) = η a * η b) : CharactersWithLocalConditions.Gal k →* ℂˣ where
  toFun g := η g
  map_one' := by
    have := hm 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  map_mul' a b := hm a a.2 b b.2
def characterMatrixRep₂ (χ : CharactersWithLocalConditions.Gal k →* ℂˣ) : CharactersWithLocalConditions.Gal k →* WeilDeligneTheory.Mat 1 ℂ :=
  ((Matrix.scalar (Fin 1) : ℂ →+* WeilDeligneTheory.Mat 1 ℂ).toMonoidHom.comp (Units.coeHom ℂ)).comp χ
theorem trace_characterMatrixRep (χ : CharactersWithLocalConditions.Gal k →* ℂˣ) (g : CharactersWithLocalConditions.Gal k) : (characterMatrixRep₂ χ g).trace = χ g := by
  simp [characterMatrixRep₂]
end fin
section fin2
variable {k : Fld} [NumberField k]
def th (χ : CharactersWithLocalConditions.Gal k →* ℂˣ) : CharactersWithLocalConditions.G → ℂ := WeilDeligneTheory.ch (characterMatrixRep₂ χ)
theorem th_of (χ : CharactersWithLocalConditions.Gal k →* ℂˣ) {g : CharactersWithLocalConditions.G} (hg : g ∈ CharactersWithLocalConditions.Gal k) : th χ g = χ ⟨g, hg⟩ := by
  rw [th, WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos hg, trace_characterMatrixRep]
theorem finiteChar_th (χ : CharactersWithLocalConditions.Gal k →* ℂˣ) (fl : SolubleTowers.HasFiniteLevel₅ χ) : SolubleTowers.Chf k (th χ) := by
  obtain ⟨N, fN, hN⟩ := fl
  exact ⟨1, characterMatrixRep₂ χ, ⟨N, fN, fun g hg => by simp [characterMatrixRep₂, hN g hg]⟩, fun g => by rw [th_of χ g.2]; exact (trace_characterMatrixRep χ g).symm⟩
theorem solvable_characterMatrixRep (χ : CharactersWithLocalConditions.Gal k →* ℂˣ) : SolubleTowers.Sol (characterMatrixRep₂ χ) := by
  refine isSolvable_of_comm fun x y => ?_
  induction x using QuotientGroup.induction_on with
  | H a =>
  induction y using QuotientGroup.induction_on with
  | H b =>
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, MonoidHom.mem_ker]
  have e : χ ((a * b)⁻¹ * (b * a)) = 1 := by
    simp only [map_mul, map_inv]; rw [mul_comm (χ a)]; exact inv_mul_cancel _
  have h1 : characterMatrixRep₂ χ ((a * b)⁻¹ * (b * a)) = Matrix.scalar (Fin 1) ((χ ((a * b)⁻¹ * (b * a)) : ℂˣ) : ℂ) := rfl
  rw [h1, e]; simp
theorem FL_rep1_of_FL (χ : CharactersWithLocalConditions.Gal k →* ℂˣ) (fl : SolubleTowers.HasFiniteLevel₅ χ) : SolubleTowers.HasFiniteLevel₅ (characterMatrixRep₂ χ) := by
  obtain ⟨N, fN, hN⟩ := fl
  exact ⟨N, fN, fun g hg => by simp [characterMatrixRep₂, hN g hg]⟩
theorem mt0 : SolubleTowers.MatchesAlmostEverywhere₂ (0 : AutomorphicTensorProduct.Isob k) 0 :=
  ⟨fun _ h => absurd h (Multiset.notMem_zero _), ∅, fun P hP _ g _ => by simp [SolubleTowers.MatchesSatakeAt, AutomorphicTensorProduct.satI]⟩
theorem fin_core (hArt : SolubleTowers.ArtinReciprocityForCharacters) (hA : SolubleTowers.MtA) (hU : SolubleTowers.ExU) (h0 : SolubleTowers.ArtinInfinityTypeOfMatching) (ad : SolubleTowers.Adm k)
    (χ : CharactersWithLocalConditions.Gal k →* ℂˣ) (fl : SolubleTowers.HasFiniteLevel₅ χ) : ∃ c : AutomorphicTensorProduct.CF k, c.f.Unitary ∧ c.rk = 1 ∧
      (∀ φ, c.f.inf φ = {0}) ∧ ∀ P (hP : P.IsMaximal), (∀ g : CharactersWithLocalConditions.Gal k, (g : CharactersWithLocalConditions.G) ∈ CharactersWithLocalConditions.Ine P → χ g = 1) →
        (c.f.loc (pl k P hP)).Sph ∧ ∀ f (hf : CharactersWithLocalConditions.IsFrob k P f), AutomorphicTensorProduct.sat (c.f.loc (pl k P hP)) = {(χ ⟨f⁻¹, inv_mem hf.1⟩ : ℂ)} := by
  obtain ⟨η, a, fo⟩ := (hArt k).1 χ fl
  have H := hA k 0 0 0 0 mt0
  have m1 := (H.2.2.2.2.2.2.2.2.1 χ η fl a).2.1
  have mt : SolubleTowers.MatchesAlmostEverywhere₂ (CMBaseChange.heckeCharIsobaric η) (th χ) :=
    (hA k (CMBaseChange.heckeCharIsobaric η) 0 _ (th χ) m1).1 fun g hg => by rw [th_of χ hg, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos hg]
  have e1 : CMBaseChange.heckeCharIsobaric η = {AutomorphicTensorProduct.cf (AutomorphicRepresentationsGL.Hecke.cusp η) one_pos} := rfl
  refine ⟨AutomorphicTensorProduct.cf (AutomorphicRepresentationsGL.Hecke.cusp η) one_pos, mt.1 _ (by rw [e1]; exact Multiset.mem_singleton_self _), rfl, ?_, ?_⟩
  · intro φ
    have := h0 k 1 (characterMatrixRep₂ χ) _ (FL_rep1_of_FL χ fl) mt (Or.inl ⟨ad, solvable_characterMatrixRep χ⟩) φ
    rw [e1, BaseChangeAndInduction.isobaricInfinitesimalCharacter, Multiset.singleton_bind] at this
    exact this
  · intro P hP hI
    have t1 : th χ 1 = 1 := by
      rw [th_of χ (one_mem _)]; show ((χ 1 : ℂˣ) : ℂ) = 1; simp
    obtain ⟨tp, mat⟩ := hU k _ (th χ) P hP (finiteChar_th χ fl) mt fun g hg => by
      rw [t1, th_of χ hg.2, hI ⟨g, hg.2⟩ hg.1]; rfl
    rw [e1] at tp mat
    haveI := hP
    have hs : AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf (AutomorphicRepresentationsGL.Hecke.cusp η) one_pos} (PolarisedDeformation.pt k P hP).v =
        AutomorphicTensorProduct.sat ((AutomorphicTensorProduct.cf (AutomorphicRepresentationsGL.Hecke.cusp η) one_pos).f.loc (pl k P hP)) := by
      simp only [AutomorphicTensorProduct.satI, Multiset.singleton_bind]
    refine ⟨tp.1 _ (Multiset.mem_singleton_self _), fun f hf => ?_⟩
    have m0 := mat 1 (one_mem _)
    rw [t1, WeilDeligneTheory.deg_eq_zero_of_mem_localInertiaGroup (one_mem _), hs] at m0
    have c1 : Multiset.card (AutomorphicTensorProduct.sat ((AutomorphicTensorProduct.cf (AutomorphicRepresentationsGL.Hecke.cusp η) one_pos).f.loc (pl k P hP))) = 1 := by
      simp at m0; exact_mod_cast m0.symm
    obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 c1
    have mf := mat f⁻¹ (inv_mem (WeilDeligneTheory.mem_weilGroup_of_isFrob hf))
    rw [WeilDeligneTheory.deg_inv (WeilDeligneTheory.mem_weilGroup_of_isFrob hf), WeilDeligneTheory.deg_frob hf, th_of χ (inv_mem hf.1), hs, hz] at mf
    rw [hz]; simp at mf; rw [mf]
end fin2
theorem locallyFinite₂ (hArt : SolubleTowers.ArtinReciprocityForCharacters) (hA : SolubleTowers.MtA) (hU : SolubleTowers.ExU) (h0 : SolubleTowers.ArtinInfinityTypeOfMatching) (ad : BaseFieldAdmissible) : W0.ClassFieldCharactersLaw := by
  intro k hk η N fN kN hm hN
  obtain ⟨inst, htr⟩ := hk
  have fl : SolubleTowers.HasFiniteLevel₅ (chr η hm) := ⟨N, fN, fun g hg => hN g hg⟩
  obtain ⟨c, u, r1, hinf, hloc⟩ := fin_core hArt hA hU h0 (ad k (nice_iff.1 ⟨inst, htr⟩)) (chr η hm) fl
  refine ⟨ofF c u, r1, fun j => ?_, fun P hP hI => ?_⟩
  · rw [inf_eq, toF_ofF]; exact hinf _
  · obtain ⟨s, f⟩ := hloc P hP (fun g hg => hI g ⟨hg, g.2⟩)
    refine ⟨(sph_iff _ P hP).2 s, fun f' hf => ?_⟩
    rw [sat_eq _ P hP, toF_ofF]; exact f f' hf
end PrimeDegreeCyclicDescent
end RegularReciprocity
end
end
