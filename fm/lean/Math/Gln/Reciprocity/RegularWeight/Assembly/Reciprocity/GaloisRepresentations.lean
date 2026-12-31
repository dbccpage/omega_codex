import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.CompositeIrreducibility
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.InertTraceZeroPlace
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowerInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SolubleTower
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.PrescribedCompletion
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.CuspidalAlongTowers
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.WeilCharacterTransfer
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.TotallyRealCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Comparison.BergerTheorem
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.Uniqueness
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.ConjugateSums
section
open scoped NumberField Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace GaloisRepExistenceCore
def SphAe : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ) (π : Cusp k (Fin n)), ∀ᶠ u in cofinite, (π.loc u).Sph

theorem galCore_of' (hs : SphAe) (h : WeightedShifting.GaloisOfCuspForm) : GalCore := by
  refine ⟨fun N => 2 * N - 1, ?_⟩
  intro k _ _ p _ ι E₀ N P hN hB hRA hSI
  obtain ⟨wt, hwt⟩ := hRA
  have cc : ∀ w : Pl k, cP (cP w) = w := fun w => AutomorphyLiftingStatement.cPl_cPl w
  have inj : Function.Injective (fun w : Pl k => cP w) := Function.LeftInverse.injective cc
  let Bad : Set (Pl k) := {w | ¬ ((P.loc w).Sph ∧ (P.loc (cP w)).Sph)}
  have f1 : {w : Pl k | ¬ (P.loc w).Sph}.Finite := eventually_cofinite.1 (hs k N P)
  have fB : Bad.Finite := by
    refine (f1.union (f1.preimage inj.injOn)).subset ?_
    intro w hw
    by_cases a : (P.loc w).Sph
    · exact .inr (fun b => hw ⟨a, b⟩)
    · exact .inl a
  have fS : (UnitaryTraceFormula.ovP k p ∪ Bad).Finite := (UnitarySimilitudeShimura.E.finite_over p Fact.out).union fB
  let S : Finset (Pl k) := fS.toFinset
  have eS : (S : Set (Pl k)) = UnitaryTraceFormula.ovP k p ∪ Bad := fS.coe_toFinset
  have mS : ∀ w, w ∈ S ↔ w ∈ UnitaryTraceFormula.ovP k p ∨ w ∈ Bad := fun w => by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_union]
  obtain ⟨hB1, hb, hpc⟩ := hB
  have hb' : UnitaryTraceFormula.IsLargeCMField k (2 * N) := by
    have e : (fun N => 2 * N - 1) N + 1 = 2 * N := by simp only; omega
    rwa [e] at hb
  have conj : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S := by
    intro w hw
    rcases (mS w).1 hw with o | b
    · exact ⟨hpc w o, (mS _).2 (.inl ((UnitarySimilitudeShimura.E.nat_mem_cPl w p).2 o))⟩
    · refine ⟨fun e => b ⟨hSI w e, by rw [e]; exact hSI w e⟩, (mS _).2 (.inr ?_)⟩
      intro ⟨x, y⟩
      exact b ⟨by rw [cc] at y; exact y, x⟩
  have ov : UnitaryTraceFormula.ovP k p ⊆ (S : Set (Pl k)) := by rw [eS]; exact Set.subset_union_left
  have off : ∀ w ∉ S, (P.loc w).Sph := fun w hw => by
    by_contra q
    exact hw ((mS w).2 (.inr fun ⟨x, _⟩ => q x))
  obtain ⟨r, hr⟩ := h k p ι E₀ N P wt S hN hB1 hb' conj ov hwt off
  exact ⟨r, by rw [← eS]; exact hr⟩

end GaloisRepExistenceCore
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField Filter
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace GaloisRepExistenceCore
open DworkFamily.St (Fld Zb Qb)
def CMFieldKillingRamification : Prop := ∀ (k : Fld) [NumberField k], Nice k → ∀ (ψ : AutomorphicRepresentationsGL.Hecke k) (q : ℕ), q.Prime →
  ∃ (L : Fld) (_ : NumberField L) (h : k ≤ L), IsCMField L ∧ ∀ (P : Ideal Zb) (hP : P.IsMaximal), (q : Zb) ∈ P →
    LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h ψ).loc (TensorDualLaws.pl L P hP))
def KeyNm : Prop := ∀ (k M : Fld) [NumberField k] [NumberField M] (h : k ≤ M) (ψ : AutomorphicRepresentationsGL.Hecke k) (w : AutomorphicTensorProduct.Pl M),
  (ψ.cusp.loc (AutomorphicTensorProduct.und h w)).Sph → ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h ψ).cusp.loc w).Sph ∧
    AutomorphicTensorProduct.sat ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h ψ).cusp.loc w) = (AutomorphicTensorProduct.sat (ψ.cusp.loc (AutomorphicTensorProduct.und h w))).map (· ^ AutomorphicTensorProduct.fd h w)
def ExH : Prop := ∀ (k : Fld) [NumberField k] (f : AutomorphicRepresentationsGL.Cusp k (Fin 1)), ∃ ψ : AutomorphicRepresentationsGL.Hecke k, f = ψ.cusp
def NormCharacterUnitary : Prop := ∀ (k M : Fld) [NumberField k] [NumberField M] (h : k ≤ M) (ψ : AutomorphicRepresentationsGL.Hecke k), ψ.cusp.Unitary →
  (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h ψ).cusp.Unitary
def OneSph : Prop := ∀ (k : Fld) [NumberField k] (ψ : AutomorphicRepresentationsGL.Hecke k) (v : AutomorphicTensorProduct.Pl k), (ψ.cusp.loc v).Sph ↔ LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (ψ.loc v)
def CofiniteUnderPlaces : Prop := ∀ (k M : Fld) [NumberField k] [NumberField M] (h : k ≤ M) (Q : AutomorphicTensorProduct.Pl k → Prop),
  (∀ᶠ v in cofinite, Q v) → ∀ᶠ w : AutomorphicTensorProduct.Pl M in cofinite, Q (AutomorphicTensorProduct.und h w)

theorem char_becomes_spherical_of_laws (B : Basic) (hK : CMFieldKillingRamification) (hKey : KeyNm) (hS : SphAe) (hE : ExH) (hU : NormCharacterUnitary) (hO : OneSph)
    (hV : CofiniteUnderPlaces) : W0.HeckeCharBecomesSpherical := by
  intro k hk χ q r1 hq
  obtain ⟨fd, ⟨⟨n, f⟩, hn, u⟩⟩ := χ
  letI : NumberField k := { to_finiteDimensional := fd }
  have e1 : n = 1 := r1
  subst e1
  obtain ⟨ψ, rfl⟩ := hE k f
  obtain ⟨L, _, h, cm, hur⟩ := hK k hk ψ q hq
  let χ' : W0.C L := TensorDualLaws.ofF (AutomorphicTensorProduct.cf (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h ψ).cusp one_pos) (hU k L h ψ u)
  refine ⟨L, χ', ⟨inferInstance, cm⟩, h, ?_, ?_⟩
  · refine (TensorDualLaws.isBaseChange_iff_weakBaseChange B h _ _).2 ?_
    show AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf ψ.cusp one_pos} {AutomorphicTensorProduct.cf (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h ψ).cusp one_pos}
    unfold AutomorphicTensorProduct.WBC
    filter_upwards [hV k L h _ (hS k 1 ψ.cusp)] with w s
    have := (hKey k L h ψ w s).2
    simpa [AutomorphicTensorProduct.satI] using this
  · intro P hP hqP
    rw [TensorDualLaws.sph_iff χ' P hP]
    exact (hO L _ _).2 (hur P hP hqP)
end GaloisRepExistenceCore
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace GaloisRepExistenceCore
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {k L : DworkFamily.St.Fld} [NumberField k] [NumberField L]

def KerAt (ψ : AutomorphicRepresentationsGL.Hecke k) (v : HeightOneSpectrum (𝓞 k)) (N : Fld) : Prop :=
  ∀ g : (ptV k v).W, (g : G) ∈ LocalInertiaGroup k (ptV k v).P → (g : G) ∈ Gal N → ψ.loc v (weilReciprocityMap (ptV k v) g) = 1

theorem kerAt_ex (hR : WeilDeligneTheory.T.Rec) (ψ : AutomorphicRepresentationsGL.Hecke k) (v : HeightOneSpectrum (𝓞 k)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ KerAt ψ v N := by
  obtain ⟨ρ, ⟨N, n1, n2⟩, e⟩ := (hR.ch1 (ptV k v) _).2 ⟨ψ.loc v, ψ.loc_cont v, rfl⟩
  refine ⟨N, n1, fun g a b => ?_⟩
  have := congrFun e g
  unfold WeilDeligneTheory.chQ WeilDeligneTheory.ch at this
  rw [subgroupExtendByZero_of_mem₂ _ g.2, subgroupExtendByZero_of_mem₂ _ g.2, n2 _ a b] at this
  simp only [Matrix.trace_fin_one, Matrix.one_apply_eq, Units.val_eq_one] at this
  exact this

theorem kerAt_mono {ψ : AutomorphicRepresentationsGL.Hecke k} {v : HeightOneSpectrum (𝓞 k)} {N N' : Fld} (h : KerAt ψ v N)
    (le : Gal N' ≤ Gal N) : KerAt ψ v N' := fun g a b => h g a (le b)

theorem unramified_heckeCharCompNorm_loc (hW : WeilDeligneTheory.T.Weil) (hR : WeilDeligneTheory.T.Rec) (h : k ≤ L) (ψ : AutomorphicRepresentationsGL.Hecke k) {N : Fld} (gN : GalOver ⊥ N)
    (P : Ideal Zb) (hP : P.IsMaximal) (hk : KerAt ψ (TensorDualLaws.pl k P hP) N) (hL : AutomorphyLiftingStatement.loc L P ≤ Gal N) :
    LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h ψ).loc (TensorDualLaws.pl L P hP)) := by
  let x := ptV k (TensorDualLaws.pl k P hP)
  let x' := AutomorphicRepresentationsGL.ptk k P hP
  let y := AutomorphicRepresentationsGL.ptk L P hP
  have hxy : x'.IsLocalExtension y := LocalCoefficients.BaseChangeRankOne.lePt h P hP
  obtain ⟨sm, f, f0, -, fd, -⟩ := hW.sub x' y hxy
  obtain ⟨hs, hPs⟩ := hW.mv x x' le_rfl rfl
  generalize mv x x' = s at hs hPs
  suffices H : ∀ b : y.Kˣ, ‖(b : y.K)‖ = 1 → ψ.loc x'.v (LocalCoefficients.BaseChangeRankOne.nmP x' y h b) = 1 by
    intro u hu
    show ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h ψ).loc (AutomorphicRepresentationsGL.ptk L P hP).v) u = 1
    rw [LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm_loc]
    exact H u hu
  intro u hu
  obtain ⟨w', rfl⟩ := hR.surj y u
  have dy : deg L P w' = 0 := by
    have := (SymplecticTransfer.norm_of_val _ (hR.val y w')).symm.trans (hu.trans (zpow_zero (SymplecticTransfer.qv y.v)).symm)
    exact (zpow_right_inj₀ (SymplecticTransfer.residueCard_pos₃ _) (SymplecticTransfer.one_lt_residueCard₇ _).ne').1 this
  have w'x : (w' : G) ∈ x'.W := by
    have : (w' : G) ∈ x'.W ⊓ Gal y.k := sm ▸ w'.2
    exact this.1
  have d' : deg x'.k x'.P w' = 0 := by
    rw [fd _ w'.2]
    show (f : ℤ) * deg L P w' = 0
    rw [dy, mul_zero]
  have wN : (w' : G) ∈ Gal N := hL ((hW.le y).2 w'.2)
  have nm : LocalCoefficients.BaseChangeRankOne.nmP x' y h (weilReciprocityMap y w') = weilReciprocityMap x' ⟨w', w'x⟩ :=
    Units.ext ((LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm hxy _).trans (hR.norm x' y hxy ⟨_, w'x⟩ w' rfl).symm)
  rw [nm]
  have w0W : s⁻¹ * (w' : G) * s ∈ x.W := (hW.conj x _ _ hs).1.1 (hPs ▸ w'x)
  have rc : weilReciprocityMap x' ⟨w', w'x⟩ = weilReciprocityMap x ⟨_, w0W⟩ :=
    hR.conj x P hP rfl ⟨_, w0W⟩ ⟨w', w'x⟩ _ hs hPs (by group)
  rw [rc]
  refine hk ⟨_, w0W⟩ ?_ ?_
  · have e := (hW.conj x _ (w' : G) hs).2
    rw [← hPs] at e
    exact ((hW.ker x _ w0W).1).1 (e.symm.trans d')
  · have := gN.2 _ (AutomorphicTensorProduct.mem_Gal_bot s⁻¹) _ wN
    simpa using this
end GaloisRepExistenceCore
end RegularReciprocity
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace GaloisRepExistenceCore
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory

def GaloisClosureExists : Prop := ∀ M : Fld, FiniteDimensional ℚ M → ∃ X : Fld, FiniteDimensional ℚ X ∧ GalOver ⊥ X ∧ M ≤ X
def HExK : Prop := ∀ (F X : Fld), TR F → FiniteDimensional ℚ X → GalOver F X → ∀ B : Finset ℕ,
  (∀ p ∈ B, p.Prime) → ∃ K : Fld, TR K ∧ ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc K P = AutomorphyLiftingStatement.loc X P
def MaximalTotallyRealSubfieldExists : Prop := ∀ (k : Fld) [NumberField k], IsCMField k → ∃ F : Fld, TR F ∧ GalOver F k
def SupIsCMField : Prop := ∀ (R M : Fld) [NumberField M] [IsCMField M] [NumberField (R ⊔ M : Fld)],
  (∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → c ∈ Gal R) → IsCMField (R ⊔ M : Fld)

theorem exN {k : Fld} [NumberField k] (hR : WeilDeligneTheory.T.Rec) (hCl : GaloisClosureExists) (ψ : AutomorphicRepresentationsGL.Hecke k)
    (S : Finset (HeightOneSpectrum (𝓞 k))) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧ ∀ v ∈ S, KerAt ψ v N := by
  suffices H : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ v ∈ S, KerAt ψ v N by
    obtain ⟨N, fN, hN⟩ := H
    obtain ⟨X, fX, gX, le⟩ := hCl N fN
    exact ⟨X, fX, gX, fun v hv => kerAt_mono (hN v hv) (Gal_anti le)⟩
  refine Finset.induction_on S ⟨⊥, inferInstance, by simp⟩ ?_
  intro v S hv ih
  obtain ⟨N, fN, hN⟩ := ih
  obtain ⟨N', fN', hN'⟩ := kerAt_ex hR ψ v
  refine ⟨N ⊔ N', inferInstance, fun w hw => ?_⟩
  rcases Finset.mem_insert.1 hw with rfl | hw
  · exact kerAt_mono hN' (Gal_anti le_sup_right)
  · exact kerAt_mono (hN w hw) (Gal_anti le_sup_left)

theorem glob (hX : HExK) (hC : SupIsCMField) {k F M N : Fld} [NumberField k] [NumberField M] [IsCMField M]
    (tF : TR F) (gk : GalOver F k) (kM : k ≤ M) (fN : FiniteDimensional ℚ N) (gN : GalOver ⊥ N)
    (q : ℕ) (hq : q.Prime) : ∃ (L : Fld) (_ : NumberField L) (h : k ≤ L), IsCMField L ∧
      ∀ P : Ideal Zb, P.IsMaximal → (q : Zb) ∈ P → AutomorphyLiftingStatement.loc L P ≤ Gal N := by
  have gX : GalOver F (N ⊔ k) := ⟨gk.1.trans le_sup_right, fun g hg h hh =>
    mem_Gal_sup.2 ⟨gN.2 g (AutomorphicTensorProduct.mem_Gal_bot g) h (mem_Gal_sup.1 hh).1, gk.2 g hg h (mem_Gal_sup.1 hh).2⟩⟩
  obtain ⟨K, tK, hK⟩ := hX F (N ⊔ k) tF inferInstance gX {q} (by simpa using hq)
  have := tK.1
  have : NumberField (K ⊔ M : Fld) := CharactersWithLocalConditions.nf _
  refine ⟨K ⊔ M, inferInstance, kM.trans le_sup_right,
    hC K M fun c hc => AutomorphicRepresentationsGL.La.P.cx (AutomorphicRepresentationsGL.La.plus_self tK.1 tK.2) hc, fun P hP hqP g hg => ?_⟩
  have o : ¬ Off {q} P := fun o => o q (by simp) hq hqP
  have : g ∈ AutomorphyLiftingStatement.loc K P := ⟨hg.1, (mem_Gal_sup.1 hg.2).1⟩
  rw [hK P hP o] at this
  exact (mem_Gal_sup.1 this.2).1

theorem cmFieldKillingRamification_of (hW : WeilDeligneTheory.T.Weil) (hR : WeilDeligneTheory.T.Rec) (hCl : GaloisClosureExists) (hX : HExK) (hP : MaximalTotallyRealSubfieldExists) (hC : SupIsCMField) :
    CMFieldKillingRamification := by
  intro k _ hk ψ q hq
  obtain ⟨S, hS⟩ := CharactersWithLocalConditions.exists_places k {q} (by simpa using hq)
  obtain ⟨N, fN, gN, hN⟩ := exN hR hCl ψ S
  have key : ∀ (L : Fld) [NumberField L] (h : k ≤ L),
      (∀ P : Ideal Zb, P.IsMaximal → (q : Zb) ∈ P → AutomorphyLiftingStatement.loc L P ≤ Gal N) →
      ∀ (P : Ideal Zb) (hP : P.IsMaximal), (q : Zb) ∈ P → LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h ψ).loc (TensorDualLaws.pl L P hP)) :=
    fun L _ h hL P hP hqP => unramified_heckeCharCompNorm_loc hW hR h ψ gN P hP (hN _ ((hS _).2 ⟨q, by simp, by
      show (q : 𝓞 k) ∈ P.under (𝓞 k)
      rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
      exact hqP⟩)) (hL P hP hqP)
  obtain ⟨_, hc⟩ := hk
  have gs : GalOver k k := ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩
  rcases hc with t | t
  · obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qb) two_pos
    have tk : TR k := ⟨inferInstance, t⟩
    have iq : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨1, δ, one_pos, by simpa using hδ, rfl⟩
    obtain ⟨f1, c1⟩ := AutomorphyLiftingStatement.isCMField_sup_of_totallyReal_imaginaryQuadratic tk iq
    have : NumberField (k ⊔ IntermediateField.adjoin ℚ {δ} : Fld) := CharactersWithLocalConditions.nf _
    obtain ⟨L, _, h, cm, hL⟩ := glob (M := k ⊔ IntermediateField.adjoin ℚ {δ}) hX hC tk gs le_sup_left fN gN q hq
    exact ⟨L, inferInstance, h, cm, key L h hL⟩
  · obtain ⟨F, tF, gk⟩ := hP k t
    obtain ⟨L, _, h, cm, hL⟩ := glob hX hC tF gk le_rfl fN gN q hq
    exact ⟨L, inferInstance, h, cm, key L h hL⟩
end GaloisRepExistenceCore
end RegularReciprocity
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
theorem galCore_of (h : WeightedShifting.GaloisOfCuspForm) : GalCore :=
  GaloisRepExistenceCore.galCore_of' (fun k _ n π => BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π) h
theorem charBecomesSpherical_of_killingRamification (B : Basic) (hK : GaloisRepExistenceCore.CMFieldKillingRamification) : W0.HeckeCharBecomesSpherical :=
  GaloisRepExistenceCore.char_becomes_spherical_of_laws B hK (fun k M _ _ h ψ w s => CyclicBaseChange.E.GL2BaseChangeComposition.satake_heckeCharCompNorm h ψ w s) (fun k _ n π => BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π)
    (fun k _ f => AutomorphicRepresentationsGL.exists_hecke f) (fun k M _ _ h ψ u => LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm h u) (fun k _ ψ v => (LocalCoefficients.BaseChangeRankOne.one_loc ψ v).sph)
    (fun k M _ _ h Q e => TotallyRealFunctoriality.x2.eventually_cofinite_under₂ h e)
theorem charBecomesSpherical (B : Basic) : W0.HeckeCharBecomesSpherical :=
  charBecomesSpherical_of_killingRamification B (GaloisRepExistenceCore.cmFieldKillingRamification_of LocalCoefficients.wlf.weil LocalCoefficients.wlf.rc (fun M fM => @ModularityOverCMFields.U.GenericPrimeChange.closure_ex M fM)
    (fun F X hF fX gX B hB => by
      obtain ⟨K, -, tK, hK⟩ := EllipticTateModule.SolubleExtensionBadPlaces.exK (WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂) hF fX gX Set.univ B hB (by simp)
      exact ⟨K, tK, fun P hP o => (hK P hP o).1 trivial⟩)
    (fun k _ t => by
      obtain ⟨K₀, f, -, r, g⟩ := NonSolubleDescent.SupercuspidalWeilCharacters.ex_plus' (NonSolubleDescent.SupercuspidalWeilCharacters.gal_self k) (Or.inr t)
      exact ⟨K₀, TotallyRealModularity.SmoothingRotationAverages.tr_of f fun c hc => r c hc, g⟩)
    (fun R M _ _ _ hR => LocalLanglandsCorrespondence.fx.isCM_sup_real R M hR))
end RegularReciprocity
end
end
section
namespace RegularReciprocity.ReciprocityAssembly₂
open St
theorem uniqG : GaloisRepresentationUnique := w0Skel.uniq.1
theorem uniqA : StrongMultiplicityOneForAttached := w0Skel.uniq.2
theorem potentialAutomorphy_deRham_of_pst {𝒞 : Cls} (h : W0.PotentialAutomorphyAvoiding .pst 𝒞) : W0.PotentialAutomorphyAvoiding .dR 𝒞 := World.potentialAutomorphyAvoiding_deRham_of_pst bergerUp berger h
theorem l1 (pa : W0.PotentialAutomorphyPolarised .pcr) : L1 := w0Skel.l12 hPartC pa
theorem l2 (pa : W0.PotentialAutomorphyPolarised .pst) : FontaineMazurPotSemistableCases ∧ FontaineMazurDeRhamCases := ⟨w0Skel.l12 hPartS' pa, w0Skel.l12 hPartD (potentialAutomorphy_deRham_of_pst pa)⟩
theorem l2' (pa : W0.PotentialAutomorphyPolarised .dR) : FontaineMazurPotSemistableCases ∧ FontaineMazurDeRhamCases := l2 (World.potentialAutomorphyAvoiding_pst pa)
theorem galoisRepExistsConjUnramified_of (g : WeightedShifting.GaloisOfCuspForm) : GaloisRepExistsConjUnramified := galUp basic (galCore_of g)
theorem galoisRepExistsAlmostEverywhere_of (g : WeightedShifting.GaloisOfCuspForm) : GaloisRepExistsAlmostEverywhere := (ccAe basic).2.1 (galoisRepExistsConjUnramified_of g)
theorem galoisRepOfForms_false (l3 : GaloisRepExistsAlmostEverywhere) : W0.GaloisRepOfForms False := w0Skel.galoisRepOfForms_false_of_exists l3
theorem l4pure {k : Kind} (l3 : GaloisRepExistsAlmostEverywhere) (pa : W0.PAe k) : FontaineMazurPureWeights k := w0Skel.l4pure l3 pa
theorem automorphy_pure_deRham (l3 : GaloisRepExistsAlmostEverywhere) (pa : W0.PAe .pst) : FontaineMazurPureWeights .dR := l4pure l3 (potentialAutomorphy_deRham_of_pst pa)
theorem l4sym (l3 : GaloisRepExistsAlmostEverywhere) (pa : W0.PAs) : FontaineMazurSymmetricMonodromy := w0Skel.l4sym l3 pa
theorem fontaine_mazur_irrInf_pol_of_potential_automorphy {k : Kind} (pa : W0.PotentialAutomorphyPolarised k) : W0.FontaineMazur₂ k Nice fun _ _ _ _ _ F ρ => IrrInf F ρ ∧ Pol F ρ := w0Skel.inf k pa
theorem fontaine_mazur_class_of_potential_automorphy {k : Kind} {𝒞 : Cls} (l3 : GaloisRepExistsAlmostEverywhere) (u : 𝒞.Up) (pa : W0.PotentialAutomorphyAvoiding k 𝒞) :
    W0.FontaineMazur₂ k Nice fun p n _ ι μ F ρ => IrrInf F ρ ∧ 𝒞 p n ι μ F ρ := w0Skel.cls k 𝒞 (galoisRepOfForms_false l3) u pa
theorem fontaineMazur_of_potentialAutomorphy {k : Kind} (l3 : GaloisRepExistsAlmostEverywhere) (pa : W0.PotentialAutomorphyAll k) : W0.FontaineMazur₂ k Nice fun _ _ _ _ _ F ρ => Irr F ρ := w0Skel.fontaineMazur_irreducible_of_potentialAutomorphy (hPart k) l3 pa
theorem l4 {k : Kind} (l3 : GaloisRepExistsAlmostEverywhere) (pa : W0.PotentialAutomorphyAll k) : FontaineMazurIrreducible k := w0Skel.l4 (hPart k) l3 pa
theorem automorphy_deRham (l3 : GaloisRepExistsAlmostEverywhere) (pa : W0.PotentialAutomorphyAll .pst) : FontaineMazurIrreducible .dR := l4 l3 (potentialAutomorphy_deRham_of_pst pa)
theorem purity {k : Kind} (h : FontaineMazurIrreducible k) : PureHodgeTateWeights k := World.redPure W0 basic hodge w0Laws w0Calc w0Red w0Skel
  (World.quadBC W0 basic hodge w0Laws w0Calc) k h
theorem l3cris (l3 : GaloisRepExistsAlmostEverywhere) (g : W0.GeoC .pcr True) : GaloisRepresentationCrystalline := World.redCris W0 basic hodge w0Laws w0Calc w0Red w0Skel
  (World.quadBC W0 basic hodge w0Laws w0Calc) l3 g
theorem automorphyPotCrystalline_of (l3 : GaloisRepExistsAlmostEverywhere) (pa : W0.PotentialAutomorphyAll .pcr) : AutomorphyPotCrystalline := World.redCr W0 basic hodge w0Laws w0Calc w0Red w0Skel
  (World.quadBC W0 basic hodge w0Laws w0Calc) (charBecomesSpherical basic) hPartC l3 pa
theorem bijCr (l3 : GaloisRepExistsAlmostEverywhere) (pa : W0.PotentialAutomorphyAll .pcr) (g : W0.GeoC .pcr True) : PotCrystallineBijection :=
  World.redBijCr W0 basic hodge w0Laws w0Calc w0Red w0Skel (World.quadBC W0 basic hodge w0Laws w0Calc) (charBecomesSpherical basic) hPartC l3 pa g
theorem galoisRep_irreducible_and_geometric {k : Kind} (l3 : GaloisRepExistsAlmostEverywhere) (pa : W0.PotentialAutomorphyAll k) (g : W0.GeoC k False) : GaloisRepresentationIrreducible ∧ GaloisRepresentationGeometric k := w0Skel.galoisRep_irreducible_and_geometric_of_summands (hPart k) l3 pa g
theorem main_theorem_of_potential_automorphy {k : Kind} (l3 : GaloisRepExistsAlmostEverywhere) (pa : W0.PotentialAutomorphyAll k) (g : W0.GeoC k False) : RegularGlobalReciprocity k := w0Skel.main_theorem_of_geometric_summands (hPart k) l3 pa g
theorem bij {k : Kind} (l3 : GaloisRepExistsAlmostEverywhere) (pa : W0.PotentialAutomorphyAll k) (g : W0.GeoC k False) : ReciprocityBijection k := w0Skel.bij (hPart k) l3 pa g
theorem top (l3 : GaloisRepExistsAlmostEverywhere) (pa : W0.PotentialAutomorphyAll .pst) (g : W0.GeoC .dR False) :
    ReciprocityBijection .pst ∧ ReciprocityBijection .dR ∧ RegularGlobalReciprocity .pst ∧ RegularGlobalReciprocity .dR ∧ GaloisRepresentationIrreducible ∧ GaloisRepresentationGeometric .pst ∧ GaloisRepresentationGeometric .dR ∧ PureHodgeTateWeights .dR :=
  have g' := World.geometric_potSemistable_of_deRham bergerUp berger g
  ⟨bij l3 pa g', bij l3 (potentialAutomorphy_deRham_of_pst pa) g, main_theorem_of_potential_automorphy l3 pa g', main_theorem_of_potential_automorphy l3 (potentialAutomorphy_deRham_of_pst pa) g, (galoisRep_irreducible_and_geometric l3 pa g').1, (galoisRep_irreducible_and_geometric l3 pa g').2,
    (galoisRep_irreducible_and_geometric l3 (potentialAutomorphy_deRham_of_pst pa) g).2, purity (automorphy_deRham l3 pa)⟩
end RegularReciprocity.ReciprocityAssembly₂
end
