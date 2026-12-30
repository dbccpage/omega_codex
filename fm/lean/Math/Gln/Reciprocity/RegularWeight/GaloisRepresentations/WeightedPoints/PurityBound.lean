import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FrobeniusCongruences.LocalNonvanishing
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.Purity
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.SpectralLocalisation
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.DeterminantTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CharacterExistence
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.TrivialCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FrobeniusCongruences.CyclotomicCongruence
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.ProductLevels
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.InverseParameter
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FrobeniusCongruences.CompleteSplitting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionPoints.CharacterTwist
import Gln.Functoriality.SmallRank.NumberFields.CMFields.LargeDecompositionPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.PairingOfInductions
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.TaylorWilesPlaces
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LocalParameters
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.UnramifiedCMExtension
import Gln.Reciprocity.RegularWeight.NumberFields.Places.ComplexConjugation
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace PurityExponentWeightBound
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]

theorem rho_sum (n : ℕ) : ∑ i : Fin n, AutomorphicRepresentationsGL.rhoB n i = 0 := by
  simp only [AutomorphicRepresentationsGL.rhoB, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℂ)) n]
  have h := Finset.sum_range_id_mul_two n
  have h2 : (∑ i ∈ Finset.range n, (i : ℂ)) * 2 = (n : ℂ) * ((n : ℂ) - 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : ((∑ i ∈ Finset.range n, i : ℕ) : ℂ) * 2 = ((n * (n - 1) : ℕ) : ℂ) := by exact_mod_cast h
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one] at this
      simpa [Nat.cast_sum] using this
  linear_combination (-1 / 2 : ℂ) * h2

theorem inf_sum_bd {n A : ℕ} (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) (wt : (F →+* ℂ) → Fin n → ℤ) (hw : P.Wt wt)
    (hb : ∀ τ i, |wt τ i| ≤ A) (τ : F →+* ℂ) : ‖(P.inf τ).sum‖ ≤ n * A := by
  rw [(hw τ).2, Multiset.sum_map_neg, norm_neg]
  have e : (Finset.univ.val.map fun i : Fin n => (wt τ i : ℂ) + AutomorphicRepresentationsGL.rhoB n i).sum = ∑ i : Fin n, (wt τ i : ℂ) := by
    change ∑ i : Fin n, ((wt τ i : ℂ) + AutomorphicRepresentationsGL.rhoB n i) = _
    rw [Finset.sum_add_distrib, rho_sum, add_zero]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i ∈ (Finset.univ : Finset (Fin n)), ‖(wt τ i : ℂ)‖ ≤ A := fun i _ => by
    rw [Complex.norm_intCast]; exact_mod_cast hb τ i
  simpa using Finset.sum_le_sum this

end PurityExponentWeightBound
end AutomorphicCohomology

namespace AutomorphicCohomology
namespace PurityExponentWeightBound
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]
open ComplexEmbedding in
theorem cen_bd {n A : ℕ} (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) (wt : (F →+* ℂ) → Fin n → ℤ) (hw : P.Wt wt)
    (hb : ∀ τ i, |wt τ i| ≤ A) {s : ℂ} (hs : AutomorphicRepresentationsGL.Cen P.1 s) : ‖s‖ ≤ AutomorphicRepresentationsGL.dK F * (n * A) := by
  have bτ := inf_sum_bd P wt hw hb
  rw [TwistedTraceFormula.S.IsobaricInfinityTypes.cen_sum P hs]
  have r1 : ‖∑ w : AutomorphicRepresentationsGL.RP F, (P.inf w.1.embedding).sum‖ ≤ Fintype.card (AutomorphicRepresentationsGL.RP F) * (n * A) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum fun (w : AutomorphicRepresentationsGL.RP F) (_ : w ∈ Finset.univ) => bτ w.1.embedding
  have r2 : ‖∑ w : AutomorphicRepresentationsGL.CP F, ((P.inf w.1.embedding).sum + (P.inf (conjugate w.1.embedding)).sum)‖ ≤
      Fintype.card (AutomorphicRepresentationsGL.CP F) * (2 * (n * A)) := by
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset (AutomorphicRepresentationsGL.CP F))) =>
      (norm_add_le _ _).trans (add_le_add (bτ w.1.embedding) (bτ (conjugate w.1.embedding)))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  refine (norm_add_le _ _).trans ?_
  have e : (AutomorphicRepresentationsGL.dK F : ℝ) = Fintype.card (AutomorphicRepresentationsGL.RP F) + 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) := by
    simp [AutomorphicRepresentationsGL.dK]
  rw [e]; nlinarith

theorem sBd : BoundedPurityNonvanishing.SBd := by
  intro F _ _ n A P wt hn hw hb
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨s, hs⟩ := P.2.1
  have hd : (0 : ℝ) < AutomorphicRepresentationsGL.dK F := by exact_mod_cast AutomorphicRepresentationsGL.dK_pos
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set x : ℝ := -s.re / (n * AutomorphicRepresentationsGL.dK F) with hxdef
  have hx : (P.twAbs (x : ℂ)).Unitary := by
    refine ⟨_, ?_, P.cen_twAbs _ hs⟩
    have := hd.ne'
    rw [hxdef, Fintype.card_fin, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
    field_simp; ring
  refine ⟨x, ?_, fun w hs' z hz => ?_⟩
  · have hsb := cen_bd P wt hw hb hs
    have hre : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
    have hp : (0 : ℝ) < n * AutomorphicRepresentationsGL.dK F := mul_pos hnr hd
    rw [hxdef, abs_div, abs_neg, abs_of_pos hp, div_le_iff₀ hp]
    have : (AutomorphicRepresentationsGL.dK F : ℝ) * (n * A) = A * (n * AutomorphicRepresentationsGL.dK F) := by ring
    linarith
  · obtain ⟨pl⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have md := (UnitaryTraceFormula.TwistInfinitesimalCharacter.mod_one CyclicBaseChange.Top.inn CyclicBaseChange.Top.pInf CyclicBaseChange.Top.exponentDictionary_holds (AutomorphicTensorProduct.cf (P.twAbs (x : ℂ)) hn) hx
      ⟨pl.embedding, SatakePurityTwist.cong_tw TwistedTraceFormula.S.twInf hn P wt hw x pl.embedding⟩).1
    have hs2 : ((P.twAbs (x : ℂ)).loc w).Sph := AutomorphicTensorProduct.Sl.sph_abs (x : ℂ) hs'
    have m : z * (SymplecticTransfer.qv w : ℂ) ^ (-(x : ℂ)) ∈ AutomorphicTensorProduct.sat ((P.twAbs (x : ℂ)).loc w) := by
      rw [TwistedTraceFormula.S.twSat F n P (x : ℂ) w hn hs']; exact Multiset.mem_map_of_mem _ hz
    have h1 := md w hs2 _ m
    have q0 : (0 : ℝ) < SymplecticTransfer.qv w := by linarith [BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ w]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos q0] at h1
    simp only [Complex.neg_re, Complex.ofReal_re] at h1
    rw [Real.rpow_neg q0.le] at h1
    have qx : 0 < SymplecticTransfer.qv w ^ x := Real.rpow_pos_of_pos q0 x
    field_simp at h1
    exact h1

end PurityExponentWeightBound
end AutomorphicCohomology
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace PurityNonvanishing

theorem genericValue_nonzero_of_bound (sb : BoundedPurityNonvanishing.SBd) (br : BoundedPurityNonvanishing.Bridge) : WeightedShifting.GenericValueCongruence.ExistsPrimeNonzeroGenericValue := by
  intro m A B' iw L _ _ l _ ι wt J S E₀ R' π' cv θ q₂ l₂ hH
  obtain ⟨hS, hl₂, hcv, -, -, -⟩ := hH
  have hm : 0 < m := by have := hS.one; omega
  obtain ⟨x, hx, hpure⟩ := sb L m A π' wt hm hS.wt hS.bd
  set C : ℕ := l * l₂ + ∑ v ∈ insert q₂ S, Ideal.absNorm v.asIdeal with hC
  have fL : FiniteDimensional ℚ L := inferInstance
  obtain ⟨p, hp, hCp, hD⟩ := DworkFamily.Q.LabelSumCharacterExistence.ex_prime (N := 1) fL one_pos C
  have hD' : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → CharactersWithLocalConditions.Dec P ≤ CharactersWithLocalConditions.Gal L := fun P h1 h2 => (hD P h1 h2).1
  have hle : ∀ v ∈ insert q₂ S, Ideal.absNorm v.asIdeal ≤ C := fun v hv => by
    rw [hC]; exact le_add_left (Finset.single_le_sum (f := fun v : Pl L => Ideal.absNorm v.asIdeal)
      (fun _ _ => Nat.zero_le _) hv)
  have hoff : ∀ v ∈ insert q₂ S, (p : 𝓞 L) ∉ v.asIdeal := fun v hv h => by
    have := MiddleDegreeVanishing.PlacesUpToConjugation.absNorm_eq hp hD' v h
    have := hle v hv
    omega
  have hll : l * l₂ ≤ C := by rw [hC]; exact Nat.le_add_right _ _
  have hl1 : l ≤ l * l₂ := Nat.le_mul_of_pos_right l hl₂
  have hpl : p ≠ l := by omega
  refine ⟨p, ⟨hp, MiddleDegreeVanishing.PlacesUpToConjugation.splitC hp hD', fun h => ?_, hoff⟩, ?_⟩
  · have hpos : 0 < l * l₂ := Nat.mul_pos (Fact.out : l.Prime).pos hl₂
    have := Nat.le_of_dvd hpos h
    omega
  · refine br m A B' L l ι π' cv l₂ p x hS.one hl₂ hcv hp hpl hx fun w hw => ?_
    have hwS : w ∉ S := fun h => hoff w (Finset.mem_insert_of_mem h) hw
    have sph := hS.sph w hwS
    exact ⟨MiddleDegreeVanishing.PlacesUpToConjugation.absNorm_eq hp hD' w hw, (MiddleDegreeVanishing.PlacesUpToConjugation.place_facts hp hD' w hw).2.2, sph,
      BaseChangeAndInduction.sat_card BaseChangeAndInduction.Main.glob π' hm sph, hpure w sph⟩

end PurityNonvanishing
end AutomorphicCohomology
end
end
section
noncomputable section
namespace AutomorphicCohomology
theorem genericValue_nonzero_holds : WeightedShifting.GenericValueCongruence.ExistsPrimeNonzeroGenericValue := PurityNonvanishing.genericValue_nonzero_of_bound PurityExponentWeightBound.sBd PurityTransferToComplex.bridge
end AutomorphicCohomology
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace CharpolyTermCongruence
variable {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime]
def Tm (M : Matrix (Fin m) (Fin m) (Ql l)) (q i : ℕ) : Ql l :=
  (-1) ^ i * M.charpoly.coeff (m - i) / (q : Ql l) ^ (i * (i - 1) / 2)
theorem heckeValue_eq_satake_eval (ι : Ql l ≃+* ℂ) (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) {w : Pl L} {i : ℕ} (b : Bool) (hi0 : i ≠ 0) (him : i ≤ m)
    (hc : cP w ≠ w) : SplittingCongruence.xv ι π' w i b =
      ι.symm (UnitaryTraceFormula.ev w m i (if b then AutomorphicTensorProduct.sat (π'.loc w) else (AutomorphicTensorProduct.sat (π'.loc w)).map (·⁻¹))) := by
  simp [SplittingCongruence.xv, WeightedShifting.tv, WeightedShifting.thP, hi0, hc, him]
theorem ev_eq (ι : Ql l ≃+* ℂ) (R' : Rep m (Ol l)) {w : Pl L} {s : Multiset ℂ} (hs : s.card = m) {P : Ideal Zb}
    {φ : G} (F : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L P R' (UnitaryTraceFormula.NormalizedHeckePolynomial m w s)) (hφ : IsFrob L P φ) {ℓ : ℕ} (hN : Ideal.absNorm w.asIdeal = ℓ)
    (hℓ : ℓ ≠ 0) {i : ℕ} (hi : i ≤ m) : UnitaryTraceFormula.ev w m i s = ι (Tm (AutomorphyLiftingStatement.gen R' φ⁻¹).val ℓ i) := by
  have h := NormFunctor.TrivialLevelPlacesOver.coeff_HP ι R' w hs F hφ hi
  rw [hN] at h
  have hN0 : ((ℓ : ℂ)) ^ (i * (i - 1) / 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hℓ)
  have h1 : ((-1 : ℂ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
  rw [Tm, map_div₀, map_mul, map_pow, map_neg, map_one, map_pow, map_natCast, h, eq_div_iff hN0]
  linear_combination (-(((ℓ : ℂ)) ^ (i * (i - 1) / 2) * UnitaryTraceFormula.ev w m i s)) * h1
end CharpolyTermCongruence
end AutomorphicCohomology

namespace AutomorphicCohomology
namespace CharpolyTermCongruence
variable {L : Fld} [NumberField L] [IsCMField L] {l m : ℕ} [Fact l.Prime]
theorem genericFibre_charpoly_coeff (R' : Rep m (Ol l)) (g : G) (n : ℕ) :
    (AutomorphyLiftingStatement.gen R' g).val.charpoly.coeff n = (((R' g).val.charpoly.coeff n : Ol l) : Ql l) := by
  show ((R' g).val.map (algebraMap (Ol l) (Ql l))).charpoly.coeff n = _
  rw [Matrix.charpoly_map, Polynomial.coeff_map]; rfl
theorem coe_norm_le (x : Ol l) : ‖(x : Ql l)‖ ≤ 1 := (DworkFamily.G.DworkRationalTraces.mem_integers_iff_norm_le_one₁₅ l _).1 x.2
theorem unit_norm (u : (Ol l)ˣ) : ‖((u : Ol l) : Ql l)‖ = 1 := by
  have h1 := coe_norm_le (u : Ol l)
  have h2 := coe_norm_le ((u⁻¹ : (Ol l)ˣ) : Ol l)
  have e := congrArg (fun x : Ol l => ‖(x : Ql l)‖) u.mul_inv
  push_cast at e
  rw [norm_mul, norm_one] at e
  refine le_antisymm h1 (not_lt.1 fun h => ?_)
  have : ‖((u : Ol l) : Ql l)‖ * ‖(((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l)‖ < 1 :=
    mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h h2
  linarith
theorem c0_norm (R' : Rep m (Ol l)) (g : G) : ‖(((R' g).val.charpoly.coeff 0 : Ol l) : Ql l)‖ = 1 := by
  have e := Matrix.det_eq_sign_charpoly_coeff (R' g).val
  have e2 : (R' g).val.charpoly.coeff 0 = (-1) ^ Fintype.card (Fin m) * (R' g).val.det := by
    rw [e, ← mul_assoc, ← mul_pow]; simp
  have hu := unit_norm (Matrix.GeneralLinearGroup.det (R' g))
  rw [e2]; push_cast
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  simpa using hu
theorem charpolyTerm_cong (R' : Rep m (Ol l)) {g g₀ : G} {ℓ ℓ₀ k : ℕ} (hℓ : ‖(ℓ : Ql l)‖ = 1) (hℓ₀ : ‖(ℓ₀ : Ql l)‖ = 1)
    (hd : ‖(ℓ : Ql l) - ℓ₀‖ ≤ ‖(l : Ql l)‖ ^ k)
    (hM : ∀ i j, ‖(AutomorphyLiftingStatement.gen R' g).val i j - (AutomorphyLiftingStatement.gen R' g₀).val i j‖ ≤ ‖(l : Ql l)‖ ^ k) (i : ℕ) :
    ‖Tm (AutomorphyLiftingStatement.gen R' g).val ℓ i - Tm (AutomorphyLiftingStatement.gen R' g₀).val ℓ₀ i‖ ≤ ‖(l : Ql l)‖ ^ k ∧
      ‖Tm (AutomorphyLiftingStatement.gen R' g).val ℓ i‖ ≤ 1 ∧ ‖Tm (AutomorphyLiftingStatement.gen R' g₀).val ℓ₀ i‖ ≤ 1 := by
  have hε : (0 : ℝ) ≤ ‖(l : Ql l)‖ ^ k := by positivity
  set e := i * (i - 1) / 2
  have hc := CharpolyCongruence.norm_charpoly_coeff_sub_le (R' g).val (R' g₀).val (k := k) (fun i j => hM i j) (m - i)
  unfold Tm
  rw [genericFibre_charpoly_coeff, genericFibre_charpoly_coeff, div_eq_mul_inv, div_eq_mul_inv]
  set c := (((R' g).val.charpoly.coeff (m - i) : Ol l) : Ql l)
  set c₀ := (((R' g₀).val.charpoly.coeff (m - i) : Ol l) : Ql l)
  have hs : ‖((-1 : Ql l)) ^ i‖ = 1 := by simp
  have ha : ‖(-1 : Ql l) ^ i * c‖ ≤ 1 := by rw [norm_mul, hs, one_mul]; exact coe_norm_le _
  have hb : ‖(-1 : Ql l) ^ i * c₀‖ ≤ 1 := by rw [norm_mul, hs, one_mul]; exact coe_norm_le _
  have hab : ‖(-1 : Ql l) ^ i * c - (-1) ^ i * c₀‖ ≤ ‖(l : Ql l)‖ ^ k := by
    rw [← mul_sub, norm_mul, hs, one_mul]; exact hc
  have hu : ‖(ℓ : Ql l) ^ e‖ = 1 := by rw [norm_pow, hℓ, one_pow]
  have hv : ‖(ℓ₀ : Ql l) ^ e‖ = 1 := by rw [norm_pow, hℓ₀, one_pow]
  have huv := CharpolyCongruence.cong_inv hu hv (CharpolyCongruence.cong_pow hε hℓ.le hℓ₀.le hd e)
  refine ⟨CharpolyCongruence.cong_mul hε ha (by rw [norm_inv, hv, inv_one]) hab huv, ?_, ?_⟩
  · rw [norm_mul, norm_inv, hu, inv_one, mul_one]; exact ha
  · rw [norm_mul, norm_inv, hv, inv_one, mul_one]; exact hb
theorem norm_top_heckeCoeff_eq_one (R' : Rep m (Ol l)) (g : G) {ℓ : ℕ} (hℓ : ‖(ℓ : Ql l)‖ = 1) : ‖Tm (AutomorphyLiftingStatement.gen R' g).val ℓ m‖ = 1 := by
  unfold Tm
  rw [genericFibre_charpoly_coeff, Nat.sub_self, norm_div, norm_mul, norm_pow, norm_pow, hℓ, c0_norm]; simp
end CharpolyTermCongruence
end AutomorphicCohomology
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace LocalCongruenceAtPlace
theorem loc_c : SplittingCongruence.SplitPlaceFrobeniusCongruence := by
  unfold SplittingCongruence.SplitPlaceFrobeniusCongruence
  intro m L _ _ l _ ι R' π' S w w₀ P P₀ φ φ₀ ℓ ℓ₀ k hm hR hsph hfrob hwS hw₀S hc hc₀ hov hov₀ hF hF₀ hℓ hℓ₀ hℓl hℓ₀l
    hN hN₀ hdiv hmat i b
  have hε : (0 : ℝ) ≤ ‖(l : Ql l)‖ ^ k := by positivity
  have nℓ : ‖(ℓ : Ql l)‖ = 1 :=
    WeilDeligneTheory.norm_nat_one fun h => hℓl ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).1 h).symm
  have nℓ₀ : ‖(ℓ₀ : Ql l)‖ = 1 :=
    WeilDeligneTheory.norm_nat_one fun h => hℓ₀l ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ₀).1 h).symm
  have hd := CharpolyCongruence.nat_cong hdiv
  have key := fun j => CharpolyTermCongruence.charpolyTerm_cong R' (g := φ⁻¹) (g₀ := φ₀⁻¹) nℓ nℓ₀ hd hmat j
  have hs := NormFunctor.LocalSphericalOperators.sph_card π' hm w (hsph w hwS)
  have hs₀ := NormFunctor.LocalSphericalOperators.sph_card π' hm w₀ (hsph w₀ hw₀S)
  have Fw := hfrob w hwS P hov
  have Fw₀ := hfrob w₀ hw₀S P₀ hov₀
  have ev := fun j (hj : j ≤ m) => CharpolyTermCongruence.ev_eq ι R' hs Fw hF hN hℓ.ne_zero hj
  have ev₀ := fun j (hj : j ≤ m) => CharpolyTermCongruence.ev_eq ι R' hs₀ Fw₀ hF₀ hN₀ hℓ₀.ne_zero hj
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [SplittingCongruence.xv, WeightedShifting.tv, hε]
  by_cases him : i ≤ m
  swap
  · simp [SplittingCongruence.xv, WeightedShifting.tv, hi.ne', him, hε]
  rw [CharpolyTermCongruence.heckeValue_eq_satake_eval ι π' b hi.ne' him hc, CharpolyTermCongruence.heckeValue_eq_satake_eval ι π' b hi.ne' him hc₀]
  cases b
  · rw [if_neg (by simp), if_neg (by simp)]
    have t1 := CharpolyTermCongruence.norm_top_heckeCoeff_eq_one R' φ⁻¹ nℓ
    have t2 := CharpolyTermCongruence.norm_top_heckeCoeff_eq_one R' φ₀⁻¹ nℓ₀
    have z : (0 : ℂ) ∉ AutomorphicTensorProduct.sat (π'.loc w) := by
      intro h0
      have e1 := NormFunctor.EsymmOfInverses.ev_top w (AutomorphicTensorProduct.sat (π'.loc w)) hs
      rw [ev m le_rfl, Multiset.prod_eq_zero h0, map_eq_zero_iff ι ι.injective] at e1
      rw [e1, norm_zero] at t1; exact zero_ne_one t1
    have z₀ : (0 : ℂ) ∉ AutomorphicTensorProduct.sat (π'.loc w₀) := by
      intro h0
      have e1 := NormFunctor.EsymmOfInverses.ev_top w₀ (AutomorphicTensorProduct.sat (π'.loc w₀)) hs₀
      rw [ev₀ m le_rfl, Multiset.prod_eq_zero h0, map_eq_zero_iff ι ι.injective] at e1
      rw [e1, norm_zero] at t2; exact zero_ne_one t2
    rw [NormFunctor.EsymmOfInverses.ev_inv w _ hs z him, NormFunctor.EsymmOfInverses.ev_inv w₀ _ hs₀ z₀ him, ev (m - i) (Nat.sub_le _ _), ev m le_rfl,
      ev₀ (m - i) (Nat.sub_le _ _), ev₀ m le_rfl, ← map_div₀, ← map_div₀, RingEquiv.symm_apply_apply,
      RingEquiv.symm_apply_apply, div_eq_mul_inv, div_eq_mul_inv]
    obtain ⟨a1, a2, a3⟩ := key (m - i)
    obtain ⟨b1, -, -⟩ := key m
    refine ⟨CharpolyCongruence.cong_mul hε a2 (by rw [norm_inv, t2, inv_one]) a1 (CharpolyCongruence.cong_inv t1 t2 b1), ?_, ?_⟩
    · rw [norm_mul, norm_inv, t1, inv_one, mul_one]; exact a2
    · rw [norm_mul, norm_inv, t2, inv_one, mul_one]; exact a3
  · rw [if_pos rfl, if_pos rfl, ev i him, ev₀ i him, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
    exact key i
end LocalCongruenceAtPlace
end AutomorphicCohomology
end
end
section
set_option linter.unusedVariables false
namespace AutomorphicCohomology
theorem cong_of_valT (hV : SplittingCongruence.ValueContinuousInFrobenius) : WeightedShifting.GenericValueCongruence.Cong :=
  cong_of CompleteSplittingFrobenius.split_t CyclotomicFrobenius.cyc CyclotomicExtensionRoots.big hV
theorem cong_of_rest (hA : SplittingCongruence.ValueProductOverPlaces) (hG : SplittingCongruence.ValTOf) : WeightedShifting.GenericValueCongruence.Cong :=
  cong_of_valT (SplittingCongruence.valueContinuousInFrobenius_of_congruence KernelNearIdentity.ker_n LocalCongruenceAtPlace.loc_c hA hG)
end AutomorphicCohomology
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace HeckePolynomialCongruence₂
open WeightedShifting WeightedShifting.GenericElementFinitePlaces
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {m : ℕ}
variable {R : Type} [CommRing R] [Algebra (Ol l) R]

theorem hpoly_cong {ℓ ℓ₀ : ℕ} (h : (ℓ : R) = ℓ₀) (N : ℕ) (t : ℕ → R) : UnitarySimilitudeShimura.hpoly N ℓ t = UnitarySimilitudeShimura.hpoly N ℓ₀ t := by
  unfold UnitarySimilitudeShimura.hpoly; rw [h]

theorem genericity_congr_of_natCast_eq {ℓ ℓ₀ : ℕ} (h : (ℓ : R) = ℓ₀) (N : ℕ) (t : ℕ → R) : heckeResultantGenericElement N ℓ t = heckeResultantGenericElement N ℓ₀ t := by
  unfold heckeResultantGenericElement
  rw [UnitarySimilitudeShimura.CC.Pres_aeval, UnitarySimilitudeShimura.CC.Pres_aeval, hpoly_cong h, h]

theorem zpow_cong {u v : (Ol l)ˣ} (h : algebraMap (Ol l) R u = algebraMap (Ol l) R v) (z : ℤ) :
    algebraMap (Ol l) R ((u ^ z : (Ol l)ˣ) : Ol l) = algebraMap (Ol l) R ((v ^ z : (Ol l)ˣ) : Ol l) := by
  have e : Units.map (algebraMap (Ol l) R).toMonoidHom u = Units.map (algebraMap (Ol l) R).toMonoidHom v :=
    Units.ext h
  have e2 := congrArg (fun x : Rˣ => ((x ^ z : Rˣ) : R)) e
  simp only [← map_zpow] at e2
  exact e2

theorem twist_heckeVariable_empty (j : ℤ) (w : Pl L) (i : ℕ) (b : Bool) :
    tw l m ∅ j (tv l m ∅ w i b) =
      C (((qu l w : (Ol l)ˣ) ^ (if b then j * (i : ℤ) else -(j * (i : ℤ))) : (Ol l)ˣ) : Ol l) * tv l m ∅ w i b := by
  unfold tv
  by_cases h0 : i = 0
  · subst h0; cases b <;> simp
  · rw [if_neg h0]
    split_ifs with h
    all_goals first | (simp [tw]; done) | simp_all [tw]

def HeckeDataAgreeAtPlaces (φ φ₀ : HeckeRingGLAwayS l m (∅ : Finset (Pl L)) →ₐ[Ol l] R) (w w₀ : Pl L) : Prop :=
  algebraMap (Ol l) R (qu l w : (Ol l)ˣ) = algebraMap (Ol l) R (qu l w₀ : (Ol l)ˣ) ∧
    ∀ i b, φ (tv l m ∅ w i b) = φ₀ (tv l m ∅ w₀ i b)

theorem alg_C (φ : HeckeRingGLAwayS l m (∅ : Finset (Pl L)) →ₐ[Ol l] R) (c : Ol l) : φ (C c) = algebraMap (Ol l) R c :=
  φ.commutes c

theorem twist_heckeVariable_agree {φ φ₀ : HeckeRingGLAwayS l m (∅ : Finset (Pl L)) →ₐ[Ol l] R} {w w₀ : Pl L} (h : HeckeDataAgreeAtPlaces φ φ₀ w w₀) (j : ℤ) (i : ℕ)
    (b : Bool) : φ (tw l m ∅ j (tv l m ∅ w i b)) = φ₀ (tw l m ∅ j (tv l m ∅ w₀ i b)) := by
  rw [twist_heckeVariable_empty, twist_heckeVariable_empty, map_mul, map_mul, alg_C, alg_C, h.2, zpow_cong h.1]

theorem tw_C (j : ℤ) (c : Ol l) : tw l m (∅ : Finset (Pl L)) j (C c) = C c := (tw l m ∅ j).commutes c

theorem satake_unitaryHeckeOperator_agree {φ φ₀ : HeckeRingGLAwayS l m (∅ : Finset (Pl L)) →ₐ[Ol l] R} {w w₀ : Pl L} (h : HeckeDataAgreeAtPlaces φ φ₀ w w₀)
    (hc : HeckeDataAgreeAtPlaces φ φ₀ (cP w) (cP w₀)) (hs : cP w ≠ w ↔ cP w₀ ≠ w₀) (j : ℤ) (i : ℕ) :
    φ (siegelSatake l m ∅ j (tu l (2 * m) ∅ w i)) = φ₀ (siegelSatake l m ∅ j (tu l (2 * m) ∅ w₀ i)) := by
  unfold tu
  by_cases h0 : i = 0
  · simp [h0]
  by_cases h1 : cP w ≠ w ∧ i ≤ 2 * m
  · rw [if_neg h0, if_neg h0, dif_pos ⟨Finset.notMem_empty w, h1⟩, dif_pos ⟨Finset.notMem_empty w₀, hs.1 h1.1, h1.2⟩]
    simp only [siegelSatake, AlgHom.comp_apply, aeval_X, map_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, twist_heckeVariable_agree h, twist_heckeVariable_agree hc, tw_C, tw_C,
        alg_C, alg_C, map_pow, map_pow, h.1]
    · simp
  · have h' : ¬ (w ∉ (∅ : Finset (Pl L)) ∧ cP w ≠ w ∧ i ≤ 2 * m) := fun h'' => h1 h''.2
    have h'' : ¬ (w₀ ∉ (∅ : Finset (Pl L)) ∧ cP w₀ ≠ w₀ ∧ i ≤ 2 * m) := fun h'' => h1 ⟨hs.2 h''.2.1, h''.2.2⟩
    rw [if_neg h0, if_neg h0, dif_neg h', dif_neg h'']
    simp

theorem gen_fac {φ φ₀ : HeckeRingGLAwayS l m (∅ : Finset (Pl L)) →ₐ[Ol l] R} {w w₀ : Pl L} (h : HeckeDataAgreeAtPlaces φ φ₀ w w₀)
    (hc : HeckeDataAgreeAtPlaces φ φ₀ (cP w) (cP w₀)) (hs : cP w ≠ w ↔ cP w₀ ≠ w₀) (j : ℤ) {ℓ ℓ₀ : ℕ} (hℓ : (ℓ : R) = ℓ₀) :
    φ (siegelSatake l m ∅ j (heckeResultantGenericElement (2 * m) ℓ (tu l (2 * m) ∅ w))) = φ₀ (siegelSatake l m ∅ j (heckeResultantGenericElement (2 * m) ℓ₀ (tu l (2 * m) ∅ w₀))) := by
  have e1 := map_genN₄ (φ.toRingHom.comp (siegelSatake l m ∅ j).toRingHom) (2 * m) ℓ (tu l (2 * m) ∅ w)
  have e2 := map_genN₄ (φ₀.toRingHom.comp (siegelSatake l m ∅ j).toRingHom) (2 * m) ℓ₀ (tu l (2 * m) ∅ w₀)
  refine e1.trans (Eq.trans ?_ e2.symm)
  rw [genericity_congr_of_natCast_eq hℓ]
  congr 1
  funext i
  exact satake_unitaryHeckeOperator_agree h hc hs j i

theorem res_map (φ : HeckeRingGLAwayS l m (∅ : Finset (Pl L)) →ₐ[Ol l] R) (c : Ol l) (ℓ : ℕ) (w : Pl L) :
    φ (Polynomial.resultant (UnitarySimilitudeShimura.hpoly m ℓ fun i => tv l m ∅ w i true)
      ((UnitarySimilitudeShimura.hpoly m ℓ fun i => tv l m ∅ (cP w) i false).comp (Polynomial.C (C c) * Polynomial.X)) m m) =
    Polynomial.resultant (UnitarySimilitudeShimura.hpoly m ℓ fun i => φ (tv l m ∅ w i true))
      ((UnitarySimilitudeShimura.hpoly m ℓ fun i => φ (tv l m ∅ (cP w) i false)).comp
        (Polynomial.C (algebraMap (Ol l) R c) * Polynomial.X)) m m := by
  have e1 := (Polynomial.resultant_map_map φ.toRingHom (f := UnitarySimilitudeShimura.hpoly m ℓ fun i => tv l m ∅ w i true)
    (g := (UnitarySimilitudeShimura.hpoly m ℓ fun i => tv l m ∅ (cP w) i false).comp (Polynomial.C (C c) * Polynomial.X)) (m := m) (n := m)).symm
  refine e1.trans ?_
  rw [Polynomial.map_comp, UnitarySimilitudeShimura.CC.hpoly_map, UnitarySimilitudeShimura.CC.hpoly_map, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  have h3 : φ.toRingHom (C c : HeckeRingGLAwayS l m (∅ : Finset (Pl L))) = algebraMap (Ol l) R c := alg_C φ c
  rw [h3]
  rfl

theorem finprod_equiv {s s₀ : Set (Pl L)} (e : s ≃ s₀) (f f₀ : Pl L → R) (h : ∀ x : s, f x = f₀ (e x)) :
    ∏ᶠ w ∈ s, f w = ∏ᶠ w ∈ s₀, f₀ w := by
  rw [← finprod_set_coe_eq_finprod_mem, ← finprod_set_coe_eq_finprod_mem, ← finprod_comp_equiv e]
  exact finprod_congr h

theorem gr_cong {φ φ₀ : HeckeRingGLAwayS l m (∅ : Finset (Pl L)) →ₐ[Ol l] R} {ℓ ℓ₀ : ℕ} (hp : ℓ.Prime) (hp₀ : ℓ₀.Prime)
    (hℓ : (ℓ : R) = ℓ₀) (e : {w : Pl L // (ℓ : 𝓞 L) ∈ w.asIdeal} ≃ {w : Pl L // (ℓ₀ : 𝓞 L) ∈ w.asIdeal})
    (he : ∀ w h h', (e ⟨cP w, h'⟩).1 = cP (e ⟨w, h⟩).1) (ha : ∀ w h, HeckeDataAgreeAtPlaces φ φ₀ w (e ⟨w, h⟩).1) (j : ℤ) :
    φ (twistedSatakeGeneric l m ∅ j ℓ * twistedBlockResultant l m ∅ j ℓ) = φ₀ (twistedSatakeGeneric l m ∅ j ℓ₀ * twistedBlockResultant l m ∅ j ℓ₀) := by
  have hf := finite_over (L := L) ℓ hp
  have hf₀ := finite_over (L := L) ℓ₀ hp₀
  have hc : ∀ w h, HeckeDataAgreeAtPlaces φ φ₀ (cP w) (cP (e ⟨w, h⟩).1) := fun w h => by
    rw [← he w h ((natCast_mem_conjPlace_iff₃ w ℓ).2 h)]; exact ha _ _
  have hs : ∀ w h, cP w ≠ w ↔ cP (e ⟨w, h⟩).1 ≠ (e ⟨w, h⟩).1 := fun w h => by
    rw [← he w h ((natCast_mem_conjPlace_iff₃ w ℓ).2 h), Ne, Ne, Subtype.val_inj, e.injective.eq_iff, Subtype.mk.injEq]
  unfold twistedSatakeGeneric twistedBlockResultant WeightedShifting.gen
  rw [map_mul, map_mul, map_mul, map_mul, map_natCast, map_natCast, alg_finprod (siegelSatake l m ∅ j) _ _ hf,
    alg_finprod (siegelSatake l m ∅ j) _ _ hf₀, alg_finprod φ _ _ hf, alg_finprod φ _ _ hf, alg_finprod φ₀ _ _ hf₀,
    alg_finprod φ₀ _ _ hf₀]
  congr 1
  · congr 1
    exact finprod_equiv e _ _ fun x => gen_fac (ha x.1 x.2) (hc x.1 x.2) (hs x.1 x.2) j hℓ
  · refine finprod_equiv e _ _ fun x => ?_
    have a1 := ha x.1 x.2
    have a2 := hc x.1 x.2
    rw [res_map, res_map, hpoly_cong hℓ, hpoly_cong hℓ, zpow_cong a1.1]
    exact congrArg₂ (fun s t => Polynomial.resultant (UnitarySimilitudeShimura.hpoly m ℓ₀ s) ((UnitarySimilitudeShimura.hpoly m ℓ₀ t).comp _) m m)
      (funext fun i => a1.2 i true) (funext fun i => a2.2 i false)
end HeckePolynomialCongruence₂
end AutomorphicCohomology
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical Pointwise
noncomputable section
namespace AutomorphicCohomology
namespace PlaceMatchingStatements
def Match : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (ℓ ℓ₀ : ℕ) (P P₀ : Ideal Zb), ℓ.Prime → ℓ₀.Prime →
  MiddleDegreeVanishing.SplitsCompletelyIn L ℓ → MiddleDegreeVanishing.SplitsCompletelyIn L ℓ₀ → P.IsMaximal → P₀.IsMaximal → (ℓ : Zb) ∈ P → (ℓ₀ : Zb) ∈ P₀ →
  ∃ e : {w : Pl L // (ℓ : 𝓞 L) ∈ w.asIdeal} ≃ {w : Pl L // (ℓ₀ : 𝓞 L) ∈ w.asIdeal},
    (∀ w h h', (e ⟨cP w, h'⟩).1 = cP (e ⟨w, h⟩).1) ∧ ∀ w h, ∃ σ : G, TameTaylorWilesSystems.Ov w (σ • P) ∧ TameTaylorWilesSystems.Ov (e ⟨w, h⟩).1 (σ • P₀)
def PlaceF : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (P : Ideal Zb) (ℓ : ℕ) (φ σ : G) (w : Pl L),
  SplittingCongruence.FrAt P ℓ φ → MiddleDegreeVanishing.SplitsCompletelyIn L ℓ → TameTaylorWilesSystems.Ov w (σ • P) →
  IsFrob L (σ • P) (σ * φ * σ⁻¹) ∧ cP w ≠ w ∧ Ideal.absNorm w.asIdeal = ℓ
def CongruentMatricesOnCosets : Prop := ∀ (m : ℕ) (L N : Fld) (l : ℕ) [Fact l.Prime] (R' : Rep m (Ol l)) (k : ℕ), IsRep (Gal L) R' →
  Gal N ≤ Gal L → (∀ g ∈ Gal N, ∀ i j, ‖((AutomorphyLiftingStatement.gen R' g).val - 1) i j‖ ≤ ‖(l : Ql l)‖ ^ k) →
  ∀ a ∈ Gal L, ∀ b ∈ Gal L, a⁻¹ * b ∈ Gal N →
  ∀ i j, ‖(AutomorphyLiftingStatement.gen R' a).val i j - (AutomorphyLiftingStatement.gen R' b).val i j‖ ≤ ‖(l : Ql l)‖ ^ k
end PlaceMatchingStatements
end AutomorphicCohomology
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical Pointwise
noncomputable section
namespace AutomorphicCohomology
namespace TwistValueFactorisation
theorem fac {L : Fld} [NumberField L] {ℓ : ℕ} (hp : ℓ.Prime) (v : Pl L) (h : (ℓ : 𝓞 L) ∈ v.asIdeal) :
    ℓ ∈ (Ideal.absNorm v.asIdeal).primeFactors := by
  have hn : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  refine Nat.mem_primeFactors.2 ⟨hp, ?_, hn⟩
  by_contra hd
  have hm : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 L) ∈ v.asIdeal := Ideal.absNorm_mem v.asIdeal
  have hc : Nat.Coprime ℓ (Ideal.absNorm v.asIdeal) := (Nat.Prime.coprime_iff_not_dvd hp).2 hd
  obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 hc).map (Int.castRingHom (𝓞 L))
  apply v.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← e]
  exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ (by simpa using h))
    (v.asIdeal.mul_mem_left _ (by simpa using hm))
theorem key (N : Fld) (hnm : ∀ g : G, ∀ h ∈ Gal N, g * h * g⁻¹ ∈ Gal N) (σ φ φ₀ : G) (hrel : φ⁻¹ * φ₀ ∈ Gal N) :
    (σ * φ * σ⁻¹)⁻¹⁻¹ * (σ * φ₀ * σ⁻¹)⁻¹ ∈ Gal N := by
  have e : (σ * φ * σ⁻¹)⁻¹⁻¹ * (σ * φ₀ * σ⁻¹)⁻¹ = σ * (φ * (φ⁻¹ * φ₀)⁻¹ * φ⁻¹) * σ⁻¹ := by group
  rw [e]; exact hnm σ _ (hnm φ _ (inv_mem hrel))
theorem theta_eq {L N : Fld} {M : Type} [Monoid M] (θ : G → M) (hθ : ∀ g ∈ Gal L, ∀ h ∈ Gal L, θ (g * h) = θ g * θ h)
    (hNL : Gal N ≤ Gal L) (h1 : ∀ g ∈ Gal N, θ g = 1) (a b : G) (ha : a ∈ Gal L) (hab : a⁻¹ * b ∈ Gal N) :
    θ a = θ b := by
  have := hθ a ha (a⁻¹ * b) (hNL hab)
  rw [mul_inv_cancel_left, h1 _ hab, mul_one] at this
  exact this.symm
theorem valTOf_of (hM : PlaceMatchingStatements.Match) (hP : PlaceMatchingStatements.PlaceF) (hG : PlaceMatchingStatements.CongruentMatricesOnCosets) : SplittingCongruence.ValTOf := by
  intro hK hL hA
  unfold SplittingCongruence.ValueContinuousInFrobenius
  intro m A B' iw L _ _ l _ ι wt J S E₀ R' π' cv θ q₂ l₂ H ℓ₀ hg k
  obtain ⟨hX, -, -, hcv, hθ, hK'⟩ := H
  obtain ⟨N, fN, hLN, hN⟩ := hK m L l R' θ k hX.rep hθ hK'
  obtain ⟨N', fN', gN', hNN', -, -⟩ := CyclotomicExtensionRoots.big N N 1 fN fN Nat.one_pos
  have hNL : Gal N' ≤ Gal L := IntermediateField.fixingSubgroup_antitone (hLN.trans hNN')
  have hN'N : Gal N' ≤ Gal N := IntermediateField.fixingSubgroup_antitone hNN'
  have hnm : ∀ g : G, ∀ h ∈ Gal N', g * h * g⁻¹ ∈ Gal N' := fun g h hh => gN'.2 g (AutomorphyLiftingStatement.Gal_bot g) h hh
  have hm : 0 < m := by have := hX.one; omega
  refine ⟨N', insert l (l₂.primeFactors ∪ (insert q₂ S).biUnion fun v => (Ideal.absNorm v.asIdeal).primeFactors),
    fN', ?_⟩
  intro P₀ P ℓ φ₀ φ F₀ F hB hIne hrel hs hcong
  obtain ⟨hp₀, hs₀, hd₀, hS₀⟩ := hg
  have hℓl : ℓ ≠ l := fun e => hB (e ▸ Finset.mem_insert_self _ _)
  have hℓ₀l : ℓ₀ ≠ l := fun e => hd₀ (e ▸ dvd_mul_right _ _)
  have hS : ∀ v ∈ insert q₂ S, (ℓ : 𝓞 L) ∉ v.asIdeal := fun v hv h =>
    hB (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨v, hv, fac F.2.1 v h⟩)))
  obtain ⟨e, hec, hem⟩ := hM L ℓ ℓ₀ P P₀ F.2.1 hp₀ hs hs₀ F.1 F₀.1 F.2.2.1 F₀.2.2.1
  refine hA m A B' L l ι π' cv ℓ ℓ₀ k hm F.2.1 hp₀ hℓl hℓ₀l hs hs₀ hcong e hec ?_ ?_
  · intro w h i b
    obtain ⟨σ, hw, hw₀⟩ := hem w h
    obtain ⟨f1, c1, n1⟩ := hP L P ℓ φ σ w F hs hw
    obtain ⟨f0, c0, n0⟩ := hP L P₀ ℓ₀ φ₀ σ _ F₀ hs₀ hw₀
    have hwS : w ∉ S := fun hv => hS w (Finset.mem_insert_of_mem hv) h
    have hw0S : (e ⟨w, h⟩).1 ∉ S := fun hv => hS₀ _ (Finset.mem_insert_of_mem hv) (e ⟨w, h⟩).2
    refine hL m L l ι R' π' S w _ _ _ _ _ ℓ ℓ₀ k hm hX.rep hX.sph hX.frob hwS hw0S c1 c0 hw hw₀ f1 f0 F.2.1 hp₀
      hℓl hℓ₀l n1 n0 hcong ?_ i b
    exact hG m L N' l R' k hX.rep hNL (fun g hg => (hN g (hN'N hg)).2) _ (inv_mem f1.1) _ (inv_mem f0.1)
      (key N' hnm σ φ φ₀ hrel)
  · intro w h
    obtain ⟨σ, hw, hw₀⟩ := hem w h
    obtain ⟨f1, c1, n1⟩ := hP L P ℓ φ σ w F hs hw
    obtain ⟨f0, c0, n0⟩ := hP L P₀ ℓ₀ φ₀ σ _ F₀ hs₀ hw₀
    have hq : w ≠ q₂ := fun e' => hS w (by rw [e']; exact Finset.mem_insert_self _ _) h
    have hq0 : (e ⟨w, h⟩).1 ≠ q₂ := fun e' => hS₀ _ (by rw [e']; exact Finset.mem_insert_self _ _) (e ⟨w, h⟩).2
    rw [hcv w _ _ hq hw f1, hcv _ _ _ hq0 hw₀ f0]
    exact theta_eq θ hθ hNL (fun g hg => (hN g (hN'N hg)).1) _ _ (inv_mem f1.1) (key N' hnm σ φ φ₀ hrel)
end TwistValueFactorisation
end AutomorphicCohomology
end
end
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace IntegralMatrixEntryBound
theorem coe_le {l : ℕ} [Fact l.Prime] (x : Ol l) : ‖(x : Ql l)‖ ≤ 1 := by
  have := (Valuation.mem_valuationSubring_iff _ _).1 x.2
  exact_mod_cast this
theorem ent_le {l m : ℕ} [Fact l.Prime] (g : GL (Fin m) (Ol l)) (i t : Fin m) :
    ‖(Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) g).val i t‖ ≤ 1 := by
  change ‖((g.val i t : Ol l) : Ql l)‖ ≤ 1
  exact coe_le _
theorem gen_c : PlaceMatchingStatements.CongruentMatricesOnCosets := by
  intro m L N l _ R' k hR hNL hN a ha b hb hab i j
  have e : (AutomorphyLiftingStatement.gen R' b).val = (AutomorphyLiftingStatement.gen R' a).val * (AutomorphyLiftingStatement.gen R' (a⁻¹ * b)).val := by
    rw [← Units.val_mul]; congr 1
    conv_lhs => rw [show b = a * (a⁻¹ * b) by group]
    simp only [AutomorphyLiftingStatement.gen, hR.1 a ha _ (mul_mem (inv_mem ha) hb), map_mul]
  have e2 : (AutomorphyLiftingStatement.gen R' a).val i j - (AutomorphyLiftingStatement.gen R' b).val i j =
      -∑ t, (AutomorphyLiftingStatement.gen R' a).val i t * ((AutomorphyLiftingStatement.gen R' (a⁻¹ * b)).val - 1) t j := by
    rw [e]
    simp only [Matrix.mul_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, Matrix.one_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  rw [e2, norm_neg]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t _ => ?_
  rw [norm_mul]
  calc _ ≤ 1 * ‖(l : Ql l)‖ ^ k := mul_le_mul (ent_le _ i t) (hN _ hab t j) (norm_nonneg _) zero_le_one
    _ = _ := one_mul _
end IntegralMatrixEntryBound
end AutomorphicCohomology
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical Pointwise
noncomputable section
namespace AutomorphicCohomology
namespace PlaceFactor
theorem place_f : PlaceMatchingStatements.PlaceF := by
  intro L _ _ P ℓ φ σ w F hs hw
  have hbot : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have hmax : (σ • P).IsMaximal := TotallyRealModularity.PairingOfInductions.max_smul σ F.1
  have hmem : (ℓ : Zb) ∈ σ • P := by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have e : σ⁻¹ • (ℓ : Zb) = ℓ := map_natCast (MulSemiringAction.toRingHom G Zb σ⁻¹) ℓ
    rw [e]; exact F.2.2.1
  have hD : CharactersWithLocalConditions.Dec (σ • P) ≤ Gal L := CompleteSplittingFrobenius.dec_of_split L F.2.1 hs _ hmax hmem
  have hφD : φ ∈ CharactersWithLocalConditions.Dec P := by have := F.1; exact CharactersWithLocalConditions.frob_Dec F.2.2.2
  have hcD : σ * φ * σ⁻¹ ∈ CharactersWithLocalConditions.Dec (σ • P) := AutomorphyLiftingStatement.mem_Dec_smul.2 (by simpa [mul_assoc] using hφD)
  have hwl : (ℓ : 𝓞 L) ∈ w.asIdeal := by rw [← hw.2]; exact (CharactersWithLocalConditions.nat_mem_under L (σ • P) ℓ).2 hmem
  have hc := (hs w hwl).1
  refine ⟨⟨hD hcD, fun x => ?_⟩, ArithmeticGroupCohomology.LargeDecompositionPlaces.conjPlace_ne_of_decomposition_le₂ (σ • P) hmax hw.2 hD, ?_⟩
  · rw [hw.2, hc]
    have h1 := F.2.2.2.2 (σ⁻¹ • x)
    have := F.1
    rw [AutomorphyLiftingStatement.card_bot F.2.1 F.1 F.2.2.1] at h1
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow']
    simpa [mul_smul] using h1
  · rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact hc
end PlaceFactor
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology
theorem valTOf_holds (hM : PlaceMatchingStatements.Match) : SplittingCongruence.ValTOf :=
  TwistValueFactorisation.valTOf_of hM PlaceFactor.place_f IntegralMatrixEntryBound.gen_c
end AutomorphicCohomology
end
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicCohomology
namespace PlaceMatchingMap

variable {L : Fld} [NumberField L]

theorem same_under {ℓ : ℕ} (hℓ : ℓ.Prime) (hs : MiddleDegreeVanishing.SplitsCompletelyIn L ℓ) {P P₀ : Ideal Zb} {w : TameTaylorWilesSystems.Pl L}
    (hw : (ℓ : 𝓞 L) ∈ w.asIdeal) {σ τ : G} (h₁ : TameTaylorWilesSystems.Ov w (σ • P)) (h₂ : TameTaylorWilesSystems.Ov w (τ • P)) :
    (σ • P₀).under (𝓞 L) = (τ • P₀).under (𝓞 L) := by
  obtain ⟨h, hh, e⟩ := TameTaylorWilesSystems.TaylorWilesLevels.same_of_over h₁ h₂
  have hx : h * σ * τ⁻¹ ∈ CharactersWithLocalConditions.Dec (τ • P) := by
    rw [AutomorphyLiftingStatement.mem_Dec_smul]
    have q : τ⁻¹ * (h * σ * τ⁻¹) * τ = τ⁻¹ * h * σ := by group
    rw [q, CharactersWithLocalConditions.Dec, MulAction.mem_stabilizer_iff, mul_smul, mul_smul, ← e, inv_smul_smul]
  have hτ : (ℓ : Zb) ∈ τ • P := (TameTaylorWilesSystems.ReducedTraces.natCast_mem_iff_of_over h₂ ℓ).2 hw
  have hg : h * σ * τ⁻¹ ∈ Gal L := CompleteSplittingFrobenius.dec_of_split L hℓ hs (τ • P) h₂.1 hτ hx
  have hm : σ * τ⁻¹ ∈ Gal L := by
    have q : h⁻¹ * (h * σ * τ⁻¹) = σ * τ⁻¹ := by group
    rw [← q]; exact mul_mem (inv_mem hh) hg
  exact (AutomorphyLiftingStatement.Same.under ⟨σ * τ⁻¹, hm, by rw [mul_smul, inv_smul_smul]⟩).symm

theorem ex_sig {ℓ : ℕ} (hℓ : ℓ.Prime) {P : Ideal Zb} (hP : P.IsMaximal) (hmem : (ℓ : Zb) ∈ P) (w : TameTaylorWilesSystems.Pl L)
    (hw : (ℓ : 𝓞 L) ∈ w.asIdeal) : ∃ σ : G, TameTaylorWilesSystems.Ov w (σ • P) := by
  obtain ⟨Q, hQ, e⟩ := WeilDeligneTheory.exists_over L w
  have hQℓ : (ℓ : Zb) ∈ Q := (TameTaylorWilesSystems.ReducedTraces.natCast_mem_iff_of_over (w := w) ⟨hQ, e⟩ ℓ).2 hw
  obtain ⟨g, rfl⟩ := AutomorphyLiftingStatement.same_bot hℓ hP hQ hmem hQℓ
  exact ⟨g, hQ, e⟩

theorem place_unique_of_liesOver {w w' : TameTaylorWilesSystems.Pl L} {Q : Ideal Zb} (h : TameTaylorWilesSystems.Ov w Q) (h' : TameTaylorWilesSystems.Ov w' Q) : w = w' :=
  IsDedekindDomain.HeightOneSpectrum.ext (h.2.symm.trans h'.2)

theorem nat_mem_smul (g : G) (Q : Ideal Zb) (n : ℕ) : (n : Zb) ∈ g • Q ↔ (n : Zb) ∈ Q := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • (n : Zb) = n := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) n
  rw [this]

section mp
variable {ℓ ℓ₀ : ℕ} {P P₀ : Ideal Zb}

def sg (hℓ : ℓ.Prime) (hP : P.IsMaximal) (hmem : (ℓ : Zb) ∈ P)
    (w : {w : TameTaylorWilesSystems.Pl L // (ℓ : 𝓞 L) ∈ w.asIdeal}) : G :=
  (ex_sig hℓ hP hmem w.1 w.2).choose

theorem ov_sg_smul (hℓ : ℓ.Prime) (hP : P.IsMaximal) (hmem : (ℓ : Zb) ∈ P)
    (w : {w : TameTaylorWilesSystems.Pl L // (ℓ : 𝓞 L) ∈ w.asIdeal}) : TameTaylorWilesSystems.Ov w.1 (sg hℓ hP hmem w • P) :=
  (ex_sig hℓ hP hmem w.1 w.2).choose_spec

def mp (hℓ : ℓ.Prime) (hP : P.IsMaximal) (hmem : (ℓ : Zb) ∈ P) (hP₀ : P₀.IsMaximal) (hmem₀ : (ℓ₀ : Zb) ∈ P₀)
    (w : {w : TameTaylorWilesSystems.Pl L // (ℓ : 𝓞 L) ∈ w.asIdeal}) : {w : TameTaylorWilesSystems.Pl L // (ℓ₀ : 𝓞 L) ∈ w.asIdeal} :=
  ⟨@CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L _ (sg hℓ hP hmem w • P₀) (WeilDeligneTheory.max_smul _ hP₀),
    (CharactersWithLocalConditions.nat_mem_under L _ ℓ₀).2 ((nat_mem_smul _ _ _).2 hmem₀)⟩

theorem mp_spec (hℓ : ℓ.Prime) (hs : MiddleDegreeVanishing.SplitsCompletelyIn L ℓ) (hP : P.IsMaximal) (hmem : (ℓ : Zb) ∈ P)
    (hP₀ : P₀.IsMaximal) (hmem₀ : (ℓ₀ : Zb) ∈ P₀) (w : {w : TameTaylorWilesSystems.Pl L // (ℓ : 𝓞 L) ∈ w.asIdeal}) (σ : G)
    (h : TameTaylorWilesSystems.Ov w.1 (σ • P)) : TameTaylorWilesSystems.Ov (mp hℓ hP hmem hP₀ hmem₀ w).1 (σ • P₀) :=
  ⟨WeilDeligneTheory.max_smul σ hP₀, same_under hℓ hs w.2 h (ov_sg_smul hℓ hP hmem w)⟩

end mp

end PlaceMatchingMap
end AutomorphicCohomology
end
end
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PrimeOverConjugatePlace

theorem liesOver_conjPlace_smul_of_not_mem {L : Fld} [NumberField L] [IsCMField L] {s : G} (hs : s ∈ Gal (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp L)) (hk : s ∉ Gal L)
    {w : TameTaylorWilesSystems.Pl L} {Q : Ideal Zb} (h : TameTaylorWilesSystems.Ov w Q) : TameTaylorWilesSystems.Ov (UnitaryLift.cP w) (s • Q) := by
  have := TameTaylorWilesSystems.UnitaryDatumConstruction₂.liesOver_conjPlace_smul h (PolarisedDeformation.kb.maximalReal_eq_maximalReal L ▸ hs) hk
  rwa [UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply] at this

end PrimeOverConjugatePlace

theorem match_holds : PlaceMatchingStatements.Match := by
  intro L _ _ ℓ ℓ₀ P P₀ hℓ hℓ₀ hs hs₀ hP hP₀ hmem hmem₀
  obtain ⟨s, hsk, hsL⟩ := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.exists_s L
  refine ⟨⟨PlaceMatchingMap.mp hℓ hP hmem hP₀ hmem₀, PlaceMatchingMap.mp hℓ₀ hP₀ hmem₀ hP hmem, fun w => ?_, fun w => ?_⟩,
    fun w h h' => ?_, fun w h => ?_⟩
  · apply Subtype.ext
    have o₁ := PlaceMatchingMap.ov_sg_smul hℓ hP hmem w
    have o₂ := PlaceMatchingMap.mp_spec hℓ hs hP hmem hP₀ hmem₀ w _ o₁
    have o₃ := PlaceMatchingMap.mp_spec hℓ₀ hs₀ hP₀ hmem₀ hP hmem _ _ o₂
    exact (PlaceMatchingMap.place_unique_of_liesOver o₁ o₃).symm
  · apply Subtype.ext
    have o₁ := PlaceMatchingMap.ov_sg_smul hℓ₀ hP₀ hmem₀ w
    have o₂ := PlaceMatchingMap.mp_spec hℓ₀ hs₀ hP₀ hmem₀ hP hmem w _ o₁
    have o₃ := PlaceMatchingMap.mp_spec hℓ hs hP hmem hP₀ hmem₀ _ _ o₂
    exact (PlaceMatchingMap.place_unique_of_liesOver o₁ o₃).symm
  · have o₁ := PlaceMatchingMap.ov_sg_smul hℓ hP hmem ⟨w, h⟩
    have o₂ := PlaceMatchingMap.mp_spec hℓ hs hP hmem hP₀ hmem₀ ⟨w, h⟩ _ o₁
    have c₁ := PrimeOverConjugatePlace.liesOver_conjPlace_smul_of_not_mem hsk hsL o₁
    rw [← mul_smul] at c₁
    have c₂ := PlaceMatchingMap.mp_spec hℓ hs hP hmem hP₀ hmem₀ ⟨UnitaryLift.cP w, h'⟩ _ c₁
    have c₃ := PrimeOverConjugatePlace.liesOver_conjPlace_smul_of_not_mem hsk hsL o₂
    rw [← mul_smul] at c₃
    exact PlaceMatchingMap.place_unique_of_liesOver c₂ c₃
  · have o₁ := PlaceMatchingMap.ov_sg_smul hℓ hP hmem ⟨w, h⟩
    exact ⟨_, o₁, PlaceMatchingMap.mp_spec hℓ hs hP hmem hP₀ hmem₀ ⟨w, h⟩ _ o₁⟩

end AutomorphicCohomology

end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace IntegralElementCongruence
open WeightedShifting WeightedShifting.TwistedSatakeEvaluation WeightedShifting.GenericElementFinitePlaces WeightedShifting.GenericValueIndependence HeckePolynomialCongruence₂
variable {L : Fld} [NumberField L] [IsCMField L] {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem unit_nat {ℓ : ℕ} (hp : ℓ.Prime) (hne : ℓ ≠ l) : IsUnit (ℓ : Ol l) := by
  have hc : Nat.Coprime ℓ l := (Nat.coprime_primes hp Fact.out).2 hne
  have hc' : IsCoprime (ℓ : Ol l) (l : Ol l) := Nat.Coprime.cast hc
  obtain ⟨a, b, hab⟩ := hc'
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hab with h | h
  · exact isUnit_of_mul_isUnit_right h
  · exfalso
    have h2 := (isUnit_of_mul_isUnit_right h).map (IsLocalRing.residue (Ol l))
    rw [DworkFamily.G.DworkRationalTraces.res_l] at h2
    exact not_isUnit_zero h2

theorem residueCard_eq_of_splitsCompletely {ℓ : ℕ} (hp : ℓ.Prime) (hne : ℓ ≠ l) (hsp : MiddleDegreeVanishing.SplitsCompletelyIn L ℓ) {w : Pl L} (hw : (ℓ : 𝓞 L) ∈ w.asIdeal) :
    ((qu l w : (Ol l)ˣ) : Ol l) = ℓ := by
  have hN : Ideal.absNorm w.asIdeal = ℓ := by
    rw [← (hsp w hw).1, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hu : IsUnit ((Ideal.absNorm w.asIdeal : ℕ) : Ol l) := by rw [hN]; exact unit_nat hp hne
  unfold qu
  rw [dif_pos hu, IsUnit.unit_spec, hN]

def lft (φ : HeckeRingGLAwayS l m (∅ : Finset (Pl L)) →ₐ[Ol l] Ql l) : HeckeRingGLAwayS l m (∅ : Finset (Pl L)) →ₐ[Ol l] Ol l :=
  aeval fun x => if h : φ (X x) ∈ Ol l then (⟨φ (X x), h⟩ : Ol l) else 0

theorem coe_lft_tv (φ : HeckeRingGLAwayS l m (∅ : Finset (Pl L)) →ₐ[Ol l] Ql l) (w : Pl L) (i : ℕ) (b : Bool)
    (h : ‖φ (tv l m ∅ w i b)‖ ≤ 1) : ((lft φ (tv l m ∅ w i b) : Ol l) : Ql l) = φ (tv l m ∅ w i b) := by
  rw [← DworkFamily.G.DworkRationalTraces.mem_integers_iff_norm_le_one₁₅] at h
  unfold tv at h ⊢
  by_cases h0 : i = 0
  · rw [if_pos h0, map_one, map_one]; rfl
  · rw [if_neg h0] at h ⊢
    by_cases h1 : w ∉ (∅ : Finset (Pl L)) ∧ cP w ≠ w ∧ i ≤ m
    · rw [dif_pos h1] at h ⊢
      rw [lft, aeval_X, dif_pos h]
    · rw [dif_neg h1, map_zero, map_zero]; rfl

theorem apply_gJ_mul_res0_eq_coe_lft (φ : HeckeRingGLAwayS l m (∅ : Finset (Pl L)) →ₐ[Ol l] Ql l) {ℓ : ℕ} (hp : ℓ.Prime)
    (h : ∀ w : Pl L, (ℓ : 𝓞 L) ∈ w.asIdeal → ∀ i b, ‖φ (tv l m ∅ w i b)‖ ≤ 1) (j : ℤ) :
    φ (twistedSatakeGeneric l m ∅ j ℓ * twistedBlockResultant l m ∅ j ℓ) = ((lft φ (twistedSatakeGeneric l m ∅ j ℓ * twistedBlockResultant l m ∅ j ℓ) : Ol l) : Ql l) :=
  gr_cong (φ := φ) (φ₀ := (Algebra.ofId (Ol l) (Ql l)).comp (lft φ)) hp hp rfl (Equiv.refl _) (fun _ _ _ => rfl)
    (fun w hw => ⟨rfl, fun i b => (coe_lft_tv φ w i b (h w hw i b)).symm⟩) j

def Cng (k : ℕ) (x y : Ql l) : Prop := ‖x - y‖ ≤ ‖(l : Ql l)‖ ^ k ∧ ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1

theorem congruentMod_mul {k : ℕ} {a b c d : Ql l} (h : Cng k a b) (h' : Cng k c d) : Cng k (a * c) (b * d) :=
  ⟨CharpolyCongruence.cong_mul (by positivity) h.2.1 h'.2.2 h.1 h'.1,
    by rw [norm_mul]; exact mul_le_one₀ h.2.1 (norm_nonneg _) h'.2.1,
    by rw [norm_mul]; exact mul_le_one₀ h.2.2 (norm_nonneg _) h'.2.2⟩

theorem congruentMod_coe_refl (k : ℕ) (o : Ol l) : Cng k (o : Ql l) (o : Ql l) :=
  ⟨by rw [sub_self, norm_zero]; positivity, (DworkFamily.G.DworkRationalTraces.mem_integers_iff_norm_le_one₁₅ l _).1 o.2, (DworkFamily.G.DworkRationalTraces.mem_integers_iff_norm_le_one₁₅ l _).1 o.2⟩

theorem congruentMod_prod {k : ℕ} {κ : Type} (s : Finset κ) (f g : κ → Ql l) (h : ∀ j ∈ s, Cng k (f j) (g j)) :
    Cng k (∏ j ∈ s, f j) (∏ j ∈ s, g j) := by
  induction s using Finset.induction_on with
  | empty => simpa using congruentMod_coe_refl (l := l) k 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact congruentMod_mul (h a (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mk_iff (k : ℕ) (a b : Ol l) :
    Ideal.Quotient.mkₐ (Ol l) (Ideal.span {(l : Ol l) ^ k}) a = Ideal.Quotient.mkₐ (Ol l) (Ideal.span {(l : Ol l) ^ k}) b ↔
      ‖(a : Ql l) - b‖ ≤ ‖(l : Ql l)‖ ^ k := by
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq, CharpolyCongruence.mem_span]; rfl

theorem congruentMod_generic_mul_resultant {φ φ₀ : HeckeRingGLAwayS l m (∅ : Finset (Pl L)) →ₐ[Ol l] Ql l} {ℓ ℓ₀ k : ℕ} (hp : ℓ.Prime) (hp₀ : ℓ₀.Prime)
    (hne : ℓ ≠ l) (hne₀ : ℓ₀ ≠ l) (hsp : MiddleDegreeVanishing.SplitsCompletelyIn L ℓ) (hsp₀ : MiddleDegreeVanishing.SplitsCompletelyIn L ℓ₀) (hd : (l : ℤ) ^ k ∣ (ℓ : ℤ) - ℓ₀)
    (e : {w : Pl L // (ℓ : 𝓞 L) ∈ w.asIdeal} ≃ {w : Pl L // (ℓ₀ : 𝓞 L) ∈ w.asIdeal})
    (he : ∀ w h h', (e ⟨cP w, h'⟩).1 = cP (e ⟨w, h⟩).1)
    (ha : ∀ w h i b, Cng k (φ (tv l m ∅ w i b)) (φ₀ (tv l m ∅ (e ⟨w, h⟩).1 i b))) (j : ℤ) :
    Cng k (φ (twistedSatakeGeneric l m ∅ j ℓ * twistedBlockResultant l m ∅ j ℓ)) (φ₀ (twistedSatakeGeneric l m ∅ j ℓ₀ * twistedBlockResultant l m ∅ j ℓ₀)) := by
  have h₀ : ∀ w : Pl L, (ℓ₀ : 𝓞 L) ∈ w.asIdeal → ∀ i b, ‖φ₀ (tv l m ∅ w i b)‖ ≤ 1 := fun w hw i b => by
    have := (ha (e.symm ⟨w, hw⟩).1 (e.symm ⟨w, hw⟩).2 i b).2.2
    rwa [Subtype.coe_eta, Equiv.apply_symm_apply] at this
  rw [apply_gJ_mul_res0_eq_coe_lft φ hp (fun w hw i b => (ha w hw i b).2.1), apply_gJ_mul_res0_eq_coe_lft φ₀ hp₀ h₀]
  refine ⟨?_, (congruentMod_coe_refl k _).2.1, (congruentMod_coe_refl k _).2.1⟩
  rw [← mk_iff]
  have hm : Ideal.Quotient.mkₐ (Ol l) (Ideal.span {(l : Ol l) ^ k}) (ℓ : Ol l) =
      Ideal.Quotient.mkₐ (Ol l) (Ideal.span {(l : Ol l) ^ k}) (ℓ₀ : Ol l) :=
    (mk_iff k _ _).2 (by simpa using CharpolyCongruence.nat_cong hd)
  refine gr_cong (φ := (Ideal.Quotient.mkₐ (Ol l) (Ideal.span {(l : Ol l) ^ k})).comp (lft φ))
    (φ₀ := (Ideal.Quotient.mkₐ (Ol l) (Ideal.span {(l : Ol l) ^ k})).comp (lft φ₀)) hp hp₀
    (by simpa only [map_natCast] using hm) e he (fun w hw => ⟨?_, fun i b => ?_⟩) j
  · rw [residueCard_eq_of_splitsCompletely hp hne hsp hw, residueCard_eq_of_splitsCompletely hp₀ hne₀ hsp₀ (e ⟨w, hw⟩).2]; exact hm
  · refine (mk_iff k (lft φ (tv l m ∅ w i b)) (lft φ₀ (tv l m ∅ (e ⟨w, hw⟩).1 i b))).2 ?_
    rw [coe_lft_tv φ w i b (ha w hw i b).2.1, coe_lft_tv φ₀ _ i b (ha w hw i b).2.2]
    exact (ha w hw i b).1

theorem evG_fa_tv_eq_xv (ι : Ql l ≃+* ℂ) (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (w : Pl L) (i : ℕ) (b : Bool) :
    evG m ∅ (fa ι π') (tv l m ∅ w i b) = SplittingCongruence.xv ι π' w i b := by
  have h : evG m ∅ (fa ι π') = thP l ι m ∅ π' := by
    apply MvPolynomial.algHom_ext; intro x
    rw [thP_X, evG, aeval_X]
  rw [h]; rfl

theorem evG_fb_tv_eq_zpow_mul_xv (ι : Ql l ≃+* ℂ) (π' : AutomorphicRepresentationsGL.Cusp L (Fin m)) (cv : Pl L → (Ol l)ˣ) (w : Pl L) (i : ℕ) (b : Bool) :
    evG m ∅ (fb ι π' cv) (tv l m ∅ w i b) =
      (((cv w ^ (if b then ((i : ℕ) : ℤ) else -((i : ℕ) : ℤ)) : (Ol l)ˣ) : Ol l) : Ql l) * SplittingCongruence.xv ι π' w i b := by
  rw [← evG_fa_tv_eq_xv, eval_heckeVariable, eval_heckeVariable]
  by_cases h0 : i = 0
  · subst h0; cases b <;> simp
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : w ∉ (∅ : Finset (Pl L)) ∧ cP w ≠ w ∧ i ≤ m
    · rw [if_pos h1, if_pos h1]; rfl
    · rw [if_neg h1, if_neg h1, mul_zero]

theorem main : SplittingCongruence.ValueProductOverPlaces := by
  intro m A B' L _ _ l _ ι π' cv ℓ ℓ₀ k hm hp hp₀ hne hne₀ hsp hsp₀ hd e he hx hcv
  unfold GenericValueCongruence.val
  rw [thS_generic_element_eq, thS_generic_element_eq]
  refine (congruentMod_prod _ _ _ fun j _ => congruentMod_mul ?_ ?_).1
  · refine congruentMod_generic_mul_resultant hp hp₀ hne hne₀ hsp hsp₀ hd e he (fun w h i b => ?_) j
    rw [evG_fa_tv_eq_xv, evG_fa_tv_eq_xv]; exact hx w h i b
  · refine congruentMod_generic_mul_resultant hp hp₀ hne hne₀ hsp hsp₀ hd e he (fun w h i b => ?_) j
    rw [evG_fb_tv_eq_zpow_mul_xv, evG_fb_tv_eq_zpow_mul_xv, ← hcv w h]
    exact congruentMod_mul (congruentMod_coe_refl k _) (hx w h i b)
end IntegralElementCongruence
end AutomorphicCohomology
end
end
section
namespace AutomorphicCohomology
theorem algC_holds2 : SplittingCongruence.ValueProductOverPlaces := IntegralElementCongruence.main
end AutomorphicCohomology
end
section
namespace WeightedShifting
theorem genBd_main : GenBd :=
  GenericElementBound.genBd_of_nonzero_value_of_congruence AutomorphicCohomology.genericValue_nonzero_holds (AutomorphicCohomology.cong_of_rest AutomorphicCohomology.algC_holds2 (AutomorphicCohomology.valTOf_holds AutomorphicCohomology.match_holds))
end WeightedShifting
end
