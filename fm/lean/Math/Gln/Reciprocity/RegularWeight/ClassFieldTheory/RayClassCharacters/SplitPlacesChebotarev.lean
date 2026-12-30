import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.PrincipalElements
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.FrobeniusDensity
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.DirectSystems.SemilinearTowers
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.KernelIntertwining
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalKummerFiniteness
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Dilation
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.CoefficientExtension
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Main
import Gln.Reciprocity.RegularWeight.Families.Classicality.FreeModelExactness
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.ResiduesSeparateBlocks
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.RayClassGroup
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.UnitRankSurjection
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LimitsOfTraces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.EigenvalueMultisets
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open scoped Pointwise

noncomputable section
namespace FramedDeformation
namespace DegreeOneSplitChebotarev


theorem conj_ext (L : Fld) [NumberField L] [IsCMField L] :
    ∃ c : G, c ∉ Gal L ∧ ∀ x : L, c (x : Qb) = ((IsCMField.complexConj L x : L) : Qb) := by
  let ψ : L →+* ℂ := Classical.choice inferInstance
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_ext L ψ
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  have hck : ∀ x : L, c (x : Qb) = ((IsCMField.complexConj L x : L) : Qb) := fun x => by
    apply φ.injective
    rw [hc, hφ x, hφ, IsCMField.complexEmbedding_complexConj]
  refine ⟨c, fun hm => IsCMField.complexConj_ne_one L ?_, hck⟩
  ext x
  rw [AlgEquiv.one_apply, ← hck x]
  exact CharactersWithLocalConditions.mem_Gal.1 hm x x.2

theorem conjPlace_ne_of_degree_one (L : Fld) [NumberField L] [IsCMField L] (P : Ideal Zb) (hP : P.IsMaximal) (hD : Dec P ≤ Gal L)
    (w : Pl L) (hw : P.under (𝓞 L) = w.asIdeal) : cP w ≠ w := by
  obtain ⟨c, hcn, hck⟩ := conj_ext L
  intro h
  have := hP
  have mx : (c⁻¹ • P).IsMaximal := WeilDeligneTheory.smul_max hP _
  have eq : P.under (𝓞 L) = (c⁻¹ • P).under (𝓞 L) := by
    ext y
    have h1 : algebraMap (𝓞 L) Zb (IsCMField.ringOfIntegersComplexConj L y) = c • algebraMap (𝓞 L) Zb y :=
      Subtype.ext (hck y).symm
    have h2 : y ∈ (cP w).asIdeal ↔ IsCMField.ringOfIntegersComplexConj L y ∈ w.asIdeal := Iff.rfl
    have h3 : y ∈ w.asIdeal ↔ y ∈ P.under (𝓞 L) := by rw [hw]
    rw [h] at h2
    rw [← h3, h2, ← hw]
    show algebraMap (𝓞 L) Zb (IsCMField.ringOfIntegersComplexConj L y) ∈ P ↔ algebraMap (𝓞 L) Zb y ∈ c⁻¹ • P
    rw [h1, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
  obtain ⟨g, hgk, e2⟩ := CharactersWithLocalConditions.trans_primes L P (c⁻¹ • P) eq
  have hd : g⁻¹ * c⁻¹ ∈ Dec P := by
    rw [CharactersWithLocalConditions.mem_Dec, mul_smul, e2, inv_smul_smul]
  have : c⁻¹ ∈ Gal L := by
    have := mul_mem hgk (hD hd)
    rwa [mul_inv_cancel_left] at this
  exact hcn (by simpa using inv_mem this)

theorem chebotarevSplitPlaces_holds : Classicality.GaloisRepresentationStatements.ChebotarevSplitPlaces₂ := by
  classical
  intro L _ _ Z g hg M hM
  obtain ⟨B', hB'⟩ := UnitarySimilitudeShimura.FromSplitPrimes.off_of_finite (k := L) Z.finite_toSet
  have h1 := UnitarySimilitudeShimura.Cg.dense_set (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (k := L) B' (inv_mem hg)
  have hO : IsOpen {x : G | g⁻¹ * x⁻¹ ∈ Gal M} :=
    (CharactersWithLocalConditions.isOpen_Gal M).preimage (continuous_const.mul continuous_inv)
  obtain ⟨x, hx, P, hP, o, hD, φ, hφ, rfl⟩ := mem_closure_iff.1 h1 _ hO (by simp)
  let w : Pl L := (UnitarySimilitudeShimura.FromSplitPrimes.pk L P hP).v
  have hw : P.under (𝓞 L) = w.asIdeal := rfl
  exact ⟨w, φ, fun h => hB' P hP o (Finset.mem_coe.2 h), conjPlace_ne_of_degree_one L P hP hD w hw, ⟨P, ⟨hP, hw⟩, hφ⟩,
    by simpa using hx⟩

end DegreeOneSplitChebotarev
end FramedDeformation
end
end
section

namespace Classicality

theorem chebotarevSplitPlaces₃ : Classicality.GaloisRepresentationStatements.ChebotarevSplitPlaces₂ := FramedDeformation.DegreeOneSplitChebotarev.chebotarevSplitPlaces_holds

end Classicality

end
section

namespace Classicality

theorem adjoinVariable_point_holds : AdjoinVariableDefs.AdjPt := FramedDeformation.AdjoinedPoint.adjPt

end Classicality
end
section

open NumberField Filter
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl

noncomputable section
namespace Classicality
namespace GaloisRepresentationAssembly

theorem zero_of_small {p : ℕ} [Fact p.Prime] (z : Ql p) (h : ∀ K : ℕ, ‖z‖ ≤ ‖(p : Ql p)‖ ^ K) : z = 0 := by
  by_contra hz
  have h0 : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 : ‖(p : Ql p)‖ < 1 := by
    have h2 : ‖(p : Ql p)‖ = ‖(p : ℚ_[p])‖ := by
      rw [← PadicAlgCl.norm_extends, map_natCast]
    rw [h2]
    exact Padic.norm_p_lt_one
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one h0 h1
  linarith [h K]

theorem ev_ge {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) (K : ℕ) : ∀ᶠ n in (U : Filter ℕ), K ≤ n :=
  hU (Filter.eventually_cofinite.mpr ((Set.finite_lt_nat K).subset fun _ hn => not_le.mp hn))

theorem pow_mono {p : ℕ} [Fact p.Prime] {a b : ℕ} (h : a ≤ b) : ‖(p : Ql p)‖ ^ b ≤ ‖(p : Ql p)‖ ^ a :=
  pow_le_pow_of_le_one (norm_nonneg _) LevelwiseNormBound.norm_p_le h

theorem ultra3 {p : ℕ} [Fact p.Prime] (a b c d : Ql p) (ε : ℝ) (h1 : ‖a - b‖ ≤ ε) (h2 : ‖b - c‖ ≤ ε)
    (h3 : ‖c - d‖ ≤ ε) : ‖a - d‖ ≤ ε := by
  have e1 : a - d = (a - b) + ((b - c) + (c - d)) := by ring
  rw [e1]
  refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le h1 ?_)
  exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le h2 h3)

theorem asm : GaloisRepresentationStatements.Asm := by
  intro hDn hL hT hMem hUL L _ _ p _ ι U S v V j f hU hS hv hI hq nn wt κ y a hwt hCL
  obtain ⟨hE, hK⟩ := hCL
  choose xK hxK using hK
  have hlv : ∀ K, ∀ᶠ n in (U : Filter ℕ), ∃ (m : ℕ) (σ : Fin m → Rep (nn + 1) (Ol p)) (b : Fin m → ℕ → Ql p) (D : ℕ),
      TraceApproximationFamily.Fam (S n) j (IsCrystallineKilledByPolynomial (PadicHodge.localGaloisComap j L V.P) f (htW ι wt j) κ) σ b ∧ TraceApproximationFamily.AreCloseToTranslatesAtDepth σ b D K (xK K n) a :=
    fun K => (hxK K).1.mono fun n ⟨J, _, P, hP, hQ⟩ =>
      LevelwiseNormBound.limit_of_heckeEigenvalue_approximation hMem hL hT ι U S v V j f hU hS hv hI hq nn wt κ hwt n K (xK K n) a J P hP hQ
  have htot : ∀ K n, ∃ (m : ℕ) (σ : Fin m → Rep (nn + 1) (Ol p)) (b : Fin m → ℕ → Ql p) (D : ℕ),
      (∀ i, IsRep (Gal L) (σ i)) ∧ ((∃ (m : ℕ) (σ : Fin m → Rep (nn + 1) (Ol p)) (b : Fin m → ℕ → Ql p) (D : ℕ),
      TraceApproximationFamily.Fam (S n) j (IsCrystallineKilledByPolynomial (PadicHodge.localGaloisComap j L V.P) f (htW ι wt j) κ) σ b ∧ TraceApproximationFamily.AreCloseToTranslatesAtDepth σ b D K (xK K n) a) →
      TraceApproximationFamily.Fam (S n) j (IsCrystallineKilledByPolynomial (PadicHodge.localGaloisComap j L V.P) f (htW ι wt j) κ) σ b ∧ TraceApproximationFamily.AreCloseToTranslatesAtDepth σ b D K (xK K n) a) := by
    intro K n
    by_cases h : ∃ (m : ℕ) (σ : Fin m → Rep (nn + 1) (Ol p)) (b : Fin m → ℕ → Ql p) (D : ℕ),
      TraceApproximationFamily.Fam (S n) j (IsCrystallineKilledByPolynomial (PadicHodge.localGaloisComap j L V.P) f (htW ι wt j) κ) σ b ∧ TraceApproximationFamily.AreCloseToTranslatesAtDepth σ b D K (xK K n) a
    · obtain ⟨m, σ, b, D, h1⟩ := h
      exact ⟨m, σ, b, D, fun i => (h1.1 i).1, fun _ => h1⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, 0, fun i => Fin.elim0 i, fun h' => absurd h' h⟩
  choose m σ b D hrep hmσ using htot
  have hW : ∀ n (g : G), ∃ (w : {w : Pl L // w ∉ S n ∧ cP w ≠ w}) (φ : G), FrAt w.1 φ ∧ (g ∈ Gal L →
      ∀ k : (Σ K : Fin (n + 1), Fin (m K n)), ‖(gen (σ k.1 n k.2) φ⁻¹).val.trace - (gen (σ k.1 n k.2) g).val.trace‖ ≤
        ‖(p : Ql p)‖ ^ (Finset.univ.sup fun K : Fin (n + 1) => D K n)) := by
    intro n g
    by_cases hg : g ∈ Gal L
    · obtain ⟨w, φ, hw, hc, hfr, hcl⟩ := hDn L p (nn + 1) (Σ K : Fin (n + 1), Fin (m K n))
        (fun k => σ k.1 n k.2) (fun k => hrep _ _ _) (S n) (Finset.univ.sup fun K : Fin (n + 1) => D K n) g hg
      exact ⟨⟨w, hw, hc⟩, φ, hfr, fun _ => hcl⟩
    · obtain ⟨w, φ, hw, hc, hfr, -⟩ := hDn L p (nn + 1) (Σ K : Fin (n + 1), Fin (m K n))
        (fun k => σ k.1 n k.2) (fun k => hrep _ _ _) (S n) 0 1 (Gal L).one_mem
      exact ⟨⟨w, hw, hc⟩, φ, hfr, fun h => absurd h hg⟩
  choose W Φn hW using hW
  have hE' : ∃ E : LocalLiftingRing.Cf p, FiniteDimensional ℚ_[p] E ∧ (∀ γ : ℕ → G, y (fun n => (W n (γ n), 1)) ∈ LocalLiftingRing.OE E) ∧
      ∀ i, a i ∈ LocalLiftingRing.OE E := by
    obtain ⟨E, hEf, hy, ha⟩ := hE
    exact ⟨E, hEf, fun γ => hy _, ha⟩
  have hlev : ∀ K : ℕ, ∃ x : ℕ → G → Ql p, (∀ᶠ n in (U : Filter ℕ), ∃ (J : Type) (_ : Fintype J)
      (σ' : J → Rep (nn + 1) (Ol p)) (b' : J → ℕ → Ql p),
      (∀ i, IsRep (Gal L) (σ' i) ∧ (∀ (w : Pl L) P', w ∉ (S n : Set (Pl L)) → TameTaylorWilesSystems.Ov w P' → Unram L P' (σ' i)) ∧
        (∀ e, ‖b' i e‖ ≤ 1) ∧ IsCrystallineKilledByPolynomial (PadicHodge.localGaloisComap j L V.P) f (htW ι wt j) κ (PadicHodge.localPullbackRep j (σ' i)) (b' i)) ∧
      ∀ Q : MvPolynomial (Gal L ⊕ ℕ) (Ol p),
        (∀ i, MvPolynomial.aeval (Sum.elim (fun g : Gal L => (gen (σ' i) g).val.trace) (b' i)) Q = 0) →
        ‖MvPolynomial.aeval (Sum.elim (fun g : Gal L => x n g) a) Q‖ ≤ ‖(p : Ql p)‖ ^ K) ∧
      ∀ γ : ℕ → G, (∀ n, γ n ∈ Gal L) → ∀ᶠ n in (U : Filter ℕ),
        ‖x n (γ n) - y (fun n => (W n (γ n), 1))‖ ≤ ‖(p : Ql p)‖ ^ K := by
    intro K
    refine ⟨fun n g => xK K n (W n g, 1), ?_, fun γ _ => (hxK K).2 fun n => (W n (γ n), 1)⟩
    filter_upwards [hlv K, ev_ge hU K] with n hn hnK
    obtain ⟨hF, hA⟩ := hmσ K n hn
    refine ⟨Fin (m K n), inferInstance, σ K n, b K n, fun i => ⟨(hF i).1, fun w P' hw hOv => (hF i).2.1 w P' hw hOv,
      (hF i).2.2.1, (hF i).2.2.2⟩, fun Q hQ => ?_⟩
    refine hA (Gal L) (fun g => (W n g, 1)) (fun g => Φn n g) (fun g => g) (fun g => ⟨?_, (hW n g).1, fun i => ?_⟩) Q hQ
    · simp
    · exact le_trans ((hW n g).2 g.2 ⟨⟨K, Nat.lt_succ_of_le hnK⟩, i⟩)
        (pow_mono (Finset.le_sup (f := fun K : Fin (n + 1) => D K n) (Finset.mem_univ ⟨K, Nat.lt_succ_of_le hnK⟩)))
  obtain ⟨r, hSG, hSS, htr, hRF, hRL⟩ := hUL p L U (fun k => (S k : Set (Pl L))) (nn + 1)
    (fun γ => y fun n => (W n (γ n), 1)) a V.P j (IsCrystallineKilledByPolynomial (PadicHodge.localGaloisComap j L V.P) f (htW ι wt j) κ) V.max hI hE' hlev
  refine ⟨r, hSG, hSS, ?_, hRF, hRL⟩
  intro w φ hwφ
  have hφL : ∀ n, φ n ∈ Gal L := fun n => by
    obtain ⟨P, -, hP⟩ := (hwφ n).2.2
    exact hP.1
  rw [htr (fun n => (φ n)⁻¹) (fun n => inv_mem (hφL n))]
  refine sub_eq_zero.mp (zero_of_small _ fun K => ?_)
  obtain ⟨n, h1, h2, h3, hnK⟩ := (((hxK K).2 w).and (((hxK K).2 fun n => (W n (φ n)⁻¹, 1)).and
    ((hlv K).and (ev_ge hU K)))).exists
  obtain ⟨-, hA⟩ := hmσ K n h3
  have h4 := hA (Fin 2) ![w n, (W n (φ n)⁻¹, 1)] ![φ n, Φn n (φ n)⁻¹] (fun _ => (φ n)⁻¹) (by
      intro t
      fin_cases t
      · exact ⟨(hwφ n).1, (hwφ n).2.2, fun i => by simp⟩
      · refine ⟨by simp, (hW n _).1, fun i => ?_⟩
        exact le_trans ((hW n _).2 (inv_mem (hφL n)) ⟨⟨K, Nat.lt_succ_of_le hnK⟩, i⟩)
          (pow_mono (Finset.le_sup (f := fun K : Fin (n + 1) => D K n) (Finset.mem_univ ⟨K, Nat.lt_succ_of_le hnK⟩))))
    (MvPolynomial.X (Sum.inl 0) - MvPolynomial.X (Sum.inl 1)) (fun i => by simp)
  simp at h4
  exact ultra3 _ (xK K n (W n (φ n)⁻¹, 1)) (xK K n (w n)) _ _ (by rw [norm_sub_rev]; exact h2)
    (by rw [norm_sub_rev]; exact h4) h1
end GaloisRepresentationAssembly
end Classicality
end
end
section

noncomputable section
namespace Classicality

theorem galU_of_chebotarevSplitPlaces (hC : GaloisRepresentationStatements.ChebotarevSplitPlaces₂) : T.LimitCuspFormGaloisRep :=
  GaloisRepresentationStatements.galU_of_chebotarev_of_approximation FrobeniusTraceDensity.dense LagrangeInterpolation.lagrangeApproximation_holds FrobeniusTraceIdentity.trFr GaloisRepresentationAssembly.asm hC

end Classicality

end
end
section

namespace Classicality
namespace UnitTorsionInputs
theorem curve : T.Curve := curve_holds baseCh_holds primeAvoidingResidueChar_holds
theorem intPt : T.IntPt := intPt_holds smallOnImageAnnihilator_holds
theorem unitTors : T.UnitTors := unitTors_holds finiteQuotient_holds
theorem rayF : T.RayClassFieldExists := rayClassFieldExists_of_rayClassGroup rayGrp_holds
theorem intAdj : T.IntAdj := intAdj_holds adjoinVariables_tower adjoinVariable_point_holds
theorem galU : T.LimitCuspFormGaloisRep := galU_of_chebotarevSplitPlaces chebotarevSplitPlaces₃
end UnitTorsionInputs
end Classicality
end
