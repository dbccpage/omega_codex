import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.SplitFrobeniusDensity
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.WildInertia
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PrincipalSeriesShape
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.Main
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.CommonEigenvectors
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.FreeModule
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.ChebotarevSplitPlaces
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.MatrixUltralimits
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.GoodPlaces
section

open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory Filter

namespace FramedDeformation.CyclotomicSplitFinite
noncomputable section

theorem pow_dvd_residueCard_sub_one_of_decomp_le {F : Fld} [FiniteDimensional ℚ F] {l : ℕ} (hl : l.Prime) {P : Ideal Zb} [P.IsMaximal]
    (hlP : (l : Zb) ∉ P) (n : ℕ) (hc : loc F P ≤ Gal (cyc (l ^ (n + 2)))) :
    l ^ (n + 2) ∣ GaloisComparison.qq F P - 1 := by
  have nfF : NumberField F := nf F
  obtain ⟨φ, hφ⟩ := exists_frob F P
  have hr : ((l ^ (n + 2) : ℕ) : Zb) ∉ P := fun m => hlP
    (Ideal.IsPrime.mem_of_pow_mem inferInstance (n + 2) (by simpa using m))
  have hl0 : l ^ (n + 2) ≠ 0 := pow_ne_zero _ hl.ne_zero
  have : NeZero ((l ^ (n + 2) : ℕ) : Qb) := ⟨by exact_mod_cast hl0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (l ^ (n + 2))
  have h1 : φ ζ = ζ := mem_Gal_cyc.1 (hc (frob_loc hφ)) ζ hζ.pow_eq_one
  have h2 : φ ζ = ζ ^ GaloisComparison.qq F P := frob_root hr hζ.pow_eq_one hφ
  have hq : 1 ≤ GaloisComparison.qq F P := (one_lt_residueCard₁₃ F P).le
  have hz : ζ ≠ 0 := hζ.ne_zero hl0
  have e : ζ ^ (GaloisComparison.qq F P - 1) * ζ = 1 * ζ := by
    rw [← pow_succ, Nat.sub_add_cancel hq, ← h2, h1, one_mul]
  exact (hζ.pow_eq_one_iff_dvd _).1 (mul_right_cancel₀ hz e)

theorem ev_off {F L : Fld} [NumberField L] (hCM : PolarisedDeformation.CM F L) {l : ℕ} (hl : l.Prime) (w : TameTaylorWilesSystems.Pl L)
    (hw : ∀ P, TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P) {q : ℕ} (P : ℕ → Fin q → Ideal Zb)
    (hc : ∀ n i, loc F (P n i) ≤ Gal (cyc (l ^ (n + 2)))) :
    ∀ᶠ n in atTop, ∀ i, ¬ TameTaylorWilesSystems.Ov w (P n i) := by
  have fdF : FiniteDimensional ℚ F := hCM.tr.1
  obtain ⟨P₀, h0, e0⟩ := exists_over L w
  have h1 : 1 < GaloisComparison.qq F P₀ := one_lt_residueCard₁₃ F P₀
  filter_upwards [eventually_ge_atTop (GaloisComparison.qq F P₀)] with n hn i hov
  have : (P n i).IsMaximal := hov.1
  obtain ⟨s, hs, e⟩ := trans_primes L P₀ (P n i) (by rw [e0, hov.2])
  have hq : GaloisComparison.qq F (P n i) = GaloisComparison.qq F P₀ := by
    unfold GaloisComparison.qq; rw [← Same.under (k := F) ⟨s, Gal_anti hCM.le hs, e⟩]
  have d := pow_dvd_residueCard_sub_one_of_decomp_le hl (hw _ hov) n (hc n i)
  rw [hq] at d
  have h2 := Nat.le_of_dvd (by omega) d
  have h3 : n + 2 < l ^ (n + 2) := Nat.lt_pow_self hl.one_lt
  omega

end
end FramedDeformation.CyclotomicSplitFinite
end
section

open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory Filter

namespace FramedDeformation.EventuallyAwayFromPlace
noncomputable section

theorem ev_off {F L : Fld} [NumberField L] (hCM : PolarisedDeformation.CM F L) {l : ℕ} (hl : l.Prime) (w : TameTaylorWilesSystems.Pl L)
    (hw : ∀ P, TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P) {q : ℕ} (P : ℕ → Fin q → Ideal Zb)
    (hc : ∀ n i, loc F (P n i) ≤ Gal (cyc (l ^ (n + 2)))) :
    ∀ᶠ n in atTop, ∀ i P', TameTaylorWilesSystems.Ov w P' → ¬ Same F P' (P n i) := by
  have fdF : FiniteDimensional ℚ F := hCM.tr.1
  obtain ⟨P₀, h0, e0⟩ := exists_over L w
  have h1 : 1 < GaloisComparison.qq F P₀ := one_lt_residueCard₁₃ F P₀
  filter_upwards [eventually_ge_atTop (GaloisComparison.qq F P₀)] with n hn i P' hov hS
  have : P'.IsMaximal := hov.1
  have hmax : (P n i).IsMaximal := by
    obtain ⟨g, -, e⟩ := hS
    rw [e]
    exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)
  obtain ⟨s, hs, e⟩ := trans_primes L P₀ P' (by rw [e0, hov.2])
  have hu := Same.under (k := F) hS
  have hq : GaloisComparison.qq F (P n i) = GaloisComparison.qq F P₀ := by
    unfold GaloisComparison.qq; rw [← hu, ← Same.under (k := F) ⟨s, Gal_anti hCM.le hs, e⟩]
  have hl' : (l : Zb) ∉ P n i := fun m =>
    hw P' hov ((nat_mem_under F P' l).1 (hu ▸ (nat_mem_under F (P n i) l).2 m))
  have d := FramedDeformation.CyclotomicSplitFinite.pow_dvd_residueCard_sub_one_of_decomp_le hl hl' n (hc n i)
  rw [hq] at d
  have h2 := Nat.le_of_dvd (by omega) d
  have h3 : n + 2 < l ^ (n + 2) := Nat.lt_pow_self hl.one_lt
  omega

end
end FramedDeformation.EventuallyAwayFromPlace
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation.BrauerNesbittProof
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

lemma gen_one {H : Subgroup G} {R : Rep m (Ol l)} (hR : IsRep H R) : gen R 1 = 1 := by
  have h := hR.1 1 H.one_mem 1 H.one_mem
  have h' : gen R (1 * 1) = gen R 1 * gen R 1 := by
    simp only [gen, h, map_mul]
  simp only [mul_one] at h'
  exact (mul_eq_left.mp h'.symm)

def hom (H : Subgroup G) (R : Rep m (Ol l)) (hR : IsRep H R) : H →* GL (Fin m) (Ql l) where
  toFun h := gen R h
  map_one' := gen_one hR
  map_mul' a b := by
    show gen R (a.1 * b.1) = gen R a.1 * gen R b.1
    simp only [gen, hR.1 a.1 a.2 b.1 b.2, map_mul]

theorem formsPushforward_statement_holds : FramedDeformation.FormsPushforward.T.BrauerNesbittIrreducible₃ := by
  intro l _ m H R₁ R₂ h₁ h₂ hirr htr
  obtain ⟨X, hX⟩ := DworkFamily.FontaineMazurCoprimeCase.brauerNesbittIrreducibleAnyChar_holds (Ql l) m H (hom H R₁ h₁) (hom H R₂ h₂)
    (fun h => htr h.1 h.2) (fun V hV => hirr V fun h hh v hv => hV ⟨h, hh⟩ v hv)
  exact ⟨X, fun h hh => hX ⟨h, hh⟩⟩

end FramedDeformation.BrauerNesbittProof
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

theorem FramedDeformation.EigensystemDecomposition.decomp_holds (hS : FramedDeformation.FormsPushforward.T.SphericalHeckeFrobeniusTrace) : FramedDeformation.FormsPushforward.T.Decomp := FramedDeformation.EigenspaceDecomposition.decomp_main hS

theorem FramedDeformation.EigensystemDecomposition.trDense_holds : FramedDeformation.FormsPushforward.T.TrDense := FramedDeformation.FrobeniusTraceDensity₂.trDense_main

theorem FramedDeformation.EigensystemDecomposition.splittingBound_holds : FramedDeformation.FormsPushforward.T.BrauerNesbittIrreducible₃ := FramedDeformation.BrauerNesbittProof.formsPushforward_statement_holds

theorem FramedDeformation.EigensystemDecomposition.eigOf_holds : FramedDeformation.FormsPushforward.T.EigOf := by
  intro l _ E _ S _ d ψ χ h0 hsc
  obtain ⟨θ, hθ⟩ := FramedDeformation.CharacterExtensionExists.exists_theta ψ χ h0 hsc
  exact FramedDeformation.EigenvalueOfCharacterExtension.eig_of_theta ((RingHom.mapMatrix (OE E).subtype).comp ψ) χ θ hθ

end
section

open CharactersWithLocalConditions Filter

theorem FramedDeformation.DefiniteUnitaryForms.idx_final : FramedDeformation.DefiniteUnitaryForms.T.Idx := by
  intro l _ E m D _ q Q hD hQ
  have hCM : PolarisedDeformation.CM D.F D.L := hD.cm
  have spec : ∀ x : FramedDeformation.DefiniteUnitaryForms.I₀ D, ∃ P, FramedDeformation.DefiniteUnitaryForms.Good D (FramedDeformation.DefiniteUnitaryForms.frobeniusPlace x) ∧ TameTaylorWilesSystems.Ov (FramedDeformation.DefiniteUnitaryForms.frobeniusPlace x) P ∧
      IsFrob D.L P (FramedDeformation.DefiniteUnitaryForms.frb x) := fun x => Classical.choose_spec x.2
  refine ⟨fun w => ?_, fun w => ?_, fun n g hg N hN => ?_⟩
  · obtain ⟨P, hgd, -⟩ := spec w
    exact FramedDeformation.EventuallyAwayFromPlace.ev_off hCM Fact.out _ hgd.2 (fun n i => (Q n).P i)
      (fun n i => ((hQ n).split i).trans inf_le_right)
  · obtain ⟨P, -, -, hP⟩ := spec w
    exact hP.1
  · obtain ⟨φ, ⟨w, P, hgd, hov, hfr⟩, hT, hN'⟩ :=
      FramedDeformation.ChebotarevSplitPlaces₄.cheb_pt hCM D.T (Finset.univ.image (Q n).P) (l := l) Fact.out hg N hN
    refine ⟨⟨⟨φ, w, P, hgd, hov, hfr⟩, fun i P₁ hov₁ => ?_⟩, hN'⟩
    obtain ⟨P', -, h1, h2⟩ := spec ⟨φ, w, P, hgd, hov, hfr⟩
    exact hT _ P' h1 h2 P₁ hov₁ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem FramedDeformation.DefiniteUnitaryForms.seedEnd_final : FramedDeformation.DefiniteUnitaryForms.T.SeedEnd :=
  FramedDeformation.InitialFormConclusion.seedEnd_asm FramedDeformation.DefiniteUnitaryForms.idx_final FramedDeformation.UltralimitStatements.mLim_holds FramedDeformation.UltralimitStatements.smulTop_holds FramedDeformation.HeckeBaseChangeStatements.freeBC_holds
    FramedDeformation.HeckeBaseChangeStatements.heckeCommutesPushforward_holds FramedDeformation.HeckeBaseChangeStatements.hkSph_holds FramedDeformation.HeckeBaseChangeStatements.sphericalHeckeEigenvalue_holds FramedDeformation.UltralimitStatements.taylorWilesPlacesGood_holds FramedDeformation.UltralimitStatements.eigLim_holds
    FramedDeformation.InitialFormIrreducible.irrSeed_holds FramedDeformation.UltralimitStatements.charOf_holds (FramedDeformation.EigensystemDecomposition.decomp_holds FramedDeformation.HeckeBaseChangeStatements.hkSph_holds)
    FramedDeformation.EigensystemDecomposition.trDense_holds FramedDeformation.EigensystemDecomposition.splittingBound_holds FramedDeformation.EigensystemDecomposition.eigOf_holds

theorem FramedDeformation.DefiniteUnitaryForms.baseEx_final : FramedDeformation.DefiniteUnitaryForms.T.BaseEx :=
  FramedDeformation.BaseLevelHeckeProof.base FramedDeformation.SphericalHeckeComm.sphComm_holds FramedDeformation.GlobalHeckeEqLocal.baseLevel_hecke_statement_holds FramedDeformation.EigenformHeckeComm.eigComm_holds FramedDeformation.TaylorWilesDatumGood.qGood_holds

end
