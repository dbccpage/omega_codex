import Gln.Reciprocity.RegularWeight.NumberFields.CyclicTowers.ResidueBoundSplitField
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.NumberFields.CyclicTowers.InertPlaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.JacobiSums.TorusSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnlinkedPrincipalSeries
import Gln.Functoriality.SmallRank.NumberFields.Towers.CyclotomicTotallyRamified
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.UnitaryGroupDatum
import Gln.Reciprocity.RegularWeight.AutomorphicForms.ChangeOfWeight.WeightTwoCongruence
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.EllAdicCoefficients
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryEveryRank.Existence
import Gln.Reciprocity.RegularWeight.AutomorphicForms.ChangeOfWeight.Statement
import Gln.Reciprocity.RegularWeight.AutomorphicForms.ChangeOfWeight.IntegralGroupAlgebra
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingTheorems.TowerPrescribedCompletion
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.AutomorphicModule
import Mathlib.Algebra.Ring.GeomSum
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.W

theorem inertKummerStep_holds : InertKummerStep := by
  intro ℓ L Y S hℓ hL _ hY _ hS
  exact InertPlacesCyclicStep.main ℓ L Y S hℓ hL hY.fin hY.le hY.gal hS

end DeRhamReciprocity.W

end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.W
namespace MaximalIdealOverPrime

lemma ex_max {t : ℕ} (tp : t.Prime) : ∃ P : Ideal Zb, P.IsMaximal ∧ (t : Zb) ∈ P := by
  have hm : (Ideal.span {(t : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 tp).irreducible
  obtain ⟨Q, hQ, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) (Ideal.span {(t : ℤ)})
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (algebraMap ℤ Zb).injective_int]; exact bot_le)
  refine ⟨Q, hQ, ?_⟩
  have : (t : ℤ) ∈ Q.comap (algebraMap ℤ Zb) := e ▸ Ideal.mem_span_singleton_self _
  simpa using this

end MaximalIdealOverPrime

theorem muAdj_holds : MuAdj := by
  intro L Y S fL av
  have := av.fin
  obtain ⟨N, hYN, fN, gN⟩ := PolarisedDeformation.kb.gal_closure Y
  obtain ⟨ℓ, hℓ, hC, hdec⟩ := DworkFamily.Z.existsSplitPrime_holds N (S.sup id) fN gN
  have hNL : Gal N ≤ Gal L := Gal_anti (av.le.trans hYN)
  have hs : ∀ P : Ideal Zb, P.IsMaximal → (ℓ : Zb) ∈ P → PolarisedDeformation.Spl L P := fun P hP h g hg => by
    unfold AutomorphyLiftingStatement.loc at hg
    exact hNL (hdec P hP h (Subgroup.mem_inf.1 hg).1)
  have hnot : ℓ ∉ S := fun h => by
    have := Finset.le_sup (f := id) h
    simp only [id] at this
    omega
  have tw := RootsOfUnityTower.twr_sup_cyc_of_split L ℓ fL hℓ hs
  refine ⟨ℓ, L ⊔ cyc ℓ, hℓ, hnot, tw, (PolarisedDeformation.ke.fieldTower_isUnramifiedCMField_and_le tw fL).1, ?_,
    fun z hz => (le_sup_right : cyc ℓ ≤ L ⊔ cyc ℓ) (IntermediateField.subset_adjoin ℚ _ hz), ?_⟩
  · intro g hg
    obtain ⟨Q, hQ, hℓQ⟩ := MaximalIdealOverPrime.ex_max hℓ
    obtain ⟨h, hI, hh⟩ := PolarisedDeformation.ha.cycTot ℓ hℓ Q hQ hℓQ g⁻¹
    have hY : h ∈ Gal Y := Gal_anti hYN (hdec Q hQ hℓQ (Ideal.inertia_le_stabilizer Q hI))
    have hL : h ∈ Gal L := Gal_anti av.le hY
    refine ⟨g * h, mem_Gal_sup.2 ⟨mul_mem hg hL, ?_⟩, ?_⟩
    · have := inv_mem hh
      simpa [mul_inv_rev] using this
    · simpa using inv_mem hY
  · intro P hP hoff g hg
    obtain ⟨p, hpS, hp, hpP⟩ : ∃ p ∈ S, p.Prime ∧ (p : Zb) ∈ P := by
      unfold Off at hoff
      push Not at hoff
      exact hoff
    have hpl : p ≠ ℓ := fun e => hnot (e ▸ hpS)
    exact mem_Gal_sup.2 ⟨(Subgroup.mem_inf.1 hg).2, unram_cyc hp hℓ hpl P hP hpP (Subgroup.mem_inf.1 hg).1⟩

end DeRhamReciprocity.W

end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
set_option linter.unusedSectionVars false

noncomputable section
namespace DeRhamReciprocity.W
namespace ElementarySymmetricScaling

theorem esymm_mul (c : ℂ) (s : Multiset ℂ) (j : ℕ) : (s.map (c * ·)).esymm j = c ^ j * s.esymm j := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
  rw [← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun t ht => ?_)
  have hc : t.card = j := (Multiset.mem_powersetCard.1 ht).2
  simp only [Function.comp_apply]
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', hc]

theorem coeff_eq {l a : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) (M : Matrix (Fin a) (Fin a) (Ql l)) (c : ℂ)
    (s : Multiset ℂ) (hs : s.card = a) {j : ℕ} (hj : j ≤ a)
    (h : M.charpoly.map ι.toRingHom = (s.map fun α => X - C (c * α)).prod) :
    ι (M.charpoly.coeff (a - j)) = (-1) ^ j * (c ^ j * s.esymm j) := by
  have e1 : (s.map fun α => X - C (c * α)) = (s.map (c * ·)).map (fun t => X - C t) := by
    rw [Multiset.map_map]; rfl
  have e2 := Multiset.prod_X_sub_C_coeff (s.map (c * ·)) (k := a - j) (by simp [hs])
  rw [← e1, Multiset.card_map, hs, Nat.sub_sub_self hj, ← h, Polynomial.coeff_map] at e2
  rw [show ι (M.charpoly.coeff (a - j)) = ι.toRingHom (M.charpoly.coeff (a - j)) from rfl, e2, esymm_mul]

theorem ind_succ {a j : ℕ} (hj : j + 1 ≤ a) :
    LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj a (j + 1)) = LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj a j) + Pi.single (⟨a - 1 - j, by omega⟩ : Fin a) 1 := by
  funext i
  simp only [LocalHarmonicAnalysis.Sph.ind, UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.single_apply,
    Fin.ext_iff]
  split_ifs <;> omega

theorem delta_j {K : Fld} [NumberField K] (v : HeightOneSpectrum (𝓞 K)) {a j : ℕ} (hj : j ≤ a) :
    SymplecticTransfer.δnh v (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj a j)) = SymplecticTransfer.qv v ^ ((j : ℝ) * ((a : ℝ) - j) / 2) := by
  induction j with
  | zero =>
    have : LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj a 0) = 0 := funext fun i => by
      simp only [LocalHarmonicAnalysis.Sph.ind, UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj, Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply]
      split_ifs with h
      · exact absurd h (by have := i.2; omega)
      · rfl
    rw [this, LocalHarmonicAnalysis.Sph.δnh_zero]; simp
  | succ j ih =>
    rw [ind_succ hj, LocalHarmonicAnalysis.Sph.δnh_add, ih (by omega), LocalHarmonicAnalysis.Sph.δnh_single, ← Real.rpow_add (SymplecticTransfer.residueCard_pos₃ v)]
    congr 1
    have e : (((⟨a - 1 - j, by omega⟩ : Fin a) : ℕ) : ℝ) = (a : ℝ) - 1 - j := by
      simp only []
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [e]; push_cast; ring

theorem half_nat (j : ℕ) : ((j * (j - 1) / 2 : ℕ) : ℝ) = (j : ℝ) * ((j : ℝ) - 1) / 2 := by
  have h2 : 2 * (j * (j - 1) / 2) = j * (j - 1) := Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd
  rcases j with _ | k
  · simp
  · have h3 := congrArg (Nat.cast (R := ℝ)) h2
    simp only [Nat.add_sub_cancel] at h3 ⊢
    push_cast at h3 ⊢
    linarith

theorem pow_id (q : ℝ) (hq : 0 < q) (a j : ℕ) :
    (q : ℂ) ^ (j * (j - 1) / 2) * ((q ^ ((j : ℝ) * ((a : ℝ) - j) / 2) : ℝ) : ℂ) =
      ((q : ℂ) ^ (((a : ℂ) - 1) / 2)) ^ j := by
  have e1 : (q : ℂ) ^ (((a : ℂ) - 1) / 2) = ((q ^ (((a : ℝ) - 1) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hq.le]; push_cast; rfl
  rw [e1, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  congr 1
  rw [← Real.rpow_natCast q, ← Real.rpow_add hq, ← Real.rpow_mul_natCast hq.le, half_nat]
  congr 1
  ring
end ElementarySymmetricScaling
end DeRhamReciprocity.W
end
end
section

open scoped Matrix Classical NumberField
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
open AutomorphicComparison (Rp GLv)
open scoped UnitaryBaseChange SimpleTraceFormula TR LocalHarmonicAnalysis
set_option linter.unusedSectionVars false

noncomputable section
namespace DeRhamReciprocity.W
namespace SphericalHeckeOperators
open _root_.TameTaylorWilesSystems hiding Aut

def SphericalAllHecke : Prop := ∀ (l a : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (w : TameTaylorWilesSystems.Pl K) (P : Ideal Zb)
  (ρ : Rp (GLv (Fin a) w)) (R : Rep a (Ol l)) (M : Type) [AddCommGroup M] [Module (Ql l) M]
  (τ : Representation (Ql l) (Gv w a) M) (W : Submodule (Ql l) M), 0 < a → Ov w P → ρ.Good →
  (ρ.Sph → PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι K P R ((AutomorphicTensorProduct.sat ρ).map fun α => Polynomial.X -
    Polynomial.C ((SymplecticTransfer.qv w : ℂ) ^ (((a : ℂ) - 1) / 2) * α)).prod) →
  W ≤ Submodule.span (Ql l) {f | ∃ φ : ρ.Y →ₛₗ[ι.symm.toRingHom] M, (∀ y, φ y ∈ W) ∧
    (∀ h y, φ (ρ.π h y) = τ h (φ y)) ∧ ∃ y, f = φ y} →
  W ⊓ TameTaylorWilesSystems.Iso τ (Kx w a) 1 ≠ ⊥ → Unram K P R ∧ ∀ ϖ φ, Unif ϖ → IsFrob K P φ → ∀ j ≤ a,
    ∀ f ∈ W ⊓ TameTaylorWilesSystems.Iso τ (Kx w a) 1,
      ((-1) ^ j * (Ideal.absNorm w.asIdeal : Ql l) ^ (j * (j - 1) / 2)) •
        hkR τ (Kx w a) (Kx w a) 1 (diagonalPowerOnSet ϖ (firstS a j)) f = (gen R φ⁻¹).val.charpoly.coeff (a - j) • f

theorem sphericalAllHecke_holds : SphericalAllHecke := by
  intro l a _ K _ ι w P ρ R M _ _ τ W ha hw hg hFr hW hne
  have h1 : (fun g : Gv w a => ι ((1 : Gv w a → Ql l) g)) = 1 := by funext; simp
  have LV : ∀ f ∈ W ⊓ Iso τ (Kx w a) 1, ∃ (n : ℕ) (φ : Fin n → (ρ.Y →ₛₗ[ι.symm.toRingHom] M))
      (y : Fin n → ρ.Y), (∀ i, (∀ y, φ i y ∈ W) ∧ ∀ h y, φ i (ρ.π h y) = τ h (φ i y)) ∧
      (∀ i, y i ∈ Iso ρ.π (Kx w a) 1) ∧ f = ∑ i, φ i (y i) := fun f hf => by
    obtain ⟨n, φ, y, a1, a2, a3⟩ := S1.loc_vec ι ρ hg τ (Kx w a) le_rfl S1.principalCongruenceSubgroup_le_maximalCompact 1 rfl
      (fun _ _ _ _ => (mul_one 1).symm) (fun _ _ => rfl) W hW (Submodule.mem_inf.1 hf).1
      (Submodule.mem_inf.1 hf).2
    exact ⟨n, φ, y, a1, fun i => h1 ▸ a2 i, a3⟩
  obtain ⟨f0, hf0, hf00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨n, φ0, y0, -, hy0, hs0⟩ := LV f0 hf0
  obtain ⟨i0, hi0⟩ : ∃ i, y0 i ≠ 0 := by
    by_contra hc; push_neg at hc
    exact hf00 (by rw [hs0]; exact Finset.sum_eq_zero fun i _ => by rw [hc i]; exact map_zero _)
  have hsph : ρ.Sph := ⟨y0 i0, hi0, fun k hk => by
    have := S1.mem_Iso.1 (hy0 i0) k (S1.integralGL_le_Kx hk); simpa using this⟩
  obtain ⟨hU, hch⟩ := hFr hsph
  refine ⟨hU, fun ϖ φ hϖ hφ j hj f hf => ?_⟩
  set c : ℂ := (SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj a j)) : ℂ) * (AutomorphicTensorProduct.sat ρ).esymm j with hc'
  obtain ⟨n, φ', y, hφ', hy, hs⟩ := LV f hf
  have step : hkR τ (Kx w a) (Kx w a) 1 (diagonalPowerOnSet ϖ (firstS a j)) f = ι.symm c • f := by
    rw [hs, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (TameTaylorWilesSystems.finIdx K w a (fun _ => 0) (fun _ => 0) (diagonalPowerOnSet ϖ (firstS a j))).1
    have hk' : hkR ρ.π (Kx w a) (Kx w a) 1 (diagonalPowerOnSet ϖ (firstS a j)) (y i) = c • y i :=
      spherical_hecke_eq_esymm_satake hg hsph hϖ hj (hy i)
    rw [← S1.map_doubleCoset_hecke ι ρ.π τ (φ' i) (hφ' i).2 _ _ 1 1 (fun _ => by simp), hk', map_smulₛₗ]
    rfl
  rw [step, smul_smul]
  congr 1
  apply ι.injective
  obtain ⟨α, -, hα⟩ := sat_spec hg hsph
  have hc := hch φ hφ
  rw [ElementarySymmetricScaling.coeff_eq ι _ _ _ (by rw [hα]; simp [AutomorphicRepresentationsGL.ms]) hj hc, map_mul, RingEquiv.apply_symm_apply, hc',
    ElementarySymmetricScaling.delta_j w hj]
  have e2 : (SymplecticTransfer.qv w : ℂ) = (Ideal.absNorm w.asIdeal : ℂ) := by simp [SymplecticTransfer.qv]
  have key := ElementarySymmetricScaling.pow_id (SymplecticTransfer.qv w) (SymplecticTransfer.residueCard_pos₃ w) a j
  rw [e2] at key
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  rw [e2, ← key]
  ring
end SphericalHeckeOperators
end DeRhamReciprocity.W
end
end
section

open scoped NumberField Classical Matrix
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.W.IwahoriAdmissibleFamily
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.A2 AutomorphyLifting.AdmissibleWeightFixedVector AutomorphyLifting.E.SphericalVectorStep DeRhamReciprocity.W.AdmissibleFamilyExistence
variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem iwahori_le_iwahori (v : TameTaylorWilesSystems.Pl K) : AutomorphicRepresentationsGL.Iw v n ≤ TameTaylorWilesSystems.IwahoriSubgroup₃ v n := (Subgroup.closure_le _).2 fun g hg => by
  have h := SymplecticTransfer.mem_integralGLSubgroup.1 hg.1
  exact ((_root_.TameTaylorWilesSystems.finIdx K v n (fun i => i.val) (fun i => i.val) 1).2.1 g).2
    ⟨fun i j => ⟨(UnitaryFormTowers.norm_le_one_iff_valued_le_one₃ _).1 (h.1 i j), (UnitaryFormTowers.norm_le_one_iff_valued_le_one₃ _).1 (h.2 i j)⟩, fun i j hij => (UnitaryFormTowers.norm_lt_one_iff_valued_lt_one₂ _).1 (hg.2 i j hij)⟩

theorem adm_fam (ι : Ql l ≃+* ℂ) {k m : ℕ} (hm : 0 < m) {Q : Finset (TameTaylorWilesSystems.Pl K)} {isU : TameTaylorWilesSystems.Pl K → Prop}
    (d : ∀ w : TameTaylorWilesSystems.Pl K, PlaceCharactersWithWeights l n w) (hd : ∀ w ∈ Q, IsLocalCharacterFamilyAt ι k m isU w (d w)) (hgd : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) ∅ w)
    (hap : ∀ w ∈ Q, ∀ w' ∈ Q, w ≠ w' → Apart (PolarisedDeformation.kp K) w w') (s : ∀ w, Fin (d w).N) :
    IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q (IwahoriOrPrincipalCongruence l n m) (fun w => (d w).η (s w)) := by
  refine admJ_of_pairwise_apart (fun w hw => ⟨hgd w hw, ?_⟩) hap
  obtain ⟨h1, h2, h3, -⟩ := hd w hw
  by_cases hl : (l : 𝓞 K) ∈ w.asIdeal
  · obtain ⟨ψ, β, hS, -, he⟩ := h1 hl
    rw [JJ_eq_principalCongruenceSubgroup_of_mem hl, he (s w)]; exact one_w1 ι w hm ψ (β (s w)) (hS _)
  · by_cases hu : isU w
    · obtain ⟨χ, hχ, he⟩ := h2 hl hu
      rw [JJ_eq_iwahori_of_not_mem hl, he (s w)]; exact one_iwahori_of_isTameChar w (χ (s w)) (hχ _).1
    · rw [JJ_eq_iwahori_of_not_mem hl, h3 hl hu (s w)]; exact one_triv w

end DeRhamReciprocity.W.IwahoriAdmissibleFamily

namespace DeRhamReciprocity.W
open _root_.TameTaylorWilesSystems hiding Aut
open _root_.TameTaylorWilesSystems.A2 AutomorphyLifting.AdmissibleWeightFixedVector AutomorphyLifting.E.SphericalVectorStep DeRhamReciprocity.W.AdmissibleFamilyExistence DeRhamReciprocity.W.IwahoriAdmissibleFamily

theorem weightChangeIwahori_of (hU1 : UnitaryDatumOneExists) (hC : DefiniteGroupCongruence) (hE : CongruenceExtendsFromDenseSet) (hLT : RegularTameCharacterCombination) (hLP : LocalCharacterCombination) (hO : AutomorphyLifting.E.T.Out0) (hFl : PolarisedDeformation.K.Fl)
    (hLo : PolarisedDeformation.K.Lo) (hAt : AutomorphyLifting.E.At) (hP : SphericalHeckeEigenvalues₂.PrincipalSeriesOfIwahoriVector) (hP' : SphericalHeckeEigenvalues₂.PrincipalSeriesOfType) (hT : SphericalHeckeEigenvalues₂.CongruenceSubgroupTorsionFree) (hG : BaseChangeAndInduction.Glob) : WeightChangeIwahori := by
  intro l n k _ K _ ι π r U U₀ wt hk hr hBf hw hatt hUd hU0d hdisj hUi hU0i hl hout
  have hfd := hr.fd
  have hn0 : 0 < n := by have := hr.one; omega
  obtain ⟨𝒢, h1, hρ, hE1⟩ := hU1 l n K ι hr.one hBf
  obtain ⟨a, ha⟩ := hr.ra
  obtain ⟨𝒟⟩ := hE1 a (wtOk_of_conjSelfDual hr.conjSelfDual₂ ha)
  obtain ⟨𝒟'⟩ := hE1 wt hw
  obtain ⟨x₀, hg₀, hx₀⟩ := 𝒟.desc π ⟨hr.conjSelfDual₂, ha, fun P hP hs => (hr.gd P hP).resolve_left hs⟩
  have hspl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PolarisedDeformation.Spl K P := fun P hP h => (hBf.ell P hP h).1
  have hW := Ws_Wl_of_split (placeSetCondition_union hUd hU0d) hspl
  obtain ⟨Q, hq⟩ := exists_placeRepresentatives (T := ∅) hfd hFl splitPlaces_empty hW (by simp) (by simp) (by simp)
  have hov : ∀ {w : TameTaylorWilesSystems.Pl K} {P}, Ov w P → ((l : 𝓞 K) ∈ w.asIdeal ↔ (l : Zb) ∈ P) := fun {w P} o => by
    rw [← o.2]
    exact nat_mem_under K P l
  obtain ⟨P₀, hP₀, hl₀⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : l.Prime)
  obtain ⟨w₀, hw₀, P₁, o₁, hs₁⟩ := hq.cov P₀ (.inr ⟨hP₀, hl₀⟩)
  have hl₁ : (l : 𝓞 K) ∈ w₀.asIdeal := (hov o₁).2 ((UnitaryFormTowers.same_nat hs₁ l).2 hl₀)
  have hε : (0 : ℝ) < ‖(l : Ql l)‖ ^ k :=
    pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) k
  obtain ⟨m₁, h₁⟩ := 𝒟.deepK _ hε
  obtain ⟨m₂, h₂⟩ := 𝒟'.deepK _ hε
  obtain ⟨m₃, h₃⟩ := hT K w₀ n
  choose m₄ y₄ hy₀ hy₄ using fun w : TameTaylorWilesSystems.Pl K => fix_vec hG π w hn0
  obtain ⟨m, hmdef⟩ : ∃ m, m = m₁ + m₂ + m₃ + Q.sup m₄ + 1 := ⟨_, rfl⟩
  have hm : 0 < m := by omega
  let isU : TameTaylorWilesSystems.Pl K → Prop := fun w => ∃ P, Ov w P ∧ P ∈ U
  have hQU : ∀ w ∈ Q, (l : 𝓞 K) ∉ w.asIdeal → ∀ P, Ov w P → P ∈ U ∪ U₀ := fun w hw h P o =>
    (hq.mem w hw P o).resolve_right fun h' => h ((hov o).2 h'.2)
  have hqP : ∀ w ∈ Q, (l : 𝓞 K) ∈ w.asIdeal → n ≤ Ideal.absNorm w.asIdeal ∧ l ^ k ≤ Ideal.absNorm w.asIdeal :=
    fun w hw h => by
      obtain ⟨P, o⟩ := exists_prime_over_place₂ w
      rw [← S1.residueCard_eq_absNorm₁₀ o]
      exact hl P o.1 ((hov o).1 h)
  have hqT : ∀ w ∈ Q, (l : 𝓞 K) ∉ w.asIdeal → isU w → l ^ (k + n) ∣ Ideal.absNorm w.asIdeal - 1 :=
    fun w hw h hu => by
      obtain ⟨P, o, hPU⟩ := hu
      have h2 := (pow_dvd_residueCard_sub_one (N := k + n) (by omega) inferInstance o.1 (hUd.ne P hPU) (hUi P hPU).2).1
      have h3 : _root_.TameTaylorWilesSystems.residueFieldCard₃ K P = Ideal.absNorm w.asIdeal := S1.residueCard_eq_absNorm₁₀ o
      rwa [h3] at h2
  obtain ⟨d, hd⟩ := fam_ex hLT hLP ι hk hm Q isU hqP hqT
  have hA1 : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q (IwahoriOrPrincipalCongruence l n m) (fun _ _ => (1 : Ql l)) := admissible_iwahoriOrPrincipalCongruence_one hq.gd hq.apart
  have hAs := fun s => adm_fam ι hm d hd hq.gd hq.apart s
  have hsm : Small (Ol l) 𝒢.Δ (𝒢.D.levelAtPlaces Q (IwahoriOrPrincipalCongruence l n m)) := small_level_of_torsionFree 𝒢 Q _ hq.gd (fun w _ => isOpen_iwahoriOrPrincipalCongruence w) hw₀
    fun g hg k hk e => h₃ g (principalCongruenceSubgroupGL_le m₃ (SymplecticTransfer.principalCongruenceSubgroupGL_anti (by omega) (JJ_eq_principalCongruenceSubgroup_of_mem hl₁ ▸ hg))) k hk e
  have hv0 := inf_levelForms_ne_bot_of_fixed_of_spherical 𝒢 𝒟.toUD0 hg₀ hx₀ hq (IwahoriOrPrincipalCongruence l n m) hA1 (fun w hw => by
    by_cases h : (l : 𝓞 K) ∈ w.asIdeal
    · rw [JJ_eq_principalCongruenceSubgroup_of_mem h]
      have hle : m₄ w ≤ m := by
        have : m₄ w ≤ Q.sup m₄ := Finset.le_sup hw
        omega
      exact ⟨y₄ w, hy₀ w, fun g hg => hy₄ w g (SymplecticTransfer.principalCongruenceSubgroupGL_anti hle hg)⟩
    · rw [JJ_eq_iwahori_of_not_mem h]
      obtain ⟨P, o⟩ := exists_prime_over_place₂ w
      have hPW := hQU w hw h P o
      have hI : PolarisedDeformation.HasIwahoriFixedVector π P := hPW.elim (fun h' => (hUi P h').1) (hU0i P)
      obtain ⟨hP, y, h0, hy⟩ := hI
      have e := S1.place_eq_of_over o hP
      subst e
      exact ⟨y, h0, fun g hg => hy g (iwahoriSubgroup_le_iwahoriSubgroup hg)⟩)
    (fun P hP h => hout P hP (fun h' => h (.inl (.inl h'))) (fun h' => h (.inl (.inr h'))) fun h' => h (.inr ⟨hP, h'⟩))
  have hdeep : ∀ u ∈ 𝒢.D.levelAtPlaces Q (IwahoriOrPrincipalCongruence l n m), (∀ i j, ‖(𝒟.ξ u - 1) i j‖ ≤ ‖(l : Ql l)‖ ^ k) ∧
      ∀ i j, ‖(𝒟'.ξ u - 1) i j‖ ≤ ‖(l : Ql l)‖ ^ k := by
    intro u hu''
    obtain ⟨huU, hQu⟩ := (UnitaryFormTowers.mem_levelAtPlaces _ _ _ _).1 hu''
    have key : ∀ m', m' ≤ m → ∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal →
        ∃ w', ¬ Apart (PolarisedDeformation.kp K) w w' ∧ 𝒢.D.p w' u ∈ PrincipalCongruenceSubgroup₅ w' n m' := fun m' hm' w hw => by
      obtain ⟨P, o⟩ := exists_prime_over_place₂ w
      have hlP := (hov o).1 hw
      obtain ⟨w', hw', P', o', hs⟩ := hq.cov P (.inr ⟨o.1, hlP⟩)
      have hl' : (l : 𝓞 K) ∈ w'.asIdeal := (hov o').2 ((UnitaryFormTowers.same_nat hs l).2 hlP)
      exact ⟨w', fun ha => ha P P' o o' (UnitaryFormTowers.same_symm hs),
        principalCongruenceSubgroupGL_le m' (SymplecticTransfer.principalCongruenceSubgroupGL_anti hm' (JJ_eq_principalCongruenceSubgroup_of_mem hl' ▸ hQu w' hw'))⟩
    exact ⟨h₁ u huU (key m₁ (by omega)), h₂ u huU (key m₂ (by omega))⟩
  have hsum : ∀ w ∈ Q, ∀ g ∈ IwahoriOrPrincipalCongruence l n m w, ‖∑ s, (d w).c s * (d w).η s g - 1‖ ≤ ‖(l : Ql l)‖ ^ k :=
    fun w hw g hg => (hd w hw).2.2.2 g hg
  have : ∀ w, Nonempty (Fin (d w).N) := fun w => ⟨⟨0, (d w).pos⟩⟩
  obtain ⟨X₀, D, hD, hDc, hmem, hnear⟩ := hC l n k K ι 𝒢 a wt 𝒟 𝒟' Q (IwahoriOrPrincipalCongruence l n m) (fun w => Fin (d w).N)
    (fun w => (d w).η) (fun w => (d w).c) hn0 hfd h1 hρ hA1 hAs hsm hsum hdeep x₀ hv0
  have hN := hE l n k K X₀ D (𝒟.r x₀) (fun x' => 𝒟'.r x'.1) hn0 hD hDc (𝒟.cont x₀) (fun j => 𝒟'.cont _) hnear
  have hatt0 : AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) (𝒟.r x₀) := hx₀ ▸ 𝒟.att x₀ hg₀
  have hcp := (((hAt l n K ι π (AutomorphyLifting.E.hf n) r).2 hn0 hr.conjSelfDual₂.1 hatt).2.2.2.1 _ hatt0).1
  refine ⟨{j : X₀ // DeRhamReciprocity.Cong K (𝒟'.r j.1) (𝒟.r x₀)}, inferInstance, fun j => 𝒟'.r j.1.1, ?_, fun j => ⟨𝒟'.cont _,
    fun g hg => (j.2 g hg).trans (trace_and_red_charpoly_eq_of_charpoly_eq (hcp g hg)).2.symm, fun hi => ?_⟩⟩
  · intro Qp hQp
    have e : (fun g : Gal K => (r g).val.trace) = fun g : Gal K => (𝒟.r x₀ g).val.trace :=
      funext fun g => (trace_and_red_charpoly_eq_of_charpoly_eq (hcp g g.2)).1
    rw [e]
    exact hN Qp hQp
  · have hg' := 𝒟'.up _ hi
    obtain ⟨s, hs⟩ := hmem j.1.1 j.1.2
    have hm' := 𝒟'.mem _ hg'
    refine ⟨𝒟'.π j.1.1, hm'.conjSelfDual₂, hm'.wt, 𝒟'.att _ hg', fun P hPm => ⟨fun h => ?_, fun hU hU0 hlP =>
      spherical_of_inf_levelForms_ne_bot hO 𝒢 𝒟'.toUD0 hg' hq (hAs s) hs hPm fun h' =>
        h'.elim (fun h'' => h''.elim hU hU0) fun h'' => hlP h''.2⟩, fun P hP0 => ?_⟩
    swap
    ·
      obtain ⟨w, hw, P', o, g, hgg, rfl⟩ := hq.cov P (.inl (.inr hP0))
      have hP'0 : P' ∈ U₀ := (IsStableSplitPrimeSet.isStableSplitPrimeSet_of_dividing hU0d).mem_of_same hP0 (UnitaryFormTowers.same_symm ⟨g, hgg, rfl⟩)
      have hlw : (l : 𝓞 K) ∉ w.asIdeal := fun h => hU0d.ne P' hP'0 ((hov o).1 h)
      have hnu : ¬ isU w := fun ⟨P'', o'', hU''⟩ => by
        have hs : Same (PolarisedDeformation.kp K) P'' P' := by
          have : NumberField.IsCMField K := (UnitaryDatumConstruction₂.placesAndPrimesCM_holds K hfd).some
          obtain ⟨-, -, -, hsame, -⟩ := UnitaryDatumConstruction₂.dict K hfd
          exact (hsame w w P'' P' o'' o).2 (.inl rfl)
        obtain ⟨g', hg', e'⟩ := hs
        have : P' ∈ U := e' ▸ hUd.inv P'' hU'' g' hg'
        exact Set.disjoint_left.1 hdisj this hP'0
      obtain ⟨z, h0, hz⟩ := (hO l n K ι 𝒢 _ 𝒟'.toUD0 Q (IwahoriOrPrincipalCongruence l n m) _ j.1.1 w hg' (hAs s) hs).2 hw (isCompact_JJ w)
      have hI : PolarisedDeformation.HasIwahoriFixedVector (𝒟'.π j.1.1) P' := ⟨o.1, by
        rw [S1.place_eq_of_over o o.1]
        exact ⟨z, h0, fun k hk => by
          rw [hz k (JJ_eq_iwahori_of_not_mem hlw ▸ iwahori_le_iwahori w hk), (hd w hw).2.2.1 hlw hnu (s w)]
          simp⟩⟩
      obtain ⟨-, -, -, -, -, -, -, -, -, -, h11⟩ := hLo n K (𝒟'.π j.1.1) P' hn0 hfd hm'.conjSelfDual₂.1
      exact (h11 g hgg hm'.conjSelfDual₂).2.2.2.1 hI
    refine exists_psu_on_smaller_stable_set hLo hfd hn0 hm'.conjSelfDual₂ hq (Ws_Wl_of_split hUd hspl) (fun w hw P o hPW => ?_) P
      (h.elim .inl fun h' => .inr ⟨hPm, h'⟩) (h.elim (fun h' => .inl (.inl h')) fun h' => .inr ⟨hPm, h'⟩)
    obtain ⟨z, h0, hz⟩ := (hO l n K ι 𝒢 _ 𝒟'.toUD0 Q (IwahoriOrPrincipalCongruence l n m) _ j.1.1 w hg' (hAs s) hs).2 hw (isCompact_JJ w)
    by_cases hlw : (l : 𝓞 K) ∈ w.asIdeal
    · obtain ⟨ψ, β, hS, -, he⟩ := (hd w hw).1 hlw
      refine hP' n K (𝒟'.π j.1.1) w P (pw w m) ψ (β (s w)) hn0 hm'.conjSelfDual₂.1 o (hS _) ⟨z, h0, fun g hg => ?_⟩
      rw [hz g (JJ_eq_principalCongruenceSubgroup_of_mem hlw ▸ (near_iff w hm g).1 hg), he (s w)]
      simp
    · have hPU : P ∈ U := hPW.elim id fun h' => absurd ((hov o).2 h'.2) hlw
      obtain ⟨χ, hχ, he⟩ := (hd w hw).2.1 hlw ⟨P, o, hPU⟩
      refine hP n K (𝒟'.π j.1.1) w P (fun i y => ι (χ (s w) i y)) hn0 hm'.conjSelfDual₂.1 o
        (fun i => S1.tame_map ι ((hχ (s w)).1 i)) (fun i i' hii => ?_) (iso_ne h0 fun g hg => ?_)
      · obtain ⟨y, hy1, hy2⟩ := (hχ (s w)).2.2 i i' hii
        exact ⟨y, hy1, fun e => hy2 (ι.injective e)⟩
      · rw [hz g (JJ_eq_iwahori_of_not_mem hlw ▸ hg), he (s w), S1.map_blockCharacter₂]

end DeRhamReciprocity.W
end
end
section

open scoped Matrix Classical NumberField Topology UnitaryBaseChange SimpleTraceFormula LocalHarmonicAnalysis
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open UnitaryLift (cP)
open UnitaryTraceFormula (A0 StandardMatrixAlgebra HermitianMatrixFrame AlgebraicWeight₂ DefiniteUnitaryForms₂ e0)
open UnitaryTraceFormula.SplitPlaceFrame (pG jG)
open UnitaryTraceFormula.UnitaryOrbitalIntegral (U1)
open UnitaryBaseChange (rationalUnitaryInclusion)
open TameTaylorWilesSystems.UnitaryDatumConstruction₂ (trM cjH)
open AutomorphyLifting.U (FiniteAdelicUnitaryGroup EllAdicCoefficientTransport pV)
open AutomorphyLifting.U.DefiniteUnitaryDeepLevel (xi xi_apply Tm transportMap_injective Tm_equivariant mem_range_Tm_iff)
set_option linter.unusedSectionVars false

noncomputable section
namespace DeRhamReciprocity.W
namespace DeepLevelExistence₂
variable {l : ℕ} [Fact l.Prime]

theorem exists_nhds_norm_conj_sub_one_le {I : Type} [Fintype I] {G : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] {d : ℕ}
    (T : (∀ i, G i) →* Matrix (Fin d) (Fin d) (Ql l)) (hc : ∀ a b, Continuous fun h => T h a b)
    (X : GL (Fin d) (Ql l)) {ε : ℝ} (hε : 0 < ε) : ∃ t : ∀ i, Set (G i), (∀ i, t i ∈ 𝓝 (1 : G i)) ∧
      ∀ h : ∀ i, G i, (∀ i, h i ∈ t i) → ∀ a b, ‖(cjH X (T h) - 1) a b‖ ≤ ε := by
  have hT : Continuous fun h => T h := continuous_matrix hc
  have hW : ∀ᶠ h in 𝓝 (1 : ∀ i, G i), ∀ a b, ‖(cjH X (T h) - 1) a b‖ < ε := by
    refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
    have c : Continuous fun h => ‖(cjH X (T h) - 1) a b‖ :=
      (((continuous_const.matrix_mul hT).matrix_mul continuous_const).sub continuous_const).matrix_elem a b |>.norm
    have e : ‖(cjH X (T 1) - 1) a b‖ = 0 := by
      rw [map_one, map_one, sub_self, Matrix.zero_apply, norm_zero]
    exact Filter.Tendsto.eventually_lt_const (v := 0) hε (c.tendsto' 1 0 e)
  rw [Filter.Eventually, nhds_pi] at hW
  obtain ⟨Is, -, t, ht, hsub⟩ := Filter.mem_pi.1 hW
  exact ⟨t, ht, fun h hh a b => (hsub (fun i _ => hh i) a b).le⟩

theorem exists_deep_level_norm_conj_sub_one_le {E : Fld} [NumberField E] [IsCMField E] {I : Type} [Fintype I] {N d : ℕ} (w : I → TameTaylorWilesSystems.Pl E)
    (T : (∀ i, GL (Fin N) ((w i).adicCompletion E)) →* Matrix (Fin d) (Fin d) (Ql l))
    (hc : ∀ a b, Continuous fun h => T h a b) (X : GL (Fin d) (Ql l)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m, ∀ h : ∀ i, GL (Fin N) ((w i).adicCompletion E), (∀ i, h i ∈ TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ (w i) N m ∨
      ∃ h' ∈ TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ (cP (w i)) N m, h i = OrbitalEulerProduct.ConjugateTransposeInverse (AutomorphyLiftingStatement.cPl_cPl (w i)) h') →
      ∀ a b, ‖(cjH X (T h) - 1) a b‖ ≤ ε := by
  obtain ⟨t, ht, hh⟩ := exists_nhds_norm_conj_sub_one_le (G := fun i => GL (Fin N) ((w i).adicCompletion E)) T hc X hε
  have : ∀ i, ∃ m, (∀ k ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL (w i) (Fin N) m, k ∈ t i) ∧
      ∀ k ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL (cP (w i)) (Fin N) m, OrbitalEulerProduct.ConjugateTransposeInverse (AutomorphyLiftingStatement.cPl_cPl (w i)) k ∈ t i := fun i => by
    obtain ⟨a, ha⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL (ht i)
    have j1 : (OrbitalEulerProduct.ConjugateTransposeInverse (N := N) (AutomorphyLiftingStatement.cPl_cPl (w i))) ⁻¹' t i ∈ 𝓝 1 :=
      (OrbitalEulerProduct.continuous_conjugateTransposeInverse _).continuousAt.preimage_mem_nhds (by rw [map_one]; exact ht i)
    obtain ⟨b, hb⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL j1
    exact ⟨max a b, fun k hk => ha k (SymplecticTransfer.principalCongruenceSubgroupGL_anti (le_max_left _ _) hk),
      fun k hk => hb k (SymplecticTransfer.principalCongruenceSubgroupGL_anti (le_max_right _ _) hk)⟩
  choose m hm using this
  refine ⟨Finset.univ.sup m, fun h h' => hh h fun i => ?_⟩
  have hl : m i ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ i)
  rcases h' i with a | ⟨k, a, e⟩
  · exact (hm i).1 _ (SymplecticTransfer.principalCongruenceSubgroupGL_anti hl (TameTaylorWilesSystems.UnitaryFormTowers.principalCongruence_le_principalCongruenceGL _ a))
  · rw [e]; exact (hm i).2 _ (SymplecticTransfer.principalCongruenceSubgroupGL_anti hl (TameTaylorWilesSystems.UnitaryFormTowers.principalCongruence_le_principalCongruenceGL _ a))
end DeepLevelExistence₂
end DeRhamReciprocity.W
end
end
section

open scoped Matrix Classical NumberField Topology UnitaryBaseChange SimpleTraceFormula LocalHarmonicAnalysis
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open UnitaryLift (cP)
open UnitaryTraceFormula (A0 StandardMatrixAlgebra HermitianMatrixFrame AlgebraicWeight₂ DefiniteUnitaryForms₂ e0)
open UnitaryTraceFormula.SplitPlaceFrame (pG jG)
open UnitaryTraceFormula.UnitaryOrbitalIntegral (U1)
open UnitaryBaseChange (rationalUnitaryInclusion)
open TameTaylorWilesSystems.UnitaryDatumConstruction₂ (trM cjH)
open AutomorphyLifting.U (FiniteAdelicUnitaryGroup EllAdicCoefficientTransport pV)
open AutomorphyLifting.U.DefiniteUnitaryDeepLevel (xi xi_apply Tm transportMap_injective Tm_equivariant mem_range_Tm_iff exists_congruenceSubgroup_norm_sub_one_lt_one)
set_option linter.unusedSectionVars false

noncomputable section
namespace DeRhamReciprocity.W
namespace CoefficientModPower
open DeepLevelExistence₂

def CoefficientsNearOneAtDeepLevel : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (n : ℕ) (ι : Ql l ≃+* ℂ)
  (lw : AlgebraicWeight₂ (A0 K n)) (D : DefiniteUnitaryForms₂ lw), (∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal → cP w ≠ w) →
  ∃ t : EllAdicCoefficientTransport ι D, ∀ ε > (0 : ℝ), ∃ m, ∀ u ∈ U1 D.q, (∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal →
    pV D.q w u ∈ TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ w (n + 1) m ∨ pV D.q (cP w) u ∈ TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ (cP w) (n + 1) m) → ∀ i j, ‖(t.ξ u - 1) i j‖ ≤ ε

theorem coefficientsNearOneAtDeepLevel_holds (h0 : UnitaryTraceFormula.LocalInputs₃) : CoefficientsNearOneAtDeepLevel := by
  intro l _ K _ _ n ι lw D _
  have SA : UnitaryBaseChange.SoftAt (A0 K n) := h0.2.2.2.2.1 K (StandardMatrixAlgebra K (n + 1)) (n + 1) (A0 K n) n.succ_pos
  have hK : IsCompact (U1 D.q : Set (FiniteAdelicUnitaryGroup K n)) := UnitaryTraceFormula.UnitaryOrbitalIntegral.U1_cpt D.q SA
  obtain ⟨pl, ext, c1, c2, -, c4⟩ := (DefiniteUnitaryGroup.tEmb K).1 l
  let t : (A0 K n).I → (K →+* Ql l) := fun i => ι.symm.toRingHom.comp ((A0 K n).φ i)
  let w : (A0 K n).I → TameTaylorWilesSystems.Pl K := fun i => pl (t i)
  let α : ∀ i, GL (Fin (n + 1)) ((w i).adicCompletion K) →* GL (Fin (n + 1)) (Ql l) :=
    fun i => Matrix.GeneralLinearGroup.map (ext (t i))
  let p : FiniteAdelicUnitaryGroup K n →* ∀ i, GL (Fin (n + 1)) ((w i).adicCompletion K) := MonoidHom.pi fun i => pG D.q (w i)
  let e := (Fintype.equivFin (∀ i, Fin (lw.d i))).symm
  let P := TameTaylorWilesSystems.UnitaryDatumConstruction₂.phi ι lw.ξ α
  let S := (trM ι e).comp P
  have hw : ∀ i, ∃ a, DefiniteUnitaryGroup.IsHighestWeightRep a (lw.ξ i) := fun i => ⟨_, lw.hw i⟩
  have hS : ∀ a b, Continuous fun h => S h a b := TameTaylorWilesSystems.UnitaryDatumConstruction₂.cont_T ι lw.ξ α
    (fun i => (Units.continuous_val).matrix_map (c1 _)) hw e
  have hp : Continuous p := continuous_pi fun i =>
    (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ _).comp (D.q.e.continuous.comp continuous_subtype_val)
  obtain ⟨L, fd, hL⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.ex_fin ι lw.ξ α hw e (fun i => t i '' Set.range (Module.finBasis ℚ K))
    (fun i => (Set.finite_range _).image _) fun L fd hQ i x a b =>
      TameTaylorWilesSystems.UnitaryDatumConstruction₂.ext_mem L fd (ext (t i)) (c1 _) (fun y => by
        rw [c2]
        exact TameTaylorWilesSystems.UnitaryDatumConstruction₂.range_sub _ L (fun z hz => hQ i _ ⟨z, hz, rfl⟩) y) _
  obtain ⟨X, hX⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.ex_lat hK (S.comp p) (fun a b => (hS a b).comp hp) L fd fun g a b => hL _ a b
  obtain ⟨m, hm⟩ := exists_congruenceSubgroup_norm_sub_one_lt_one w S hS X
  let τ := P.comp p
  have hr : ∀ γ, τ (rationalUnitaryInclusion γ) = lw.ρ γ := fun γ => by
    ext x y
    refine Finset.prod_congr rfl fun i _ => congrFun (congrFun (congrArg (lw.ξ i) ?_) _) _
    ext u v
    have : (D.q.e (rationalUnitaryInclusion γ).1).val = γ.1.val.map (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) := by
      rw [D.qe]; exact UnitaryTraceFormula.MatrixAlgebraLatticeDatum.e0_rat γ.1
    show ι (ext (t i) (AutomorphicRepresentationsGL.ev _ ((D.q.e (rationalUnitaryInclusion γ).1).val u v))) = (A0 K n).φ i (γ.1.val u v)
    rw [this]
    exact (congrArg ι (c2 (t i) (γ.1.val u v))).trans (ι.apply_symm_apply _)
  have ne' : ∀ i, Nonempty (Fin (lw.d i)) := fun i => by
    obtain ⟨-, -, v, v0, -⟩ := lw.hw i
    by_contra hc
    exact v0 (funext fun j => (hc ⟨j⟩).elim)
  have ne : Nonempty (∀ i, Fin (lw.d i)) := ⟨fun i => (ne' i).some⟩
  have cov : ∀ (m : ℕ) (u : FiniteAdelicUnitaryGroup K n), u ∈ U1 D.q → (∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal →
      pV D.q w u ∈ TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ w (n + 1) m ∨ pV D.q (cP w) u ∈ TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ (cP w) (n + 1) m) → ∀ k,
      p u k ∈ TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ (w k) (n + 1) m ∨ ∃ h' ∈ TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ (cP (w k)) (n + 1) m,
        p u k = OrbitalEulerProduct.ConjugateTransposeInverse (AutomorphyLiftingStatement.cPl_cPl (w k)) h' := fun m u _ hu k => by
    rcases hu (w k) ((c4 _).2 ⟨_, rfl⟩) with a | a
    · exact .inl a
    · exact .inr ⟨_, a, OrbitalEulerProduct.mem_finiteAdelicUnitary_iff_localComponent.1 (UnitaryTraceFormula.SplitPlaceFrame.e_mem D.q u) _ _ (AutomorphyLiftingStatement.cPl_cPl _)⟩
  have hE : ∀ ε > (0 : ℝ), ∃ m', ∀ u ∈ U1 D.q, (∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal →
      pV D.q w u ∈ TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ w (n + 1) m' ∨ pV D.q (cP w) u ∈ TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ (cP w) (n + 1) m') →
      ∀ i j, ‖(xi ι e τ X u - 1) i j‖ ≤ ε := fun ε hε => by
    obtain ⟨m', hm'⟩ := exists_deep_level_norm_conj_sub_one_le w S hS X hε
    exact ⟨m', fun u hu' hu i j => hm' (p u) (cov m' u hu' hu) i j⟩
  refine ⟨{ d := _, pos := Fintype.card_pos, ξ := xi ι e τ X, zero := fun h => ?_, ξ1 := fun g hg => ?_,
            int := ⟨L, fd, hX⟩, deep := ⟨m, fun u hu' hu i j => hm (p u) (cov m u hu' hu) i j⟩,
            T := Tm ι e τ X D.i, inj := transportMap_injective D.af.1, eqv := Tm_equivariant D.af.2.2,
            rng := mem_range_Tm_iff rationalUnitaryInclusion lw.ρ hr D.af.2.1 }, hE⟩
  · have hd : ∀ i, lw.d i = 1 ∧ ∀ g, lw.ξ i g = 1 := fun i =>
      UnitaryTraceComparison.Wt.trivial_of_highestWeight_zero _ _ _ (by have := lw.hw i; rw [h] at this; exact this)
    have hu : ∀ a b : ∀ i, Fin (lw.d i), a = b := fun a b => funext fun i => Fin.ext (by
      have := (hd i).1; have := (a i).2; have := (b i).2; omega)
    have h1 : ∀ g, τ g = 1 := fun g => by
      ext a b
      rw [hu a b, Matrix.one_apply_eq]
      refine Finset.prod_eq_one fun i _ => ?_
      change lw.ξ i _ _ _ = 1
      rw [(hd i).2]
      exact Matrix.one_apply_eq _
    refine ⟨Fintype.card_eq_one_iff.2 ⟨ne.some, fun y => hu _ _⟩, MonoidHom.ext fun g => ?_⟩
    rw [xi_apply, h1, map_one, mul_one, Units.mul_inv, MonoidHom.one_apply]
  · have h1 : p g = 1 := funext fun i => hg _ ((c4 _).2 ⟨_, rfl⟩)
    have h2 : τ g = 1 := by
      change P (p g) = 1
      rw [h1, map_one]
    rw [xi_apply, h2, map_one, mul_one, Units.mul_inv]
end CoefficientModPower
end DeRhamReciprocity.W
end
end
section

open scoped Matrix Classical NumberField Topology UnitaryBaseChange SimpleTraceFormula LocalHarmonicAnalysis
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Filter
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open UnitaryTraceFormula (A0 StandardMatrixAlgebra HermitianMatrixFrame AlgebraicWeight₂ DefiniteUnitaryForms₂ e0 IsSplitLocalComponent IsSphericalAtInertPlaces Kw)
open UnitaryTraceFormula.SplitPlaceFrame (pG jG FixesSphericalVector)
open UnitaryTraceFormula.UnitaryOrbitalIntegral (U1)
open UnitaryBaseChange (IsIrreducibleSubrepresentation rationalUnitaryInclusion)
set_option linter.unusedSectionVars false

noncomputable section
namespace DeRhamReciprocity.W
namespace UnitaryDatumConstruction
open _root_.TameTaylorWilesSystems hiding Aut
open AutomorphyLifting.U (IsGaloisRepresentationOfConstituent EllAdicCoefficientTransport UnitaryGroupBasicProperties FiniteAdelicUnitaryGroup RationalUnitarySubgroup iV pV k1)
open AutomorphyLifting.U.DefiniteUnitaryDatum (ConstituentsWithBaseChange TransportedSubmodule xi1 deep' stab' span' sph' glob' span_map act_T T_tr)
open AutomorphyLifting.E (UD0 IsAttachedHalfExponent hf)
open AutomorphyLifting (IsConjSelfDualSphericalInert)
variable {K : Fld} [NumberField K] [IsCMField K] {n l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ}
  {lw : AlgebraicWeight₂ (A0 K n)} {D : DefiniteUnitaryForms₂ lw}

theorem norm_coefficient_sub_one_le_of_deep_level (t : EllAdicCoefficientTransport ι D) (h : UnitaryGroupBasicProperties D.q) {m : ℕ} {ε : ℝ} (hm : ∀ u ∈ U1 D.q, (∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal →
      pV D.q w u ∈ PrincipalCongruenceSubgroup₅ w (n + 1) m ∨ pV D.q (cP w) u ∈ PrincipalCongruenceSubgroup₅ (cP w) (n + 1) m) → ∀ i j, ‖(t.ξ u - 1) i j‖ ≤ ε) :
    ∀ u ∈ U1 D.q, (∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal →
      ∃ w', ¬ Apart (PolarisedDeformation.kp K) w w' ∧ pV D.q w' u ∈ PrincipalCongruenceSubgroup₅ w' (n + 1) m) → ∀ i j, ‖(t.ξ u - 1) i j‖ ≤ ε := by
  intro u hu hp
  refine hm u hu fun w hw => ?_
  obtain ⟨w', na, hk⟩ := hp w hw
  have : w' = w ∨ w' = cP w := by
    by_contra c
    exact na ((h.ap w w').2 (not_or.1 c))
  rcases this with rfl | rfl
  · exact .inl hk
  · exact .inr hk

theorem sphericalHecke_eq_charpoly_coeff_smul (t : EllAdicCoefficientTransport ι D) (hF : SphericalHeckeOperators.SphericalAllHecke) (hL : AutomorphyLifting.U.T.Loc) (h : UnitaryGroupBasicProperties D.q)
    (split : ∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal → cP w ≠ w)
    {Y : Submodule ℂ D.M.Y} (i1 : IsIrreducibleSubrepresentation D.M Y) {r : Rep (n + 1) (Ol l)} {σ : ∀ w : TameTaylorWilesSystems.Pl K, Rp (GLv (Fin (n + 1)) w)}
    (g : IsGaloisRepresentationOfConstituent ι D Y r σ) {w : TameTaylorWilesSystems.Pl K} {P : Ideal Zb} (hw : Gd (PolarisedDeformation.kp K) ∅ w) (hO : Ov w P)
    (hl : (l : 𝓞 K) ∉ w.asIdeal) (hl' : (l : Zb) ∉ P) :
    ∀ ϖ φ, Unif ϖ → IsFrob K P φ → ∀ j ≤ n + 1,
      ∀ f ∈ TransportedSubmodule t Y ⊓ Iso (h.fac.tr w (Ql l) (Fin 1 × Fin t.d)) (Kx w (n + 1)) 1,
      ((-1) ^ j * (Ideal.absNorm w.asIdeal : Ql l) ^ (j * (j - 1) / 2)) •
        hkR (h.fac.tr w (Ql l) (Fin 1 × Fin t.d)) (Kx w (n + 1)) (Kx w (n + 1)) 1 (diagonalPowerOnSet ϖ (firstS (n + 1) j)) f =
          (gen r φ⁻¹).val.charpoly.coeff (n + 1 - j) • f := by
  intro ϖ φ hϖ hφ j hj f hf
  by_cases hne : TransportedSubmodule t Y ⊓ Iso (h.fac.tr w (Ql l) (Fin 1 × Fin t.d)) (Kx w (n + 1)) 1 = ⊥
  · rw [hne] at hf
    rw [(Submodule.mem_bot _).1 hf]
    simp
  have c := (h.gd w).1 hw
  have lo := g.loc w c
  exact (hF l (n + 1) K ι w P (σ w) r _ (h.fac.tr w (Ql l) (Fin 1 × Fin t.d)) (TransportedSubmodule t Y) (Nat.succ_pos n) hO lo.1
    (fun hs => g.sph w P c hO hl' hs)
    (span_map t (fun g => h.fac.tr w (Ql l) (Fin 1 × Fin t.d) g) (T_tr t h split hw hl)
      ((hL K n lw D Y w i1 c).2 _ lo)) hne).2 ϖ φ hϖ hφ j hj f hf

theorem ud1 (hS : AutomorphyLifting.U.T.Span) (hL : AutomorphyLifting.U.T.Loc) (hGl : AutomorphyLifting.U.T.Glob) (hG : AutomorphyLifting.E.T.Gal) (hF : SphericalHeckeOperators.SphericalAllHecke)
    (hp : ∀ (w : TameTaylorWilesSystems.Pl K) (P : Ideal Zb), Ov w P → ((l : Zb) ∈ P ↔ (l : 𝓞 K) ∈ w.asIdeal))
    (c0 : Cusp K (Fin (n + 1))) (h : UnitaryGroupBasicProperties D.q) (t : EllAdicCoefficientTransport ι D)
    (hε : ∀ ε > (0 : ℝ), ∃ m, ∀ u ∈ U1 D.q, (∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal →
      pV D.q w u ∈ PrincipalCongruenceSubgroup₅ w (n + 1) m ∨ pV D.q (cP w) u ∈ PrincipalCongruenceSubgroup₅ (cP w) (n + 1) m) → ∀ i j, ‖(t.ξ u - 1) i j‖ ≤ ε)
    (bf : AutomorphyLifting.IsDefiniteUnitaryBaseField l (n + 1) K)
    (split : ∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal → cP w ≠ w) : Nonempty (UnitaryDatumOne (h.gr l) ι lw.a) := by
  obtain ⟨G1, G2⟩ := hG l K n ι lw D bf
  have key : ∀ x : ConstituentsWithBaseChange D, ∃ (r : Rep (n + 1) (Ol l)) (σ : ∀ w : TameTaylorWilesSystems.Pl K, Rp (GLv (Fin (n + 1)) w)),
      IsGaloisRepresentationOfConstituent ι D x.1.1 r σ ∧ (∀ π, x.1.2 = some π → IsConjSelfDualSphericalInert lw.a π ∧ IsAttachedHalfExponent π ι (hf (n + 1)) r) ∧
        (x.1.2 = none → ¬ Irr (CharactersWithLocalConditions.Gal K) (gen r)) := by
    rintro ⟨⟨Y, o⟩, h1, h2, h3, h4⟩
    cases o with
    | none =>
      obtain ⟨r, σ, g, ni⟩ := (G2 Y h1 h2).2 (h4 rfl)
      exact ⟨r, σ, g, fun π e => by simp at e, fun _ => ni⟩
    | some π =>
      obtain ⟨m, r, g, a⟩ := (G2 Y h1 h2).1 π (h3 π rfl)
      exact ⟨r, _, g, fun π' e => by obtain rfl := Option.some.inj e; exact ⟨m, a⟩, fun e => by simp at e⟩
  choose r σ hx h1 h2 using key
  have bc : ∀ x : ConstituentsWithBaseChange D, (∃ π, x.1.2 = some π) → D.IsUnitaryBaseChange₃ x.1.1 (x.1.2.getD c0) := by
    rintro x ⟨π, e⟩
    rw [e]
    exact x.2.2.2.1 π e
  exact ⟨{
    d := t.d
    pos := t.pos
    ξ := t.ξ
    zero := t.zero
    ξ1 := fun w hw hl g => xi1 t h split hw hl g
    int := t.int
    deep := let ⟨m, hm⟩ := t.deep; ⟨m, deep' t h hm⟩
    X := ConstituentsWithBaseChange D
    V := fun x => TransportedSubmodule t x.1.1
    stab := fun x w _ g f hf => stab' t h x.2.1 w g hf
    span := fun Q J η ad => span' t hS h ad
    r := r
    cont := fun x => (hx x).cont
    ss := fun x => (hx x).ss
    pol := fun x => (hx x).pol
    inert := fun x P hP hn => (hx x).inert P hP hn
    sph := fun x w P hw hO hl hne => sph' t (AutomorphyLifting.U.sphericalHeckeEigenvalueIsotypic_holds) hL h split x.2.1 (hx x) hw hO
      (fun c => hl ((hp w P hO).2 c)) hl hne
    gd := fun x => ∃ π, x.1.2 = some π
    π := fun x => x.1.2.getD c0
    up := fun x hi => by
      cases e : x.1.2 with
      | none => exact absurd hi (h2 x e)
      | some π => exact ⟨π, rfl⟩
    mem := fun x hg => by
      obtain ⟨π, e⟩ := hg
      show IsConjSelfDualSphericalInert lw.a (x.1.2.getD c0)
      rw [e]
      exact (h1 x π e).1
    att := fun x hg => by
      obtain ⟨π, e⟩ := hg
      show IsAttachedHalfExponent (x.1.2.getD c0) ι (hf (n + 1)) (r x)
      rw [e]
      exact (h1 x π e).2
    desc := fun s hs => by
      obtain ⟨Y, i1, i2, b⟩ := G1 s hs
      exact ⟨⟨(Y, some s), i1, i2, fun π e => by obtain rfl := Option.some.inj e; exact b,
        fun e => by simp at e⟩, ⟨s, rfl⟩, rfl⟩
    loc := fun x w hg hw => span_map t (fun g => h.fac.act (m := 1) t.ξ w g)
      (fun g y => (act_T t h w g y).symm)
      ((hL K n lw D _ w x.2.1 ((h.gd w).1 hw)).2 _ ((bc x hg).2.2 w ((h.gd w).1 hw)))
    glob := fun x Q J η hg ad hI hS' => glob' t hGl h x.2.1 x.2.2.1 (bc x hg) ad hI hS'
    deepK := fun ε hε' => let ⟨m, hm⟩ := hε ε hε'; ⟨m, norm_coefficient_sub_one_le_of_deep_level t h hm⟩
    sphA := fun x w P hw hO hl ϖ φ hϖ hφ j hj f hf' => sphericalHecke_eq_charpoly_coeff_smul t hF hL h split x.2.1 (hx x) hw hO
      (fun c => hl ((hp w P hO).2 c)) hl ϖ φ hϖ hφ j hj f hf' }⟩
end UnitaryDatumConstruction
end DeRhamReciprocity.W
end
end
section

open scoped Matrix Classical NumberField
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open UnitaryLift (cP)
set_option linter.unusedSectionVars false

noncomputable section
namespace DeRhamReciprocity.W

theorem unitaryDatumOneExists_of (g0 : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (I : UnitaryTraceFormula.SpectralInputs) (hS : UnitaryTraceFormula.Seed) (hU : UnitaryTraceFormula.Up) (hD : UnitaryTraceFormula.Down) (hI : UnitaryTraceFormula.UpIrr)
    (hG : UnitaryTraceFormula.GaloisDefiniteAllForms) : DeRhamReciprocity.W.UnitaryDatumOneExists := by
  obtain ⟨h0, hl, -, -, -, -, -, lr, -, -, fr, -, gd, -⟩ := I
  have ne := AutomorphyLifting.U.ne (AutomorphyLifting.U.weightsAndFormSpacesExist_of_inputs h0 fr gd) hS hU
  have hSoft := AutomorphyLifting.U.soft h0
  have hCoef := CoefficientModPower.coefficientsNearOneAtDeepLevel_holds h0
  have hGlob := AutomorphyLifting.U.glob h0
  have hGal := AutomorphyLifting.E.gal g0 hD hG hI AutomorphyLifting.U.loc
  have hWts := AutomorphyLifting.U.weightsAndFormSpacesExist_of_inputs h0 fr gd
  intro l a _ K _ ι h1 bf
  have : IsCMField K := (TameTaylorWilesSystems.UnitaryDatumConstruction₂.placesAndPrimesCM_holds K bf.fd).some
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  obtain ⟨-, -, hOvE, -, hSpl, hp, -, -⟩ := TameTaylorWilesSystems.UnitaryDatumConstruction₂.dict K bf.fd
  have split : ∀ w : TameTaylorWilesSystems.Pl K, (l : 𝓞 K) ∈ w.asIdeal → cP w ≠ w := fun w hw => by
    obtain ⟨P, hP⟩ := hOvE w
    exact (hSpl w P hP).1 (bf.ell P hP.1 ((hp l w P hP).2 hw)).1
  obtain ⟨q, qe, hq⟩ := hWts K n
  have h : AutomorphyLifting.U.UnitaryGroupBasicProperties q := hSoft K n q bf.fd qe
  refine ⟨h.gr l, rfl, fun _ => rfl, fun wt hwt => ?_⟩
  obtain ⟨lw, D, rfl, rfl⟩ := hq wt hwt
  obtain ⟨t, ht⟩ := hCoef l K n ι lw D split
  obtain ⟨c0⟩ := ne l (n + 1) K (Fact.out) (Nat.succ_pos n) bf
  exact UnitaryDatumConstruction.ud1 AutomorphyLifting.U.span AutomorphyLifting.U.loc hGlob hGal SphericalHeckeOperators.sphericalAllHecke_holds (hp l) c0 h t ht bf split
end DeRhamReciprocity.W
end
end
section

namespace DeRhamReciprocity.W

theorem strongWeightChange_holds (g0 : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (I : UnitaryTraceFormula.SpectralInputs) (hS : UnitaryTraceFormula.Seed) (hU : UnitaryTraceFormula.Up) (hD : UnitaryTraceFormula.Down) (hI : UnitaryTraceFormula.UpIrr)
    (hG : UnitaryTraceFormula.GaloisDefiniteAllForms) (hSD : TameTaylorWilesSystems.TaylorWilesLevels.SplitDense) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hO : AutomorphyLifting.E.T.Out0) (hFl : PolarisedDeformation.K.Fl) (hLo : PolarisedDeformation.K.Lo)
    (hUp : PolarisedDeformation.K.Up) (hKill : PolarisedDeformation.K.Kill) (hIw : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hAt : AutomorphyLifting.E.At) (hP : TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.PrincipalSeriesOfIwahoriVector) (hP' : TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.PrincipalSeriesOfType)
    (hT : TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.CongruenceSubgroupTorsionFree) (hGl : BaseChangeAndInduction.Glob) : DeRhamReciprocity.StrongWeightChange :=
  strongWeightChange_of_potentiallyIwahoriLevel (weightChangeAssembly_holds (unitaryDatumOneExists_of g0 I hS hU hD hI hG) (congruenceModPowerImplication_holds absNear_holds hSD hFm) extC_holds
      (loct_holds four_holds) (locp_holds four_holds) hO hFl hLo hAt hP hP' hT hGl)
    (auxiliaryTowerImplication_holds hFl) wtC_holds hFl hLo hUp hKill hIw (AutomorphyLifting.T.bfF hFl) hAt

theorem towerWeightChange_holds (g0 : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (I : UnitaryTraceFormula.SpectralInputs) (hS : UnitaryTraceFormula.Seed) (hU : UnitaryTraceFormula.Up) (hD : UnitaryTraceFormula.Down) (hI : UnitaryTraceFormula.UpIrr)
    (hG : UnitaryTraceFormula.GaloisDefiniteAllForms) (hSD : TameTaylorWilesSystems.TaylorWilesLevels.SplitDense) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hO : AutomorphyLifting.E.T.Out0) (hFl : PolarisedDeformation.K.Fl) (hLo : PolarisedDeformation.K.Lo)
    (hUp : PolarisedDeformation.K.Up) (hKill : PolarisedDeformation.K.Kill) (hIw : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hAt : AutomorphyLifting.E.At) (hP : TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.PrincipalSeriesOfIwahoriVector) (hP' : TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.PrincipalSeriesOfType)
    (hT : TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.CongruenceSubgroupTorsionFree) (hGl : BaseChangeAndInduction.Glob) : DeRhamReciprocity.W2T :=
  (strongWeightChange_holds g0 I hS hU hD hI hG hSD hFm hO hFl hLo hUp hKill hIw hAt hP hP' hT hGl).w2t
end DeRhamReciprocity.W
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DeRhamReciprocity.W
open PolarisedDeformation DeRhamReciprocity.W.TowerTransitivity

theorem iwahoriWeightChangeAssembly_holds : IwahoriWeightChangeAssembly := by
  intro hW2C hTow hTI hMu hCyc hQq hPow hWt hFl hLo hUp hKill hIw hBfF hAt
  intro p n _ ι K₀ K Y _ π r μ ν B₀ U₀ hn hK₀ hK hgal htw hY hKY haut hirr hreg hwok hpB₀ hsplB₀ hU₀ hU₀i hsph hMu0
    hlocK
  classical
  have pp : p.Prime := Fact.out
  have hn0 : 0 < n := by omega
  have hun : π.Unitary := haut.conjSelfDual₂.1
  obtain ⟨-, Batt, hBatt⟩ := haut.att
  set B : Finset ℕ := insert p (Batt \ B₀) with hB
  have hBB₀ : Disjoint B B₀ := by
    rw [Finset.disjoint_left]
    intro q hq hq₀
    rcases Finset.mem_insert.1 hq with e | e
    · exact hpB₀ (e ▸ hq₀)
    · exact (Finset.mem_sdiff.1 e).2 hq₀
  obtain ⟨N₁, fN₁, hN₁⟩ := hIw n K π hn0 hK hun
  have fY : FiniteDimensional ℚ Y := hY.fin
  obtain ⟨ℓ, Lμ, hℓ, hℓS, hTμ, hLμ, hDμ, hμℓ, hunrμ⟩ := hMu K₀ Y (B ∪ B₀) hK₀ hY
  have : FiniteDimensional ℚ Lμ := hLμ.1.fd
  obtain ⟨Yμ, fYμ, leYμ, nYμ⟩ := CharactersWithLocalConditions.exists_normal (Y ⊔ Lμ)
  have hAvμ : DeRhamReciprocity.IsAvoidField Lμ Yμ := ⟨fYμ, le_sup_right.trans leYμ,
    ⟨inf_le_left.trans (le_sup_right.trans leYμ), fun g _ h hh => nYμ g h hh⟩⟩
  have fC : FiniteDimensional ℚ (cyc p) := fd_cyc pp.pos
  obtain ⟨Lz, hTz, hBfz, hDz, hBz, hB0z⟩ := hTow p n (n + p) Lμ (N₁ ⊔ cyc p) Yμ B B₀ pp hLμ inferInstance hAvμ
    hBB₀ (Finset.mem_insert_self _ _) fun P hP h => ke.spl_of_tower hTμ hLμ (hsplB₀ P hP h)
  have hLz : Fd Lz := hBfz.fd
  have hTz0 : FieldTower₃ K₀ Lz := hTμ.trans hTz
  have htwz : FieldTower₃ K (K ⊔ Lz) := hFl.2.2.2.1 K₀ Lz K hK₀ hTz0 htw
  have hKz : Fd (K ⊔ Lz) := (ke.fieldTower_isUnramifiedCMField_and_le htwz hK).1
  have hoffS : ∀ P : Ideal Zb, ¬ Off B₀ P → ¬ Off (B ∪ B₀) P := fun P h o =>
    h fun q hq => o q (Finset.mem_union_right _ hq)
  refine ⟨Lz, hTz0, hLz, disj_trans hDμ hDz (le_sup_left.trans leYμ), htwz, hKz, fun P hP h =>
    ⟨fun g hg => hB0z P hP h ⟨Ine_le_Dec P hg.1, hunrμ P hP (hoffS P h) hg⟩,
      ke.spl_of_tower hTz0 hLz (hsplB₀ P hP h)⟩, ?_⟩
  intro k Y' hY'
  set k' := max k 1 with hk'
  have hk'0 : 0 < k' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hkk : k' ≤ k + 1 := max_le (by omega) (by omega)
  have hμp : ∀ z : Qb, z ^ p = 1 → z ∈ Lz := fun z hz =>
    hu.le_of_fieldTower₂ hTz0 (hMu0 z (by rw [mul_comm, pow_mul, hz, one_pow]))
  set Sa : Finset ℕ := B₀ ∪ Batt.erase p with hSa
  have hpSa : p ∉ Sa := by simp [hSa, hpB₀]
  have hSaB₀ : ∀ {P : Ideal Zb}, ¬ Off B₀ P → ¬ Off Sa P := fun h o => h fun q hq => o q (Finset.mem_union_left _ hq)
  have splSa : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off Sa P → Spl Lz P := by
    intro P hP h
    by_cases h₀ : Off B₀ P
    · refine (hBz P hP fun o => h fun q hq qp qP => ?_).1
      rcases Finset.mem_union.1 hq with e | e
      · exact h₀ q e qp qP
      · by_cases hq₀ : q ∈ B₀
        · exact h₀ q hq₀ qp qP
        · exact o q (Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨Finset.mem_of_mem_erase e, hq₀⟩)) qp qP
    · exact ke.spl_of_tower hTz0 hLz (hsplB₀ P hP h₀)
  obtain ⟨L₁a, hTa, hFa, hDa, hIa⟩ := hTI p (k + n) Lz Y' Sa pp hLz hμp hY' hpSa splSa
  have : FiniteDimensional ℚ L₁a := hFa.1.fd
  have : FiniteDimensional ℚ Lz := hLz.1.fd
  have fY' : FiniteDimensional ℚ Y' := hY'.fin
  obtain ⟨Yb, fYb, leYb, nYb⟩ := CharactersWithLocalConditions.exists_normal (Y' ⊔ L₁a)
  have hAvb : DeRhamReciprocity.IsAvoidField L₁a Yb := ⟨fYb, le_sup_right.trans leYb,
    ⟨inf_le_left.trans (le_sup_right.trans leYb), fun g _ h hh => nYb g h hh⟩⟩
  set Sb : Finset ℕ := insert p B₀ with hSb
  have hSbB₀ : ∀ {P : Ideal Zb}, ¬ Off B₀ P → ¬ Off Sb P := fun h o => h fun q hq => o q (Finset.mem_insert_of_mem hq)
  have hℓSb : ℓ ∉ Sb := fun h => hℓS (by
    rcases Finset.mem_insert.1 h with e | e
    · exact Finset.mem_union_left _ (e ▸ Finset.mem_insert_self _ _)
    · exact Finset.mem_union_right _ e)
  have splSb : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off Sb P → Spl L₁a P := by
    intro P hP h
    by_cases h₀ : Off B₀ P
    · have hpP : (p : Zb) ∈ P := by
        by_contra hpP
        exact h fun q hq qp qP => (Finset.mem_insert.1 hq).elim (fun e => hpP (e ▸ qP)) fun e => h₀ q e qp qP
      exact ke.spl_of_tower hTa hFa (hBfz.ell P hP hpP).1
    · exact ke.spl_of_tower (hTz0.trans hTa) hFa (hsplB₀ P hP h₀)
  have hμℓ' : ∀ z : Qb, z ^ ℓ = 1 → z ∈ L₁a := fun z hz => hu.le_of_fieldTower₂ hTa (hu.le_of_fieldTower₂ hTz (hμℓ z hz))
  obtain ⟨L₁, hTb, hFb, hDb, hIb⟩ := hTI ℓ k' L₁a Yb Sb hℓ hFa hμℓ' hAvb hℓSb splSb
  have hT1 : FieldTower₃ K₀ L₁ := (hTz0.trans hTa).trans hTb
  have hTz1 : FieldTower₃ Lz L₁ := hTa.trans hTb
  have hL₁ : Fd L₁ := hFb
  have htw1 : FieldTower₃ K (K ⊔ L₁) := hFl.2.2.2.1 K₀ L₁ K hK₀ hT1 htw
  have htwL : FieldTower₃ L₁ (K ⊔ L₁) := sup_comm L₁ K ▸ hFl.2.2.2.1 K₀ K L₁ hK₀ htw hT1
  have hK₁ : Fd (K ⊔ L₁) := (ke.fieldTower_isUnramifiedCMField_and_le htw1 hK).1
  have : NumberField (K ⊔ L₁ : Fld) := PolarisedDeformation.hu.nf hK₁
  have le₁ : K ≤ K ⊔ L₁ := le_sup_left
  have leZ1 : Lz ≤ K ⊔ L₁ := (hu.le_of_fieldTower₂ hTz1).trans le_sup_right
  have htwZ1 : FieldTower₃ Lz (K ⊔ L₁) := hTz1.trans htwL
  have hBfK₁ : AutomorphyLifting.IsDefiniteUnitaryBaseField p n (K ⊔ L₁) := (hBfF p n Lz pp).1 _ hBfz htwZ1
  have hAt0 := (hAt p n K ι π (AutomorphyLifting.E.hf n) r).2 hn0 hun haut.att
  obtain ⟨π₁, hu₁, hbc⟩ := hAt0.2.2.2.2.2.2 (K ⊔ L₁) htw1 (hirr _ le₁ inferInstance)
  have hUp1 := hUp n K (K ⊔ L₁) π π₁ hK htw1 hun hu₁ hbc
  have hatt₁ : AutomorphyLifting.E.IsAttachedHalfExponent π₁ ι (AutomorphyLifting.E.hf n) r := (hAt0.1 (K ⊔ L₁) π₁ le₁).1 hbc
  have hsp : ∀ P : Ideal Zb, P.IsMaximal → Sph π P → Sph π₁ P := fun P _ h => (hUp1.2.2.2.2.2.2 P).2.1 h
  have sphOff : ∀ P : Ideal Zb, P.IsMaximal → Off B₀ P → Off B P → Sph π P := by
    intro P hP h₀ hBP
    refine (hBatt P hP fun q hq qp qP => ?_).1
    by_cases hq₀ : q ∈ B₀
    · exact h₀ q hq₀ qp qP
    · exact hBP q (Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hq, hq₀⟩)) qp qP
  have splB : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → Spl (K ⊔ L₁) P := fun P hP h =>
    ke.spl_of_tower htwZ1 hK₁ (hBz P hP h).1
  have splB₀ : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B₀ P → Spl (K ⊔ L₁) P := fun P hP h =>
    ke.spl_of_tower (hT1.trans htwL) hK₁ (hsplB₀ P hP h)
  have hRg : AutomorphyLifting.E.Rg π₁ := by
    refine ⟨hn, hK₁, hUp1.2.1 haut.conjSelfDual₂, (hWt p n ι (K ⊔ L₁) μ hK₁ haut.reg).1 π₁ fun j => ?_, fun P hP => ?_⟩
    · rw [hUp1.2.2.1 (ι.toRingHom.comp j)]
      exact haut.inf j
    · by_cases h₀ : Off B₀ P
      · by_cases hBP : Off B P
        · exact .inr (hsp P hP (sphOff P hP h₀ hBP))
        · exact .inl (splB P hP hBP)
      · exact .inl (splB₀ P hP h₀)
  obtain ⟨wt, hwt, hwtinf⟩ := (hWt p n ι (K ⊔ L₁) ν hK₁ hreg).2 (wOk_up hK hK₁ le₁ hwok)
  set U : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off (B.erase p) P} with hUdef
  have hUd : IsSplitPlaceSetAwayFromEll p (K ⊔ L₁) U := dv_places_over_of_split (by simp) fun P hP h => splB P hP fun o => h fun q hq =>
    o q (Finset.mem_of_mem_erase hq)
  have hU₀d : IsSplitPlaceSetAwayFromEll p (K ⊔ L₁) U₀ := dv_of_tower hU₀ htw1 hK₁
  have hdisj : Disjoint U U₀ := by
    rw [Set.disjoint_left]
    intro P hPU hPU₀
    obtain ⟨q, hq, qp, qP⟩ : ∃ q ∈ B.erase p, q.Prime ∧ (q : Zb) ∈ P := by
      by_contra c; push_neg at c; exact hPU.2 fun q hq qp qP => c q hq qp qP
    obtain ⟨q₀, hq₀, qp₀, qP₀⟩ : ∃ q ∈ B₀, q.Prime ∧ (q : Zb) ∈ P := by
      by_contra c; push_neg at c; exact (hU₀i P hPU₀).1 fun q hq qp qP => c q hq qp qP
    have e := AutomorphyLifting.PrescribedCompletionTower.prime_uniq hPU.1 qp qp₀ qP qP₀
    exact Finset.disjoint_left.1 hBB₀ (Finset.mem_of_mem_erase hq) (e ▸ hq₀)
  have hUi : ∀ P ∈ U, HasIwahoriFixedVector π₁ P ∧ loc (K ⊔ L₁) P ≤ Gal (cyc (p ^ (k' + n))) := by
    intro P hP
    have hPB : ¬ Off B P := fun o => hP.2 fun q hq => o q (Finset.mem_of_mem_erase hq)
    have hPSa : ¬ Off Sa P := fun o => hP.2 fun q hq => o q (Finset.mem_union_right _ (by
      rcases Finset.mem_insert.1 (Finset.mem_of_mem_erase hq) with e | e
      · exact absurd e (Finset.ne_of_mem_erase hq)
      · exact Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hq, (Finset.mem_sdiff.1 e).1⟩))
    have hlz : loc Lz P ≤ Gal (N₁ ⊔ cyc p) := (hBz P hP.1 hPB).2.1
    have hl : loc (K ⊔ L₁) P ≤ Gal (N₁ ⊔ cyc p) := (loc_mono leZ1).trans hlz
    refine ⟨hN₁ (K ⊔ L₁) π₁ htw1 hu₁ hbc P hP.1 (hl.trans (Gal_anti le_sup_left)), ?_⟩
    have hpP : (p : Zb) ∉ P := fun h => hUd.ne P hP h
    have hq0 := AutomorphyLifting.AdmissibleWeightFixedVector.pow_dvd_residueCard_sub_one (l := p) (N := 1) one_pos inferInstance hP.1 hpP
      (by rw [pow_one]; exact hlz.trans (Gal_anti le_sup_right))
    have h1 : p ^ 1 ∣ GaloisComparison.qq Lz P - 1 := hq0.1
    have h2 : p ^ (1 + (k + n)) ∣ GaloisComparison.qq L₁a P - 1 := by
      rw [(hIa P hP.1 hPSa).2.2]
      exact hPow p (GaloisComparison.qq Lz P) 1 (k + n) pp one_pos hq0.2 h1
    obtain ⟨f, hf0, hf⟩ := hQq L₁a (K ⊔ L₁) P inferInstance ((hu.le_of_fieldTower₂ hTb).trans le_sup_right) hP.1
    have h3 : p ^ (k' + n) ∣ GaloisComparison.qq (K ⊔ L₁) P - 1 := by
      rw [hf]
      refine (pow_dvd_pow p (by omega)).trans (h2.trans ?_)
      exact Nat.sub_one_dvd_pow_sub_one (GaloisComparison.qq L₁a P) f
    exact hCyc p (k' + n) (K ⊔ L₁) P pp inferInstance hP.1 hpP h3
  have hU₀i' : ∀ P ∈ U₀, HasIwahoriFixedVector π₁ P := fun P hP => (hUp1.2.2.2.2.2.2 P).2.2.1 (hU₀i P hP).2
  have hl : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → n ≤ GaloisComparison.qq (K ⊔ L₁) P ∧ p ^ k' ≤ GaloisComparison.qq (K ⊔ L₁) P := by
    intro P hP hpP
    have hPB : ¬ Off B P := fun o => o p (Finset.mem_insert_self _ _) pp hpP
    have hd := (hBz P hP hPB).2.2
    have hPSb : ¬ Off Sb P := fun o => o p (Finset.mem_insert_self _ _) pp hpP
    have hqb := (hIb P hP hPSb).2.2
    have h1 := hd L₁a (hu.le_of_fieldTower₂ hTa) inferInstance
    have h2 := hd (K ⊔ L₁) leZ1 inferInstance
    obtain ⟨f, hf0, hf⟩ := hQq L₁ (K ⊔ L₁) P inferInstance le_sup_right hP
    refine ⟨by omega, ?_⟩
    rw [hf, hqb]
    calc p ^ k' ≤ p ^ (ℓ ^ k') := Nat.pow_le_pow_right pp.pos (Nat.lt_pow_self hℓ.one_lt).le
      _ ≤ (GaloisComparison.qq L₁a P) ^ (ℓ ^ k') := Nat.pow_le_pow_left (by omega) _
      _ ≤ (GaloisComparison.qq L₁a P ^ ℓ ^ k') ^ f := Nat.le_self_pow hf0.ne' _
  have hout : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → P ∉ U₀ → (p : Zb) ∉ P → Sph π₁ P := by
    intro P hP hPU hPU₀ hpP
    by_cases h₀ : Off B₀ P
    · refine hsp P hP (sphOff P hP h₀ fun q hq qp qP => ?_)
      rcases Finset.mem_insert.1 hq with e | e
      · exact hpP (e ▸ qP)
      · exact hPU ⟨hP, fun o => o q (Finset.mem_erase.2 ⟨fun e' => hpP (e' ▸ qP), hq⟩) qp qP⟩
    · exact hsp P hP (hsph P hP h₀ hPU₀)
  obtain ⟨J, _, ρ, hnear, hρ⟩ := hW2C p n k' (K ⊔ L₁) ι π₁ r U U₀ wt hk'0 hRg hBfK₁ hwt hatt₁ hUd hU₀d hdisj hUi
    hU₀i' hl hout
  set Uk : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off B P} with hUk
  have key : ∀ j, ∃ Nj : Fld, FiniteDimensional ℚ Nj ∧ (Irr (Gal (K ⊔ L₁)) (gen (ρ j)) →
      ∃ π₃ : AutomorphicRepresentationsGL.Cusp (K ⊔ L₁ : Fld) (Fin n), PolarisedDeformation.IsUnitaryConjSelfDual π₃ ∧ π₃.Wt wt ∧ AutomorphyLifting.E.IsAttachedHalfExponent π₃ ι (AutomorphyLifting.E.hf n) (ρ j) ∧
        (∀ P : Ideal Zb, P.IsMaximal → ((P ∈ U ∨ (p : Zb) ∈ P) → ∃ X, IsUnlinkedPrincipalSeries π₃ P X) ∧
          (P ∉ U → P ∉ U₀ → (p : Zb) ∉ P → Sph π₃ P)) ∧ (∀ P ∈ U₀, HasIwahoriFixedVector π₃ P) ∧
        ∀ (K' : Fld) [NumberField K'] (π' : AutomorphicRepresentationsGL.Cusp K' (Fin n)), FieldTower₃ (K ⊔ L₁) K' → π'.Unitary → IsWeakBaseChangeOf π₃ π' →
          ∀ P ∈ Uk, loc K' P ≤ Gal Nj → ((∃ X, IsUnlinkedPrincipalSeries π₃ P X) → Sph π' P)) := by
    intro j
    by_cases hi : Irr (Gal (K ⊔ L₁)) (gen (ρ j))
    · obtain ⟨π₃, c3, w3, a3, s3, i3⟩ := (hρ j).2.2 hi
      obtain ⟨Nj, fNj, -, hNj⟩ := hKill n (K ⊔ L₁) π₃ Uk B hK₁ c3.1 fun P hP => hP.2
      exact ⟨Nj, fNj, fun _ => ⟨π₃, c3, w3, a3, s3, i3, fun K' _ π' t u b P hP hl => (hNj K' π' t u b P hP hl).1⟩⟩
    · exact ⟨⊥, inferInstance, fun h => absurd h hi⟩
  choose Nj fNj hNj using key
  have fN' : FiniteDimensional ℚ (⨆ j, Nj j : Fld) := inferInstance
  have : FiniteDimensional ℚ L₁ := hL₁.1.fd
  obtain ⟨Y'', fY'', leY'', nY''⟩ := CharactersWithLocalConditions.exists_normal (Y' ⊔ L₁)
  have hAvY'' : DeRhamReciprocity.IsAvoidField L₁ Y'' := ⟨fY'', le_sup_right.trans leY'',
    ⟨inf_le_left.trans (le_sup_right.trans leY''), fun g _ h hh => nY'' g h hh⟩⟩
  obtain ⟨L₂, hT2, hBf2, hD2, hB2, hB02⟩ := hTow p n (n + p) L₁ (⨆ j, Nj j) Y'' B B₀ pp hL₁ fN' hAvY'' hBB₀
    (Finset.mem_insert_self _ _) (fun P hP h => ke.spl_of_tower hT1 hL₁ (hsplB₀ P hP h))
  have hL₂ : Fd L₂ := hBf2.fd
  have le12 : L₁ ≤ L₂ := hu.le_of_fieldTower₂ hT2
  have htw2 : FieldTower₃ K (K ⊔ L₂) := hFl.2.2.2.1 K₀ L₂ K hK₀ (hT1.trans hT2) htw
  have hK₂ : Fd (K ⊔ L₂) := (ke.fieldTower_isUnramifiedCMField_and_le htw2 hK).1
  have : NumberField (K ⊔ L₂ : Fld) := PolarisedDeformation.hu.nf hK₂
  have eK : (K ⊔ L₁) ⊔ L₂ = K ⊔ L₂ := by rw [sup_assoc, sup_eq_right.2 le12]
  have htw12 : FieldTower₃ (K ⊔ L₁) (K ⊔ L₂) := eK ▸ hFl.2.2.2.1 L₁ L₂ (K ⊔ L₁) hL₁ hT2 htwL
  have le12' : K ⊔ L₁ ≤ K ⊔ L₂ := sup_le_sup_left le12 K
  have hDisj : LinearlyDisjointFromGalois Lz L₂ Y' := disj_trans (disj_trans hDa hDb (le_sup_left.trans leYb)) hD2 (le_sup_left.trans leY'')
  refine ⟨L₁, L₂, inferInstance, hTz1, hT2, hL₁, hL₂, hDisj, htw2, hK₂, fun P hP h => ⟨fun g hg =>
    (hIb P hP (hSbB₀ h)).1 ⟨hg.1, (hIa P hP (hSaB₀ h)).1 hg⟩, fun g hg => ?_⟩, fun P hP h => hB02 P hP h,
    fun P hP h => (hBf2.ell P hP h).1, J, inferInstance, ρ, near_mono hnear (le_max_left _ _) le12',
    fun j => ⟨(hρ j).1, fun g hg => (hρ j).2.1 g (Gal_anti le12' hg), fun hi => ?_⟩⟩
  · rw [CharactersWithLocalConditions.Gal_sup] at hg
    obtain ⟨hgK, hgZ⟩ := Subgroup.mem_inf.1 hg
    obtain ⟨h₁, hh₁, e₁⟩ := (hIa P hP (hSaB₀ h)).2.1 g hgZ
    obtain ⟨h₂, hh₂, e₂⟩ := (hIb P hP (hSbB₀ h)).2.1 h₁ hh₁
    have hd : h₂⁻¹ * g ∈ loc Lz P := by
      have e : h₂⁻¹ * g = (h₂⁻¹ * h₁) * (h₁⁻¹ * g) := by group
      rw [e]
      exact ⟨mul_mem e₂.1 e₁.1, mul_mem (Gal_anti (hu.le_of_fieldTower₂ hTa) e₂.2) e₁.2⟩
    have hK' : h₂⁻¹ * g ∈ Gal K := hlocK P hP h (loc_mono (hu.le_of_fieldTower₂ hTz0) hd)
    have hh₂K : h₂ ∈ Gal K := by
      have := mul_mem hgK (inv_mem hK')
      simpa [mul_inv_rev] using this
    refine ⟨h₂, ?_, ?_⟩
    · rw [CharactersWithLocalConditions.Gal_sup]; exact Subgroup.mem_inf.2 ⟨hh₂K, hh₂⟩
    · exact ⟨hd.1, by rw [CharactersWithLocalConditions.Gal_sup]; exact Subgroup.mem_inf.2 ⟨hK', hd.2⟩⟩
  · have hi₁ : Irr (Gal (K ⊔ L₁)) (gen (ρ j)) := hu.irr_mono (Gal_anti le12') hi
    obtain ⟨π₃, c3, w3, a3, s3, i3, k3⟩ := hNj j hi₁
    have hAt3 := (hAt p n (K ⊔ L₁) ι π₃ (AutomorphyLifting.E.hf n) (ρ j)).2 hn0 c3.1 a3
    obtain ⟨π', hu', hbc'⟩ := hAt3.2.2.2.2.2.2 (K ⊔ L₂) htw12 hi
    have hUp3 := hUp n (K ⊔ L₁) (K ⊔ L₂) π₃ π' hK₁ htw12 c3.1 hu' hbc'
    refine ⟨π', ⟨hUp3.2.1 c3, (hAt3.1 (K ⊔ L₂) π' le12').1 hbc', hreg, fun jj => ?_⟩, fun P hP hPU₀ => ?_,
      fun P hP => (hUp3.2.2.2.2.2.2 P).2.2.1 (i3 P hP)⟩
    · rw [hUp3.2.2.1 (ι.toRingHom.comp jj)]
      exact hwtinf π₃ w3 jj
    · by_cases hPB : Off B P
      · have hpP : (p : Zb) ∉ P := fun h => hPB p (Finset.mem_insert_self _ _) pp h
        have hPU : P ∉ U := fun h => h.2 fun q hq => hPB q (Finset.mem_of_mem_erase hq)
        exact (hUp3.2.2.2.2.2.2 P).2.1 ((s3 P hP).2 hPU hPU₀ hpP)
      · have hin : P ∈ U ∨ (p : Zb) ∈ P := by
          by_cases hpP : (p : Zb) ∈ P
          · exact .inr hpP
          · refine .inl ⟨hP, fun o => hPB fun q hq qp qP => o q (Finset.mem_erase.2 ⟨fun e => hpP (e ▸ qP), hq⟩) qp qP⟩
        exact k3 (K ⊔ L₂) π' htw12 hu' hbc' P ⟨hP, hPB⟩
          ((loc_mono le_sup_right).trans ((hB2 P hP hPB).2.1.trans (Gal_anti (le_iSup Nj j)))) ((s3 P hP).1 hin)
end DeRhamReciprocity.W
end
end
section

namespace DeRhamReciprocity.W

theorem iwahoriWeightChange_holds (g0 : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (I : UnitaryTraceFormula.SpectralInputs) (hS : UnitaryTraceFormula.Seed) (hU : UnitaryTraceFormula.Up) (hD : UnitaryTraceFormula.Down) (hI : UnitaryTraceFormula.UpIrr)
    (hG : UnitaryTraceFormula.GaloisDefiniteAllForms) (hSD : TameTaylorWilesSystems.TaylorWilesLevels.SplitDense) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hO : AutomorphyLifting.E.T.Out0) (hFl : PolarisedDeformation.K.Fl) (hLo : PolarisedDeformation.K.Lo)
    (hUp : PolarisedDeformation.K.Up) (hKill : PolarisedDeformation.K.Kill) (hIw : AutomorphyLifting.T.PotentiallyIwahoriLevel) (hAt : AutomorphyLifting.E.At) (hP : TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.PrincipalSeriesOfIwahoriVector) (hP' : TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.PrincipalSeriesOfType)
    (hT : TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.CongruenceSubgroupTorsionFree) (hGl : BaseChangeAndInduction.Glob) : DeRhamReciprocity.W2I :=
  iwahoriWeightChangeAssembly_holds (weightChangeIwahori_of (unitaryDatumOneExists_of g0 I hS hU hD hI hG) (congruenceModPowerImplication_holds absNear_holds hSD hFm) extC_holds
      (loct_holds four_holds) (locp_holds four_holds) hO hFl hLo hAt hP hP' hT hGl)
    (auxiliaryTowerImplication_holds hFl) (towi_holds inertKummerStep_holds) muAdj_holds cycLoc_holds residueCardIsPower_holds powLem_holds wtC_holds hFl hLo hUp
    hKill hIw (AutomorphyLifting.T.bfF hFl) hAt
end DeRhamReciprocity.W
end
