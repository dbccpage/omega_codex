import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.SplitSupercuspidal
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.TypeAndThorneRelation
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.ParabolicSubgroup
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.UnitaryDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main
import Gln.Reciprocity.RegularWeight.NumberFields.CyclicTowers.ResidueBoundSplitField
section
namespace EichlerShimuraIwahori
theorem MonoKill : MonomialNonvanishingStatements.MonoKill := MonomialAnnihilation.monoKill
theorem NonVan : MonomialNonvanishingStatements.NonVan := TraceCharacterNonvanishing.nonVan
theorem ChoiceC : MonomialNonvanishingStatements.ChoiceC := PermutationTraceDerangement.choiceC
theorem farC_holds : MonomialNonvanishingStatements.DistinctInfinityTypeCharactersDiffer := TraceCharacterNonvanishing.farC
end EichlerShimuraIwahori
end
section
open scoped NumberField Matrix Classical
open NumberField
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriEigenvalueComparison

theorem residueCard_ne_zero₃ {E : CharactersWithLocalConditions.Fld} [NumberField E] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by
  have : Ideal.absNorm w.asIdeal ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  simp [SymplecticTransfer.qv, this]

theorem iwahoriEigenvalue_ne_zero {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (w : IsDedekindDomain.HeightOneSpectrum (𝓞 E))
    {α : Fin N → ℂ} (hα : ∀ i, α i ≠ 0) (a : Fin N → ℤ) : NonPolarizableAndCovers.refinementEigenvalue w α a ≠ 0 := by
  unfold NonPolarizableAndCovers.refinementEigenvalue
  exact mul_ne_zero (by rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => residueCard_ne_zero₃ w h.1) (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hα i))

theorem iwEig_of_hasIwahoriEigenvector {K : CharactersWithLocalConditions.Fld} [NumberField K] {l m : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
    (π : AutomorphicRepresentationsGL.Cusp K (Fin m)) (w : TameTaylorWilesSystems.Pl K) (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (hϖ : TameTaylorWilesSystems.Unif ϖ) (α : Fin m → ℂ)
    (h : NonPolarizableAndCovers.HasIwahoriEigenvector (π.loc w) α) : FramedDeformation.IwahoriSelfPatching.HasIwahoriEigenvector₂ ι π w ϖ (fun j => ι.symm (NonPolarizableAndCovers.refinementEigenvalue w α (NonPolarizableAndCovers.fundamentalCoweight m j))) := by
  obtain ⟨hα, y, y0, hy, hk⟩ := h
  have hy' : ∀ k ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m, (π.loc w).π k y = y := by
    intro k hk'
    rw [EichlerShimuraIwahori.IwahoriOperatorsJacquetModule.iwahori_local_eq_iwahori] at hk'
    exact (Representation.mem_invariants _ _).1 hy ⟨k, hk'⟩
  refine ⟨y, (EichlerShimuraIwahori.IwahoriOperatorsJacquetModule.mem_iso _ _ y).2 hy', y0, fun j hj => ⟨?_, ?_⟩⟩
  · rw [Ne, map_eq_zero_iff _ ι.symm.injective]
    exact iwahoriEigenvalue_ne_zero w hα _
  · rw [EichlerShimuraIwahori.HeckeOperatorUniformizerChange.iwahoriHeckeOperator_eq_fundamentalCoweight hϖ _ hy' j, hk _ (EichlerShimuraIwahori.IwahoriEigenvalueOfEigenvector.omg_antitone m j), RingEquiv.apply_symm_apply]

theorem iwahoriEigenvalue_congr {E E' : CharactersWithLocalConditions.Fld} [NumberField E] [NumberField E'] {N : ℕ}
    (w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) (w' : IsDedekindDomain.HeightOneSpectrum (𝓞 E'))
    (h : Ideal.absNorm w.asIdeal = Ideal.absNorm w'.asIdeal) (α : Fin N → ℂ) (a : Fin N → ℤ) :
    NonPolarizableAndCovers.refinementEigenvalue w α a = NonPolarizableAndCovers.refinementEigenvalue w' α a := by
  unfold NonPolarizableAndCovers.refinementEigenvalue SymplecticTransfer.qv
  rw [h]

end EichlerShimuraIwahori.IwahoriEigenvalueComparison
end
end
section
open scoped NumberField Matrix Classical Pointwise
open NumberField
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open AutomorphicComparison (Rp GLv)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.IwahoriGaloisOrbit₂

theorem conj_mem_gal_totallyReal₂ {K : Fld} {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : c ∈ Gal (PolarisedDeformation.kp K) := by
  rw [mem_Gal]
  intro x hx
  exact (IntermediateField.mem_fixedField_iff _ _).1 (IntermediateField.mem_inf.1 hx).2 c
    (Subgroup.subset_closure hc)

theorem nat_mem_smul {P : Ideal Zb} (g : G) (n : ℕ) : (n : Zb) ∈ g • P ↔ (n : Zb) ∈ P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • (n : Zb) = n := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) n
  rw [this]

theorem pt_v_eq {K : Fld} [NumberField K] {P Q : Ideal Zb} (hP : P.IsMaximal) (hQ : Q.IsMaximal)
    (h : Q.under (𝓞 K) = P.under (𝓞 K)) : (PolarisedDeformation.pt K Q hQ).v = (PolarisedDeformation.pt K P hP).v :=
  IsDedekindDomain.HeightOneSpectrum.ext h

theorem iwa_smul_of_mem_gal {K : Fld} [NumberField K] {m : ℕ} {π : AutomorphicRepresentationsGL.Cusp K (Fin m)} {P : Ideal Zb} {g : G}
    (hg : g ∈ Gal K) (h : PolarisedDeformation.HasIwahoriFixedVector π P) : PolarisedDeformation.HasIwahoriFixedVector π (g • P) := by
  obtain ⟨hP, hf⟩ := h
  refine ⟨LocalLiftingRing.smul_max g hP, ?_⟩
  rw [pt_v_eq hP (LocalLiftingRing.smul_max g hP) (EllipticTateModule.TeichmullerQuadraticTwisting.under_smul (P := P) hg)]
  exact hf

theorem iwa_smul_of_mem_gal_kp {K : Fld} [NumberField K] (hK : PolarisedDeformation.CM (PolarisedDeformation.kp K) K) (hIC : EichlerShimuraIwahori.SolubleBaseChangeStatements.IwahoriAtConjugatePlace) {m : ℕ}
    {π : AutomorphicRepresentationsGL.Cusp K (Fin m)} (hcsd : PolarisedDeformation.IsUnitaryConjSelfDual π) {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) {P₀ : Ideal Zb} (h0 : PolarisedDeformation.HasIwahoriFixedVector π P₀)
    {g : G} (hg : g ∈ Gal (PolarisedDeformation.kp K)) : PolarisedDeformation.HasIwahoriFixedVector π (g • P₀) := by
  by_cases hgK : g ∈ Gal K
  · exact iwa_smul_of_mem_gal hgK h0
  · have hc' : c⁻¹ ∉ Gal K := fun h => hK.cx c hc (by simpa using inv_mem h)
    have hh : c⁻¹ * g ∈ Gal K := hK.two _ (inv_mem (conj_mem_gal_totallyReal₂ hc)) _ hg hc' hgK
    have := hIC K m π _ c hcsd hc (iwa_smul_of_mem_gal hh h0)
    rwa [smul_smul, mul_inv_cancel_left] at this

theorem iwa_of_hasIwahoriEigenvector {K : Fld} [NumberField K] {m : ℕ} {π : AutomorphicRepresentationsGL.Cusp K (Fin m)} {P : Ideal Zb} (hP : P.IsMaximal)
    {α : Fin m → ℂ} (h : NonPolarizableAndCovers.HasIwahoriEigenvector (π.loc (PolarisedDeformation.pt K P hP).v) α) : PolarisedDeformation.HasIwahoriFixedVector π P := by
  obtain ⟨-, y, y0, hy, -⟩ := h
  exact ⟨hP, y, y0, fun k hk => (Representation.mem_invariants _ _).1 hy ⟨k, hk⟩⟩

end EichlerShimuraIwahori.IwahoriGaloisOrbit₂
end
end
section
open scoped NumberField Matrix Classical Topology
open NumberField
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.ResidualTrivialisation
variable {p m : ℕ} [Fact p.Prime]

theorem res_zero (x : Ol p) (h : ‖(x : Ql p)‖ < 1) : IsLocalRing.residue (Ol p) x = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have h' : Valued.v (x : Ql p) < 1 := by
    rw [← NNReal.coe_lt_coe, PadicAlgCl.valuation_coe]; simpa using h
  exact ((Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one).1 h'

theorem rep_one {k : Fld} {r' : Rep m (Ol p)} (h : IsRep (Gal k) r') : r' 1 = 1 := by
  have e := h.1 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at e
  exact (mul_eq_left.1 e.symm)

theorem exists_red_triv {k : Fld} {r' : Rep m (Ol p)} (h : IsRep (Gal k) r') :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal k ⊓ Gal N, red r' g = 1 := by
  let V : Set (Matrix (Fin m) (Fin m) (Ql p)) :=
    ⋂ i, ⋂ j, {M | ‖M i j - (1 : Matrix (Fin m) (Fin m) (Ql p)) i j‖ < 1}
  have hV : IsOpen V := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_lt ((continuous_id.matrix_elem i j).sub continuous_const).norm continuous_const
  have h1V : (gen r' 1).val ∈ V := by
    simp only [V, Set.mem_iInter, Set.mem_ofPred_eq]
    intro i j
    simp [gen, rep_one h]
  have hm : (fun g => (gen r' g).val) ⁻¹' V ∈ 𝓝[(Gal k : Set G)] 1 :=
    (h.2 1 (one_mem _)).preimage_mem_nhdsWithin (hV.mem_nhds h1V)
  obtain ⟨U, hUo, hU1, hUV⟩ := mem_nhdsWithin.1 hm
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb U).1 (hUo.mem_nhds hU1)
  refine ⟨E, hE, fun g hg => ?_⟩
  have hgV : (gen r' g).val ∈ V := hUV ⟨hEU hg.2, hg.1⟩
  simp only [V, Set.mem_iInter, Set.mem_ofPred_eq] at hgV
  ext i j
  have hij := hgV i j
  simp only [red, Matrix.GeneralLinearGroup.map_apply, Units.val_one]
  by_cases e : i = j
  · subst e
    have : IsLocalRing.residue (Ol p) ((r' g).val i i - 1) = 0 :=
      res_zero _ (by simpa [gen] using hij)
    rw [map_sub, map_one, sub_eq_zero] at this
    simpa using this
  · have : IsLocalRing.residue (Ol p) ((r' g).val i j) = 0 := res_zero _ (by simpa [gen, e] using hij)
    simpa [e] using this

end EichlerShimuraIwahori.ResidualTrivialisation
end
end
section
open scoped NumberField Matrix Classical Pointwise
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
open NonPolarizableAndCovers (HasIwahoriEigenvector refinementEigenvalue fundamentalCoweight)
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.SolubleBaseChangeExistence

theorem two_primes {Q : Ideal Zb} (hQ : Q.IsMaximal) {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    (h1 : (a : Zb) ∈ Q) (h2 : (b : Zb) ∈ Q) : False := by
  have hc : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes ha hb).2 hab)
  obtain ⟨x, y, e⟩ := hc
  have : (1 : Zb) ∈ Q := by
    have e' : ((x : Zb) * (a : Zb) + (y : Zb) * (b : Zb)) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) e
    rw [← e']
    exact Q.add_mem (Q.mul_mem_left _ h1) (Q.mul_mem_left _ h2)
  exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 this)

theorem nat_mem_over {k : Fld} [NumberField k] {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (a : ℕ) :
    (a : Zb) ∈ v.P ↔ (a : 𝓞 k) ∈ w.asIdeal := by
  rw [v.ov, Ideal.mem_comap, map_natCast]

theorem supercuspidalBaseChangeExists_of (hF : EichlerShimuraIwahori.SolubleBaseChangeStatements.SolubleChainInRangeExists) (hA : EichlerShimuraIwahori.SolubleBaseChangeStatements.SolubleBaseChangeApproximant) (hL : EichlerShimuraIwahori.SolubleBaseChangeStatements.LatticeSymmetricPairingExists) (hB : EichlerShimuraIwahori.SolubleBaseChangeStatements.RegularSemisimpleImagesSpan)
    (hI : EichlerShimuraIwahori.SolubleBaseChangeStatements.IwahoriAtConjugatePlace) : EichlerShimuraIwahori.SplitSupercuspidalBaseChange.SupercuspidalBaseChangeExists := by
  intro k _ _ p _ ι n P r hAp hS hsc w v α hw hc hIw
  obtain ⟨r', X, c, Y, hX, hcc, hprg⟩ := hL k p ι n P r hAp hS
  have hr' := EichlerShimuraIwahori.SolubleChainConjugation.isRep_conj hAp.2.2.2.2.2.1 hX
  obtain ⟨N₁, hN₁, hred⟩ := EichlerShimuraIwahori.ResidualTrivialisation.exists_red_triv hr'
  obtain ⟨B₀, N₀, hN₀, hbc⟩ := hA k p ι n P r hAp hsc
  obtain ⟨ℓ, hℓ, hℓw⟩ := UnitarySimilitudeShimura.B1.exists_prime_mem w
  have hℓP : (ℓ : Zb) ∈ v.P := (nat_mem_over v ℓ).2 hℓw
  have hpv : (p : Zb) ∉ v.P := fun h => hw ((nat_mem_over v p).1 h)
  have hp : p.Prime := Fact.out
  have hpl : p ≠ ℓ := fun e => hpv (e ▸ hℓP)
  obtain ⟨q, hq0, hq⟩ := Nat.exists_infinite_primes (p + ℓ + 1)
  let B : Finset ℕ := insert p (insert ℓ (insert q B₀))
  have hpB : p ∈ B := Finset.mem_insert_self _ _
  have hℓB : ℓ ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hqB : q ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hB₀ : B₀ ⊆ B := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
  have hspl : PolarisedDeformation.Spl k v.P := (QuaternionJacquetLanglands.UnitaryDatumLevels.spl_iff (w := w) ⟨v.max, v.ov.symm⟩).2 hc
  have hNN : FiniteDimensional ℚ ((N₀ ⊔ N₁ : Fld)) := by
    have := hN₀; have := hN₁; infer_instance
  obtain ⟨K, hch, hBf, hdec, hsplK, hloc⟩ := hF k p (n + 1) B ((N₀ ⊔ N₁ : Fld)) v.P c hNN v.max hspl hpv
    (fun h => h ℓ hℓB hℓ hℓP) hcc
  obtain ⟨hkK, hfd⟩ := EichlerShimuraIwahori.SolubleChainConjugation.isSolubleChain_le hch
  have hfK : FiniteDimensional ℚ K := hfd inferInstance
  have : NumberField K := { to_finiteDimensional := hfK }
  have hKk : Gal K ≤ Gal k := Gal_anti hkK
  have hirr := hS K hfK hKk
  have hGs : Gal ((N₀ ⊔ N₁ : Fld)) = Gal N₀ ⊓ Gal N₁ := IntermediateField.fixingSubgroup_sup
  have hdec1 : Dec v.P ⊓ Gal k ≤ Gal K := by simpa using hdec 1 (one_mem _)
  let U : Set (Ideal Zb) := {Q | ∃ g ∈ Gal k, Q = g • v.P ∨ Q = c • g • v.P}
  have horb : ∀ Q ∈ U, (ℓ : Zb) ∈ Q ∧ (p : Zb) ∉ Q := fun Q hQ => by
    obtain ⟨g, -, e | e⟩ := hQ <;> subst e
    · exact ⟨(EichlerShimuraIwahori.IwahoriGaloisOrbit₂.nat_mem_smul g ℓ).2 hℓP, fun h => hpv ((EichlerShimuraIwahori.IwahoriGaloisOrbit₂.nat_mem_smul g p).1 h)⟩
    · exact ⟨(EichlerShimuraIwahori.IwahoriGaloisOrbit₂.nat_mem_smul c ℓ).2 ((EichlerShimuraIwahori.IwahoriGaloisOrbit₂.nat_mem_smul g ℓ).2 hℓP),
        fun h => hpv ((EichlerShimuraIwahori.IwahoriGaloisOrbit₂.nat_mem_smul g p).1 ((EichlerShimuraIwahori.IwahoriGaloisOrbit₂.nat_mem_smul c p).1 h))⟩
  have hout : ∀ Q, Q ∉ U → ∀ g ∈ Gal k, g • v.P ≠ Q ∧ c • g • v.P ≠ Q := fun Q hU g hg =>
    ⟨fun e => hU ⟨g, hg, Or.inl e.symm⟩, fun e => hU ⟨g, hg, Or.inr e.symm⟩⟩
  have hpN : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → loc K Q ≤ Gal N₀ := fun Q hQ hpQ =>
    (hloc Q hQ (fun h => h p hpB hp hpQ) (hout Q fun hU => (horb Q hU).2 hpQ)).trans (hGs ▸ inf_le_left)
  obtain ⟨wt, π, hcsd, hwt, hatt, hoff, hsphp, hiw⟩ := hbc K hch hBf hirr hpN
  obtain ⟨α', hIw', hms⟩ := hiw w v hdec1 α hIw
  have hconj : ∀ g ∈ Gal K, gen r' g = X * gen r g * X⁻¹ := fun g hg => hX g (hKk hg)
  have hiwa : ∀ g ∈ Gal k, PolarisedDeformation.HasIwahoriFixedVector π (g • v.P) := fun g hg => by
    let v' : UnitarySimilitudeShimura.Over k w := ⟨g • v.P, LocalLiftingRing.smul_max g v.max, by
      rw [v.ov]; exact (EllipticTateModule.TeichmullerQuadraticTwisting.under_smul (P := v.P) hg).symm⟩
    obtain ⟨α'', h'', -⟩ := hiw w v' (hdec g hg) α hIw
    exact EichlerShimuraIwahori.IwahoriGaloisOrbit₂.iwa_of_hasIwahoriEigenvector _ h''
  have hCM := hBf.fd.1
  have hckp := EichlerShimuraIwahori.IwahoriGaloisOrbit₂.conj_mem_gal_totallyReal₂ (K := K) hcc
  have hcK : c ∉ Gal K := hCM.cx c hcc
  have hc'K : c⁻¹ ∉ Gal K := fun h => hcK (by simpa using inv_mem h)
  refine ⟨K, inferInstance, wt, π, r', B, U, (PolarisedDeformation.pt K v.P v.max).v,
    SymplecticTransfer.unif _, fun j => ι.symm (refinementEigenvalue (PolarisedDeformation.pt K v.P v.max).v α' (fundamentalCoweight (n + 1) j)), ⟨X, hconj⟩, ?_,
    ⟨1, one_mem _, Or.inl (one_smul _ _).symm⟩, ⟨v.max, rfl⟩, EichlerShimuraIwahori.IwahoriOperatorsJacquetModule.isUniformiser_chosen_uniformiser,
    EichlerShimuraIwahori.IwahoriEigenvalueComparison.iwEig_of_hasIwahoriEigenvector ι π _ _ EichlerShimuraIwahori.IwahoriOperatorsJacquetModule.isUniformiser_chosen_uniformiser α' hIw', ⟨α', hms, hIw'.1, fun j _ => ?_⟩,
    EichlerShimuraIwahori.HeckeOperatorUniformizerChange.absNorm_eq v hKk hdec1, hdec1, fun φ hφ => EichlerShimuraIwahori.HeckeOperatorUniformizerChange.rc_frob v.max hKk hdec1 ⟨v.max, rfl⟩ hφ⟩
  · refine
      { seed :=
          { one := by have := hAp.1.two_le; omega
            bf := hBf
            conjSelfDual₂ := hcsd
            wt := hwt
            attachedInitial := EichlerShimuraIwahori.SolubleChainConjugation.attached_of_conj hatt (EichlerShimuraIwahori.SolubleChainConjugation.isRep_mono hr' hKk) hconj
            lvl := fun Q hQ hpQ => by
              unfold FramedDeformation.Lvl
              rw [if_neg not_false]
              exact hsphp Q hQ hpQ }
        pairingCondition := ⟨c, Y, hcc, EichlerShimuraIwahori.SolubleChainConjugation.prg_of_gal_le hprg hKk⟩
        big := EichlerShimuraIwahori.SolubleChainConjugation.big_conj hKk hX (hB k p ι n P r hAp hS K hfK hKk)
        ell := hpB
        off := fun Q hQ hO => by
          have h := hoff Q hQ (fun x hx => hO x (hB₀ hx))
          exact ⟨h.1, EichlerShimuraIwahori.SolubleChainConjugation.unram_conj hconj h.2⟩
        spl := fun Q hQ hO => hsplK Q hQ hO
        inv := fun P' hP' h hh => by
          obtain ⟨g, hg, e | e⟩ := hP' <;> subst e <;> by_cases hhK : h ∈ Gal K
          · exact ⟨h * g, mul_mem (hKk hhK) hg, Or.inl (smul_smul _ _ _)⟩
          · have h1 : c⁻¹ * h ∈ Gal K := hCM.two _ (inv_mem hckp) _ hh hc'K hhK
            refine ⟨c⁻¹ * h * g, mul_mem (hKk h1) hg, Or.inr ?_⟩
            simp only [smul_smul]; congr 1; group
          · have h1 : c⁻¹ * h * c⁻¹⁻¹ ∈ Gal K := TameTaylorWilesSystems.UnitaryFormTowers.cm_normal hCM (inv_mem hckp) hhK
            refine ⟨c⁻¹ * h * c⁻¹⁻¹ * g, mul_mem (hKk h1) hg, Or.inr ?_⟩
            simp only [smul_smul]; congr 1; group
          · have h1 : h * c ∈ Gal K := hCM.two _ hh _ hckp hhK hcK
            refine ⟨h * c * g, mul_mem (hKk h1) hg, Or.inl ?_⟩
            rw [smul_smul, smul_smul, mul_assoc]
        iwahoriPlaces := fun P' hP' => by
          have ho := horb P' hP'
          obtain ⟨g, hg, e | e⟩ := hP' <;> subst e
          · exact ⟨LocalLiftingRing.smul_max g v.max, fun h => h ℓ hℓB hℓ ho.1, ho.2, hiwa g hg⟩
          · exact ⟨LocalLiftingRing.smul_max c (LocalLiftingRing.smul_max g v.max), fun h => h ℓ hℓB hℓ ho.1, ho.2,
              hI K (n + 1) π _ c hcsd hcc (hiwa g hg)⟩
        triv := fun Q hQ hO hU g hg => by
          have h1 := hloc Q hQ hO (hout Q hU) hg
          rw [hGs] at h1
          exact hred g ⟨hKk hg.2, h1.2⟩
        deep := by
          obtain ⟨Q, hQm, hqQ⟩ := EichlerShimuraIwahori.SolubleChainConjugation.exists_max_mem q hq
          refine ⟨Q, hQm, fun h => h q hqB hq hqQ, fun hU => ?_, fun hpQ => ?_⟩
          · exact two_primes hQm hq hℓ (by omega) hqQ (horb Q hU).1
          · exact two_primes hQm hq hp (by omega) hqQ hpQ }
  · simp only [RingEquiv.apply_symm_apply]
    exact EichlerShimuraIwahori.IwahoriEigenvalueComparison.iwahoriEigenvalue_congr _ _ (EichlerShimuraIwahori.HeckeOperatorUniformizerChange.absNorm_eq v hKk hdec1) α' _

end EichlerShimuraIwahori.SolubleBaseChangeExistence
end
end
section
open scoped NumberField Classical Pointwise
open NumberField
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.GaloisClosureAndConjugation

theorem step_sol {d : ℕ} {K K' : Fld} (h : PolarisedDeformation.Step d K K') : SolStep K K' := by
  obtain ⟨-, hK', -, hle, ⟨ξ, hξ, hker, -⟩, -⟩ := h
  have h1 : ξ 1 = 1 := by
    have e := hξ 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at e
    exact (mul_eq_left.1 e.symm)
  let φ : Gal K →* Multiplicative (ZMod d) :=
    { toFun := fun g => ξ g
      map_one' := h1
      map_mul' := fun a b => hξ a a.2 b b.2 }
  have e : (Gal K').subgroupOf (Gal K) = φ.ker := by
    ext g
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    exact (hker g g.2).symm
  refine ⟨hle, hK'.1.fd, ?_⟩
  rw [e]
  exact ⟨inferInstance, Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective φ)⟩

theorem isSolubleChain_of_tower {K K' : Fld} (h : PolarisedDeformation.FieldTower₃ K K') : EichlerShimuraIwahori.SolubleBaseChangeStatements.IsSolubleChain K K' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => obtain ⟨d, hd⟩ := hs; exact ih.tail (step_sol hd)

theorem fd_of_le {E F : Fld} (h : E ≤ F) (hF : FiniteDimensional ℚ F) : FiniteDimensional ℚ E := by
  have := hF; exact CMBaseChange.finiteDimensional_rat_of_le h

theorem gal_closure (N : Fld) (hN : FiniteDimensional ℚ N) :
    ∃ N' : Fld, FiniteDimensional ℚ N' ∧ N ≤ N' ∧ ∀ g : G, ∀ h ∈ Gal N', g * h * g⁻¹ ∈ Gal N' := by
  have := hN
  obtain ⟨L, fL, le, st, -⟩ := CMBaseChange.exists_normalClosure_rat N
  refine ⟨L, fL, le, fun g h hh => mem_Gal.2 fun x hx => ?_⟩
  have e : h (g⁻¹ x) = g⁻¹ x := mem_Gal.1 hh _ (st _ _ hx)
  show g (h (g⁻¹ x)) = x
  rw [e]
  exact g.apply_symm_apply x

theorem galOver_totallyReal {K : Fld} (hK : PolarisedDeformation.Fd K) : GalOver (PolarisedDeformation.kp K) K :=
  ⟨inf_le_left, fun g hg h hh => TameTaylorWilesSystems.UnitaryFormTowers.cm_normal hK.1 hg hh⟩

theorem alt {K : Fld} (hK : PolarisedDeformation.Fd K) {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) {t : G} (ht : t ∈ Gal (PolarisedDeformation.kp K)) :
    t ∈ Gal K ∨ c⁻¹ * t ∈ Gal K := by
  by_cases h : t ∈ Gal K
  · exact Or.inl h
  · refine Or.inr (hK.1.two _ (inv_mem (EichlerShimuraIwahori.IwahoriGaloisOrbit₂.conj_mem_gal_totallyReal₂ hc)) _ ht (fun h' => hK.1.cx c hc ?_) h)
    simpa using inv_mem h'

end EichlerShimuraIwahori.GaloisClosureAndConjugation
end
end
section
open scoped NumberField Classical Pointwise
open NumberField
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace EichlerShimuraIwahori.SolubleFieldPrimeOrbit

theorem exists_prime_of_not_off {S : Finset ℕ} {Q : Ideal Zb} (h : ¬ Off S Q) :
    ∃ s ∈ S, s.Prime ∧ (s : Zb) ∈ Q := by
  by_contra hh
  push Not at hh
  exact h fun s hs hsp => hh s hs hsp

theorem orb_form {k K₀ : Fld} (hK₀ : PolarisedDeformation.Fd K₀) (hK : Gal K₀ ≤ Gal k) {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) (P₀ : Ideal Zb)
    {t h : G} (ht : t ∈ Gal (PolarisedDeformation.kp K₀)) (hh : h ∈ Gal k) :
    (∃ g ∈ Gal k, (t * h) • P₀ = g • P₀) ∨ (∃ g ∈ Gal k, (t * h) • P₀ = c • g • P₀) := by
  rcases EichlerShimuraIwahori.GaloisClosureAndConjugation.alt hK₀ hc ht with h1 | h1
  · exact Or.inl ⟨t * h, mul_mem (hK h1) hh, rfl⟩
  · refine Or.inr ⟨c⁻¹ * t * h, mul_mem (hK h1) hh, ?_⟩
    rw [smul_smul]; congr 1; group

theorem solubleChainInRangeExists_of_toSplitField (hFd : EichlerShimuraIwahori.SolubleBaseChangeStatements.SolubleChainToSplitField) : EichlerShimuraIwahori.SolubleBaseChangeStatements.SolubleChainInRangeExists := by
  intro k _ _ p m _ S N P₀ c hN hP₀ hspl hpP₀ hSP₀ hc
  obtain ⟨K₀, hch₀, hFd₀, hdec₀⟩ := hFd k P₀ hP₀ hspl
  have fK₀ : FiniteDimensional ℚ K₀ := hFd₀.1.fd
  have hK₀k : Gal K₀ ≤ Gal k := Gal_anti (EichlerShimuraIwahori.SolubleChainConjugation.isSolubleChain_le hch₀).1
  obtain ⟨N', fN', hNN', hN'n⟩ := EichlerShimuraIwahori.GaloisClosureAndConjugation.gal_closure N hN
  have hGN : Gal N' ≤ Gal N := Gal_anti hNN'
  have hckp : c ∈ Gal (PolarisedDeformation.kp K₀) := EichlerShimuraIwahori.IwahoriGaloisOrbit₂.conj_mem_gal_totallyReal₂ hc
  obtain ⟨T, -, hT, hTD, hTc⟩ := PolarisedDeformation.flMain.2.2.1 {Q | Q.IsMaximal ∧ ¬ Off S Q} (PolarisedDeformation.kp K₀) S ∅
    (EichlerShimuraIwahori.GaloisClosureAndConjugation.fd_of_le inf_le_left fK₀) (fun Q hQ => hQ) ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
    (fun _ h => by simp at h)
  have hcov : ∀ Q : Ideal Zb, Q.IsMaximal → ¬ Off S Q → ∃ P ∈ T, ∃ g ∈ Gal (PolarisedDeformation.kp K₀), Q = g • P := by
    intro Q hQ hS
    by_contra hh
    push Not at hh
    exact hTc Q ⟨hQ, hS⟩ fun P hP ⟨g, hg, e⟩ => hh P hP g hg e
  let Orb : Ideal Zb → Prop := fun P => ∃ h ∈ Gal k, Same (PolarisedDeformation.kp K₀) (h • P₀) P ∨ Same (PolarisedDeformation.kp K₀) (c • h • P₀) P
  let NP : Ideal Zb → Fld := fun P => if Orb P then ⊥ else N'
  have hcond : ∀ P ∈ T, FiniteDimensional ℚ (NP P) ∧ ∀ g ∈ loc (PolarisedDeformation.kp K₀) P, ∀ h ∈ loc K₀ P ⊓ Gal (NP P),
      g * h * g⁻¹ ∈ Gal (NP P) := by
    intro P _
    by_cases hO : Orb P
    · rw [show NP P = ⊥ from if_pos hO]
      refine ⟨inferInstance, fun g _ h _ => ?_⟩
      rw [Gal, IntermediateField.fixingSubgroup_bot]; trivial
    · rw [show NP P = N' from if_neg hO]
      exact ⟨fN', fun g _ h hh => hN'n g h hh.2⟩
  obtain ⟨K₁, ht₁, hFd₁, -, -, hK₁⟩ := PolarisedDeformation.flMain.1 K₀ K₀ T NP hFd₀ fK₀ (EichlerShimuraIwahori.GaloisClosureAndConjugation.galOver_totallyReal hFd₀) hT hcond
  have fK₁ : FiniteDimensional ℚ K₁ := hFd₁.1.fd
  have hK₁₀ : Gal K₁ ≤ Gal K₀ := Gal_anti (EichlerShimuraIwahori.SolubleChainConjugation.isSolubleChain_le (EichlerShimuraIwahori.GaloisClosureAndConjugation.isSolubleChain_of_tower ht₁)).1
  have hloc : ∀ P ∈ T, ∀ g ∈ Gal (PolarisedDeformation.kp K₀), ∀ y, y ∈ loc K₁ (g • P) ↔ g⁻¹ * y * g ∈ loc K₀ P ⊓ Gal (NP P) := by
    intro P hP g hg y
    have := (hK₁ P hP g hg).2 (g⁻¹ * y * g)
    rwa [show g * (g⁻¹ * y * g) * g⁻¹ = y by group] at this
  have hspl₁ : ∀ Q : Ideal Zb, Q.IsMaximal → ¬ Off S Q → PolarisedDeformation.Spl K₁ Q := fun Q hQ hS => by
    obtain ⟨P, hP, g, hg, rfl⟩ := hcov Q hQ hS
    exact (hK₁ P hP g hg).1
  have TX : DeRhamReciprocity.W.TowerWithPrescribedCompletions := DeRhamReciprocity.W.auxiliaryTowerImplication_holds PolarisedDeformation.flMain
  have hdisj : Disjoint ({p} : Finset ℕ) (S.erase p) := by simp
  obtain ⟨K₂, ht₂, hBf, -, hp₂, hB'₂⟩ := TX p m 0 K₁ N' K₁ {p} (S.erase p) Fact.out hFd₁ fN'
    ⟨fK₁, le_rfl, EichlerShimuraIwahori.GaloisClosureAndConjugation.galOver_totallyReal hFd₁⟩ hdisj (Finset.mem_singleton_self p)
    (fun Q hQ hO => hspl₁ Q hQ (fun h => hO fun s hs hsp => h s (Finset.mem_of_mem_erase hs) hsp))
  have hle₂ := (EichlerShimuraIwahori.SolubleChainConjugation.isSolubleChain_le (EichlerShimuraIwahori.GaloisClosureAndConjugation.isSolubleChain_of_tower ht₂)).1
  have hK₂₁ : Gal K₂ ≤ Gal K₁ := Gal_anti hle₂
  have hcase : ∀ Q : Ideal Zb, ¬ Off S Q → ¬ Off {p} Q ∨ ¬ Off (S.erase p) Q := fun Q hS => by
    obtain ⟨s, hs, hsp, hsQ⟩ := exists_prime_of_not_off hS
    by_cases e : s = p
    · subst e; exact Or.inl fun h => h s (Finset.mem_singleton_self s) hsp hsQ
    · exact Or.inr fun h => h s (Finset.mem_erase.2 ⟨e, hs⟩) hsp hsQ
  refine ⟨K₂, (hch₀.trans (EichlerShimuraIwahori.GaloisClosureAndConjugation.isSolubleChain_of_tower ht₁)).trans (EichlerShimuraIwahori.GaloisClosureAndConjugation.isSolubleChain_of_tower ht₂), hBf, ?_, ?_, ?_⟩
  · intro h hh y hy
    have hQm : (h • P₀).IsMaximal := LocalLiftingRing.smul_max h hP₀
    have hQS : ¬ Off (S.erase p) (h • P₀) := by
      obtain ⟨s, hs, hsp, hsQ⟩ := exists_prime_of_not_off hSP₀
      have hs' : s ≠ p := fun e => hpP₀ (e ▸ hsQ)
      exact fun hO => hO s (Finset.mem_erase.2 ⟨hs', hs⟩) hsp ((EichlerShimuraIwahori.IwahoriGaloisOrbit₂.nat_mem_smul h s).2 hsQ)
    refine hB'₂ _ hQm hQS ⟨hy.1, ?_⟩
    have hS' : ¬ Off S (h • P₀) := fun hO => hQS fun s hs hsp => hO s (Finset.mem_of_mem_erase hs) hsp
    obtain ⟨P, hP, g, hg, e⟩ := hcov _ hQm hS'
    have hO : Orb P := ⟨h, hh, Or.inl ⟨g⁻¹, inv_mem hg, by rw [e, smul_smul, inv_mul_cancel, one_smul]⟩⟩
    have hyK₀ : y ∈ Gal K₀ := hdec₀ h hh hy
    have hdP : g⁻¹ * y * g ∈ Dec P := by
      rw [Dec, MulAction.mem_stabilizer_iff, mul_smul, mul_smul, ← e, MulAction.mem_stabilizer_iff.1 hy.1, e,
        smul_smul, inv_mul_cancel, one_smul]
    have hgK : g⁻¹ * y * g ∈ Gal K₀ := by
      have := TameTaylorWilesSystems.UnitaryFormTowers.cm_normal hFd₀.1 (inv_mem hg) hyK₀
      rwa [inv_inv] at this
    have hbot : g⁻¹ * y * g ∈ Gal (NP P) := by
      rw [show NP P = ⊥ from if_pos hO, Gal, IntermediateField.fixingSubgroup_bot]; trivial
    have := (hloc P hP g hg y).2 ⟨⟨hdP, hgK⟩, hbot⟩
    rw [← e] at this
    exact this.2
  · intro Q hQ hS
    rcases hcase Q hS with h1 | h1
    · exact (hp₂ Q hQ h1).1
    · intro x hx
      have hxK₁ : x ∈ Gal K₁ := hspl₁ Q hQ hS ⟨hx.1, Gal_anti (TameTaylorWilesSystems.UnitaryFormTowers.realSubfield_mono hle₂) hx.2⟩
      exact hB'₂ Q hQ h1 ⟨hx.1, hxK₁⟩
  · intro Q hQ hS hout y hy
    rcases hcase Q hS with h1 | h1
    · exact hGN ((hp₂ Q hQ h1).2.1 hy)
    · obtain ⟨P, hP, g, hg, e⟩ := hcov Q hQ hS
      have hO : ¬ Orb P := by
        rintro ⟨h, hh, ⟨g', hg', e'⟩ | ⟨g', hg', e'⟩⟩
        · rcases orb_form hFd₀ hK₀k hc P₀ (mul_mem hg hg') hh with ⟨g₁, hg₁, e₁⟩ | ⟨g₁, hg₁, e₁⟩
          · exact (hout g₁ hg₁).1 (by rw [← e₁, e, e']; simp only [smul_smul, mul_assoc])
          · exact (hout g₁ hg₁).2 (by rw [← e₁, e, e']; simp only [smul_smul, mul_assoc])
        · rcases orb_form hFd₀ hK₀k hc P₀ (mul_mem (mul_mem hg hg') hckp) hh with ⟨g₁, hg₁, e₁⟩ | ⟨g₁, hg₁, e₁⟩
          · exact (hout g₁ hg₁).1 (by rw [← e₁, e, e']; simp only [smul_smul, mul_assoc])
          · exact (hout g₁ hg₁).2 (by rw [← e₁, e, e']; simp only [smul_smul, mul_assoc])
      have hy₁ : y ∈ loc K₁ (g • P) := by rw [← e]; exact ⟨hy.1, hK₂₁ hy.2⟩
      have h2 := ((hloc P hP g hg y).1 hy₁).2
      rw [show NP P = N' from if_neg hO] at h2
      have h3 := hN'n g _ h2
      rw [show g * (g⁻¹ * y * g) * g⁻¹ = y by group] at h3
      exact hGN h3

end EichlerShimuraIwahori.SolubleFieldPrimeOrbit
end
end
