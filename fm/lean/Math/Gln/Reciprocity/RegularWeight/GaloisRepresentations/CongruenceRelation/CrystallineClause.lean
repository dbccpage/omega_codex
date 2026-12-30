import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.WeightZeroStatement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.IntegralExtensionOfPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Semisimplification
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.Main
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.NonOrdinaryVanishing
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.TwistedInvolution
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.FromShimuraVariety
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineSemisimplification.Main
import Gln.Functoriality.SmallRank.ModuliSpaces.ShimuraIntegralModels.GaloisRepresentations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TorsionLimits.ApproximateTraceRelations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.SemisimpleLimit
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter AutomorphicRepresentationsGL UnitarySimilitudeShimura UnitarySimilitudeShimura.D
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace EichlerShimuraIwahori
namespace EichlerShimuraFromCoefficients

theorem polynomialKillsDcrisAt_prod_of_coeff {l : ℕ} [Fact l.Prime] {n : ℕ} (ι : Ql l ≃+* ℂ) {k : Fld} [NumberField k]
    {w : HeightOneSpectrum (𝓞 k)} (v : Over k w) (r : Rep n (Ol l)) (β : Fin n → ℂ)
    (h : FrobeniusSumKillsDcrisAt v r (n + 1) fun e => ι.symm ((∏ i, (Polynomial.X - Polynomial.C (β i))).coeff e)) :
    PolynomialKillsDcrisAt ι v r (∏ i, (Polynomial.X - Polynomial.C (β i))) := by
  intro j hj f hf
  have hdeg : ((∏ i, (Polynomial.X - Polynomial.C (β i))).map ι.symm.toRingHom).natDegree = n := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingEquiv.injective _),
      Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
    simp
  unfold PolynomialKillsDcris
  rw [hdeg]
  have e : ((∏ i, (Polynomial.X - Polynomial.C (β i))).map ι.symm.toRingHom).coeff =
      fun e => ι.symm ((∏ i, (Polynomial.X - Polynomial.C (β i))).coeff e) :=
    funext fun e => Polynomial.coeff_map _ _
  rw [e]
  exact h j hj f hf
end EichlerShimuraFromCoefficients

set_option maxHeartbeats 1600000 in
theorem standardDecompositionImplication_holds : ConstituentRepEichlerShimuraOfInputs := by
  intro hF hRDw hSL k E₀ _ _ B _ _ _ _ _ N _ C S I T l _ ι K P hyp hFull ⟨X, hPES⟩ hsm hP hne hmult hgen
  have hS := stSoft
  have hC := stC
  have hB1 := stB1 stSoft
  have hB2 := ordinaryFixedPointsDefiniteComparison_holds
  have hCN := parahoricToSphericalLevel'
  have hCr := crystallineSemisimplificationTwist_holds
  haveI : FiniteDimensional ℚ_[l] (subgroupFixedVectors K (X.R (N - 1))) := X.fd (N - 1) K hsm
  have hfin : {w : Pl k | ((l : ℕ) : 𝓞 k) ∈ w.asIdeal}.Finite := by
    have hl0 : ((l : ℕ) : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
    have hI : Ideal.span {((l : ℕ) : 𝓞 k)} ≠ 0 := by
      simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hl0
    exact (Ideal.finite_factors hI).subset fun w hw => Ideal.dvd_span_singleton.2 hw
  obtain ⟨w, hw, ψ, hsp, hG, M, hA⟩ := (hFull K hsm).2 hfin.toFinset
  have hwl : ((l : ℕ) : 𝓞 k) ∉ w.asIdeal := fun h => hw (hfin.mem_toFinset.2 h)
  obtain ⟨Pm, hPm, hund⟩ := WeilDeligneTheory.exists_over k w
  let v : Over k w := ⟨Pm, hPm, hund.symm⟩
  have hl : (l : Zb) ∉ v.P := fun h => hwl (by
    rw [← hund, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact h)
  obtain ⟨σ, hσ⟩ := exists_frob k v.P
  obtain ⟨f, sw, y₁, hy₁, hy₁0, hsw, hEB1, hEB2, hE2, hnil, hcomm⟩ :=
    exists_E hS hC hB1 X ι hyp hsm hP hne hmult hgen M v hsp hG hl hA
  have hW : ∀ g, ∀ x ∈ LinearMap.range (EVf (X.R (N - 1)) f sw),
      GaloisOnFixedVectors X K g x ∈ LinearMap.range (EVf (X.R (N - 1)) f sw) := by
    rintro g _ ⟨t, rfl⟩
    exact ⟨GaloisOnFixedVectors X K g t, LinearMap.congr_fun (hcomm g) t⟩
  obtain ⟨a, y, α, c, z, hI, hy, hy0, hE, hcz, hz⟩ := aff_data (T := T) hS hyp hsm hP hne hsp hG
  obtain ⟨r₀, hr₀⟩ := place_trace hS hC hB1 hB2 hCN X ι hyp hsm hP hne hgen hy₁ hy₁0 f sw hsw hEB1 hEB2
    hE2 hnil hcomm M v hsp hG hl hσ hI hy hy0 hE hcz hz
  have hinv : GaloisOnFixedVectors X K σ⁻¹ * GaloisOnFixedVectors X K σ = 1 := by
    rw [← galoisOnFixedVectors_mul X K (inv_mem hσ.1) hσ.1, inv_mul_cancel, galoisOnFixedVectors_one]
  have hfr : Module.finrank (Ql l) (LinearMap.range (EVf (X.R (N - 1)) f sw)) = N :=
    dim_W (GaloisOnFixedVectors X K σ⁻¹) (GaloisOnFixedVectors X K σ) (hW _) (hW _) hinv _ (beta_ne hS hyp hgen ι hsp hI hy hy0 hE hz) r₀ hr₀
  obtain ⟨b⟩ := exists_basis_of_finrank _ hfr
  have hEid : ∀ x ∈ LinearMap.range (EVf (X.R (N - 1)) f sw), EVf (X.R (N - 1)) f sw x = x := by
    rintro _ ⟨t, rfl⟩; exact LinearMap.congr_fun hE2 t
  have hcont : ∀ i j, ContinuousOn (fun g => b.repr ⟨GaloisOnFixedVectors X K g (b j), hW g _ (b j).2⟩ i) (Gal k) := fun i j => by
    have h := continuousOn_galoisOnFixedVectors X hsm ((b.coord i) ∘ₗ (EVf (X.R (N - 1)) f sw).rangeRestrict) (b j : _)
    refine h.congr fun g _ => ?_
    have e : (EVf (X.R (N - 1)) f sw).rangeRestrict (GaloisOnFixedVectors X K g (b j)) = ⟨GaloisOnFixedVectors X K g (b j), hW g _ (b j).2⟩ :=
      Subtype.ext (hEid _ (hW g _ (b j).2))
    simp only [LinearMap.comp_apply, e, Module.Basis.coord_apply]
  obtain ⟨Rw, hRw1, hRw2⟩ := rw_build b (GaloisOnFixedVectors X K) hW (galoisOnFixedVectors_one X K) (fun a ha c hc => galoisOnFixedVectors_mul X K ha hc) hcont
  obtain ⟨r₁, hr₁, hiso⟩ := IdempotentLifting₂.lat hRw1
  obtain ⟨r, hr, hss, htr, htriv⟩ := gal_build hRw1
  obtain ⟨itg, -, hinc, descentField1, hlev⟩ := hS k E₀ B N C S hyp
  haveI := itg
  obtain ⟨ho, hc⟩ := T.small_isOpen_isCompact K hsm
  obtain ⟨Xf, hXf⟩ := (hlev K ho hc).1
  have hfd : FiniteDimensional ℂ (DoubleCosetFunctions K (Del B C)) := UnitarySimilitudeShimura.D.automorphicForm_fd Xf hXf
  refine ⟨r, hr, hss, fun w' ψ' M' v' hsp' hG' => ⟨fun hl' => ?_,
    fun a' y' α' c' z' hI' hy' hy0' hE' hcz' hz' => ⟨fun hl' => ?_, fun hl' => ?_⟩⟩⟩
  · have hloc : loc k v'.P ≤ Gal k := inf_le_right
    have hsub := isSubquotientOfBaseChange_of_iso X b hW hloc hRw2 hiso
    have hrep : IsRep (loc k v'.P) r₁ := ⟨fun a ha c hc => hr₁.1 a (hloc ha) c (hloc hc), hr₁.2.mono hloc⟩
    have hcb := X.cris K w' ψ' M' v' (N - 1) N r₁ hsm hl' hrep hsub
    refine (hCr l k v'.P N (N - 1) r₁ r hr₁ hr hcb).1 hss fun g hg => ?_
    apply Subtype.ext
    rw [← IdempotentLifting₂.tr_gen, ← IdempotentLifting₂.tr_gen, htr g hg, tr_iso hiso hg]
  · refine ⟨fun g hg => htriv g hg.2 (Units.ext ?_), fun φ hφ => ?_⟩
    · have hF := Fa_eq_one_of_fixes X hg.2 (X.unr K w' ψ' M' v' hsm hl' (N - 1) g hg)
      have e : (GaloisOnFixedVectors X K g).restrict (hW g) = LinearMap.id :=
        LinearMap.ext fun x => Subtype.ext (by simp [hF])
      rw [hRw2 g hg.2, e, LinearMap.toMatrix_id]; rfl
    · obtain ⟨r₂, hr₂⟩ := place_trace hS hC hB1 hB2 hCN X ι hyp hsm hP hne hgen hy₁ hy₁0 f sw hsw hEB1 hEB2
        hE2 hnil hcomm M' v' hsp' hG' hl' hφ hI' hy' hy0' hE' hcz' hz'
      have htrace : ∀ m, r₂ ≤ m → ((gen r φ⁻¹).val ^ m).trace =
          ∑ i, (ι.symm (z' * (qw w' : ℂ) ^ (N - 1) / α' i)) ^ m := fun m hm => by
        have hg := pow_mem (inv_mem hφ.1) m
        have e := Fa_map_pow X K (inv_mem hφ.1) m
        have h' : ∀ x ∈ LinearMap.range (EVf (X.R (N - 1)) f sw),
            (GaloisOnFixedVectors X K φ⁻¹ ^ m) x ∈ LinearMap.range (EVf (X.R (N - 1)) f sw) := fun x hx => by
          rw [← e]; exact hW _ x hx
        have e2 : (GaloisOnFixedVectors X K (φ⁻¹ ^ m)).restrict (hW _) = (GaloisOnFixedVectors X K φ⁻¹ ^ m).restrict h' :=
          LinearMap.ext fun x => Subtype.ext (by simp only [LinearMap.coe_restrict_apply, e])
        rw [gen_pow hr (inv_mem hφ.1), htr _ hg, hRw2 _ hg, ← LinearMap.trace_eq_matrix_trace, e2]
        exact hr₂ m hm h'
      have hdet : (gen r φ⁻¹).val.det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit (gen r φ⁻¹))).ne_zero
      obtain ⟨-, hcp⟩ := SchurDensity.charpoly_eq_prod_of_trace_pow _ hdet _ (beta_ne hS hyp hgen ι hsp' hI' hy' hy0' hE' hz') r₂ htrace
      rw [hcp, Polynomial.map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp
  · obtain ⟨hHF, hRel⟩ := hF k E₀ B N C S I T K w' ψ' M' v' hyp hsm hsp' hG' c' hcz'
    have hq : (qw w' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (residueCard_ne_zero₆ w')
    have hw' : conjPlace k w' ≠ w' := (descentField1 w' 1 hsp' one_ne_zero).1
    obtain ⟨a'', hI'', -, -, hcm⟩ := hinc w' ψ' hw'
    obtain rfl : a' = a'' := MonoidHom.ext fun g =>
      LocalHeckeLift.isLocalAtPlace_ext ψ' (hI' g).1 (hI'' g).1 (by rw [(hI' g).2, (hI'' g).2])
    have hcc : c' ∈ Subgroup.center (UnitarySimilitudeGroupType B C) := by
      obtain ⟨-, c₁, -, h2, hu⟩ := descentField1 w' (qw w' : ℚ)⁻¹ hsp' (inv_ne_zero hq)
      rw [hu c' hcz']; exact h2
    have S' := LocalHeckeLift.splitting_of_goodAt₂ hG' hI' hcm
    have hcm' : ∀ e, ∀ φ', HFn K φ' → ∀ x ∈ subgroupFixedVectors K (X.R (N - 1)),
        hk K (X.R (N - 1)) (HeckePolynomialCoeff K ψ' c' e) (hk K (X.R (N - 1)) φ' x) =
          hk K (X.R (N - 1)) φ' (hk K (X.R (N - 1)) (HeckePolynomialCoeff K ψ' c' e) x) :=
      fun e φ' hφ' x hx => HeckeCoefficientCommutation.hc_comm hI' S' hcc hφ' hx
    have hEc : ∀ e, genV (Ql l) (X.R (N - 1)) ⟨HeckePolynomialCoeff K ψ' c' e, hHF e⟩ * EVf (X.R (N - 1)) f sw =
        EVf (X.R (N - 1)) f sw * genV (Ql l) (X.R (N - 1)) ⟨HeckePolynomialCoeff K ψ' c' e, hHF e⟩ :=
      fun e => RestrictionCommutation.ev_comm (hHF e) (hcm' e) f sw
    have hWh : ∀ e, ∀ x ∈ LinearMap.range (EVf (X.R (N - 1)) f sw),
        genV (Ql l) (X.R (N - 1)) ⟨HeckePolynomialCoeff K ψ' c' e, hHF e⟩ x ∈ LinearMap.range (EVf (X.R (N - 1)) f sw) :=
      fun e => RestrictionCommutation.range_st (hEc e)
    have hloc : loc k v'.P ≤ Gal k := inf_le_right
    have hsubq := isSubquotientOfBaseChange_of_iso X b hW hloc hRw2 hiso
    have hrep : IsRep (loc k v'.P) r₁ := ⟨fun a ha c hc => hr₁.1 a (hloc ha) c (hloc hc), hr₁.2.mono hloc⟩
    have hcb := X.cris K w' ψ' M' v' (N - 1) N r₁ hsm hl' hrep hsubq
    obtain ⟨Y, hY⟩ := hiso
    have hsub := SubrepresentationCriterion.subT_of X b hW hloc hRw2 Y hY (N + 1) (HeckePolynomialCoeff K ψ' c') hHF hWh
    have hest := hPES K w' ψ' M' v' (N + 1) (HeckePolynomialCoeff K ψ' c') hsm hl' hHF hRel (N - 1) N (gen r₁) _ hsub
    have hgenr₁ : ∀ g ∈ Gal k, (gen r₁ g).val = ConjugatedEndomorphismMatrix.conjugatedMatrix₂ Y b ((GaloisOnFixedVectors X K g).restrict (hW g)) := fun g hg => by
      rw [hY g hg, Units.val_mul, Units.val_mul, hRw2 g hg]; rfl
    refine EichlerShimuraFromCoefficients.polynomialKillsDcrisAt_prod_of_coeff ι v' r (fun i => z' * (qw w' : ℂ) ^ (N - 1) / α' i) (RestrictedCongruenceRelation.crystalline_eichlerShimura_of v' (hSL l).1 hr₁ hr hss
      (fun g hg => (tr_iso ⟨Y, hY⟩ hg).trans (htr g hg).symm) hcb ?_ ?_ ?_ hest
      (fun j hj f hf => ((hRDw l k w' v' hl').2 j hj f hf).1))
    · intro e _ g hg
      rw [hgenr₁ g hg]
      exact ConjugatedEndomorphismMatrix.commute_tmat_of_comm Y b (RestrictionCommutation.restrict_comm _ _ (RestrictionCommutation.heckeOperator_comm_galoisAction X _ g))
    · intro e _ e' _
      exact ConjugatedEndomorphismMatrix.commute_tmat_of_comm Y b (RestrictionCommutation.restrict_comm _ _ (RestrictionCommutation.genV_comm_of_hecke_comm (hHF e) (hcm' e) _))
    · intro e he
      obtain ⟨m, hm⟩ := hnil ⟨HeckePolynomialCoeff K ψ' c' e, hHF e⟩
        (ι.symm ((∏ i, (Polynomial.X - Polynomial.C (z' * (qw w' : ℂ) ^ (N - 1) / α' i))).coeff e))
        (fun x hx => by
          rw [RingEquiv.apply_symm_apply]
          exact HeckeCoefficientEigenvalues.hc_eig ho hc hG' hI' hcm hP hne hfd hy' hy0' hE' hcc hz' (Nat.lt_succ_iff.1 he) x hx)
      exact ConjugatedEndomorphismMatrix.isNilpotent_tmat_sub_scalar Y b (RestrictionCommutation.nil_restrict hE2 (hEc e) hm)

end EichlerShimuraIwahori

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology ComplexConjugate
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WithZero Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori
namespace GaloisCongruenceRelation
open UnitarySimilitudeShimura UnitarySimilitudeShimura.E Crystallinity.ShimuraVarietyDatum

theorem shimuraGaloisCongruence_of (hSoft : StSoft) (hCr : CrystallineSemisimplificationTwist) (hAE : WeightZeroCongruenceRelation) (hD : ConstituentRepEichlerShimura) (hPR : HasCrystallineWeilCohomology) (hSh : Crystallinity.ShVarE)
    (hR : RDw) (hLw : ∀ (l : ℕ) [Fact l.Prime], Laws l) (hExt : EExtE) (hHk : EHk) (hEig : SphericalEigenvectorExists) (hSph : SphericalAlmostAllSplitPlaces)
    (hGal : GaloisCharacterOfHeckeCharacter) (hSpl : ESplit) (hIso : IsoOfChebotarevBrauerNesbitt) : ShimuraGaloisCongruence := by
  intro k E₀ _ _ B _ _ _ _ _ N C S π l _ ι hb hu hodd h1 hd hc hmo hgen
  have : NeZero N := ⟨by omega⟩
  have hy : Hyp k E₀ B N C S := ⟨hb, hodd, h1, hd, hu⟩
  obtain ⟨I, T, hS1, hfull⟩ := hSh k E₀ B N C S hb hu hodd h1 hd
  have hfull' : T.Full E₀ := hfull
  obtain ⟨W, hW, hWc, hWp⟩ := hPR l
  obtain ⟨Rs, hRs⟩ := hSph k E₀ B N C S π hy hc hmo hgen
  have step : ∀ w (ψ : Spl B N w) H, SplitE E₀ w → HasHeckePolynomialAt C (tr1 _) π ψ H →
      ∃ (K : Subgroup (UnitarySimilitudeGroupType B C)) (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)) (r : Rep N (Ol l)), T.sm K ∧ GoodAt E₀ K ψ ∧
        Nonempty (Model T E₀ K ψ) ∧ ConstU P ∧ IsExt π P ∧ P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ ∧
        GoodRepEichlerShimura.IsGoodRepWithEichlerShimura T E₀ ι K P r := by
    intro w ψ H hs hH
    obtain ⟨P, ω, cu, ext, mu, gu, hk, hfin, ⟨K₁, o1, c1, g1, f1⟩, hω⟩ :=
      hExt k E₀ B N C S π hy hc hmo hgen w ψ H hs hH
    obtain ⟨χ, art, ⟨m, hm0, hm⟩, ⟨L, fdL, hL⟩, ram⟩ := hGal k ω hk hfin
    obtain ⟨K, hKle, sK, gK, hM⟩ := hS1 w ψ K₁ hs o1 c1 g1
    have hK : P ⊓ subgroupFixedVectors K (rt _) ≠ ⊥ := fun e =>
      f1 (le_bot_iff.1 (e ▸ inf_le_inf_left _ (fixedVectors_anti hKle _)))
    have hpk : ∃ X : Pack T E₀ l, SatisfiesEichlerShimura X := hAE k E₀ B N C I T l W hW hWc hWp ⟨K, sK⟩
    obtain ⟨r, gr⟩ := GoodRepEichlerShimura.goodE hSoft hCr hD (hLw l) hR T ι hy hfull' hpk P cu mu gu ω hω χ art m hm0 hm
      fdL hL ram K sK hK
    exact ⟨K, P, r, sK, gK, hM, cu, ext, hK, gr⟩
  obtain ⟨w₀, hw₀R, hw₀s, -⟩ := hSpl k E₀ hb Rs {2} (by simpa using Nat.prime_two)
  obtain ⟨ψ₀, H₀, hH₀⟩ := hRs w₀ hw₀R hw₀s
  obtain ⟨K₀, P₀, r, sK₀, -, -, cu₀, ext₀, hK₀, gr₀⟩ :=
    step w₀ ψ₀ H₀ hw₀s hH₀
  refine ⟨r, gr₀.1.1, gr₀.1.2.1, fun w v ψ H hs hH => ?_⟩
  obtain ⟨K, P, r', sK, gK, ⟨M⟩, cu, ext, hK, gr⟩ := step w ψ H hs hH
  have iso := cmp hSoft hEig hHk hIso T ι π hy hc hmo hgen hfull' sK sK₀ cu cu₀ ext ext₀ hK hK₀ gr.1 gr₀.1
  have hsoft := hSoft k E₀ B N C S hy
  obtain ⟨a, ha, -⟩ := hsoft.2.2.1 w ψ (hsoft.2.2.2.1 w 1 hs one_ne_zero).1
  have oc := T.small_isOpen_isCompact K sK
  obtain ⟨y, α, hy1, hy2, he⟩ := hEig k E₀ B N C S P hy cu w ψ a K hs ha oc.1 oc.2 gK hK
  have hk := hHk k E₀ B N C S π hy hc hmo hgen
  have hpe := hk.1 w ψ _ _ hs (hk.2 P w ψ a y α cu ext hs ha hy1 hy2 he) hH
  refine ⟨fun hl => ?_, fun hl => ⟨?_, ?_⟩⟩
  · have fr := (gr.1.2.2 w ψ M v hs gK).2 hl a y α ha hy1 hy2 he
    rw [hpe] at fr
    exact frobeniusCharpoly_of_iso iso fr
  · exact (hCr l k v.P N (N - 1) r' r gr.1.1 gr₀.1.1 ((gr.1.2.2 w ψ M v hs gK).1 hl)).1 gr₀.1.2.1 (tr_iso iso)
  · have es := gr.2 w ψ M v hs gK hl a y α ha hy1 hy2 he
    rw [hpe] at es
    exact EichlerShimuraTwist.eichlerShimura_iso (hLw l) ι v iso es

end GaloisCongruenceRelation
end EichlerShimuraIwahori
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement MvPolynomial TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra
noncomputable section
namespace EichlerShimuraIwahori.EichlerShimuraLimit
open FramedDeformation.CrystallineBox.TraceLatticeStep FramedDeformation.CrystallineBox.SemisimpleLimitInBox EichlerShimuraIwahori.TraceRelationDenseExtension EichlerShimuraIwahori.AlgebraicExpansion
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

def groupElementVariable (H : Set G) (g : G) : MvPolynomial (H ⊕ ℕ) (Ol l) :=
  if h : g ∈ H then X (Sum.inl ⟨g, h⟩) else 0

def extraVariableMonomial (H : Set G) (z : ℕ →₀ ℕ) : MvPolynomial (H ⊕ ℕ) (Ol l) := z.prod fun e k => X (Sum.inr e) ^ k

def translatedRelationPolynomial (H : Set G) (c : G × (ℕ →₀ ℕ) →₀ ℤ_[l]) (x : G) : MvPolynomial (H ⊕ ℕ) (Ol l) :=
  c.sum fun z t => C (oz t) * groupElementVariable H (x * z.1) * extraVariableMonomial H z.2

theorem eval_translatedRelationPolynomial {H : Subgroup G} (ρ : Rep N (Ol l)) (hρ : IsHom H ρ) (bb : ℕ → Ol l)
    (c : G × (ℕ →₀ ℕ) →₀ ℤ_[l]) (hc : ∀ z ∈ c.support, z.1 ∈ H) {x : G} (hx : x ∈ H) :
    ((eval (Sum.elim (fun g : (H : Set G) => (ρ g).val.trace) bb) (translatedRelationPolynomial H c x) : Ol l) : Ql l) =
      ((gen ρ x).val * c.sum fun z t => t • (z.2.prod fun e k => (bb e : Ql l) ^ k) • (gen ρ z.1).val).trace := by
  rw [tr_sum]
  change algebraMap (Ol l) (Ql l) _ = _
  rw [translatedRelationPolynomial, Finsupp.sum, map_sum, map_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hxg : x * z.1 ∈ (H : Set G) := H.mul_mem hx (hc z hz)
  have e : (gen ρ x).val * (gen ρ z.1).val = (gen ρ (x * z.1)).val := by
    rw [hρ.gen x hx z.1 (hc z hz)]; rfl
  rw [Matrix.mul_smul, Matrix.trace_smul, e, gen_tr]
  rw [groupElementVariable, dif_pos hxg]
  simp [extraVariableMonomial, Finsupp.prod, oz, Algebra.smul_def]
  ring

theorem semisimpleLimitRelation_of_algebraicLemma (A : EichlerShimuraAlgebraicLemma) : EichlerShimuraSemisimpleLimit := by
  intro l _ N E lo hi k _ w v r a hlo hl hrep hss hlim
  obtain ⟨s, C, hs, hC, hB⟩ := FramedDeformation.CrystallineBox.tQs_holds l N (Gal k) (gen r) hrep.1.gen hss
  obtain ⟨a0, ha⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hC) (lt_one (l := l))
  have hsub : loc k v.P ≤ Gal k := inf_le_right
  refine A l N E lo hi k w v r ((l : Ql l) ^ a0) a hlo hl (hrep.mono hsub)
    (pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)) fun m => ?_
  obtain ⟨J, _, ρ, b, D, hD, hcl, hρ, h⟩ := hlim m
  obtain ⟨ε, ε0, hε⟩ := approximate_trace_relation_extra_variables hD hcl (fun j => (hρ j).1) hrep h
  refine ⟨J, inferInstance, fun _ => N, ρ, b, (loc k v.P : Set G), subset_rfl, subset_closure,
    fun j => (hρ j).2, fun c hc hj => ?_⟩
  have hc' : ∀ z ∈ c.support, z.1 ∈ Gal k := fun z hz => hsub (hc z hz)
  have hX : (c.sum fun z t => t • (z.2.prod fun e k => (a e : Ql l) ^ k) • (gen r z.1).val) ∈
      Submodule.span (Ql l) ((fun g => (gen r g).val) '' (Gal k : Set G)) :=
    Submodule.sum_mem _ fun z hz => Submodule.smul_of_tower_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨z.1, hc' z hz, rfl⟩))
  intro i j
  have hb := hB _ hX (‖(l : Ql l)‖ ^ m) (by positivity) (fun x hx => by
    rw [← eval_translatedRelationPolynomial r hrep.1 a c hc' (hs x hx)]
    refine hε _ fun j => ?_
    rw [eval_translatedRelationPolynomial (ρ j) (hρ j).1.1 (b j) c hc' (hs x hx), hj j]
    simpa using ε0) i j
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow]
  have B0 : (0 : ℝ) ≤ ‖(l : Ql l)‖ ^ m := by positivity
  have h1 : ‖(l : Ql l)‖ ^ a0 * C ≤ 1 := by
    have := mul_lt_mul_of_pos_right ha hC
    rw [inv_mul_cancel₀ hC.ne'] at this
    exact this.le
  calc _ ≤ ‖(l : Ql l)‖ ^ a0 * (C * ‖(l : Ql l)‖ ^ m) := by gcongr
    _ = (‖(l : Ql l)‖ ^ a0 * C) * ‖(l : Ql l)‖ ^ m := by ring
    _ ≤ _ := mul_le_of_le_one_left B0 h1

end EichlerShimuraIwahori.EichlerShimuraLimit
end
end
section
namespace EichlerShimuraIwahori

theorem moduleTorsionLimitRelation_of_eigenvalues (h : ∀ (p : ℕ) [Fact p.Prime], TorsionLimitEigenvalues p) (hr : RDw) : EichlerShimuraIwahori.EichlerShimuraModuleTorsionLimit := ModuleTorsionLimit.moduleTorsionLimitRelation_of_torsionLimitEigenvalues h hr

theorem semisimpleLimitRelation_of_eigenvalues (h : ∀ (p : ℕ) [Fact p.Prime], TorsionLimitEigenvalues p) (hr : RDw) : EichlerShimuraIwahori.EichlerShimuraSemisimpleLimit :=
  EichlerShimuraLimit.semisimpleLimitRelation_of_algebraicLemma (AlgebraTorsionLimit.eichlerShimuraAlgebraicLemma_of_torsionLimit h hr)

end EichlerShimuraIwahori
end
