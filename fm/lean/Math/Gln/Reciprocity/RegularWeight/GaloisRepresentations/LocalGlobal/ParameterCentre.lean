import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.Purity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.Levels
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.GeometricLevels
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.FullCompatibility
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.TotallyRealCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.Consistency
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilGroupEmbedding
import Gln.Functoriality.SmallRank.Statements.Functoriality.ArtinAutomorphy
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.AttachedRepresentation
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedPairs
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.ComponentEigenvectors
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.RegularGeometric
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.AttachedRepresentations
import Gln.Reciprocity.RegularWeight.Assembly.Reciprocity.GaloisRepresentations
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobalAtP.MonodromyTraces
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.RegularNilpotent
section
open scoped NumberField Classical Polynomial
open Polynomial
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.FullCompatibilityAwayFromP

theorem pt_eq {y : Pt} {F : Fld} (hF : F = y.k) (fd : FiniteDimensional ℚ F) {P : Ideal Zb} (hP : P.IsMaximal)
    (hyP : y.P = P) : ptP F fd P hP = y := by
  obtain ⟨k0, fd0, v0, P0, m0, ov0⟩ := y
  subst hF
  change P0 = P at hyP
  subst hyP
  unfold ptP
  congr 1
  exact IsDedekindDomain.HeightOneSpectrum.ext ov0

theorem irr_of_inf {l n : ℕ} [Fact l.Prime] {F : Fld} {ρ : DworkFamily.St.Rep l n} (h : St.IrrInf F ρ) : St.Irr F ρ :=
  fun V hV => h V fun g hg _ v hv => hV g hg v hv

theorem piecesAutomorphic_of_L4 (hDn : W0.LDown) (hRA : RegularAlgebraicPatching.TwistRegularAlgebraic) (hAt : SphericalLocalCompatibility.AttachedLatticeTwist) (k : RegularReciprocity.St.Kind) (h4 : St.FontaineMazurIrreducible k) :
    PiecesAutomorphic k := by
  intro l n _ ι y P hP σ μ hyP hn hN hNC hrep hss hreg hirr hpure
  obtain ⟨_, hcm⟩ := hN
  obtain ⟨φ, e, hc, hwt, hatt⟩ := h4 l n y.k ι μ (gen σ) hcm hn hreg (irr_of_inf hirr)
  obtain ⟨π, hrk, hs, hi⟩ := hDn y.k n φ hcm hn hc
  obtain ⟨fd, ⟨⟨N, Pi⟩, hN0, hUn⟩⟩ := π
  change N = n at hrk
  subst hrk
  have hra := SphericalLocalCompatibility.regularAlgebraic_twAbs_half hN0 ι μ φ e Pi hRA (fun j => (hreg.reg j).1) hwt (fun j l h => hi j l h)
  have hs' : ∀ (P : Ideal Zb) (hP : P.IsMaximal) (v : RamanujanSelberg.Pl y.k) a, v.asIdeal = P.under (𝓞 y.k) → RamanujanSelberg.Sat v φ a →
      (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal y.k P hP)).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal y.k P hP)) = a :=
    fun P hP v a hv ha => RegularAlgebraicPatching.down_at hDn fd Pi hN0 hUn hs hP hv ha
  have hiso : St.Iso y.k (gen σ) (gen σ) := ⟨1, fun g _ => by simp⟩
  exact ⟨SphericalLocalCompatibility.normTwistedCuspForm Pi e, pt_eq rfl _ hP hyP, hra,
    ⟨hAt l ι y.k N Pi e φ (gen σ) σ hN0 hs' hreg.unr hatt hrep hiso, hss⟩⟩

def CentreU : Prop := ∀ (m : ℕ) (F : Fld) [NumberField F] (Pi : AutomorphicRepresentationsGL.Cusp F (Fin m)) (e : ℤ) (P : Ideal Zb) (hP : P.IsMaximal),
  0 < m → Pi.Unitary → ∀ a ∈ (SphericalLocalCompatibility.normTwistedCuspForm Pi e).normalizedTwistParameter P hP, |a.2 - ((e : ℝ) / 2 + (1 - (m : ℝ)) / 2)| < 1 / 2

def PiecesAutomorphicWithCentre (k : RegularReciprocity.St.Kind) : Prop := ∀ (l n : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (y : Pt) (P : Ideal Zb) (hP : P.IsMaximal)
  (σ : Rep n (Ol l)) (μ : HTw l) (w : ℤ), y.P = P → 0 < n → Nice y.k → IsCMNumberField₂ y.k → IsRep (Gal y.k) σ →
  AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal y.k) (gen σ) → RegularReciprocity.St.RegGeom k y.k μ (gen σ) → RegularReciprocity.St.IrrInf y.k (gen σ) → IsPureOfWeight₂ ι w μ →
  ∃ π' : AutomorphicRepresentationsGL.FC n, π'.pt P hP = y ∧ π'.π.IsRegularAlgebraic ∧ AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π' l ι σ ∧ ∀ b ∈ π'.normalizedTwistParameter P hP, |b.2 - (-(w : ℝ) / 2)| < 1 / 2

theorem sum_eq {M : Multiset ℤ} {A : ℂ} {w : ℤ} (hM : 0 < Multiset.card M)
    (h : (M.map (w - ·)).map (fun m : ℤ => A - (m : ℂ)) = (M.map fun m : ℤ => A - (m : ℂ)).map (- ·)) :
    2 * A = w := by
  have h2 := congrArg Multiset.sum h
  simp only [Multiset.map_map, Function.comp_def, Multiset.sum_map_neg] at h2
  rw [Multiset.sum_map_sub, Multiset.sum_map_sub] at h2
  simp only [Int.cast_sub, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] at h2
  have hc : (Multiset.card M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [Multiset.sum_map_sub, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] at h2
  have h3 : (Multiset.card M : ℂ) * (2 * A - w) = 0 := by linear_combination h2
  have h4 := (mul_eq_zero.1 h3).resolve_left hc
  linear_combination h4


theorem piecesAutomorphicWithCentre_of_L4 (hDn : W0.LDown) (hRA : RegularAlgebraicPatching.TwistRegularAlgebraic) (hAt : SphericalLocalCompatibility.AttachedLatticeTwist) (hR : W0.RamanujanPurityLaw) (hC : CentreU)
    (k : RegularReciprocity.St.Kind) (h4 : St.FontaineMazurIrreducible k) : PiecesAutomorphicWithCentre k := by
  intro l n _ ι y P hP σ μ w hyP hn hN hNC hrep hss hreg hirr hpure
  have hN' := hN
  obtain ⟨_, hcm⟩ := hN
  obtain ⟨φ, e, hc, hwt, hatt⟩ := h4 l n y.k ι μ (gen σ) hcm hn hreg (irr_of_inf hirr)
  obtain ⟨π, hrk, hs, hi⟩ := hDn y.k n φ hcm hn hc
  have hinf : ∀ j : DworkFamily.St.Qb →+* Ql l, W0.inf π (ι.toRingHom.comp j) =
      (μ j).map fun m : ℤ => ((n : ℂ) - 1 - e) / 2 - m := fun j => hi (ι.toRingHom.comp j) _ (hwt j)
  have halg : W0.Alg ({π} : W0.I y.k) ((n : ℤ) - 1 - e) := by
    intro J z hz
    rw [World.isobaricInfinityType, Multiset.singleton_bind] at hz
    have hJ : J = ι.toRingHom.comp (ι.symm.toRingHom.comp J) := by ext x; simp
    rw [hJ, hinf] at hz
    obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨m, by push_cast; ring⟩
  have hram := (hR y.k hN' π _ halg).2
  have hwe : (((n : ℤ) - 1 - e : ℤ) : ℂ) = w := by
    obtain ⟨τ⟩ : Nonempty (y.k →+* ℂ) := inferInstance
    obtain ⟨J, -⟩ := RegularAlgebraicPatching.ext_emb' τ
    have hjj : ∀ x, ι ((ι.symm.toRingHom.comp (conjugateEmbedding₂ J)) x) = star (ι ((ι.symm.toRingHom.comp J) x)) :=
      fun x => by simp [conjugateEmbedding₂]
    have hp := hpure _ _ hjj
    have e1 := hram (ι.toRingHom.comp (ι.symm.toRingHom.comp J))
    have e2 : ι.toRingHom.comp (ι.symm.toRingHom.comp (conjugateEmbedding₂ J)) = conjugateEmbedding₂ (ι.toRingHom.comp (ι.symm.toRingHom.comp J)) := by
      ext x; simp [conjugateEmbedding₂]
    rw [← e2, hinf, hinf, hp] at e1
    have hcard : 0 < Multiset.card (μ (ι.symm.toRingHom.comp J)) := by rw [(hreg.reg _).2]; exact hn
    have := sum_eq hcard e1
    push_cast
    linear_combination this
  have hwz : (n : ℤ) - 1 - e = w := by exact_mod_cast hwe
  obtain ⟨fd, ⟨⟨N, Pi⟩, hN0, hUn⟩⟩ := π
  change N = n at hrk
  subst hrk
  have hra := SphericalLocalCompatibility.regularAlgebraic_twAbs_half hN0 ι μ φ e Pi hRA (fun j => (hreg.reg j).1) hwt (fun j l h => hi j l h)
  have hs' : ∀ (P : Ideal Zb) (hP : P.IsMaximal) (v : RamanujanSelberg.Pl y.k) a, v.asIdeal = P.under (𝓞 y.k) → RamanujanSelberg.Sat v φ a →
      (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal y.k P hP)).Sph ∧ AutomorphicTensorProduct.sat (Pi.loc (RegularAlgebraicPatching.placeUnderMaximalIdeal y.k P hP)) = a :=
    fun P hP v a hv ha => RegularAlgebraicPatching.down_at hDn fd Pi hN0 hUn hs hP hv ha
  have hiso : St.Iso y.k (gen σ) (gen σ) := ⟨1, fun g _ => by simp⟩
  refine ⟨SphericalLocalCompatibility.normTwistedCuspForm Pi e, pt_eq rfl _ hP hyP, hra,
    ⟨hAt l ι y.k N Pi e φ (gen σ) σ hN0 hs' hreg.unr hatt hrep hiso, hss⟩, fun b hb => ?_⟩
  have := hC N y.k Pi e P hP hN0 hUn b hb
  have hr : -(w : ℝ) / 2 = (e : ℝ) / 2 + (1 - (N : ℝ)) / 2 := by
    rw [← hwz]; push_cast; ring
  rw [hr]; exact this

theorem regularGeometricDecomposition_of' (k : RegularReciprocity.St.Kind) (hG : AttachedWeightsPure k) (hD : CliffordDecompositionOverCM k) (hA : PiecesAutomorphicWithCentre k) : RegularGeometricDecomposition k := by
  intro l m _ ι π r P hP hm hn hra hat hl ⟨μ, hreg⟩
  have hpure := hG l m ι π r P hP hm hn hra hat hl μ hreg
  obtain ⟨y, hle, hN, hNC, hmu, w, t, d, σ, μ', hsum, hi⟩ := hD l m ι π r P hP hm hn hra hat hl μ hreg hpure
  have hyP : y.P = P := hle.2.symm
  have hA' : ∀ i, ∃ π'' : AutomorphicRepresentationsGL.FC (d i), π''.pt P hP = y ∧ π''.π.IsRegularAlgebraic ∧ AutomorphyLifting.TrivialMonodromyCompatibility.IsAttachedSemisimple π'' l ι (σ i) ∧
      ∀ b ∈ π''.normalizedTwistParameter P hP, |b.2 - (-(w : ℝ) / 2)| < 1 / 2 := fun i =>
    hA l (d i) ι y P hP (σ i) (μ' i) w hyP (hi i).1 hN hNC (hi i).2.1 (hi i).2.2.1 (hi i).2.2.2.1
      (hi i).2.2.2.2.1 (hi i).2.2.2.2.2
  choose π' hπ' using hA'
  refine ⟨y, hle, -(w : ℝ) / 2, t, d, σ, π', hsum, fun i => ⟨(hπ' i).1, (hi i).1, ?_, (hπ' i).2.1,
    (hπ' i).2.2.1, (hπ' i).2.2.2, ?_⟩⟩
  · rw [show (π' i).k = y.k from congrArg Pt.k (hπ' i).1]; exact hN
  · by_cases h1 : d i = 1
    · exact Or.inl h1
    · exact Or.inr ⟨μ' i, hNC, hmu, by have := (hi i).1; omega, (hi i).2.2.2.1, (hi i).2.2.2.2.1,
        ⟨w, (hi i).2.2.2.2.2⟩⟩

theorem fullOfK_of' (h10 : PhiModuleTheory.N.MonodromyRankComparison) (hL : ∀ x : Pt, (locOf x).Laws) (hT : SupTr) (hR : RegularReciprocity.SphericalLocalCompatibility.RegularAlgebraicParameterBound)
    (hU : GenericImpliesUnlinked) (hX : ResExp) (hS1 : SumExp) (h1 : RkOne) (hIA : W0.AutomorphyComparison) (hIO : ∀ k, W0.IrrOf k) (hP : ∀ k, GeometricSummands k)
    (hM : AttachedGivesMatchedMember) (hpu : ∀ k, St.FontaineMazurIrreducible k → St.PureHodgeTateWeights k) (hDn : W0.LDown) (hRA : RegularAlgebraicPatching.TwistRegularAlgebraic) (hAt : SphericalLocalCompatibility.AttachedLatticeTwist)
    (hRm : W0.RamanujanPurityLaw) (hC : CentreU)
    (hD : ∀ k, St.GaloisRepExistsAlmostEverywhere → St.FontaineMazurIrreducible k → RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂ → RegularReciprocity.LocalGlobal₂.GnC k → CliffordDecompositionOverCM k) : RegularReciprocity.LocalGlobal₂.FullOfK := fun k a b c d =>
  fullCompatibilityRegularGeometric_of k h10 hL hT hR c hU hX d hS1 h1
    (regularGeometricDecomposition_of' k (attachedWeightsPure_of_pureHodgeTateWeights hIA hIO hP hM k b (hpu k b)) (hD k a b c d) (piecesAutomorphicWithCentre_of_L4 hDn hRA hAt hRm hC k b))

end RegularReciprocity.FullCompatibilityAwayFromP
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity.FullCompatibilityAwayFromP

theorem chP_eq_zero_of_not_mem_weil {x : Pt} (φ : Par x) {g : G} (hg : g ∉ x.W) : chP x φ g = 0 := by
  induction φ using Multiset.induction_on with
  | empty => simp [chP]
  | cons a φ ih =>
    have e : chP x (a ::ₘ φ) g = a.1.1.1 g * seg x a.1.2 a.2 g + chP x φ g := by simp [chP]
    rw [e, ih]
    obtain ⟨n, ρ, -, -, -, h⟩ := a.1.1.2
    rw [h]; simp [ch, subgroupExtendByZero₃, hg]

theorem supTr : SupTr := by
  intro l m _ x ι r φ hrep hl htr
  have hr : AutomorphicRepresentationsGL.IsRepQ x.D (gen r) := (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep hrep).mono inf_le_right
  refine (LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq _ _).1 (funext fun g => ?_)
  by_cases hg : g ∈ x.W
  · rw [← AutomorphicRepresentationsGL.PotentialAutomorphySpecializations.tr_of_par hl hr hg, htr g hg]
  · rw [chP_eq_zero_of_not_mem_weil _ hg, chP_eq_zero_of_not_mem_weil _ hg]

theorem lawsLoc (x : Pt) : (locOf x).Laws :=
  WeilDeligneTheory.laws_fin WeilDeligneTheory.weil x (WeilDeligneTheory.mainEps ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.deligne41 ClassFieldsTheory.deligne511).2.1

theorem resExp : ResExp := by
  intro l m _ x y ι r hle hrep hl a ha
  have hr : AutomorphicRepresentationsGL.IsRepQ (Gal x.k) (gen r) := AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep hrep
  have hyl : (l : Zb) ∉ y.P := hle.2 ▸ hl
  have a1 := ((AutomorphicRepresentationsGL.Wf.wd_spec hl (hr.mono inf_le_right)).awd).map ι.toRingHom
  have a2 := ((AutomorphicRepresentationsGL.Wf.wd_spec hyl (hr.mono (inf_le_right.trans (Gal_anti hle.1)))).awd).map ι.toRingHom
  have o : Ov x y 1 := ⟨hle.1, one_mem _, by simp [hle.2]⟩
  have hh : IsHom (Gal x.k) (fun g => ((gen r g).val).map ι.toRingHom) := fun a ha b hb => by
    simp only [gen_hom hrep.1 a ha b hb, Matrix.map_mul]
  have h1 : ((gen r 1).val).map ι.toRingHom = 1 := by
    rw [RegularReciprocity.ComplexConjugationOnCM.gen_one_of hrep]; simp
  have e := WeilDeligneTheory.AlgebraicWeilDeligne.par_res WeilDeligneTheory.weil o hh h1 a1 a2
  change wdPar y ι _ = restrictParameter₂ x y 1 (wdPar x ι _) at e
  rw [e]
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero (TotallyRealAndCMFunctoriality.restrict_irreducible_ne_zero LocalCoefficients.wlf hle a.1)
  exact ⟨(c, a.2), Multiset.mem_bind.2 ⟨a, ha, Multiset.mem_map.2 ⟨c, hc, rfl⟩⟩, rfl⟩

theorem genericImpliesUnlinked_holds : GenericImpliesUnlinked := by
  intro l m _ x ι r hrep hl g1
  have hr : AutomorphicRepresentationsGL.IsRepQ x.D (gen r) := (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep hrep).mono inf_le_right
  exact PhiModuleTheory.N.gu l m x ι _ hl hr.2 ⟨_, AutomorphicRepresentationsGL.Wf.wd_spec hl hr⟩
    (fun a ha b hb => by rw [hr.1 a ha b hb, Units.val_mul]) g1

theorem rkOne : RkOne := by
  intro l n _ y σ hn hrep hl T hT
  subst hn
  have hr : AutomorphicRepresentationsGL.IsRepQ y.D (gen σ) := (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep hrep).mono inf_le_right
  obtain ⟨F, t, hF, ht, hrF⟩ := AutomorphicRepresentationsGL.Wf.wd_spec hl hr
  have hFW : F ∈ y.W := by
    have : F⁻¹ ∈ y.W := Subgroup.subset_closure hF
    simpa using y.W.inv_mem this
  have epsF : eps l F = ((y.q : Ql l))⁻¹ := by
    have e := GaloisComparison.eps_mul l F F⁻¹
    rw [mul_inv_cancel, GaloisComparison.eps_one, LocalLiftingRing.B.eps_frob y.max hl hF] at e
    exact eq_inv_of_mul_eq_one_left e.symm
  have h := hT F ((weil.le y).2 hFW)
  dsimp only at h
  rw [epsF] at h
  have hq : ((y.q : Ql l))⁻¹ ≠ 1 := by
    have h2 : 2 ≤ y.q := GaloisComparison.two_le_residueCard₄ y.fd y.max
    intro e
    rw [inv_eq_one] at e
    have : (y.q : Ql l) = ((1 : ℕ) : Ql l) := by simpa using e
    have := Nat.cast_injective this
    omega
  have hc : (gen σ F).val * T = T * (gen σ F).val := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm]
  rw [hc] at h
  have h0 : (1 - ((y.q : Ql l))⁻¹) • (T * (gen σ F).val) = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
  have h2 : T * (gen σ F).val = 0 := (smul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hq.symm)
  calc T = T * (gen σ F).val * ((gen σ F)⁻¹).val := by
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    _ = 0 := by rw [h2, zero_mul]

theorem fullOf_of_finite_extension_decomposition (hS : SumExp) (hD : CoreD) : RegularReciprocity.LocalGlobal₂.FullOf :=
  fullOf_of_split PhiModuleTheory.N.l10 lawsLoc supTr RegularReciprocity.SphericalLocalCompatibility.regularAlgebraicParameterBound_holds genericImpliesUnlinked_holds resExp (coreS_of hS rkOne hD)

theorem fullOf_of_globalCompatibilityInputs (hS : SumExp) (h : GlobalCompatibilityInputs) : RegularReciprocity.LocalGlobal₂.FullOf := fullOf_of_finite_extension_decomposition hS (decomposition_of_globalCompatibilityInputs h)

theorem fullOf_of_coreS (hs : GlobalSplittingOfReciprocity) : RegularReciprocity.LocalGlobal₂.FullOf :=
  fullOf_of_split PhiModuleTheory.N.l10 lawsLoc supTr RegularReciprocity.SphericalLocalCompatibility.regularAlgebraicParameterBound_holds genericImpliesUnlinked_holds resExp hs

theorem fullOfK_of_core (hS : SumExp) (h : FullCompatibilityGlobalInputs) : RegularReciprocity.LocalGlobal₂.FullOfK :=
  fullOfK_of PhiModuleTheory.N.l10 lawsLoc supTr RegularReciprocity.SphericalLocalCompatibility.regularAlgebraicParameterBound_holds genericImpliesUnlinked_holds resExp hS rkOne h

theorem centreU : CentreU := by
  intro m F _ Pi e P hP hm hu a ha
  have hs := LocalHarmonicAnalysis.cuspidal_exponents_small LocalCoefficients.wlf (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) LocalHarmonicAnalysis.locAll.1 ((SphericalLocalCompatibility.normTwistedCuspForm Pi e).pt P hP) m Pi hm hu
  rw [SphericalLocalCompatibility.parTShift] at ha
  have he : (SphericalLocalCompatibility.normTwistedCuspForm Pi e).π = Pi.twAbs (((e : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [he] at ha
  have e2 := (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal m ((SphericalLocalCompatibility.normTwistedCuspForm Pi e).pt P hP) Pi).2.2.1 ((e : ℝ) / 2)
  have ha' : a ∈ SymmetricPowerDeduction.Loc.shift ((1 - (m : ℝ)) / 2) (SymmetricPowerDeduction.Loc.shift ((e : ℝ) / 2)
      (AutomorphicRepresentationsGL.Cusp.par ((SphericalLocalCompatibility.normTwistedCuspForm Pi e).pt P hP) Pi)) := by
    rw [← e2]; exact ha
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha'
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
  have := hs c hc
  simp only
  rw [show c.2 + (e : ℝ) / 2 + (1 - (m : ℝ)) / 2 - ((e : ℝ) / 2 + (1 - (m : ℝ)) / 2) = c.2 by ring]
  exact this

theorem attachedGivesMatchedMember_holds : AttachedGivesMatchedMember := attachedGivesMatchedMember_of_exUnit_infTw RegularReciprocity.BaseChangeMemberGaloisRep.exUnit RegularReciprocity.BaseChangeMemberGaloisRep.infTw RegularReciprocity.BaseChangeMemberGaloisRep.unitaryTwistExponentHalfIntegral_holds

theorem fullOfK_of_cliffordDecomposition (hS : SumExp) (hD : ∀ k, St.GaloisRepExistsAlmostEverywhere → St.FontaineMazurIrreducible k → RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂ → RegularReciprocity.LocalGlobal₂.GnC k → CliffordDecompositionOverCM k) :
    RegularReciprocity.LocalGlobal₂.FullOfK :=
  fullOfK_of' PhiModuleTheory.N.l10 lawsLoc supTr RegularReciprocity.SphericalLocalCompatibility.regularAlgebraicParameterBound_holds genericImpliesUnlinked_holds resExp hS rkOne RegularReciprocity.w0Skel.aut RegularReciprocity.w0Skel.irr RegularReciprocity.hPart attachedGivesMatchedMember_holds
    (fun k h => RegularReciprocity.ReciprocityAssembly₂.purity h) RegularReciprocity.w0Laws.down RegularReciprocity.RegularAlgebraicPatching.twistRegularAlgebraic_holds (RegularReciprocity.SphericalLocalCompatibility.attSt RegularReciprocity.RegularAlgebraicPatching.twAbsL) RegularReciprocity.w0Laws.ram
    centreU hD

theorem sumExp_of (h : PrimSum) : SumExp := by
  intro l n _ y ι ρ t d σ hr hσ hl hs a ha
  have hp := h l n y ι ρ t d σ hr hσ hl hs
  have hM : ∀ i, d i ≤ n + ∑ i, d i := fun i =>
    (Finset.single_le_sum (fun i _ => Nat.zero_le (d i)) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
  have e : ((wd y.k y.P fun g => (gen ρ g).val).map ι.toRingHom).par =
      ∑ i, ((wd y.k y.P fun g => (gen (σ i) g).val).map ι.toRingHom).par := by
    apply WeilDeligneTheory.Z_inj WeilDeligneTheory.weil y
    funext u g
    rw [map_sum, Finset.sum_apply, Finset.sum_apply, WeilDeligneTheory.P.Z_par _ (Nat.le_add_right n (∑ i, d i))]
    simp only [fun i => WeilDeligneTheory.P.Z_par ((wd y.k y.P fun g => (gen (σ i) g).val).map ι.toRingHom) (hM i) u g, hp,
      Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  change a ∈ ((wd y.k y.P fun g => (gen ρ g).val).map ι.toRingHom).par at ha
  rw [e] at ha
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 ha
  exact ⟨i, a, hi, rfl⟩

theorem attachedSemisimpleRegularGeometric_holds : AttachedSemisimpleRegularGeometric := regularGeometric_of RegularReciprocity.BaseChangeMemberGaloisRep.exUnit RegularReciprocity.BaseChangeMemberGaloisRep.infTw RegularReciprocity.BaseChangeMemberGaloisRep.unitaryTwistExponentHalfIntegral_holds RegularReciprocity.w0Laws.bas RegularReciprocity.w0Laws.up

end RegularReciprocity.FullCompatibilityAwayFromP
end

theorem RegularReciprocity.LocalGlobal₂.fullUp : RegularReciprocity.LocalGlobal₂.FullUp := RegularReciprocity.FullCompatibilityAwayFromP.fullUp_of RegularReciprocity.FullCompatibilityAwayFromP.attachedSemisimpleRegularGeometric_holds

theorem RegularReciprocity.FullCompatibilityAwayFromP.fullOf_of_cliffordDecomposition (hS : RegularReciprocity.FullCompatibilityAwayFromP.SumExp)
    (hD : ∀ k, St.GaloisRepExistsAlmostEverywhere → St.FontaineMazurIrreducible k → RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂ → RegularReciprocity.LocalGlobal₂.GnC k → RegularReciprocity.FullCompatibilityAwayFromP.CliffordDecompositionOverCM k) : RegularReciprocity.LocalGlobal₂.FullOf :=
  RegularReciprocity.FullCompatibilityAwayFromP.fullOf_of_K (RegularReciprocity.FullCompatibilityAwayFromP.fullOfK_of_cliffordDecomposition hS hD) RegularReciprocity.LocalGlobal₂.fullUp

theorem RegularReciprocity.FullCompatibilityAwayFromP.fullOf_of_prim (hP : RegularReciprocity.FullCompatibilityAwayFromP.PrimSum)
    (hD : ∀ k, St.GaloisRepExistsAlmostEverywhere → St.FontaineMazurIrreducible k → RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂ → RegularReciprocity.LocalGlobal₂.GnC k → RegularReciprocity.FullCompatibilityAwayFromP.CliffordDecompositionOverCM k) : RegularReciprocity.LocalGlobal₂.FullOf :=
  RegularReciprocity.FullCompatibilityAwayFromP.fullOf_of_cliffordDecomposition (RegularReciprocity.FullCompatibilityAwayFromP.sumExp_of hP) hD

theorem RegularReciprocity.LocalGlobal₂.levOfK : RegularReciprocity.LocalGlobal₂.LevOfK := RegularReciprocity.FullCompatibilityAwayFromP.levOfK_of RegularReciprocity.hodge.iso RegularReciprocity.SphericalLocalCompatibility.sphUnr RegularReciprocity.SphericalLocalCompatibility.unrFr
  RegularReciprocity.SphericalLocalCompatibility.satPar RegularReciprocity.SphericalLocalCompatibility.parTShift RegularReciprocity.RegularAlgebraicPatching.twAbsL RegularReciprocity.RegularAlgebraicPatching.twistRegularAlgebraic_holds RegularReciprocity.w0_down RegularReciprocity.w0_up RegularReciprocity.SphericalLocalCompatibility.latSt
  (RegularReciprocity.SphericalLocalCompatibility.attSt RegularReciprocity.RegularAlgebraicPatching.twAbsL) RegularReciprocity.SphericalLocalCompatibility.unrRev RegularReciprocity.SphericalLocalCompatibility.unrSph RegularReciprocity.SphericalLocalCompatibility.sphInv

end
section
noncomputable section
namespace RegularReciprocity.PrimitiveSumExponent

theorem primSum : RegularReciprocity.FullCompatibilityAwayFromP.PrimSum := fun l n _ y ι ρ t d σ hr hσ hl hs j =>
  primSum' WeilDeligneTheory.weil WeilDeligneTheory.groth l n y ι ρ t d σ hr hσ hl hs j

theorem sumExp : RegularReciprocity.FullCompatibilityAwayFromP.SumExp := RegularReciprocity.FullCompatibilityAwayFromP.sumExp_of primSum

end RegularReciprocity.PrimitiveSumExponent
end

end
