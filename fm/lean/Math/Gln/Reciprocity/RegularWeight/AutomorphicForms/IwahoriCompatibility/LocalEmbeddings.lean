import Gln.Reciprocity.RegularWeight.Families.RefinedPoints.UltrafilterLemmas
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SiegelParabolic.TaylorWilesData
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriCompatibility.ProductGroupAlgebras
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineClasses.FrobeniusSemilinear
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriCompatibility.TrivialDatum
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SiegelParabolic.PickExistence
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.TranslationAction
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.ExactnessAtOneLevel
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.CohomologicalTriviality
import Gln.Reciprocity.RegularWeight.Families.LocalDatum.LocalBaseExistence
import Gln.Reciprocity.RegularWeight.Families.Patching.AutomorphicSide
import Gln.Reciprocity.RegularWeight.Families.Classicality.LocalDataAllPlaces
import Gln.Reciprocity.RegularWeight.Families.Classicality.ChangeOfCoefficients
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.NormFunctor.BaseChange
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriCompatibility.DivisibilityBound
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryAnnihilator.Defs
section

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld Qb Zb)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)

noncomputable section
namespace NonPolarizableAndCovers
namespace LocalEmbeddingExistence
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L]
  {Lc : Classicality.LocalDataAtPrime l (OE E) E} {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)}
  {v₀ : Lc.V} {j : Qb →+* Ql l} {em : PadicHodge.Γ l → Lc.Emb} {T : Finset (PadicHodge.Γ l)}

theorem exists_completion_embedding [IsCMField L] (hint : ∀ v x, x ∈ Lc.Ov v ↔ Valued.v (κ v x) ≤ 1) (v : Lc.V) (V : UnitarySimilitudeShimura.Over L (pv v)) {j : Qb →+* Ql l} (hj : PadicHodge.Ind j V.P) :
    ∃ (e : Fv L (pv v) →+* Ql l) (σ : Lc.K v →ₐ[ℚ_[l]] Ql l), Continuous e ∧
      (∀ x : L, e (algebraMap L _ x) = j (algebraMap L Qb x)) ∧ (∀ x, Valued.v x ≤ 1 ↔ ‖e x‖ ≤ 1) ∧
      ∀ y, σ y = e (κ v y) := by
  obtain ⟨e, hc, he, h3⟩ := AutomorphicCohomology.ValuationExtensionNorm.ex_ext l (pv v) (j.comp (algebraMap L Qb))
    (fun x => by rw [NonPolarizableAndCovers.FiniteFieldPolynomialRoots.mem_w V hj]; rfl)
  let ψ : Lc.K v →+* Ql l := e.comp (κ v).toRingHom
  have lin := NonPolarizableAndCovers.GaloisLinearExtension.lin_ext (Lc.Ov v) (Lc.bs v) (Lc.int v) ψ (fun x hx => (h3 _).1 ((hint v x).1 hx))
  exact ⟨e, { ψ with commutes' := lin }, hc, he, h3, fun y => rfl⟩


theorem embedding_ext_of_algebraMap [IsCMField L] (hint : ∀ v x, x ∈ Lc.Ov v ↔ Valued.v (κ v x) ≤ 1) (v : Lc.V) (V : UnitarySimilitudeShimura.Over L (pv v)) (hj : PadicHodge.Ind j V.P)
    (φ φ' : Lc.K v →ₐ[ℚ_[l]] Ql l)
    (h : ∀ x : L, φ ((κ v).symm (algebraMap L _ x)) = φ' ((κ v).symm (algebraMap L _ x))) : φ = φ' := by
  obtain ⟨e, σ, hc, -, -, hσ⟩ := exists_completion_embedding hint v V hj
  obtain ⟨γ, hγ⟩ := NonPolarizableAndCovers.GaloisLinearExtension.ext_gal σ φ
  obtain ⟨γ', hγ'⟩ := NonPolarizableAndCovers.GaloisLinearExtension.ext_gal σ φ'
  have heq : (fun y => γ (e y)) = fun y => γ' (e y) := by
    refine (IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap (K := L) (v := pv v)).equalizer
      ((PadicHodge.isometry_gal γ).continuous.comp hc) ((PadicHodge.isometry_gal γ').continuous.comp hc) ?_
    funext x
    have h1 := hσ ((κ v).symm (algebraMap L _ x))
    rw [RingEquiv.apply_symm_apply] at h1
    show γ (e _) = γ' (e _)
    rw [← h1, hγ, hγ', h]
  ext y
  rw [← hγ, ← hγ', hσ]
  exact congrFun heq (κ v y)

theorem full (hsp : ∀ φ φ' : Lc.K v₀ →ₐ[ℚ_[l]] Ql l, (∀ x : L, φ ((κ v₀).symm (algebraMap L _ x)) = φ' ((κ v₀).symm (algebraMap L _ x))) → φ = φ') (hM : Classicality.PlaceEmbeddingRepresentatives κ v₀ j em T) (σ₀ : Lc.K v₀ →ₐ[ℚ_[l]] Ql l)
    (hσ₀ : ∀ x : L, σ₀ ((κ v₀).symm (algebraMap L _ x)) = j (algebraMap L Qb x)) (δ : PadicHodge.Γ l) (y : ∀ u, Lc.K u) :
    LocalEmbeddingIndexing.embeddingToAlgClosure Lc (em δ) (y (Lc.pl (em δ))) = δ (σ₀ (y v₀)) := by
  obtain ⟨μ, hμ⟩ := LocalEmbeddingIndexing.all_match Lc v₀
  have key : μ ⟨em δ, hM.pl δ⟩ = (δ : Ql l →ₐ[ℚ_[l]] Ql l).comp σ₀ := by
    apply hsp
    intro x
    have h1 := hμ ⟨em δ, hM.pl δ⟩ (fun u => (κ u).symm (algebraMap L (Fv L (pv u)) x))
    refine h1.trans ((hM.val δ x).trans ?_)
    show δ (j _) = δ (σ₀ _)
    rw [hσ₀]
    rfl
  have h1 := hμ ⟨em δ, hM.pl δ⟩ y
  rw [key] at h1
  exact h1.symm

theorem same_of_em (hsp : ∀ φ φ' : Lc.K v₀ →ₐ[ℚ_[l]] Ql l, (∀ x : L, φ ((κ v₀).symm (algebraMap L _ x)) = φ' ((κ v₀).symm (algebraMap L _ x))) → φ = φ') (hM : Classicality.PlaceEmbeddingRepresentatives κ v₀ j em T) (σ₀ : Lc.K v₀ →ₐ[ℚ_[l]] Ql l)
    (hσ₀ : ∀ x : L, σ₀ ((κ v₀).symm (algebraMap L _ x)) = j (algebraMap L Qb x)) {δ γ : PadicHodge.Γ l} (he : em δ = em γ)
    (z : Lc.K v₀) : δ (σ₀ z) = γ (σ₀ z) := by
  obtain ⟨y, hy⟩ : ∃ y : ∀ u, Lc.K u, y v₀ = z := ⟨Function.update 0 v₀ z, Function.update_self _ _ _⟩
  rw [← hy, ← full hsp hM σ₀ hσ₀ δ y, ← full hsp hM σ₀ hσ₀ γ y]
  exact congrArg (fun e => LocalEmbeddingIndexing.embeddingToAlgClosure Lc e (y (Lc.pl e))) he

theorem emb_of_L (hsp : ∀ φ φ' : Lc.K v₀ →ₐ[ℚ_[l]] Ql l, (∀ x : L, φ ((κ v₀).symm (algebraMap L _ x)) = φ' ((κ v₀).symm (algebraMap L _ x))) → φ = φ') (hM : Classicality.PlaceEmbeddingRepresentatives κ v₀ j em T) (σ₀ : Lc.K v₀ →ₐ[ℚ_[l]] Ql l)
    (hσ₀ : ∀ x : L, σ₀ ((κ v₀).symm (algebraMap L _ x)) = j (algebraMap L Qb x)) {δ₁ δ₂ : PadicHodge.Γ l}
    (h : ∀ x : L, δ₁ (j (algebraMap L Qb x)) = δ₂ (j (algebraMap L Qb x))) : em δ₁ = em δ₂ := by
  apply LocalEmbeddingIndexing.emb_eq Lc ((hM.pl δ₁).trans (hM.pl δ₂).symm)
  intro y
  rw [full hsp hM σ₀ hσ₀ δ₁ y, full hsp hM σ₀ hσ₀ δ₂ y]
  have : (δ₁ : Ql l →ₐ[ℚ_[l]] Ql l).comp σ₀ = (δ₂ : Ql l →ₐ[ℚ_[l]] Ql l).comp σ₀ :=
    hsp _ _ fun x => by
      show δ₁ (σ₀ _) = δ₂ (σ₀ _)
      rw [hσ₀]
      exact h x
  exact congrArg (fun φ : Lc.K v₀ →ₐ[ℚ_[l]] Ql l => φ (y v₀)) this


theorem norm_uniformizer_eq (hint : ∀ v x, x ∈ Lc.Ov v ↔ Valued.v (κ v x) ≤ 1) (v : Lc.V) (e : Fv L (pv v) →+* Ql l) (h3 : ∀ x, Valued.v x ≤ 1 ↔ ‖e x‖ ≤ 1) :
    ‖e (SymplecticTransfer.unif (pv v) : (Fv L (pv v))ˣ)‖ = ‖e (κ v (Lc.ϖ v : Lc.K v))‖ := by
  have hle : ∀ y : Lc.K v, y ∈ Lc.Ov v → ‖e (κ v y)‖ ≤ 1 := fun y hy => (h3 _).1 ((hint v y).1 hy)
  have hϖ0 : κ v (Lc.ϖ v : Lc.K v) ≠ 0 := (map_ne_zero (κ v)).2 (Lc.ϖ v).ne_zero
  have h1 : ‖κ v (Lc.ϖ v : Lc.K v)‖ < 1 := by
    have hn : ¬ Valued.v (κ v ((Lc.ϖ v)⁻¹ : (Lc.K v)ˣ).val) ≤ 1 := fun h => (Lc.mem v).2 ((hint v _).2 h)
    rw [← NonPolarizableAndCovers.TeichmullerRepresentatives.nle, Units.val_inv_eq_inv_val, map_inv₀, norm_inv, not_le] at hn
    exact (one_lt_inv₀ (norm_pos_iff.2 hϖ0)).1 hn
  have hab := NonPolarizableAndCovers.TeichmullerRepresentatives.e_unif e h3 _ h1
  have hb1 := NonPolarizableAndCovers.UniformiserEmbeddings.e_unif_lt e h3
  have ha0 : 0 < ‖e (κ v (Lc.ϖ v : Lc.K v))‖ := norm_pos_iff.2 ((map_ne_zero e).2 hϖ0)
  set U := (SymplecticTransfer.unif (pv v) : (Fv L (pv v))ˣ) with hU
  have hx0 : (κ v).symm (U : Fv L (pv v)) ≠ 0 := (map_ne_zero _).2 U.ne_zero
  obtain ⟨k, u, hu1, hu2, hx⟩ := Lc.fac v (Units.mk0 _ hx0)
  have hUk : (U : Fv L (pv v)) = κ v (Lc.ϖ v : Lc.K v) ^ k * κ v (u : Lc.K v) := by
    have := congrArg (fun z : (Lc.K v)ˣ => κ v z.val) hx
    simp only [Units.val_mk0, RingEquiv.apply_symm_apply, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul,
      map_zpow₀] at this
    exact this
  have hu : ‖e (κ v (u : Lc.K v))‖ = 1 := by
    have a1 := hle _ hu1
    have a2 := hle _ hu2
    have a3 : ‖e (κ v (u : Lc.K v))‖ * ‖e (κ v (u⁻¹ : (Lc.K v)ˣ).val)‖ = 1 := by
      rw [← norm_mul, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one, norm_one]
    refine le_antisymm a1 ?_
    calc (1 : ℝ) = _ := a3.symm
      _ ≤ ‖e (κ v (u : Lc.K v))‖ * 1 := mul_le_mul_of_nonneg_left a2 (norm_nonneg _)
      _ = _ := mul_one _
  have hk : ‖e (U : Fv L (pv v))‖ = ‖e (κ v (Lc.ϖ v : Lc.K v))‖ ^ k := by
    rw [hUk, map_mul, map_zpow₀, norm_mul, norm_zpow, hu, mul_one]
  exact NonPolarizableAndCovers.LocalUniformizer.unif_real ha0 hab hb1 hk


theorem embD_of_embM [IsCMField L] (hint : ∀ v x, x ∈ Lc.Ov v ↔ Valued.v (κ v x) ≤ 1) (V₀ : UnitarySimilitudeShimura.Over L (pv v₀)) (hj : PadicHodge.Ind j V₀.P) (hM : Classicality.PlaceEmbeddingRepresentatives κ v₀ j em T)
    (hD : EichlerShimuraIwahori.RDw) {f : ℕ} (hq : UnitarySimilitudeShimura.qw (pv v₀) = l ^ f) :
    Classicality.EmbeddingRepresentatives (PadicHodge.localGaloisComap j L V₀.P) f T (fun δ => Classicality.piE Lc (em δ)) := by
  obtain ⟨e, σ₀, hc, he, h3, hσ⟩ := exists_completion_embedding hint v₀ V₀ hj
  have hsp := embedding_ext_of_algebraMap hint v₀ V₀ hj
  have hσ₀ : ∀ x : L, σ₀ ((κ v₀).symm (algebraMap L _ x)) = j (algebraMap L Qb x) := fun x => by
    rw [hσ, RingEquiv.apply_symm_apply, he]
  have hlP : (l : Zb) ∈ V₀.P := (hj _).2 (by simpa using DefiniteUnitaryGroup.norm_prime_lt_one₇ (l := l))
  have hRD := ((hD l L (pv v₀) V₀ hlP).2 j hj f hq).1
  have fixL : ∀ g ∈ PadicHodge.localGaloisComap j L V₀.P, ∀ x : L, g (j (algebraMap L Qb x)) = j (algebraMap L Qb x) :=
    fun g hg x => NonPolarizableAndCovers.FiniteFieldPolynomialRoots.fix_k V₀ hj hg x
  have sameK : ∀ δ δ' : PadicHodge.Γ l, em δ' = em δ → Classicality.SameFixedFieldEmbedding (PadicHodge.localGaloisComap j L V₀.P) δ δ' := by
    intro δ δ' hee a ha
    have hγ : δ⁻¹ * δ' ∈ PadicHodge.localGaloisComap j L V₀.P := NonPolarizableAndCovers.LocalUniformizer.mem_localSubgroup_of_fixes hj fun x => by
      rw [← hσ₀, AlgEquiv.mul_apply, same_of_em hsp hM σ₀ hσ₀ hee, AlgEquiv.aut_inv,
        AlgEquiv.symm_apply_apply]
    have h2 := congrArg δ (ha _ hγ)
    rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at h2
    exact h2.symm
  refine ⟨NonPolarizableAndCovers.GenericFibreOfIntegralRep.isOpen_localSubgroup₃ hj, ⟨hRD, fun f' h' => NonPolarizableAndCovers.LocalUniformizer.min_div hRD.1
    (fun g hg ζ hζ => NonPolarizableAndCovers.FiniteFieldPolynomialRoots.fix_root V₀ hj hRD.1 hq hg hζ) h'⟩, fun δ => ?_, ?_⟩
  · obtain ⟨δ', hδ'T, hee⟩ := hM.bij.surjOn (hM.pl δ)
    refine ⟨δ', ⟨hδ'T, sameK δ δ' hee⟩, fun δ'' h'' => ?_⟩
    refine hM.bij.injOn h''.1 hδ'T (emb_of_L hsp hM σ₀ hσ₀ fun x => ?_)
    rw [← h''.2 _ (fixL · · x), ← sameK δ δ' hee _ (fixL · · x)]
  · intro δ hδ
    obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
    let τ₀ : L →+* ℂ := ι.toRingHom.comp (j.comp (algebraMap L Qb))
    have h₀ : NonPolarizableAndCovers.OvT ι τ₀ (pv v₀) := fun x => by
      rw [NonPolarizableAndCovers.FiniteFieldPolynomialRoots.mem_w V₀ hj]
      simp [τ₀]
    have hEx : NonPolarizableAndCovers.IsEx ι τ₀ (pv v₀) e := ⟨hc, fun x => by simp [τ₀, he]⟩
    have hU := NonPolarizableAndCovers.UniformiserPowerNorm.unif_pow ι hq h₀
    rw [NonPolarizableAndCovers.UniformiserEmbeddings.uniformiserImage_eq_of_extends hEx, norm_uniformizer_eq hint v₀ e h3] at hU
    have hpi : Classicality.piE Lc (em δ) = δ (σ₀ (Lc.ϖ v₀ : Lc.K v₀)) :=
      full hsp hM σ₀ hσ₀ δ (fun u => (Lc.ϖ u : Lc.K u))
    have hcard : T.card = (Finset.univ.filter fun τ => NonPolarizableAndCovers.OvT ι τ (pv v₀)).card := by
      refine Finset.card_bij (fun δ _ => NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT ι j L δ)
        (fun δ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, NonPolarizableAndCovers.SurjectiveEmbeddingMap.embedding_liesOver ι j V₀ hj δ⟩)
        (fun δ₁ h₁ δ₂ h₂ hh => hM.bij.injOn h₁ h₂ (emb_of_L hsp hM σ₀ hσ₀ fun x =>
          ι.injective (RingHom.congr_fun hh x))) (fun τ hτ => ?_)
      obtain ⟨γ, hγ⟩ := NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT_surj ι j V₀ hj (Finset.mem_filter.1 hτ).2
      obtain ⟨δ, hδT, hee⟩ := hM.bij.surjOn (hM.pl γ)
      refine ⟨δ, hδT, ?_⟩
      rw [← hγ]
      ext y
      show ι (δ (j (algebraMap L Qb y))) = ι (γ (j (algebraMap L Qb y)))
      rw [← hσ₀, same_of_em hsp hM σ₀ hσ₀ hee]
    rw [hpi, PadicHodge.norm_gal, hσ, hcard]
    exact hU

theorem embExA [IsCMField L] (hint : ∀ v x, x ∈ Lc.Ov v ↔ Valued.v (κ v x) ≤ 1) (v₀ : Lc.V) (V₀ : UnitarySimilitudeShimura.Over L (pv v₀))
    (j : Qb →+* Ql l) (hj : PadicHodge.Ind j V₀.P) (hl : (l : NumberField.RingOfIntegers L) ∈ (pv v₀).asIdeal) :
    ∃ f em T, UnitarySimilitudeShimura.qw (pv v₀) = l ^ f ∧ Classicality.PlaceEmbeddingRepresentatives κ v₀ j em T := by
  obtain ⟨f, hf⟩ := NonPolarizableAndCovers.GaloisLinearExtension.exists_residueCard_eq_prime_pow (pv v₀) hl
  obtain ⟨e0, σ₀, -, he0, -, hσ⟩ := exists_completion_embedding hint v₀ V₀ hj
  have hσ₀ : ∀ x : L, σ₀ ((κ v₀).symm (algebraMap L _ x)) = j (algebraMap L Qb x) := fun x => by
    rw [hσ, RingEquiv.apply_symm_apply, he0]
  have hδ : ∀ δ : PadicHodge.Γ l, ∃ e, Lc.pl e = v₀ ∧ ∀ y : ∀ u, Lc.K u, LocalEmbeddingIndexing.embeddingToAlgClosure Lc e (y (Lc.pl e)) = δ (σ₀ (y v₀)) :=
    fun δ => LocalEmbeddingIndexing.exists_emb Lc v₀ ((δ : Ql l →ₐ[ℚ_[l]] Ql l).comp σ₀)
  choose em hem1 hem2 using hδ
  have hsur : ∀ e, ∃ δ, Lc.pl e = v₀ → em δ = e := by
    intro e
    by_cases he : Lc.pl e = v₀
    · obtain ⟨μ, hμ⟩ := LocalEmbeddingIndexing.all_match Lc v₀
      obtain ⟨δ, hδ⟩ := NonPolarizableAndCovers.GaloisLinearExtension.ext_gal σ₀ (μ ⟨e, he⟩)
      refine ⟨δ, fun _ => LocalEmbeddingIndexing.emb_eq Lc ((hem1 δ).trans he.symm) fun y => ?_⟩
      rw [hem2, hδ, hμ]
    · exact ⟨1, fun h => absurd h he⟩
  choose g hg using hsur
  refine ⟨f, em, (Finset.univ.filter (Lc.pl · = v₀)).image g, hf, ⟨hem1, fun δ x => ?_, ?_⟩⟩
  · have := hem2 δ (fun u => (κ u).symm (algebraMap L (Fv L (pv u)) x))
    rw [LocalEmbeddingIndexing.embeddingToAlgClosure_apply] at this
    rw [this, hσ₀]
    rfl
  · refine ⟨fun δ _ => hem1 δ, fun δ₁ h₁ δ₂ h₂ e => ?_, fun e he => ?_⟩
    · obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.1 h₁
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.1 h₂
      rw [hg e₁ (Finset.mem_filter.1 he₁).2, hg e₂ (Finset.mem_filter.1 he₂).2] at e
      rw [e]
    · exact ⟨g e, Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩, rfl⟩, hg e he⟩



end LocalEmbeddingExistence
end NonPolarizableAndCovers
end
end
section

open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld Qb Zb)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)

noncomputable section
namespace NonPolarizableAndCovers
namespace PlacesOverDegreeCount
open NonPolarizableAndCovers.LocalEmbeddingExistence
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L]
  {Lc : Classicality.LocalDataAtPrime l (OE E) E} {pv : Lc.V → Pl L} {κ : ∀ v, Lc.K v ≃+* Fv L (pv v)}

theorem card_embeddings_over_eq [IsCMField L] (hint : ∀ v x, x ∈ Lc.Ov v ↔ Valued.v (κ v x) ≤ 1) (v₀ : Lc.V)
    (hl : (l : NumberField.RingOfIntegers L) ∈ (pv v₀).asIdeal) (ι : Ql l ≃+* ℂ) :
    (Finset.univ.filter fun e => Lc.pl e = v₀).card = (Finset.univ.filter fun τ => NonPolarizableAndCovers.OvT ι τ (pv v₀)).card := by
  obtain ⟨V₀⟩ := UnitaryShimuraModels.PointsWithModels.over_ex (pv v₀)
  have hlP : (l : Zb) ∈ V₀.P := by
    have h := hl
    rw [V₀.ov, Ideal.mem_comap, map_natCast] at h
    exact h
  obtain ⟨j, hj⟩ := (PadicHodge.trans l).ex V₀.P V₀.max hlP
  obtain ⟨-, em, T, -, hM⟩ := embExA hint v₀ V₀ j hj hl
  obtain ⟨e, σ₀, hc, he, h3, hσ⟩ := exists_completion_embedding hint v₀ V₀ hj
  have hsp := embedding_ext_of_algebraMap hint v₀ V₀ hj
  have hσ₀ : ∀ x : L, σ₀ ((κ v₀).symm (algebraMap L _ x)) = j (algebraMap L Qb x) := fun x => by
    rw [hσ, RingEquiv.apply_symm_apply, he]
  have hT : T.card = (Finset.univ.filter fun e => Lc.pl e = v₀).card := by
    refine Finset.card_bij (fun δ _ => em δ) (fun δ hδ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hM.bij.mapsTo hδ⟩)
      (fun a ha b hb h => hM.bij.injOn ha hb h) fun e he => ?_
    obtain ⟨δ, hδ, h⟩ := hM.bij.surjOn (Finset.mem_filter.1 he).2
    exact ⟨δ, hδ, h⟩
  rw [← hT]
  refine Finset.card_bij (fun δ _ => NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT ι j L δ)
    (fun δ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, NonPolarizableAndCovers.SurjectiveEmbeddingMap.embedding_liesOver ι j V₀ hj δ⟩)
    (fun δ₁ h₁ δ₂ h₂ hh => hM.bij.injOn h₁ h₂ (emb_of_L hsp hM σ₀ hσ₀ fun x =>
      ι.injective (RingHom.congr_fun hh x))) (fun τ hτ => ?_)
  obtain ⟨γ, hγ⟩ := NonPolarizableAndCovers.SurjectiveEmbeddingMap.eT_surj ι j V₀ hj (Finset.mem_filter.1 hτ).2
  obtain ⟨δ, hδT, hee⟩ := hM.bij.surjOn (hM.pl γ)
  refine ⟨δ, hδT, ?_⟩
  rw [← hγ]
  ext y
  show ι (δ (j (algebraMap L Qb y))) = ι (γ (j (algebraMap L Qb y)))
  rw [← hσ₀, same_of_em hsp hM σ₀ hσ₀ hee]

omit [NumberField L] in
theorem d_eq (v : Lc.V) :
    Module.finrank ℚ_[l] (Lc.K v) = (Finset.univ.filter fun e => Lc.pl e = v).card := by
  obtain ⟨μ, -⟩ := LocalEmbeddingIndexing.all_match Lc v
  have : FiniteDimensional ℚ_[l] (Lc.K v) := Module.Finite.of_basis (Lc.bs v)
  rw [← Fintype.card_subtype, Fintype.card_eq_nat_card, Nat.card_congr μ,
    AlgHom.natCard_of_splits _ _ _ (fun _ => IsAlgClosed.splits _)]

theorem sum_eq (eb : Lc.Emb ≃ (L →+* Ql l)) :
    ∑ v, (Finset.univ.filter fun e => Lc.pl e = v).card = Module.finrank ℚ L := by
  refine (Finset.card_eq_sum_card_fiberwise (f := Lc.pl) (s := Finset.univ) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _).symm.trans ?_
  rw [Finset.card_univ, Fintype.card_eq_nat_card, Nat.card_congr eb, ← NumberField.Embeddings.card L (Ql l),
    Fintype.card_eq_nat_card]

end PlacesOverDegreeCount
end NonPolarizableAndCovers
end
end
section

set_option linter.unusedVariables false
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq localToAdelicGL localComponentGL prodGL dbl)
open NormFunctor (LvJ levelAwayFromPrime opS IsHyperspecialOutsideLevel HyperspecialFactorData IsSys)

noncomputable section
namespace NonPolarizableAndCovers
namespace HeckeOperatorIndexData
variable {L : Fld} [NumberField L] {m : ℕ} [IsCMField L] {l q : ℕ} [Fact l.Prime] {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U}
  {J : LvJ L m} {S : Finset (Pl L)}
  (hG : IsHyperspecialOutsideLevel l J S) (hw : ∀ n, Function.Injective (Λ.w n) ∧ ∀ i, Λ.w n i ∉ S)
  (hSn : ∀ n, S ⊆ (fun _ : ℕ => S) n ∧ ∀ i, Λ.w n i ∈ (fun _ : ℕ => S) n)

def heckeOperatorIndex (x : WeightedShifting.Spl S × Fin m) : WeightedShifting.IxG m S := (x.1, x.2.succ, true)

include hG hw hSn in
theorem exists_action_isSys_heckeOperatorIndex (n : ℕ) (A : Type) [CommRing A] :
    ∃ a : (Level.triv A ((NormFunctor.LocalProductEmbedding.productLevelFactors (hw n).1 (NormFunctor.FullLevelAbovePrime.levelTopAbove l J) (NormFunctor.FullLevelAbovePrime.levelTopAbove_eq_Kx hG (hw n).2)).lev ⊥)).Act
      (MvPolynomial (WeightedShifting.Spl S × Fin m) A), IsSys a fun x => UnitaryCusps.AuxiliaryPlacesGeneralLinearData.xG (fun _ => S) n (heckeOperatorIndex x) := by
  rw [NormFunctor.BottomLevelSystem.lev_bot]
  refine NormFunctor.LevelIdealCriterion.sysOf_mem _ (fun x => ?_) fun x y => ?_
  · rw [UnitaryCusps.AuxiliaryPlacesGeneralLinearData.xG, UnitaryCusps.AuxiliaryPlacesGeneralLinearData.sum_localCosetReps_eq_doubleCoset A _ _ (UnitaryCusps.AuxiliaryPlacesGeneralLinearData.torusElement_offDiagonal_eq_zero _ _ _)]
    exact (NormFunctor.HeckeLevelIdeal.place A (heckeOperatorIndex x).1.1 (UnitaryCusps.AuxiliaryPlacesGeneralLinearData.bottomLevel_eq_integralGL_of_not_mem hG hSn n _ (heckeOperatorIndex x).1.2.1) _ _ (UnitaryCusps.AuxiliaryPlacesGeneralLinearData.torusElement_offDiagonal_eq_zero _ _ _)
      (UnitaryCusps.AuxiliaryPlacesGeneralLinearData.torusElement_offDiagonal_eq_zero _ 0 true)).1
  · rw [UnitaryCusps.AuxiliaryPlacesGeneralLinearData.xG, UnitaryCusps.AuxiliaryPlacesGeneralLinearData.xG, UnitaryCusps.AuxiliaryPlacesGeneralLinearData.sum_localCosetReps_eq_doubleCoset A _ _ (UnitaryCusps.AuxiliaryPlacesGeneralLinearData.torusElement_offDiagonal_eq_zero _ _ _),
      UnitaryCusps.AuxiliaryPlacesGeneralLinearData.sum_localCosetReps_eq_doubleCoset A _ _ (UnitaryCusps.AuxiliaryPlacesGeneralLinearData.torusElement_offDiagonal_eq_zero _ _ _)]
    exact UnitaryCusps.AuxiliaryPlacesGeneralLinearData.pairC A _ _ (UnitaryCusps.AuxiliaryPlacesGeneralLinearData.bottomLevel_eq_integralGL_of_not_mem hG hSn n _ (heckeOperatorIndex x).1.2.1) _ _ (UnitaryCusps.AuxiliaryPlacesGeneralLinearData.torusElement_offDiagonal_eq_zero _ _ _)
      (UnitaryCusps.AuxiliaryPlacesGeneralLinearData.torusElement_offDiagonal_eq_zero _ _ _)

def qRes : Classicality.GlobalLevelData Λ m (GLa L m) where
  K := levelAwayFromPrime l J
  D n := NormFunctor.FullLevelAbovePrime.levelTopAboveFactors hG (hw n).1 (hw n).2
  I _ := WeightedShifting.Spl S × Fin m
  X n x := UnitaryCusps.AuxiliaryPlacesGeneralLinearData.xG (fun _ => S) n (heckeOperatorIndex x)
  away n x y hy := (UnitaryCusps.AuxiliaryPlacesGeneralLinearData.taylorWilesLevelDataGL hG hw hSn).away n (heckeOperatorIndex x) y hy
  sys n A _ := exists_action_isSys_heckeOperatorIndex hG hw hSn n A

theorem glRes : Classicality.GeneralLinearGlobalData (qRes hG hw hSn) J fun n x => (x.1.1, x.2.val + 1, true) where
  K := rfl
  proj n g i := rfl
  emb n g w' h := (UnitaryCusps.AuxiliaryPlacesGeneralLinearData.glD hG hw hSn).emb n g w' h
  inj n := (hw n).1
  off n i := (UnitaryCusps.AuxiliaryPlacesGeneralLinearData.glD hG hw hSn).off n i
  ops n x := (UnitaryCusps.AuxiliaryPlacesGeneralLinearData.glD hG hw hSn).ops n (heckeOperatorIndex x)

end HeckeOperatorIndexData
end NonPolarizableAndCovers
end
end
section

open scoped Classical
open NumberField
open CharactersWithLocalConditions (Fld Qb)
open AutomorphyLiftingStatement (Ql)
open LocalLiftingRing (Cf OE)

noncomputable section
namespace NonPolarizableAndCovers
namespace UniformizerDiagonalElements
section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : ChangeOfWeight.LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LC)

def wUnif (v' : LC.V) : LC.Ov v' := ⟨(LC.ϖ v' : LC.K v'), (LC.mem v').1⟩

def uDiag (v : LC.V) (k : ℕ) (a : Fin LB.m) : ∀ v', LC.Ov v' := fun v' => if v' = v ∧ a.val < k then wUnif v' else 1

theorem op_pi : D.op LB.ϖp = fun v' => wUnif v' := by
  funext v'
  exact Subtype.ext (D.op_ϖ v')

theorem uDiag_dvd (v : LC.V) (k : ℕ) (a : Fin LB.m) : uDiag v k a ∣ fun v' => wUnif v' := by
  refine ⟨fun v' => if v' = v ∧ a.val < k then 1 else wUnif v', funext fun v' => ?_⟩
  simp only [uDiag, Pi.mul_apply]
  split_ifs <;> simp

theorem uDiag_anti (v : LC.V) (k : ℕ) (a b : Fin LB.m) (h : a ≤ b) : uDiag v k b ∣ uDiag v k a := by
  by_cases hb : b.val < k
  · have ha : a.val < k := lt_of_le_of_lt (Fin.le_iff_val_le_val.1 h) hb
    have : uDiag v k b = uDiag v k a := funext fun v' => by simp [uDiag, ha, hb]
    rw [this]
  · have : uDiag v k b = 1 := funext fun v' => by simp [uDiag, hb]
    rw [this]
    exact one_dvd _

def dDiag (v : LC.V) (k : ℕ) : LB.IwahoriTorusMonoid :=
  ⟨Matrix.diagonal fun a => D.op.symm (uDiag v k a), Submonoid.subset_closure (Or.inr ⟨fun a => D.op.symm (uDiag v k a), 1,
    fun a b h => (map_dvd D.op.symm (uDiag_anti v k a b h)),
    fun a => by
      rw [pow_one, ← D.op.symm_apply_apply LB.ϖp, op_pi D]
      exact map_dvd D.op.symm (uDiag_dvd v k a), rfl⟩)⟩

theorem dDiag_φ (v : LC.V) (k : ℕ) :
    (D.φ (dDiag D v k) : LC.G LB.m) = LC.tor (fun v' a => if v' = v ∧ a.val < k then 1 else 0) := by
  funext v'
  apply Units.ext
  ext a b
  rw [D.φ_eq]
  simp only [dDiag, Classicality.LocalDataAtPrime.tor, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    simp only [if_true, RingEquiv.apply_symm_apply, uDiag]
    by_cases hc : v' = v ∧ a.val < k
    · simp [hc, wUnif]
    · simp [hc]
  · simp [hab]

end
theorem plEx_holds₂ : NonPolarizableAndCovers.X.T.PlaceEmbeddingDictionary := by
  intro _ l _ E _ _ L _ _ J S b ι n₀ hOk v V₀ j f hj hq
  have hint := b.W.loc.int
  have hl : (l : NumberField.RingOfIntegers L) ∈ (b.W.pa v).asIdeal := (b.W.loc.mem _).2 ⟨v, rfl⟩
  obtain ⟨-, em, T, -, hM⟩ := NonPolarizableAndCovers.LocalEmbeddingExistence.embExA hint v V₀ j hj hl
  have hD := NonPolarizableAndCovers.LocalEmbeddingExistence.embD_of_embM hint V₀ hj hM EichlerShimuraIwahori.rDw hq
  obtain ⟨e0, σ₀, -, he0, -, hσ⟩ := NonPolarizableAndCovers.LocalEmbeddingExistence.exists_completion_embedding hint v V₀ hj
  have hσ₀ : ∀ x : L, σ₀ ((b.W.κa v).symm (algebraMap L _ x)) = j (algebraMap L Qb x) := fun x => by
    rw [hσ, RingEquiv.apply_symm_apply, he0]
  have hsp := NonPolarizableAndCovers.LocalEmbeddingExistence.embedding_ext_of_algebraMap hint v V₀ hj
  have hem : ∀ δ, b.W.D.em (b.W.D.em.symm (em δ)) = em δ := fun δ => b.W.D.em.apply_symm_apply _
  refine ⟨fun δ => b.W.D.em.symm (em δ), T, fun k => b.LB.cls (dDiag b.W.D v k), ⟨hj, hq, fun δ => ?_, fun δ x => ?_, ?_,
    fun δ δ' h => congrArg b.W.D.em.symm (NonPolarizableAndCovers.LocalEmbeddingExistence.emb_of_L hsp hM σ₀ hσ₀ fun x =>
      h _ fun g hg => NonPolarizableAndCovers.FiniteFieldPolynomialRoots.fix_k V₀ hj hg x),
    fun k _ => ⟨dDiag b.W.D v k, dDiag_φ b.W.D v k, rfl⟩⟩, ?_⟩
  · rw [hem]
    exact hM.pl δ
  · rw [hem]
    exact hM.val δ x
  · refine ⟨fun δ h => ?_, fun a ha c hc h => hM.bij.injOn ha hc (b.W.D.em.symm.injective h), fun e he => ?_⟩
    · show b.W.LA.pl (b.W.D.em (b.W.D.em.symm (em δ))) = v
      rw [hem]
      exact hM.bij.mapsTo h
    · obtain ⟨δ, hδ, h⟩ := hM.bij.surjOn he
      exact ⟨δ, hδ, by simp [h]⟩
  · have hpi : (fun δ => b.pi (b.W.D.em.symm (em δ))) = fun δ => Classicality.piE b.W.LA (em δ) := by
      funext δ
      simp only [NonPolarizableAndCovers.X.UltrafilterLevelFrame.pi, Classicality.piE, b.W.D.τ_eq, b.W.D.op_ϖ]
      have key : ∀ e e' : b.W.LA.Emb, e' = e → ((b.W.LA.τ e' (b.W.LA.ϖ (b.W.LA.pl e') : b.W.LA.K (b.W.LA.pl e')) : E) : Ql l) =
          ((b.W.LA.τ e (b.W.LA.ϖ (b.W.LA.pl e) : b.W.LA.K (b.W.LA.pl e)) : E) : Ql l) := by
        rintro e _ rfl
        rfl
      exact key _ _ (hem δ)
    rw [hpi]
    exact hD

end UniformizerDiagonalElements
end NonPolarizableAndCovers
end
end
section

open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open UnitaryLift (cP)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel IxS)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace FrameExistence₂

theorem frEx (h1 : ReciprocityAssembly.A.ConcretePatchedFunctorExists) : NonPolarizableAndCovers.X.T.FrEx := by
  intro _ l _ E L _ _ J S ι n₀ fd hσ h2 hG hS hU hJ hmany
  have hspl : ∀ w ∈ UnitaryTraceFormula.ovP L l, cP w ≠ w := fun w hw => (hS w (hG.ell w hw)).1
  obtain ⟨w₀, hw₀⟩ := Classicality.PlacesOverPrimeNonempty.placesOver_nonempty₂ (l := l) (L := L)
  obtain ⟨hdvr, ⟨ϖ, hϖ⟩, hok, -⟩ := Classicality.locEx_holds l L w₀ hw₀ hspl E (fun o => rfl) (fun x => rfl) fd hσ
  obtain ⟨LA, pa, κa, eb, hA, hd, heb⟩ := Classicality.locExA_thm l L hspl E fd hσ
  have hokϖ := hok ϖ hϖ
  obtain ⟨O', hO', LB, D, hm, hLok, -, -⟩ := ChangeOfWeight.locBExHolds l (OE E) E ϖ LA Rank.r hokϖ
  obtain ⟨n₁, hn₁⟩ := Classicality.T.packageOfSlowGrowth_holds NormFunctor.C.cEx_holds (NormFunctor.C.packageExists_of_quotient NormFunctor.C.zEExM) l 0
  set κ := TrivialAuxiliaryDatum.slowLevel₂ n₀ n₁ with hκ
  set Λ := TrivialAuxiliaryDatum.emptyAuxiliaryPlaces L l κ (TrivialAuxiliaryDatum.tendsto_slowLevel_atTop n₀ n₁) with hΛ
  have hsl0 : Classicality.T.Slow Λ n₀ := fun n => (TrivialAuxiliaryDatum.slowLevel_eq_zero_or_le n₀ n₁ n).imp id And.left
  have hsl1 : Classicality.T.Slow Λ n₁ := fun n => (TrivialAuxiliaryDatum.slowLevel_eq_zero_or_le n₀ n₁ n).imp id And.right
  have hw : ∀ n, Function.Injective (Λ.w n) ∧ ∀ i, Λ.w n i ∉ S := fun n => ⟨fun i => i.elim0, fun i => i.elim0⟩
  have hSn : ∀ n, S ⊆ (fun _ : ℕ => S) n ∧ ∀ i, Λ.w n i ∈ (fun _ : ℕ => S) n := fun n => ⟨subset_rfl, fun i => i.elim0⟩
  have hgl := HeckeOperatorIndexData.glRes hG hw hSn
  have hHP : ∀ (A : Type) [CommRing A] [Algebra (OE E) A] (I : Ideal A) (η : Fin 0 → A), (∀ a, η a ∈ I) →
      algebraMap _ A ϖ ∈ I → Classicality.HasPackages Λ (OE E) I η := fun A _ _ I η hη hϖI =>
    hn₁ E fd A I η L 0 TrivialAuxiliaryDatum.freeUltrafilter Λ hη (fun o ho => TrivialAuxiliaryDatum.mem_of_small hϖ hϖI o ho) hsl1
  obtain ⟨𝔇, W, hLA, hpa, hκa, hD, hη, hI, -⟩ := h1 l E L 0 TrivialAuxiliaryDatum.freeUltrafilter Λ (HeckeOperatorIndexData.qRes hG hw hSn) _ J S
    (HeckeOperatorIndexData.qRes hG hw hSn) (fun n i => i) _ 0 ϖ LA pa κa O' LB D (fun a => a.elim0) fd hokϖ hσ (by omega) hG hgl hgl hHP hJ
    hA hm hLok (fun a => a.elim0) rfl HEq.rfl (fun n => Function.injective_id) (fun n i => rfl)
  rcases W with ⟨LAw, paw, κaw, localCondition₂, rkw, Dw, jw, hjw, Pw, atgw, kkw, ew, hew, torw, tclw, ηw, Pkw, φw, εw, patw, clsw⟩
  obtain rfl : LA = LAw := hLA.symm
  obtain rfl : pa = paw := (eq_of_heq hpa).symm
  obtain rfl : κa = κaw := (eq_of_heq hκa).symm
  obtain rfl : D = Dw := (eq_of_heq hD).symm
  obtain ⟨𝒦, -, -, -, hK⟩ := ChangeOfWeight.anchoredPlainDeltaFunctor_holds (PS E 0) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ TrivialAuxiliaryDatum.freeUltrafilter 𝔇 l Fact.out
  have hlm : ((l : ℕ) : PS E 0) ∈ maximalIdeal (PS E 0) := by
    have := NormFunctor.PatchedFunctorAtDatum.alg_max E 0 (l : OE E) ((mem_maximalIdeal _).1 hokϖ.pm)
    rwa [map_natCast] at this
  letI alg : Algebra O' (PS E 0) :=
    (RingHom.comp (MvPowerSeries.C (σ := Fin 0) (R := OE E)) D.oe.symm.toRingHom).toAlgebra
  refine ⟨hdvr, inferInstance, NonPolarizableAndCovers.X.UltrafilterLevelFrame.mk (U := TrivialAuxiliaryDatum.freeUltrafilter) (Λ := Λ) (𝒬 := HeckeOperatorIndexData.qRes hG hw hSn)
    (dn := fun n x => (⟨x.1.1, x.1.2.1⟩, x.2)) (O' := O') (lrO := hO') (LB := LB) (𝔇 := 𝔇)
    (W := ⟨LA, pa, κa, localCondition₂, rkw, D, jw, hjw, Pw, atgw, kkw, ew, hew, torw, tclw, ηw, Pkw, φw, εw, patw, clsw⟩)
    (ϖ := ϖ) (s := 1) (alg := alg) (eb := D.em.trans eb) (𝒦 := 𝒦), ?_⟩
  have e2 : ∑ v', LA.d v' = Module.finrank ℚ L := by
    rw [← PlacesOverDegreeCount.sum_eq eb]
    exact Finset.sum_congr rfl fun v' _ => by rw [hd v', PlacesOverDegreeCount.d_eq]
  exact {
    slow := hsl0
    gl := {
      fd := fd
      coefficientConditions := hokϖ
      emb := hσ
      two := h2
      gj := hG
      gl := hgl
      hS := hS
      hQ := fun n i => i.elim0
      hix := fun n x => ⟨x.1.2.1, x.1.2.2⟩
      free := TrivialAuxiliaryDatum.freeUltrafilter_le
      unr := hU
      deg := fun v => by
        have := Module.Finite.of_basis (LA.bs v)
        show 0 < LA.d v
        rw [hd v]
        exact Module.finrank_pos
      many := fun v => by
        have hl : (l : 𝓞 L) ∈ (pa v).asIdeal := (hA.mem _).2 ⟨v, rfl⟩
        have e1 : LA.d v = (Finset.univ.filter fun τ => NonPolarizableAndCovers.OvT ι τ (pa v)).card := by
          rw [hd v, PlacesOverDegreeCount.d_eq, PlacesOverDegreeCount.card_embeddings_over_eq hA.int v hl ι]
        show 2 * (Rank.r ^ 2 + 4) * LA.d v ≤ ∑ v', LA.d v'
        rw [e1, e2]
        exact hmany (pa v) ((hA.mem _).2 ⟨v, rfl⟩)
      iw := hJ
      away := fun i => i.elim0
      loc := hLok 1 le_rfl
      eta := fun a => a.elim0 }
    con := fun x => by
      show MvPowerSeries.C (D.oe.symm (D.oe x)) = _
      rw [RingEquiv.symm_apply_apply]
    all := fun n x hx => ⟨(⟨x.1.1, x.1.2, hx⟩, x.2), rfl⟩
    emb := fun e x => heb (D.em e) x
    anchoredToPlainComplexes := hK
    idl := hI
    kap := fun n => Or.inr (Ideal.pow_le_pow_right (TrivialAuxiliaryDatum.slowLevel_le n₀ n₁ n) (Ideal.pow_mem_pow hlm n)) }

end FrameExistence₂
end NonPolarizableAndCovers
end
end
section
open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation MvPolynomial CategoryTheory
open UnitaryLift (cP)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel IxS sphericalHeckeMultiset IsSys)
open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.X.P
section gen
variable {Λ Γ G N N' : Type} [CommRing Λ] [Group Γ] [Group G] [AddCommGroup N] [Module Λ N] [AddCommGroup N'] [Module Λ N']
def inducedSubmodule {K : Subgroup G} (κ : Representation Λ K N) : Submodule Λ (G → N) where
  carrier := {F | ∀ (k : K) g, F (g * k) = κ k⁻¹ (F g)}
  add_mem' := fun {a b} ha hb k g => by rw [Pi.add_apply, Pi.add_apply, map_add, ha k g, hb k g]
  zero_mem' := fun k g => (map_zero _).symm
  smul_mem' := fun c f hf k g => by rw [Pi.smul_apply, Pi.smul_apply, map_smul, hf k g]
def inducedRep (ι : Γ →* G) {K : Subgroup G} (κ : Representation Λ K N) : _root_.Rep.{0} Λ Γ := _root_.Rep.of (X := inducedSubmodule κ)
  { toFun := fun γ =>
      { toFun := fun F => ⟨fun g => F.1 ((ι γ)⁻¹ * g), fun k g => by beta_reduce; rw [← mul_assoc]; exact F.2 k _⟩
        map_add' := fun _ _ => _root_.rfl
        map_smul' := fun _ _ => _root_.rfl }
    map_one' := _root_.LinearMap.ext fun F => _root_.Subtype.ext (funext fun g => by show F.1 _ = F.1 g; simp)
    map_mul' := fun x y => _root_.LinearMap.ext fun F => _root_.Subtype.ext (funext fun g => by
      show F.1 _ = F.1 _; simp [mul_assoc]) }
def inducedToFun (ι : Γ →* G) {K : Subgroup G} (κ : Representation Λ K N) : (inducedRep ι κ).V →+ (G → N) :=
  (inducedSubmodule κ).subtype.toAddMonoidHom
theorem inducedRep_isInduced (ι : Γ →* G) {K : Subgroup G} (κ : Representation Λ K N) : _root_.AutomorphicCohomology.IsInducedFunctionModule ι K κ (inducedRep ι κ) (inducedToFun ι κ) :=
  ⟨Subtype.val_injective, fun f => ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun h => ⟨⟨f, h⟩, _root_.rfl⟩⟩, fun _ _ _ => _root_.rfl, fun _ _ => _root_.rfl⟩
def inducedRepMap (ι : Γ →* G) {K : Subgroup G} (κ : Representation Λ K N) (κ' : Representation Λ K N') (u : N →ₗ[Λ] N')
    (hu : ∀ k v, u (κ k v) = κ' k (u v)) : inducedRep ι κ ⟶ inducedRep ι κ' := _root_.Rep.ofHom
  ⟨{ toFun := fun F => (⟨fun g => u (inducedToFun ι κ F g), fun k g => by
        beta_reduce; rw [← hu]; exact congrArg u ((show inducedSubmodule κ from F).2 k g)⟩ : inducedSubmodule κ')
     map_add' := fun _ _ => _root_.Subtype.ext (funext fun g => map_add u _ _)
     map_smul' := fun c _ => _root_.Subtype.ext (funext fun g => map_smul u c _) },
   fun γ => _root_.LinearMap.ext fun F => _root_.rfl⟩
abbrev groupCohomologyMap {M M' : _root_.Rep.{0} Λ Γ} (φ : M ⟶ M') (j : ℕ) : groupCohomology M j →ₗ[Λ] groupCohomology M' j :=
  ((groupCohomology.functor Λ Γ j).map φ).hom
end gen
def IsBC (Λ T' : Type) [CommRing Λ] [Algebra Λ ℂ] [CommRing T'] [Algebra ℂ T'] {H HC : Type} [AddCommGroup H] [Module Λ H]
    [AddCommGroup HC] [Module T' HC]
    (β : H →+ HC) : Prop := (∀ (o : Λ) y, β (o • y) = algebraMap ℂ T' (algebraMap Λ ℂ o) • β y) ∧
  (∀ y, ∃ (m : ℕ) (c : Fin m → ℂ) (x : Fin m → H), y = ∑ i, algebraMap ℂ T' (c i) • β (x i)) ∧
  ∀ (m : ℕ) (c : Fin m → ℂ) (x : Fin m → H), ∑ i, algebraMap ℂ T' (c i) • β (x i) = 0 →
    ∃ (m' : ℕ) (A : Fin m → Fin m' → Λ) (d : Fin m' → ℂ), (∀ i, c i = ∑ r, algebraMap Λ ℂ (A i r) * d r) ∧ ∀ r, ∑ i, A i r • x i = 0
def IntegralEigenvectorOfComplex : Prop := ∀ (Λ T' H HC I : Type) [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [Algebra Λ ℂ] [CommRing T'] [Algebra ℂ T']
  [AddCommGroup H] [Module Λ H] [AddCommGroup HC] [Module T' HC] (β : H →+ HC) (φ : I → H →ₗ[Λ] H) (t : I → T') (ν c : I → ℂ) (x : HC),
  Function.Injective (algebraMap Λ ℂ) → Module.Finite Λ H → _root_.NonPolarizableAndCovers.X.P.IsBC Λ T' β → (∀ i, ν i ≠ 0) →
  (∀ i y, algebraMap ℂ T' (ν i) • β (φ i y) = t i • β y) → x ≠ 0 → (∀ i, t i • x = algebraMap ℂ T' (ν i * c i) • x) → (∀ i, ∃ a a' : Λ, a' ≠ 0 ∧ c i * algebraMap Λ ℂ a' = algebraMap Λ ℂ a) →
  ∃ (y : H) (θ : I → Λ) (e : ℕ), (∀ i, algebraMap Λ ℂ (θ i) = c i) ∧ (∀ i, φ i y = θ i • y) ∧
    ∀ (p o : Λ) (k : ℕ) (y' : H), Irreducible p → o • y = p ^ k • y' → p ^ (k - e) ∣ o
def BcI : Prop := ∀ (Λ T' Γ G N Y V : Type) [CommRing Λ] [IsNoetherianRing Λ] [Algebra Λ ℂ] [CommRing T'] [Algebra ℂ T'] [Group Γ]
  [Group G] [AddCommGroup N] [Module Λ N] [AddCommGroup V] [Module ℂ V] [Module Λ V] [IsScalarTower Λ ℂ V] (ι : Γ →* G)
  (K Kp : Subgroup G) (Γ' : Subgroup Γ) [MulAction Γ Y] (e : G →* G) (𝒮 : IntegralDuality.InvariantDownwardFamily Γ Y) (n : ℕ) (κ : Representation Λ K N)
  (a : (_root_.ArithmeticGroupCohomology.Level.triv ℂ K).Act T') (σ : Representation ℂ Γ V) (s : G →* Module.End ℂ V) (u : N →ₗ[Λ] V)
  (b : (inducedRep ι κ).V →+ _root_.ArithmeticGroupCohomology.Fn a V) (j : ℕ),
  IntegralDuality.SPartProjection ι K Kp Γ' e → (∀ g, ∃ γ, e (ι γ * g) ∈ K) → IntegralDuality.HasGeo ι K 𝒮 n → _root_.Module.Flat Λ ℂ → IsBaseChange ℂ u → _root_.Module.Free Λ N →
  Module.Finite Λ N → (∀ x : K, e x.1 = 1 → κ x = 1) → (∀ γ, σ γ = s (ι γ)) → (∀ g, s (e g) = s g) →
  (∀ (k : K) y, u (κ k y) = s k (u y)) → (∀ x g, (b x).val g = s g (u (inducedToFun ι κ x g))) → (∀ γ x, b ((inducedRep ι κ).ρ γ x) = (AutomorphicCohomology.coefficientModule a σ ι).ρ γ (b x)) →
  (∀ (o : Λ) x, b (o • x) = algebraMap ℂ T' (algebraMap Λ ℂ o) • b x) →
  Module.Finite Λ (groupCohomology (inducedRep ι κ) j) ∧ ∃ β : groupCohomology (inducedRep ι κ) j →+ AutomorphicCohomology.coefficientCohomology a σ ι j,
    _root_.NonPolarizableAndCovers.X.P.IsBC Λ T' β ∧ ∀ (φ : inducedRep ι κ ⟶ inducedRep ι κ) (t : T') (ν : ℂ), (∀ x, algebraMap ℂ T' ν • b (φ.hom x) = t • b x) →
      ∀ y, algebraMap ℂ T' ν • β (groupCohomologyMap φ j y) = t • β y
def Red : Prop := ∀ (Λ Γ G N N' : Type) [CommRing Λ] [Group Γ] [Group G] [AddCommGroup N] [Module Λ N] [AddCommGroup N'] [Module Λ N']
  (ι : Γ →* G) (K : Subgroup G) (κ : Representation Λ K N) (κ' : Representation Λ K N') (u : N →ₗ[Λ] N') hu (p : Λ) (j : ℕ),
  Function.Surjective u → (∀ v, u v = 0 ↔ ∃ w, v = p • w) → (∀ v : N, p • v = 0 → v = 0) →
  ∀ y, groupCohomologyMap (inducedRepMap ι κ κ' u hu) j y = 0 → ∃ y', y = p • y'
def CharacterOfCompatibleEigenclasses : Prop := ∀ (A Δ Tp : Type) [CommRing A] [IsLocalRing A] [Monoid Δ] [_root_.One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U) (V : ProfiniteCoefficientModule A Δ)
  (j e : ℕ) (v : ∀ n k, (𝔇.D n (V.q k)).H j), Finite (ResidueField A) → (maximalIdeal A).FG → IsAdicComplete (maximalIdeal A) A →
  (∀ n k, k + 1 ≤ 𝔇.κ n → (𝔇.map n (V.tr k)).hmap j (v n (k + 1)) = v n k) →
  (∀ n k, k ≤ 𝔇.κ n → ∀ h : 𝔇.H n, ∃ c, h • v n k = 𝔇.s n c • v n k) →
  (∀ n k, k ≤ 𝔇.κ n → ∀ c, 𝔇.s n c • v n k = 0 → c ∈ maximalIdeal A ^ (k - e)) →
  ∃ χ : (∀ n, 𝔇.H n) →+* A, (∀ h ∈ (𝔇.PatchedCohomologyLimit V j).annihilator, χ h = 0) ∧
    ∀ (h : ∀ n, 𝔇.H n) (c : ℕ → A), (∀ n k, k ≤ 𝔇.κ n → h n • v n k = 𝔇.s n (c n) • v n k) →
      ∀ r, ∀ᶠ n in (U : Filter ℕ), χ h - c n ∈ maximalIdeal A ^ r
def LimitPointInSupport : Prop := ∀ (A Δ Tp F : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Monoid Δ] [_root_.One Tp] [Field F] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (V : ProfiniteCoefficientModule A Δ) (j : ℕ) (χ : (∀ n, 𝔇.H n) →+* F),
  Finite (ResidueField A) → IsAdicComplete (maximalIdeal A) A → Module.Finite A V.X → IsAnchoredToPlainComplexes 𝔇 p 𝒦 → (p : F) ≠ 0 →
  (∀ h ∈ (𝔇.PatchedCohomologyLimit V j).annihilator, χ h = 0) → ∃ z : 𝔇.Tr p →+* F, (∀ h, z (algebraMap _ (𝔇.Tr p) h) = χ h) ∧
    ∀ [(_root_.RingHom.ker z).IsPrime], 𝒦.Sup (_root_.RingHom.ker z) V
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : _root_.LocalLiftingRing.Cf l} [IsDiscreteValuationRing (_root_.LocalLiftingRing.OE E)] [IsLocalRing (_root_.PolarisedDeformation.PS E 0)] {L : _root_.CharactersWithLocalConditions.Fld} [NumberField L] [IsCMField L] {J : LvJ L _root_.IwahoriModel.Rank.r}
  {S : Finset (_root_.AdelicSymplecticBasics.Pl L)} (b : UltrafilterLevelFrame l E L J S) {N : Type} [AddCommGroup N] [Module (_root_.PolarisedDeformation.PS E 0) N] (act : b.LB.IwahoriTorusMonoid →* Module.End (_root_.PolarisedDeformation.PS E 0) N)
def actionExtendZero (y : b.W.LA.G b.LB.m) : Module.End (_root_.PolarisedDeformation.PS E 0) N := if h : y ∈ b.W.P.Δ then act (b.W.e ⟨y, h⟩) else 0
def levelGroupRep : Representation (_root_.PolarisedDeformation.PS E 0) (prodGL J) N := act.comp (b.W.e.toMonoidHom.comp
  { toFun := fun k => ⟨b.W.j k.1, b.W.P.le _ ((b.W.generalLinearAtP₂.lev _).1 k.2).2⟩
    map_one' := _root_.Subtype.ext (map_one b.W.j)
    map_mul' := fun x y => _root_.Subtype.ext (map_mul b.W.j _ _) })
abbrev inducedModel : _root_.Rep.{0} (_root_.PolarisedDeformation.PS E 0) (GLq L _root_.IwahoriModel.Rank.r) := inducedRep (rationalToAdelicGL₅ L _root_.IwahoriModel.Rank.r) (levelGroupRep b act)
def opF (Z : Multiset (GLa L _root_.IwahoriModel.Rank.r)) (F : GLa L _root_.IwahoriModel.Rank.r → N) (g : GLa L _root_.IwahoriModel.Rank.r) : N := (Z.map fun x => _root_.NonPolarizableAndCovers.X.P.actionExtendZero b act (b.W.j x) (F (g * x))).sum
def IsOp (Z : Multiset (GLa L _root_.IwahoriModel.Rank.r)) (φ : inducedModel b act ⟶ inducedModel b act) : Prop :=
  ∀ F, inducedToFun _ _ (φ.hom F) = _root_.NonPolarizableAndCovers.X.P.opF b act Z (inducedToFun _ _ F)
def inducedModelReduction (V : ProfiniteCoefficientModule (_root_.PolarisedDeformation.PS E 0) b.LB.IwahoriTorusMonoid) (k : ℕ) : inducedModel b V.act ⟶ inducedModel b (V.q k).act :=
  inducedRepMap _ (levelGroupRep b V.act) (levelGroupRep b (V.q k).act) (V.F k).mkQ fun _ _ => _root_.rfl
def tOp (n : ℕ) (a : b.𝒬.I n) : b.𝔇.H n := b.W.φ n (_root_.MvPolynomial.C (b.𝒬.tW _ n (_root_.MvPolynomial.X a)))
abbrev levelInducedModule (n : ℕ) (a : FiniteCoefficientModule (_root_.PolarisedDeformation.PS E 0) b.LB.IwahoriTorusMonoid) := Classicality.indRep b.W.P (b.W.Pk.𝒟.F n) (_root_.Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a)
def IsAnnihilatedAtLevel (n : ℕ) (a : FiniteCoefficientModule (_root_.PolarisedDeformation.PS E 0) b.LB.IwahoriTorusMonoid) : Prop := (maximalIdeal (_root_.PolarisedDeformation.PS E 0) ^ b.Λ.κ n • ⊤ : Submodule (_root_.PolarisedDeformation.PS E 0) a.X) = ⊥
end
def ConstantsRingProperties : Prop := _root_.NonPolarizableAndCovers.X.T.AllF fun {_} l _ E _ _ L _ _ J S b ι => Function.Bijective (MvPowerSeries.constantCoeff : _root_.PolarisedDeformation.PS E 0 →+* _root_.LocalLiftingRing.OE E) ∧
  (∃ _ : IsDomain (_root_.PolarisedDeformation.PS E 0), IsDiscreteValuationRing (_root_.PolarisedDeformation.PS E 0)) ∧ Irreducible (_root_.MvPowerSeries.C b.ϖ : _root_.PolarisedDeformation.PS E 0) ∧
  Finite (ResidueField (_root_.PolarisedDeformation.PS E 0)) ∧ IsAdicComplete (maximalIdeal (_root_.PolarisedDeformation.PS E 0)) (_root_.PolarisedDeformation.PS E 0) ∧
  (∀ x ∈ E, ∃ a a' : _root_.LocalLiftingRing.OE E, a' ≠ 0 ∧ x * (a' : _root_.AutomorphyLiftingStatement.Ql l) = a) ∧
  ∀ (x : _root_.PolarisedDeformation.PS E 0) (c : ℕ → _root_.PolarisedDeformation.PS E 0) (F : Filter ℕ), (∀ r, ∀ᶠ n in F, x - c n ∈ maximalIdeal (_root_.PolarisedDeformation.PS E 0) ^ r) →
    Tendsto (fun n => ((MvPowerSeries.constantCoeff (c n) : _root_.LocalLiftingRing.OE E) : _root_.AutomorphyLiftingStatement.Ql l)) F (nhds ((MvPowerSeries.constantCoeff x : _root_.LocalLiftingRing.OE E) : _root_.AutomorphyLiftingStatement.Ql l))
def OpC : Prop := _root_.NonPolarizableAndCovers.X.T.AllF fun {_} l _ E _ _ L _ _ J S b ι => ∀ (lam : b.LB.Emb → Fin b.LB.m → ℤ) (wt : (L →+* ℂ) → Fin _root_.IwahoriModel.Rank.r → ℤ)
  (V : ProfiniteCoefficientModule (_root_.PolarisedDeformation.PS E 0) b.LB.IwahoriTorusMonoid) (d : ℕ) (eV : V.X ≃+ (Fin d → _root_.LocalLiftingRing.OE E)) ρp nn ρC (XU : b.LB.IwahoriDoubleCoset₃ → Multiset (GLa L _root_.IwahoriModel.Rank.r))
  (aU : (_root_.ArithmeticGroupCohomology.Level.triv ℂ (prodGL J)).Act (MvPolynomial (IxS _root_.IwahoriModel.Rank.r S ⊕ b.LB.IwahoriDoubleCoset₃) ℂ)), b.Lat ι lam wt V eV ρp nn ρC → b.LiftsDoubleCosetReps XU →
  IsSys aU (_root_.Sum.elim (sphericalHeckeMultiset _root_.IwahoriModel.Rank.r S) XU) → (∀ t, nn (b.W.P.t t) ≠ 0) ∧ ∃ B : (inducedModel b V.act).V →+ _root_.ArithmeticGroupCohomology.Fn aU (Fin d → ℂ),
    (∀ x g, (B x).val g = ((ρp (b.W.j g)).map ι).mulVec fun i => ι (eV (inducedToFun _ _ x g) i : _root_.AutomorphyLiftingStatement.Ql l)) ∧
    (∀ γ x, B ((inducedModel b V.act).ρ γ x) = (AutomorphicCohomology.coefficientModule aU ρC (rationalToAdelicGL₅ L _root_.IwahoriModel.Rank.r)).ρ γ (B x)) ∧
    ∀ i : IxS _root_.IwahoriModel.Rank.r S ⊕ b.LB.IwahoriDoubleCoset₃, ∃ φ, IsOp b V.act (_root_.Sum.elim (sphericalHeckeMultiset _root_.IwahoriModel.Rank.r S) XU i) φ ∧ ∀ x,
      (_root_.MvPolynomial.C (_root_.Sum.elim (fun _ => (1 : ℂ)) (fun t => ι (nn (b.W.P.t t))) i) : MvPolynomial (IxS _root_.IwahoriModel.Rank.r S ⊕ b.LB.IwahoriDoubleCoset₃) ℂ) • B (φ.hom x) =
        (_root_.MvPolynomial.X i : MvPolynomial (IxS _root_.IwahoriModel.Rank.r S ⊕ b.LB.IwahoriDoubleCoset₃) ℂ) • B x
def LevelModulesAsFunctions : Prop := _root_.NonPolarizableAndCovers.X.T.AllF fun {_} l _ E _ _ L _ _ J S b ι => ∀ n,
  ∃ ev : ∀ a : FiniteCoefficientModule (_root_.PolarisedDeformation.PS E 0) b.LB.IwahoriTorusMonoid, (_root_.NonPolarizableAndCovers.X.P.levelInducedModule b n a).V →+ (GLa L _root_.IwahoriModel.Rank.r → a.X), ∀ a, _root_.NonPolarizableAndCovers.X.P.IsAnnihilatedAtLevel b n a →
    Function.Injective (ev a) ∧ (∀ f, f ∈ Set.range (ev a) ↔ f ∈ inducedSubmodule (levelGroupRep b a.act)) ∧
    (∀ γ x g, ev a ((_root_.NonPolarizableAndCovers.X.P.levelInducedModule b n a).ρ γ x) g = ev a x ((rationalToAdelicGL₅ L _root_.IwahoriModel.Rank.r γ)⁻¹ * g)) ∧
    (∀ c x, ev a ((_root_.MvPolynomial.C (b.W.Pk.𝒟.s n c) : MvPolynomial b.LB.IwahoriDoubleCoset₃ _) • x) = c • ev a x) ∧
    (∀ i x, ev a ((_root_.MvPolynomial.C (b.𝒬.tW (maximalIdeal (_root_.PolarisedDeformation.PS E 0)) n (_root_.MvPolynomial.X i)) : MvPolynomial b.LB.IwahoriDoubleCoset₃ (b.𝒬.WeylInvariantLevelRing (maximalIdeal (_root_.PolarisedDeformation.PS E 0)) n)) • x) = _root_.NonPolarizableAndCovers.X.P.opF b a.act (sphericalHeckeMultiset _root_.IwahoriModel.Rank.r S (b.dn n i)) (ev a x)) ∧
    (∀ XU, b.LiftsDoubleCosetReps XU → ∀ t x, ev a ((_root_.MvPolynomial.X t : MvPolynomial b.LB.IwahoriDoubleCoset₃ (b.𝒬.WeylInvariantLevelRing (maximalIdeal (_root_.PolarisedDeformation.PS E 0)) n)) • x) = _root_.NonPolarizableAndCovers.X.P.opF b a.act (XU t) (ev a x)) ∧
    ∀ a' (f : _root_.ChangeOfWeight.FiniteCoefficientModule.Hom a a'), _root_.NonPolarizableAndCovers.X.P.IsAnnihilatedAtLevel b n a' → ∀ x g, ev a' ((Classicality.indMap b.W.P (b.W.Pk.𝒟.F n) (M := _root_.Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a)
      (M' := _root_.Classicality.restrictFiniteModule₂ b.W.e.toMonoidHom a') ⟨f.1, fun δ w => f.2 _ w⟩).hom x) g = f.1 (ev a x g)
def Lvl : Prop := _root_.NonPolarizableAndCovers.X.T.AllF fun {_} l _ E _ _ L _ _ J S b ι => ∀ (V : ProfiniteCoefficientModule (_root_.PolarisedDeformation.PS E 0) b.LB.IwahoriTorusMonoid) (j n : ℕ),
  (∀ i, V.F i = maximalIdeal (_root_.PolarisedDeformation.PS E 0) ^ i • ⊤) →
  ∃ Θ : ∀ k, groupCohomology (inducedModel b V.act) j →+ (b.𝔇.D n (V.q k)).H j, ∀ k, k ≤ b.Λ.κ n →
    (∀ (c : _root_.PolarisedDeformation.PS E 0) y, Θ k (c • y) = b.𝔇.s n c • Θ k y) ∧
    (∀ i φ, IsOp b V.act (sphericalHeckeMultiset _root_.IwahoriModel.Rank.r S (b.dn n i)) φ → ∀ y, Θ k (groupCohomologyMap φ j y) = tOp b n i • Θ k y) ∧
    (∀ XU, b.LiftsDoubleCosetReps XU → ∀ t φ, IsOp b V.act (XU t) φ → ∀ y, Θ k (groupCohomologyMap φ j y) = b.𝔇.ut n t • Θ k y) ∧
    (∀ y, Θ k y = 0 → groupCohomologyMap (inducedModelReduction b V k) j y = 0) ∧
    (k + 1 ≤ b.Λ.κ n → ∀ y, (b.𝔇.map n (V.tr k)).hmap j (Θ (k + 1) y) = Θ k y)
def LevelStatementOfFunctionModel : Prop := LevelModulesAsFunctions → _root_.NonPolarizableAndCovers.X.P.Lvl
def HeckeRingGenerated : Prop := _root_.NonPolarizableAndCovers.X.T.AllF fun {_} l _ E _ _ L _ _ J S b ι => ∀ n (M : Type) [AddCommGroup M] [Module (b.𝔇.H n) M] (v : M),
  (∀ i, ∃ c, tOp b n i • v = b.𝔇.s n c • v) → (∀ t, ∃ c, b.𝔇.ut n t • v = b.𝔇.s n c • v) → ∀ h : b.𝔇.H n, ∃ c, h • v = b.𝔇.s n c • v
def IntegralEigenclassInModel : Prop := _root_.NonPolarizableAndCovers.X.T.AllF fun {_} l _ E _ _ L _ _ J S b ι => ∀ (lam : b.LB.Emb → Fin b.LB.m → ℤ) (wt : (L →+* ℂ) → Fin _root_.IwahoriModel.Rank.r → ℤ)
  (V : ProfiniteCoefficientModule (_root_.PolarisedDeformation.PS E 0) b.LB.IwahoriTorusMonoid) (d : ℕ) (eV : V.X ≃+ (Fin d → _root_.LocalLiftingRing.OE E)) ρp nn ρC (θ : IxS _root_.IwahoriModel.Rank.r S → _root_.AutomorphyLiftingStatement.Ql l) (u : b.LB.IwahoriDoubleCoset₃ → _root_.AutomorphyLiftingStatement.Ql l),
  b.Lat ι lam wt V eV ρp nn ρC → (∀ x, _root_.UnitaryLift.cP x.1.1 ≠ x.1.1 → θ x ∈ E) → (∀ t, u t ∈ E) →
  b.Cls ι ρC θ (fun t => nn (b.W.P.t t) * u t) →
  ∃ (XU : _) (j e : ℕ) (y : groupCohomology (inducedModel b V.act) j), b.LiftsDoubleCosetReps XU ∧
    (∀ x : IxS _root_.IwahoriModel.Rank.r S, _root_.UnitaryLift.cP x.1.1 ≠ x.1.1 → ∃ φ, ∃ c : _root_.PolarisedDeformation.PS E 0, IsOp b V.act (sphericalHeckeMultiset _root_.IwahoriModel.Rank.r S x) φ ∧
      ((MvPowerSeries.constantCoeff c : _root_.LocalLiftingRing.OE E) : _root_.AutomorphyLiftingStatement.Ql l) = θ x ∧ groupCohomologyMap φ j y = c • y) ∧
    (∀ t, ∃ φ, ∃ c : _root_.PolarisedDeformation.PS E 0, IsOp b V.act (XU t) φ ∧ ((MvPowerSeries.constantCoeff c : _root_.LocalLiftingRing.OE E) : _root_.AutomorphyLiftingStatement.Ql l) = u t ∧ groupCohomologyMap φ j y = c • y) ∧
    ∀ (o : _root_.PolarisedDeformation.PS E 0) (k : ℕ) y', o • y = (_root_.MvPowerSeries.C b.ϖ : _root_.PolarisedDeformation.PS E 0) ^ k • y' → (_root_.MvPowerSeries.C b.ϖ : _root_.PolarisedDeformation.PS E 0) ^ (k - e) ∣ o
def EigOf : Prop := _root_.NonPolarizableAndCovers.X.P.IntegralEigenvectorOfComplex → BcI → ConstantsRingProperties → _root_.NonPolarizableAndCovers.X.P.OpC → IntegralEigenclassInModel
def PtOf : Prop := _root_.NonPolarizableAndCovers.X.P.Red → CharacterOfCompatibleEigenclasses → LimitPointInSupport → ConstantsRingProperties → _root_.NonPolarizableAndCovers.X.P.Lvl → HeckeRingGenerated → IntegralEigenclassInModel → T.PtU
end NonPolarizableAndCovers.X.P
end
end
section
open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation MvPolynomial CategoryTheory
open UnitaryLift (cP)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel IxS sphericalHeckeMultiset IsSys)
open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.ScalarSurjectivity
theorem tW_surjective {F : Type} [Field F] [NumberField F] {l : ℕ} {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData F l 0 U} {m : ℕ} {ℋ : Type} [Group ℋ]
    (𝒬 : Classicality.GlobalLevelData Λ m ℋ) {A : Type} [CommRing A] (J : Ideal A) (n : ℕ) : Function.Surjective (𝒬.tW J n) := by
  intro r
  have hE : IsEmpty (Classicality.PlaceRankIndex 0 m) := ⟨fun z => z.1.elim0⟩
  have hs : ∀ x : NormFunctor.DiamondLaurentRing.DiamondLaurentAlgebra (𝒬.T J n) (Classicality.PlaceRankIndex 0 m) (l ^ n), ∃ c, algebraMap (𝒬.T J n) _ c = x := fun x => by
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy => obtain ⟨c, rfl⟩ := hx; obtain ⟨c', rfl⟩ := hy; exact ⟨c + c', map_add _ _ _⟩
    | single g c =>
      refine ⟨c, ?_⟩
      rw [show g = 0 from Prod.ext (funext fun z => hE.elim z) (funext fun z => hE.elim z)]
      rfl
  obtain ⟨c, hc⟩ := hs (show 𝒬.R J n from Classicality.InvariantRing.val _ _ r)
  exact ⟨c, Subtype.ext hc⟩
def scal {A H M : Type} [CommRing A] [CommRing H] [AddCommGroup M] [Module H M] (s : A →+* H) (v : M) : Subring H where
  carrier := {h | ∃ c, h • v = s c • v}
  mul_mem' := fun {a b} ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c * d, by rw [mul_smul, hd, smul_comm, hc, map_mul, mul_comm, mul_smul]⟩
  one_mem' := ⟨1, by rw [map_one]⟩
  add_mem' := fun {a b} ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, by rw [add_smul, hc, hd, map_add, add_smul]⟩
  zero_mem' := ⟨0, by rw [map_zero]⟩
  neg_mem' := fun {a} ⟨c, hc⟩ => ⟨-c, by rw [neg_smul, hc, map_neg, neg_smul]⟩
end NonPolarizableAndCovers.ScalarSurjectivity
namespace NonPolarizableAndCovers.X.P
theorem heckeRingGenerated_holds : HeckeRingGenerated := by
  intro _ l _ E _ _ L _ _ J S b ι n₀ hb n M _ _ v hT hU h
  obtain ⟨p, rfl⟩ := (b.W.φ n).surjective h
  show b.W.φ n p ∈ ScalarSurjectivity.scal (b.𝔇.s n) v
  induction p using MvPolynomial.induction_on with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p t hp => rw [map_mul, ← b.W.pat.ut]; exact mul_mem hp (hU t)
  | C r =>
    obtain ⟨q, rfl⟩ := ScalarSurjectivity.tW_surjective b.𝒬 _ n r
    let ψ : b.𝒬.T (maximalIdeal (PS E 0)) n →+* b.𝔇.H n := ((b.W.φ n).toRingHom.comp C).comp (b.𝒬.tW (maximalIdeal (PS E 0)) n)
    show ψ q ∈ _
    induction q using MvPolynomial.induction_on with
    | add p q hp hq => rw [ψ.map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [ψ.map_mul]; exact mul_mem hp (hT i)
    | C a =>
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
      have e : b.𝒬.tW (maximalIdeal (PS E 0)) n (C (Ideal.Quotient.mk _ c)) = b.W.Pk.𝒟.s n c := Subtype.ext (by
        have h1 := b.W.Pk.hD.hs n c
        rw [b.W.Pk.hE.s, b.W.Pk.hC.s] at h1
        exact h1.symm)
      refine ⟨c, ?_⟩
      rw [b.W.pat.s, ← e]; rfl
end NonPolarizableAndCovers.X.P
end
end
section
open ChangeOfWeight Filter NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation MvPolynomial CategoryTheory
open UnitaryLift (cP)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel IxS sphericalHeckeMultiset IsSys)
open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.FiniteTorsionFreeLattice
theorem finV {A O X : Type} [CommRing A] [CommRing O] [AddCommGroup X] [Module A X] {d : ℕ} (f : A →+* O) (hf : Function.Surjective f)
    (eV : X ≃+ (Fin d → O)) (h : ∀ (a : A) v, eV (a • v) = f a • eV v) : Module.Finite A X := by
  choose g hg using hf
  refine ⟨⟨_root_.Finset.univ.image fun i => eV.symm (_root_.Pi.single i 1), eq_top_iff.2 fun v _ => ?_⟩⟩
  have e : v = ∑ i, g (eV v i) • eV.symm (_root_.Pi.single i 1) := eV.injective (by
    rw [map_sum]
    simp only [h, hg, AddEquiv.apply_symm_apply]
    funext k
    simp [Finset.sum_apply, Pi.single_apply])
  rw [e]
  exact _root_.Submodule.sum_mem _ fun i _ => _root_.Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
theorem tfV {A O X : Type} [CommRing A] [CommRing O] [IsDomain O] [AddCommGroup X] [Module A X] {d : ℕ} (f : A →+* O)
    (eV : X ≃+ (Fin d → O)) (h : ∀ (a : A) v, eV (a • v) = f a • eV v) (p : A) (hp : f p ≠ 0) (v : X) (hv : p • v = 0) : v = 0 := by
  have := h p v
  rw [hv, map_zero] at this
  exact eV.injective (by rw [map_zero]; exact (smul_eq_zero.1 this.symm).resolve_left hp)
end NonPolarizableAndCovers.FiniteTorsionFreeLattice
namespace NonPolarizableAndCovers.X.P
set_option maxHeartbeats 1600000 in
theorem ptOf_holds : PtOf := by
  intro hRed hPt hSup hR hL hG hE _ l _ E _ _ L _ _ J S b ι n₀ hb lam wt V d eV ρp nn ρC θ u hLat hθ hu hC
  obtain ⟨XU, j, e, y, hXU, hT, hU, hsep⟩ := hE l E L J S b ι n₀ hb lam wt V d eV ρp nn ρC θ u hLat hθ hu hC
  obtain ⟨hbij, ⟨hdom, hdvr⟩, hirr, hfin, hcpl, -, htend⟩ := hR l E L J S b ι n₀ hb
  choose Θ hΘ using fun n => hL l E L J S b ι n₀ hb V j n hLat.fil
  have hκ : b.𝔇.κ = b.Λ.κ := by rw [b.W.pat.κ, b.W.Pk.hD.κ, b.W.Pk.hE.κ, b.W.Pk.hC.κ]
  have hκ' : ∀ {n k}, k ≤ b.𝔇.κ n → k ≤ b.Λ.κ n := fun h => hκ ▸ h
  have hmax : maximalIdeal (_root_.PolarisedDeformation.PS E 0) = _root_.Ideal.span {(_root_.MvPowerSeries.C b.ϖ : _root_.PolarisedDeformation.PS E 0)} := hirr.maximalIdeal_eq
  choose φT cT hT1 hT2 hT3 using hT
  choose φU cU hU1 hU2 hU3 using hU
  have hix : ∀ n i, _root_.UnitaryLift.cP (b.dn n i).1.1 ≠ (b.dn n i).1.1 := fun n i => (hb.gl.hix n i).2
  have eT : ∀ n i (k : ℕ), k ≤ b.𝔇.κ n → tOp b n i • Θ n k y = b.𝔇.s n (cT _ (hix n i)) • Θ n k y := fun n i k hk => 
    ((hΘ n k (hκ' hk)).2.1 i _ (hT1 _ (hix n i)) y).symm.trans
      ((congrArg (Θ n k) (hT3 _ (hix n i))).trans ((hΘ n k (hκ' hk)).1 _ y))
  have eU : ∀ n t (k : ℕ), k ≤ b.𝔇.κ n → b.𝔇.ut n t • Θ n k y = b.𝔇.s n (cU t) • Θ n k y := fun n t k hk => 
    ((hΘ n k (hκ' hk)).2.2.1 XU hXU t _ (hU1 t) y).symm.trans ((congrArg (Θ n k) (hU3 t)).trans ((hΘ n k (hκ' hk)).1 _ y))
  obtain ⟨χ, hχ0, hχ⟩ := hPt (_root_.PolarisedDeformation.PS E 0) b.LB.IwahoriTorusMonoid b.LB.IwahoriDoubleCoset₃ b.U b.𝔇 V j e (fun n k => Θ n k y) hfin
    (IsNoetherian.noetherian _) hcpl
    (fun n k hk => by rw [hκ] at hk; exact (hΘ n k (Nat.le_of_succ_le hk)).2.2.2.2 hk y)
    (fun n k hk => hG l E L J S b ι n₀ hb n _ _ (fun i => ⟨_, eT n i k hk⟩) fun t => ⟨_, eU n t k hk⟩)
    (fun n k hk c hc => by
      rw [hκ] at hk
      replace hc := ((hΘ n k hk).1 c y).trans hc
      obtain ⟨y', hy'⟩ := hRed (_root_.PolarisedDeformation.PS E 0) _ _ V.X (V.q k).X (rationalToAdelicGL₅ L _root_.IwahoriModel.Rank.r) _ (levelGroupRep b V.act) (levelGroupRep b (V.q k).act) (V.F k).mkQ
        (fun _ _ => _root_.rfl) ((_root_.MvPowerSeries.C b.ϖ : _root_.PolarisedDeformation.PS E 0) ^ k) j (Submodule.mkQ_surjective _)
        (fun v => by
          show _root_.Submodule.Quotient.mk v = (0 : V.X ⧸ V.F k) ↔ _
          rw [_root_.Submodule.Quotient.mk_eq_zero, hLat.fil, hmax, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
            Submodule.mem_smul_pointwise_iff_exists]
          exact ⟨fun ⟨w, _, h⟩ => ⟨w, h.symm⟩, fun ⟨w, h⟩ => ⟨w, trivial, h.symm⟩⟩)
        (FiniteTorsionFreeLattice.tfV _ eV hLat.lin _ fun h => pow_ne_zero k hirr.ne_zero (hbij.1 (h.trans (map_zero _).symm)))
        _ ((hΘ n k hk).2.2.2.1 _ hc)
      rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact hsep c k y' hy')
  let χF : (∀ n, b.𝔇.H n) →+* _root_.AutomorphyLiftingStatement.Ql l := ((_root_.LocalLiftingRing.OE E).subtype.comp MvPowerSeries.constantCoeff).comp χ
  obtain ⟨z, hz, hs⟩ := hSup (_root_.PolarisedDeformation.PS E 0) b.LB.IwahoriTorusMonoid b.LB.IwahoriDoubleCoset₃ (_root_.AutomorphyLiftingStatement.Ql l) b.U b.𝔇 l b.𝒦 V j χF hfin hcpl
    (_root_.NonPolarizableAndCovers.FiniteTorsionFreeLattice.finV _ hbij.2 eV hLat.lin) hb.anchoredToPlainComplexes (Nat.cast_ne_zero.2 (_root_.Fact.out : l.Prime).ne_zero)
    (fun h hh => by show (_root_.LocalLiftingRing.OE E).subtype (MvPowerSeries.constantCoeff (χ h)) = 0; rw [hχ0 h hh, map_zero, map_zero])
  have key : ∀ (h : ∀ n, b.𝔇.H n) (c : ℕ → _root_.PolarisedDeformation.PS E 0), (∀ n k, k ≤ b.𝔇.κ n → h n • Θ n k y = b.𝔇.s n (c n) • Θ n k y) →
      Tendsto (fun n => ((MvPowerSeries.constantCoeff (c n) : _root_.LocalLiftingRing.OE E) : _root_.AutomorphyLiftingStatement.Ql l)) (b.U : Filter ℕ) (nhds (z (algebraMap _ (b.𝔇.Tr l) h))) :=
    fun h c hc => by rw [hz]; exact htend (χ h) c _ (hχ h c hc)
  refine ⟨z, fun o => ?_, hs, fun t => ?_, fun i => ?_⟩
  · have := key (fun n => b.𝔇.s n (_root_.MvPowerSeries.C o)) (fun _ => _root_.MvPowerSeries.C o) fun _ _ _ => _root_.rfl
    have h2 := tendsto_nhds_unique this tendsto_const_nhds
    rw [MvPowerSeries.constantCoeff_C] at h2
    exact h2
  · have := key (fun n => b.𝔇.ut n t) (fun _ => cU t) fun n k hk => eU n t k hk
    exact (tendsto_nhds_unique this tendsto_const_nhds).trans (hU2 t)
  · have := key (fun n => tOp b n (i n)) (fun n => cT _ (hix n (i n))) fun n k hk => eT n (i n) k hk
    simp only [hT2] at this
    exact this
end NonPolarizableAndCovers.X.P
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.X.P
namespace EigenEquationExpansion
variable {Λ T' H HC : Type} [CommRing Λ] [IsDomain Λ] [Algebra Λ ℂ] [CommRing T'] [Algebra ℂ T']
  [AddCommGroup H] [Module Λ H] [AddCommGroup HC] [Module T' HC]

theorem baseChange_torsion_eq_zero (β : H →+ HC) (hbc : IsBC Λ T' β) (hinj : Function.Injective (algebraMap Λ ℂ)) (y : H)
    (hy : y ∈ Submodule.torsion Λ H) : β y = 0 := by
  obtain ⟨a, hay⟩ := (Submodule.mem_torsion_iff y).1 hy
  have hay' : (a : Λ) • y = 0 := hay
  have h0 : algebraMap ℂ T' (algebraMap Λ ℂ a) • β y = 0 := by rw [← hbc.1, hay', map_zero]
  have hne : algebraMap Λ ℂ a ≠ 0 := fun h => nonZeroDivisors.coe_ne_zero a (hinj (by rw [h, map_zero]))
  calc β y = algebraMap ℂ T' ((algebraMap Λ ℂ a)⁻¹ * algebraMap Λ ℂ a) • β y := by
        rw [inv_mul_cancel₀ hne, map_one, one_smul]
    _ = 0 := by rw [map_mul, mul_smul, h0, smul_zero]

theorem expand (β : H →+ HC) (hbc : IsBC Λ T' β) (hinj : Function.Injective (algebraMap Λ ℂ)) {n : ℕ}
    (b : Module.Basis (Fin n) Λ (H ⧸ Submodule.torsion Λ H)) (h : Fin n → H)
    (hh : ∀ j, (Submodule.torsion Λ H).mkQ (h j) = b j) (y : H) :
    β y = ∑ j, algebraMap ℂ T' (algebraMap Λ ℂ (b.repr ((Submodule.torsion Λ H).mkQ y) j)) • β (h j) := by
  set r := b.repr ((Submodule.torsion Λ H).mkQ y)
  have hq : (Submodule.torsion Λ H).mkQ (y - ∑ j, r j • h j) = 0 := by
    simp only [map_sub, map_sum, map_smul, hh]
    rw [b.sum_repr, sub_self]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
  have := baseChange_torsion_eq_zero β hbc hinj _ hq
  rw [map_sub, sub_eq_zero, map_sum] at this
  rw [this]
  exact Finset.sum_congr rfl fun j _ => hbc.1 _ _

theorem indep (β : H →+ HC) (hbc : IsBC Λ T' β) {n : ℕ}
    (b : Module.Basis (Fin n) Λ (H ⧸ Submodule.torsion Λ H)) (h : Fin n → H)
    (hh : ∀ j, (Submodule.torsion Λ H).mkQ (h j) = b j) (a : Fin n → ℂ)
    (ha : ∑ j, algebraMap ℂ T' (a j) • β (h j) = 0) : a = 0 := by
  obtain ⟨m', A, d, hA, hr⟩ := hbc.2.2 n a h ha
  have hA0 : ∀ j r, A j r = 0 := by
    intro j r
    have := congrArg (Submodule.torsion Λ H).mkQ (hr r)
    simp only [map_sum, map_smul, hh, map_zero] at this
    exact Fintype.linearIndependent_iff.1 b.linearIndependent (fun j => A j r) this j
  funext j
  rw [hA j]
  simp [hA0]

theorem comb (β : H →+ HC) (hbc : IsBC Λ T' β) {n : ℕ}
    (b : Module.Basis (Fin n) Λ (H ⧸ Submodule.torsion Λ H)) (h : Fin n → H)
    (hh : ∀ j, (Submodule.torsion Λ H).mkQ (h j) = b j) (p q : Fin n → ℂ)
    (he : ∑ j, algebraMap ℂ T' (p j) • β (h j) = ∑ j, algebraMap ℂ T' (q j) • β (h j)) : p = q := by
  have := indep β hbc b h hh (p - q) (by
    simp only [Pi.sub_apply, map_sub, sub_smul, Finset.sum_sub_distrib, he, sub_self])
  exact sub_eq_zero.1 this

theorem span (β : H →+ HC) (hbc : IsBC Λ T' β) (hinj : Function.Injective (algebraMap Λ ℂ)) {n : ℕ}
    (b : Module.Basis (Fin n) Λ (H ⧸ Submodule.torsion Λ H)) (h : Fin n → H)
    (hh : ∀ j, (Submodule.torsion Λ H).mkQ (h j) = b j) (v : HC) :
    ∃ a : Fin n → ℂ, v = ∑ j, algebraMap ℂ T' (a j) • β (h j) := by
  obtain ⟨m, c, x, hv⟩ := hbc.2.1 v
  refine ⟨fun j => ∑ i, c i * algebraMap Λ ℂ (b.repr ((Submodule.torsion Λ H).mkQ (x i)) j), ?_⟩
  rw [hv]
  calc _ = ∑ i, ∑ j, algebraMap ℂ T' (c i * algebraMap Λ ℂ (b.repr ((Submodule.torsion Λ H).mkQ (x i)) j)) •
        β (h j) := Finset.sum_congr rfl fun i _ => by
          rw [expand β hbc hinj b h hh (x i), Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, ← map_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by rw [map_sum, Finset.sum_smul]

theorem eigEq (β : H →+ HC) (hbc : IsBC Λ T' β) (hinj : Function.Injective (algebraMap Λ ℂ)) {n : ℕ}
    (b : Module.Basis (Fin n) Λ (H ⧸ Submodule.torsion Λ H)) (h : Fin n → H)
    (hh : ∀ j, (Submodule.torsion Λ H).mkQ (h j) = b j) {I : Type} (φ : I → H →ₗ[Λ] H) (t : I → T')
    (ν c : I → ℂ) (hν : ∀ i, ν i ≠ 0) (hφ : ∀ i y, algebraMap ℂ T' (ν i) • β (φ i y) = t i • β y)
    (a : Fin n → ℂ) (x : HC) (hxa : x = ∑ j, algebraMap ℂ T' (a j) • β (h j))
    (hx : ∀ i, t i • x = algebraMap ℂ T' (ν i * c i) • x) :
    ∀ i k, ∑ j, algebraMap Λ ℂ (b.repr ((Submodule.torsion Λ H).mkQ (φ i (h j))) k) * a j = c i * a k := by
  intro i
  have hl : t i • x = ∑ k, algebraMap ℂ T' (ν i * ∑ j,
      algebraMap Λ ℂ (b.repr ((Submodule.torsion Λ H).mkQ (φ i (h j))) k) * a j) • β (h k) := by
    rw [hxa, Finset.smul_sum]
    calc _ = ∑ j, ∑ k, algebraMap ℂ T' (ν i *
          (algebraMap Λ ℂ (b.repr ((Submodule.torsion Λ H).mkQ (φ i (h j))) k) * a j)) • β (h k) :=
          Finset.sum_congr rfl fun j _ => by
            rw [smul_comm, ← hφ, expand β hbc hinj b h hh (φ i (h j)), Finset.smul_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [smul_smul, smul_smul, ← map_mul, ← map_mul]
            exact congrArg (· • β (h k)) (congrArg (algebraMap ℂ T') (by ring))
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum, map_sum, Finset.sum_smul]
  have hr : algebraMap ℂ T' (ν i * c i) • x = ∑ k, algebraMap ℂ T' (ν i * c i * a k) • β (h k) := by
    rw [hxa, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, ← map_mul]
  have := comb β hbc b h hh _ _ (hl.symm.trans ((hx i).trans hr))
  intro k
  have hk := congrFun this k
  apply mul_left_cancel₀ (hν i)
  rw [hk, mul_assoc]

end EigenEquationExpansion
end NonPolarizableAndCovers.X.P
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.X.P

theorem algE_holds : IntegralEigenvectorOfComplex := by
  intro Λ T' H HC I _ _ _ _ _ _ _ _ _ _ β φ t ν c x hinj hfin hbc hν hφ hx0 hx hc
  classical
  let q := (Submodule.torsion Λ H).mkQ
  let b := Module.finBasis Λ (H ⧸ Submodule.torsion Λ H)
  choose h hh using fun j => Submodule.mkQ_surjective (Submodule.torsion Λ H) (b j)
  obtain ⟨a, hxa⟩ := EigenEquationExpansion.span β hbc hinj b h hh x
  obtain ⟨j0, hj0⟩ : ∃ j0, a j0 ≠ 0 := by
    by_contra hne
    push Not at hne
    apply hx0
    rw [hxa]
    simp [hne]
  have heq := EigenEquationExpansion.eigEq β hbc hinj b h hh φ t ν c hν hφ a x hxa hx
  obtain ⟨w, j1, θ, hw1, hθ, hw⟩ := IntegralEigenvectorSolutions.eigSol hinj (fun i k j => b.repr (q (φ i (h j))) k) c a j0 hj0 hc heq
  let y0 := ∑ j, w j • h j
  have hrep : ∀ k, b.repr (q y0) k = w k := by
    intro k
    simp [y0, q, map_sum, hh, Finsupp.single_apply]
  have hy0 : ∀ i, φ i y0 - θ i • y0 ∈ Submodule.torsion Λ H := by
    intro i
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    change q (φ i y0 - θ i • y0) = 0
    rw [map_sub, sub_eq_zero]
    apply b.repr.injective
    ext k
    rw [map_smul, map_smul, Finsupp.smul_apply, hrep k, smul_eq_mul, ← hw i k]
    simp [y0, q, map_sum]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have : Module.Finite Λ (Submodule.torsion Λ H) := inferInstance
  obtain ⟨r, hr1, hr2⟩ := Submodule.annihilator_top_inter_nonZeroDivisors
    (Submodule.torsion_isTorsion (R := Λ) (M := H))
  have hkill : ∀ τ ∈ Submodule.torsion Λ H, r • τ = 0 := fun τ hτ =>
    congrArg Subtype.val ((Submodule.mem_annihilator.1 hr1) ⟨τ, hτ⟩ Submodule.mem_top)
  have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr2
  obtain ⟨e, he⟩ := IntegralEigenvectorSolutions.valLem r hr0
  let f : H →ₗ[Λ] Λ := b.coord j1 ∘ₗ q
  have hfy : f (r • y0) = r := by
    simp only [f, LinearMap.comp_apply, map_smul, Module.Basis.coord_apply, hrep, hw1, smul_eq_mul, mul_one]
  refine ⟨r • y0, θ, e, hθ, fun i => ?_, fun p o k y' hp hy' => he p o k (f y') hp ?_⟩
  · have := hkill _ (hy0 i)
    rw [smul_sub, sub_eq_zero] at this
    rw [map_smul, this, smul_comm]
  · have := congrArg f hy'
    rwa [map_smul f o (r • y0), hfy, map_smul f (p ^ k) y', smul_eq_mul, smul_eq_mul] at this

end NonPolarizableAndCovers.X.P
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level Induces)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace ComplexInducedScalars
section gen
variable {T' Γ G V : Type} [CommRing T'] [Algebra ℂ T'] [Group Γ] [Group G] [AddCommGroup V] [Module ℂ V]
theorem algebraMap_smul_val₂ {K : Subgroup G} (a : (Level.triv ℂ K).Act T') (c : ℂ) (F : ArithmeticGroupCohomology.Fn a V) (g : G) :
    (algebraMap ℂ T' c • F).val g = c • F.val g := by
  have hF : F.val ∈ (Level.triv ℂ K).sub V := (show (Level.triv ℂ K).sub V from F).2
  rw [ArithmeticGroupCohomology.Fn.smul_val, ArithmeticGroupCohomology.Level.Act.congr V (a.alg c) hF]
  show ArithmeticGroupCohomology.transl V (algebraMap ℂ (MonoidAlgebra ℂ G) c) F.val g = _
  rw [MonoidAlgebra.coe_algebraMap, Function.comp_apply, ArithmeticGroupCohomology.transl_single, mul_one, Algebra.algebraMap_self, RingHom.id_apply]
theorem sInv (s : G →* Module.End ℂ V) (g : G) (v : V) : s g⁻¹ (s g v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
theorem sInv' (s : G →* Module.End ℂ V) (g : G) (v : V) : s g (s g⁻¹ v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
def untwistEval (s : G →* Module.End ℂ V) {K : Subgroup G} (a : (Level.triv ℂ K).Act T') : ArithmeticGroupCohomology.Fn a V →+ (G → V) where
  toFun F g := s g⁻¹ (F.val g)
  map_zero' := funext fun g => map_zero (s g⁻¹)
  map_add' F F' := funext fun g => map_add (s g⁻¹) (F.val g) (F'.val g)
theorem untwistEval_apply (s : G →* Module.End ℂ V) {K : Subgroup G} (a : (Level.triv ℂ K).Act T') (F : ArithmeticGroupCohomology.Fn a V) (g : G) :
    untwistEval s a F g = s g⁻¹ (F.val g) := rfl
theorem indM_untwistEval (ι : Γ →* G) (K : Subgroup G) (a : (Level.triv ℂ K).Act T') (σ : Representation ℂ Γ V)
    (s : G →* Module.End ℂ V) (hσ : ∀ γ, σ γ = s (ι γ)) : AutomorphicCohomology.IsInducedFunctionModule ι K (s.comp K.subtype) (AutomorphicCohomology.coefficientModule a σ ι) (untwistEval s a) where
  inj F F' h := ArithmeticGroupCohomology.Fn.ext fun g => by
    have h1 : s g⁻¹ (F.val g) = s g⁻¹ (F'.val g) := congrFun h g
    have h2 := congrArg (s g) h1
    rwa [sInv', sInv'] at h2
  rng f := by
    constructor
    · rintro ⟨(F : ArithmeticGroupCohomology.Fn a V), rfl⟩ k g
      have hF : F.val ∈ (Level.triv ℂ K).sub V := (show (Level.triv ℂ K).sub V from F).2
      show s (g * k)⁻¹ (F.val (g * k)) = s ((k⁻¹ : K) : G) (s g⁻¹ (F.val g))
      rw [(AutomorphicCohomology.TrivialLevelCharacterTwist.memTriv K F.val).1 hF k k.2 g, ← Module.End.mul_apply, ← map_mul, mul_inv_rev, InvMemClass.coe_inv]
    · intro h
      have hm : (fun g => s g (f g)) ∈ (Level.triv ℂ K).sub V := (AutomorphicCohomology.TrivialLevelCharacterTwist.memTriv K _).2 fun k hk g => by
        show s (g * k) (f (g * k)) = s g (f g)
        rw [h ⟨k, hk⟩ g]
        show s (g * k) (s ((⟨k, hk⟩⁻¹ : K) : G) (f g)) = s g (f g)
        rw [InvMemClass.coe_inv, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_right]
      exact ⟨(⟨_, hm⟩ : (Level.triv ℂ K).sub V), funext fun g => sInv s g (f g)⟩
  act γ x g := by
    show s g⁻¹ (σ γ (x.val ((ι γ)⁻¹ * g))) = s ((ι γ)⁻¹ * g)⁻¹ (x.val ((ι γ)⁻¹ * g))
    rw [hσ, ← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_inv]
  sca c x := funext fun g => by
    show s g⁻¹ ((algebraMap ℂ T' c • x).val g) = c • s g⁻¹ (x.val g)
    rw [algebraMap_smul_val₂ a c x g, map_smul]
end gen
theorem ind_smul {T Γ : Type} [CommRing T] [Group Γ] (M : Rep T Γ) (t : T) (n : ℕ) :
    Induces (MonoidHom.id Γ) M M (DistribSMul.toAddMonoidHom M.V t) n
      (DistribSMul.toAddMonoidHom (groupCohomology M n) t) := by
  intro z
  refine ⟨t • z, fun γ => ?_, ?_⟩
  · rw [map_smul]; rfl
  · exact (map_smul (groupCohomology.π M n).hom t z).symm
end ComplexInducedScalars
end NonPolarizableAndCovers
end
end
