import Gln.Functoriality.SmallRank.Schemes.ProjectiveSpace.StandardCharts
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.AffineSpaceOverLine
import Gln.Reciprocity.RegularWeight.EtaleCohomology.NearbyCycles.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceFormula
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.ProEtaleField
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.UniversalHomeomorphism
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace NearbyCycles
namespace ProjectiveSpaceSmoothCharts

theorem qcqs_projectiveSpace (R : Type) [CommRing R] (N : ℕ) : IsQuasiCompactSeparated (PP R N) where
  qc := QuasiCompact.compactSpace_of_compactSpace (ProjSpace.π R N)
  sep := ⟨by rw [← terminal.comp_from (ProjSpace.π R N)]; infer_instance⟩

theorem smoothOfRelativeDimension_projSpace (R : Type) [CommRing R] (N : ℕ) : SmoothOfRelativeDimension N (ProjSpace.π R N) := by
  choose u h1 h2 h3 using EtaleDuality.AffineSpaceCharts.exists_chart_iso R N
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension N) := HasRingHomProperty.instIsZariskiLocalAtSource
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension N))
  refine IsZariskiLocalAtSource.of_openCover (Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) _ _ u (fun x => by
    obtain ⟨i, hi⟩ := EtaleDuality.AffineSpaceCharts.exists_chart_mem R N x
    rw [← h3 i] at hi
    obtain ⟨y, hy⟩ := hi
    exact ⟨i, y, hy⟩) h1) fun i => ?_
  exact (h2 i).symm ▸ (isAff_spec R (Fin N)).smooth

theorem chart_of_isAff (R : Type) [CommRing R] (N : ℕ) ⦃A : SmallScheme₂⦄ (f : A ⟶ Sp R) (t : Fin N → Γ(A, ⊤))
    (h : IsAff f t) : ∃ j : A ⟶ PP R N, IsOpenImmersion j ∧ j ≫ ProjSpace.π R N = f := by
  obtain ⟨u, hu1, hu2, -⟩ := EtaleDuality.AffineSpaceCharts.exists_chart_iso R N 0
  obtain ⟨e, he, -⟩ := h.uniq_g1 (isAff_spec R (Fin N))
  refine ⟨e.hom ≫ u, inferInstance, ?_⟩
  rw [Category.assoc, hu2, he]

def polynomialToCoordinate (R : Type) [CommRing R] (N : ℕ) (j : Fin N) : Polynomial R →+* MvPolynomial (Fin N) R :=
  (Polynomial.aeval (R := R) (MvPolynomial.X j : MvPolynomial (Fin N) R)).toRingHom

theorem isAffineSpace_spec_polynomialToCoordinate (R : Type) [CommRing R] (N : ℕ) (j : Fin N) :
    ∃ t : Fin (N - 1) → Γ(Sp (MvPolynomial (Fin N) R), ⊤), IsAff (specMapOfRingHom₂ (polynomialToCoordinate R N j)) t := by
  have h0 : IsAff (specMapOfRingHom₂ (algebraMap R (Polynomial R))) fun _ : Unit =>
      (Scheme.ΓSpecIso (.of (Polynomial R))).inv Polynomial.X := isA1_spec R
  have h1 := isAff_spec (Polynomial R) (Fin (N - 1))
  have h2 := EtaleDuality.AffineSpaceCharts.isAff_sum h0 h1
  obtain ⟨ε, hε⟩ := EtaleDuality.AffineSpaceCharts.exists_equiv_inr N j
  have h3 := EtaleDuality.AffineSpaceCharts.isAff_reindex h2 ε
  have h4 := isAff_spec R (Fin N)
  obtain ⟨e, he1, he2⟩ := h4.uniq_g1 h3
  have key : specMapOfRingHom₂ (polynomialToCoordinate R N j) = e.hom ≫ specMapOfRingHom₂ (algebraMap (Polynomial R) (MvPolynomial (Fin (N - 1)) (Polynomial R))) := by
    apply h0.ext_g1
    · rw [Category.assoc, he1, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      simp [polynomialToCoordinate]
    · intro _
      rw [fn_comp_g1]
      have := he2 j
      simp only [Function.comp_apply, hε, Sum.elim_inr] at this
      rw [this, fn_specMap_g2]
      simp [polynomialToCoordinate]
  rw [show specMapOfRingHom₂ (polynomialToCoordinate R N j) = _ from key] ; exact ⟨_, IsAff.of_iso_g2 h1 e.hom⟩

end ProjectiveSpaceSmoothCharts
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace ProjectiveChartCoordinateFibre

theorem specMap_comp₈ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    specMapOfRingHom₂ (g.comp f) = specMapOfRingHom₂ g ≫ specMapOfRingHom₂ f := by
  rw [← Spec.map_comp]; rfl

def chartU (O : Type) [CommRing O] (N : ℕ) (i : Fin (N + 1)) : Sp (MvPolynomial (Fin N) O) ⟶ PP O N :=
  Classical.choose (EtaleDuality.AffineSpaceCharts.exists_chart_iso O N i)

instance chartU_open (O : Type) [CommRing O] (N : ℕ) (i : Fin (N + 1)) : IsOpenImmersion (chartU O N i) :=
  (Classical.choose_spec (EtaleDuality.AffineSpaceCharts.exists_chart_iso O N i)).1

theorem chartU_pi (O : Type) [CommRing O] (N : ℕ) (i : Fin (N + 1)) :
    chartU O N i ≫ ProjSpace.π O N = specMapOfRingHom₂ (algebraMap O (MvPolynomial (Fin N) O)) :=
  (Classical.choose_spec (EtaleDuality.AffineSpaceCharts.exists_chart_iso O N i)).2.1

section
variable {O R O' : Type} [CommRing O] [CommRing R] [CommRing O'] (s : Polynomial O →+* R) (n : R →+* O') (N : ℕ)
  (j : Fin N)

abbrev ChartBaseChange₃ : SmallScheme₂ := pullback (specMapOfRingHom₂ s) (specMapOfRingHom₂ (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j))
abbrev chartToBase : ChartBaseChange₃ s N j ⟶ Sp R := pullback.fst _ _
abbrev bb : ChartBaseChange₃ s N j ⟶ Sp (MvPolynomial (Fin N) O) := pullback.snd _ _
abbrev Ab : SmallScheme₂ := pullback (chartToBase s N j) (specMapOfRingHom₂ n)
abbrev nub : Ab s n N j ⟶ ChartBaseChange₃ s N j := pullback.fst _ _
abbrev fb : Ab s n N j ⟶ Sp O' := pullback.snd _ _

theorem isAff_W : ∃ t : Fin (N - 1) → Γ(ChartBaseChange₃ s N j, ⊤), IsAff (chartToBase s N j) t := by
  obtain ⟨t, ht⟩ := ProjectiveSpaceSmoothCharts.isAffineSpace_spec_polynomialToCoordinate O N j
  exact ⟨_, ht.bc (IsPullback.of_hasPullback (specMapOfRingHom₂ s) (specMapOfRingHom₂ (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j))).flip⟩

def tb : Fin (N - 1) → Γ(Ab s n N j, ⊤) := fun k => fn (nub s n N j) (Classical.choose (isAff_W s N j) k)

theorem isAff_A : IsAff (fb s n N j) (tb s n N j) :=
  (Classical.choose_spec (isAff_W s N j)).bc (IsPullback.of_hasPullback (chartToBase s N j) (specMapOfRingHom₂ n))

theorem baseChange_comp_chart_comp_proj (i : Fin (N + 1)) : nub s n N j ≫ bb s N j ≫ chartU O N i ≫ ProjSpace.π O N =
    fb s n N j ≫ specMapOfRingHom₂ (n.comp (s.comp Polynomial.C)) := by
  have e1 : algebraMap O (MvPolynomial (Fin N) O) = (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j).comp Polynomial.C := by
    ext a; simp [ProjectiveSpaceSmoothCharts.polynomialToCoordinate]
  rw [chartU_pi, e1, specMap_comp₈, ← pullback.condition_assoc, pullback.condition_assoc, specMap_comp₈, specMap_comp₈]

variable [IsLocalRing O'] (K' : Type) [Field K'] [Algebra O' K']

def baseChangedChartFibres : Fib O' K' (fb s n N j) where
  G := pullback (fb s n N j) (specMapOfRingHom₂ (algebraMap O' K'))
  g := pullback.fst _ _
  fG := pullback.snd _ _
  sqG := IsPullback.of_hasPullback _ _
  S := pullback (fb s n N j) (specMapOfRingHom₂ (residue O'))
  i := pullback.fst _ _
  fS := pullback.snd _ _
  sqS := IsPullback.of_hasPullback _ _

end
end ProjectiveChartCoordinateFibre
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace AffineFibreDatumConstruction
open ProjectiveChartCoordinateFibre

section
variable {O K : Type} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] {R O' K' : Type} [CommRing R] [CommRing O']
  [IsLocalRing O'] [Field K'] [Algebra O' K'] (s : Polynomial O →+* R) (n : R →+* O') (N : ℕ) (i : Fin (N + 1))
  (j : Fin N) (Φ : Fib O K (ProjSpace.π O N))

abbrev ChartGenericFibre : SmallScheme₂ := pullback (bb s N j ≫ chartU O N i) Φ.g
abbrev gb : ChartGenericFibre s N i j Φ ⟶ ChartBaseChange₃ s N j := pullback.fst _ _
abbrev hb : ChartGenericFibre s N i j Φ ⟶ Φ.G := pullback.snd _ _

theorem hG_eq (κ : K →+* K') (hκ : κ.comp (algebraMap O K) = (algebraMap O' K').comp (n.comp (s.comp Polynomial.C))) :
    ((baseChangedChartFibres s n N j K').g ≫ nub s n N j ≫ bb s N j ≫ chartU O N i) ≫ ProjSpace.π O N =
      ((baseChangedChartFibres s n N j K').fG ≫ specMapOfRingHom₂ κ) ≫ specMapOfRingHom₂ (algebraMap O K) := by
  simp only [Category.assoc]
  rw [baseChange_comp_chart_comp_proj, ← specMap_comp₈, hκ]
  simp only [specMap_comp₈]
  exact (baseChangedChartFibres s n N j K').sqG.w_assoc _

def hG (κ : K →+* K') (hκ : κ.comp (algebraMap O K) = (algebraMap O' K').comp (n.comp (s.comp Polynomial.C))) :
    (baseChangedChartFibres s n N j K').G ⟶ Φ.G :=
  Φ.sqG.lift _ _ (hG_eq s n N i j κ hκ)

def nuG (κ : K →+* K') (hκ : κ.comp (algebraMap O K) = (algebraMap O' K').comp (n.comp (s.comp Polynomial.C))) :
    (baseChangedChartFibres s n N j K').G ⟶ ChartGenericFibre s N i j Φ :=
  pullback.lift ((baseChangedChartFibres s n N j K').g ≫ nub s n N j) (hG s n N i j Φ κ hκ) (by
    simp only [hG, Category.assoc, IsPullback.lift_fst])

theorem genericFibreMap_comm (κ : K →+* K') (hκ : κ.comp (algebraMap O K) = (algebraMap O' K').comp (n.comp (s.comp Polynomial.C))) :
    nuG s n N i j Φ κ hκ ≫ gb s N i j Φ = (baseChangedChartFibres s n N j K').g ≫ nub s n N j :=
  pullback.lift_fst _ _ _

theorem genericFibreMap_comp_eq (κ : K →+* K') (hκ : κ.comp (algebraMap O K) = (algebraMap O' K').comp (n.comp (s.comp Polynomial.C))) :
    nuG s n N i j Φ κ hκ ≫ hb s N i j Φ = hG s n N i j Φ κ hκ :=
  pullback.lift_snd _ _ _

theorem gam_eq (ϰ : ResidueField O →+* ResidueField O')
    (hϰ : ϰ.comp (residue O) = (residue O').comp (n.comp (s.comp Polynomial.C))) :
    ((baseChangedChartFibres s n N j K').i ≫ nub s n N j ≫ bb s N j ≫ chartU O N i) ≫ ProjSpace.π O N =
      ((baseChangedChartFibres s n N j K').fS ≫ specMapOfRingHom₂ ϰ) ≫ specMapOfRingHom₂ (residue O) := by
  simp only [Category.assoc]
  rw [baseChange_comp_chart_comp_proj, ← specMap_comp₈, hϰ]
  simp only [specMap_comp₈]
  exact (baseChangedChartFibres s n N j K').sqS.w_assoc _

def gam (ϰ : ResidueField O →+* ResidueField O')
    (hϰ : ϰ.comp (residue O) = (residue O').comp (n.comp (s.comp Polynomial.C))) :
    (baseChangedChartFibres s n N j K').S ⟶ Φ.S :=
  Φ.sqS.lift _ _ (gam_eq s n N i j ϰ hϰ)

theorem gam_w (ϰ : ResidueField O →+* ResidueField O')
    (hϰ : ϰ.comp (residue O) = (residue O').comp (n.comp (s.comp Polynomial.C))) :
    gam (K' := K') s n N i j Φ ϰ hϰ ≫ Φ.i = (baseChangedChartFibres s n N j K').i ≫ nub s n N j ≫ bb s N j ≫ chartU O N i :=
  Φ.sqS.lift_fst _ _ _

theorem isAffine_chartGenericFibre : IsAffine (ChartGenericFibre s N i j Φ) := by
  have h1 : IsAffineHom Φ.g :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) Φ.sqG.flip inferInstance
  have h2 : IsAffineHom (gb s N i j Φ) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback (bb s N j ≫ chartU O N i) Φ.g).flip h1
  exact isAffine_of_isAffineHom (gb s N i j Φ)

theorem isAffine_baseChangedChart : IsAffine (ChartBaseChange₃ s N j) := by
  have h2 : IsAffineHom (bb s N j) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback (specMapOfRingHom₂ s) (specMapOfRingHom₂ (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j))) inferInstance
  exact isAffine_of_isAffineHom (bb s N j)

def fibreDatumOfTower (l : ℕ) (hpro : IsProEt (specMapOfRingHom₂ s)) (hn : n.IsIntegral) (κ : K →+* K')
    (hκ : κ.comp (algebraMap O K) = (algebraMap O' K').comp (n.comp (s.comp Polynomial.C)))
    (ϰ : ResidueField O →+* ResidueField O')
    (hϰ : ϰ.comp (residue O) = (residue O').comp (n.comp (s.comp Polynomial.C)))
    (tow : Tow l (nuG s n N i j Φ κ hκ)) (fG : Fac (nuG s n N i j Φ κ hκ ≫ hb s N i j Φ))
    (fS : Fac (gam (K' := K') s n N i j Φ ϰ hϰ))
    (uni : ∀ (y : GPt (baseChangedChartFibres s n N j K').S) (z : Sp y.Ω ⟶ Ab s n N j),
      z ≫ nub s n N j = y.x ≫ (baseChangedChartFibres s n N j K').i ≫ nub s n N j → z = y.x ≫ (baseChangedChartFibres s n N j K').i) :
    GaussPointFibre l N O' K' Φ :=
  haveI : IsIntegralHom (specMapOfRingHom₂ n) := IsIntegralHom.SpecMap_iff.2 hn
  haveI := isAffine_baseChangedChart s N j
  haveI := isAffine_chartGenericFibre s N i j Φ
  { A := Ab s n N j, f' := fb s n N j, t' := tb s n N j, aff := isAff_A s n N j, Φ' := baseChangedChartFibres s n N j K',
    W := ChartBaseChange₃ s N j, V := Sp (MvPolynomial (Fin N) O), ν := nub s n N j, b := bb s N j,
    pro := IsProEt.bc hpro (IsPullback.of_hasPullback (specMapOfRingHom₂ s) (specMapOfRingHom₂ (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j))),
    c := chartU O N i, G := ChartGenericFibre s N i j Φ, g := gb s N i j Φ, h := hb s N i j Φ,
    sq := IsPullback.of_hasPullback _ _, νG := nuG s n N i j Φ κ hκ, w := genericFibreMap_comm s n N i j Φ κ hκ,
    tow := tow, facG := fG, γ := gam (K' := K') s n N i j Φ ϰ hϰ, wγ := gam_w (K' := K') s n N i j Φ ϰ hϰ, facS := fS, uni := uni }

end
end AffineFibreDatumConstruction
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GaussPointExistence

theorem rho_map {O k : Type} [CommRing O] [CommRing k] (f : O →+* k) (N : ℕ) (j : Fin N) :
    (ProjectiveSpaceSmoothCharts.polynomialToCoordinate k N j).comp (Polynomial.mapRingHom f) = (MvPolynomial.map f).comp (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j) := by
  ext a
  · simp [ProjectiveSpaceSmoothCharts.polynomialToCoordinate]
  · simp [ProjectiveSpaceSmoothCharts.polynomialToCoordinate]

theorem exists_gauss (O : Type) [CommRing O] [IsLocalRing O] (N : ℕ) (P : Ideal (MvPolynomial (Fin N) O)) [P.IsPrime]
    (hP : Ideal.comap (algebraMap O _) P = maximalIdeal O) (hm : ¬ P.IsMaximal) :
    ∃ j, Ideal.comap (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j) P = (maximalIdeal O).map Polynomial.C := by
  let φ : MvPolynomial (Fin N) O →+* MvPolynomial (Fin N) (ResidueField O) := MvPolynomial.map (residue O)
  have hφ : Function.Surjective φ := MvPolynomial.map_surjective _ residue_surjective
  have hker : RingHom.ker φ ≤ P := by
    rw [MvPolynomial.ker_map, ker_residue, Ideal.map_le_iff_le_comap]
    intro a ha
    show algebraMap O _ a ∈ P
    rw [← Ideal.mem_comap, hP]; exact ha
  let Q := P.map φ
  have hQ : Q.IsPrime := Ideal.map_isPrime_of_surjective hφ hker
  have hQc : Q.comap φ = P := Ideal.comap_map_of_surjective' φ hφ P ▸ (sup_eq_left.2 hker)
  by_contra hne
  simp only [not_exists] at hne
  apply hm
  have hQm : Q.IsMaximal := by
    refine EtaleDuality.AffineSpaceCharts.isMaximal_of_comap (ResidueField O) N Q fun j h => hne j ?_
    have e1 : Ideal.comap (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j) P = Ideal.comap (Polynomial.mapRingHom (residue O))
        (Ideal.comap (EtaleDuality.AffineSpaceCharts.rho (ResidueField O) N j) Q) := by
      rw [Ideal.comap_comap, show EtaleDuality.AffineSpaceCharts.rho (ResidueField O) N j = ProjectiveSpaceSmoothCharts.polynomialToCoordinate (ResidueField O) N j from rfl,
        rho_map, ← Ideal.comap_comap, hQc]
    rw [e1, h, ← RingHom.ker_eq_comap_bot, Polynomial.ker_mapRingHom, ker_residue]
  rw [← hQc]
  exact Ideal.comap_isMaximal_of_surjective φ hφ

end GaussPointExistence
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace FieldPointCover
open ProjectiveChartCoordinateFibre AffineFibreDatumConstruction

theorem asIdeal_field (k : Type) [Field k] (p : Sp k) : p.asIdeal = ⊥ := by
  have := p.2
  exact Ideal.eq_bot_of_prime _

theorem cover {O K : Type} [CommRing O] [IsLocalRing O] [Field K] [Algebra O K] {R O' K' : Type} [CommRing R]
    [IsLocalRing R] [CommRing O'] [IsLocalRing O'] [Field K'] [Algebra O' K'] (s : Polynomial O →+* R) (n : R →+* O')
    (hmax : (maximalIdeal R).comap s = (maximalIdeal O).map Polynomial.C)
    (hn' : (maximalIdeal O').comap n = maximalIdeal R) (N : ℕ) (Φ : Fib O K (ProjSpace.π O N))
    (ϰ : ResidueField O →+* ResidueField O')
    (hϰ : ϰ.comp (residue O) = (residue O').comp (n.comp (s.comp Polynomial.C)))
    (x : Φ.S) (hx : ¬ IsClosed ({x} : Set Φ.S)) :
    ∃ (i : Fin (N + 1)) (j : Fin N), x ∈ Set.range (gam (K' := K') s n N i j Φ ϰ hϰ) := by
  have hci : IsClosedImmersion Φ.i :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion) Φ.sqS.flip
      (IsClosedImmersion.spec_of_surjective _ residue_surjective)
  have hinj : Function.Injective Φ.i.base := Φ.i.isClosedEmbedding.injective
  obtain ⟨i, hi⟩ := EtaleDuality.AffineSpaceCharts.exists_chart_mem O N (Φ.i.base x)
  rw [← (Classical.choose_spec (EtaleDuality.AffineSpaceCharts.exists_chart_iso O N i)).2.2] at hi
  change Φ.i.base x ∈ Set.range (chartU O N i).base at hi
  obtain ⟨z, hz⟩ := hi
  have hP : Ideal.comap (algebraMap O (MvPolynomial (Fin N) O)) z.asIdeal = maximalIdeal O := by
    have e1 : (specMapOfRingHom₂ (algebraMap O (MvPolynomial (Fin N) O))).base z = (specMapOfRingHom₂ (residue O)).base (Φ.fS.base x) := by
      rw [← chartU_pi O N i, Scheme.Hom.comp_apply, hz, ← Scheme.Hom.comp_apply, Φ.sqS.w, Scheme.Hom.comp_apply]
    have e2 := congrArg PrimeSpectrum.asIdeal e1
    refine e2.trans ?_
    show Ideal.comap (residue O) _ = _
    rw [asIdeal_field, ← RingHom.ker_eq_comap_bot, ker_residue]
  have hLFT : LocallyOfFiniteType Φ.fS := by
    have := ProjectiveSpaceSmoothCharts.smoothOfRelativeDimension_projSpace O N
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFiniteType) Φ.sqS inferInstance
  have hJ : JacobsonSpace Φ.S := LocallyOfFiniteType.jacobsonSpace Φ.fS
  have hm : ¬ z.asIdeal.IsMaximal := fun hm => hx (by
    have hc : IsClosed ({z} : Set (Sp (MvPolynomial (Fin N) O))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal z).2 hm
    have hl : IsLocallyClosed ((chartU O N i).base '' {z}) :=
      hc.isLocallyClosed.image (chartU O N i).isOpenEmbedding.isInducing
        (chartU O N i).isOpenEmbedding.isOpen_range.isLocallyClosed
    have he : ({x} : Set Φ.S) = Φ.i.base ⁻¹' ((chartU O N i).base '' {z}) := by
      ext w
      simp only [Set.mem_singleton_iff, Set.image_singleton, Set.mem_preimage, hz]
      exact ⟨fun h => h ▸ rfl, fun h => hinj h⟩
    apply isClosed_singleton_of_isLocallyClosed_singleton
    rw [he]
    exact hl.preimage Φ.i.base.hom.continuous)
  have hzp : z.asIdeal.IsPrime := z.2
  obtain ⟨j, hj⟩ := GaussPointExistence.exists_gauss O N z.asIdeal hP hm
  obtain ⟨w, hw1, hw2⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback (specMapOfRingHom₂ s) (specMapOfRingHom₂ (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j))) (closedPoint R) z (by
      apply PrimeSpectrum.ext
      show Ideal.comap s (maximalIdeal R) = Ideal.comap (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j) z.asIdeal
      rw [hmax, hj])
  obtain ⟨a, ha1, ha2⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback (chartToBase s N j) (specMapOfRingHom₂ n)) w (closedPoint O') (by
      rw [hw1]
      apply PrimeSpectrum.ext
      show maximalIdeal R = Ideal.comap n (maximalIdeal O')
      rw [hn'])
  obtain ⟨p, hp1, hp2⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback (fb s n N j) (specMapOfRingHom₂ (residue O'))) a (closedPoint (ResidueField O')) (by
      rw [ha2]
      apply PrimeSpectrum.ext
      show maximalIdeal O' = Ideal.comap (residue O') (maximalIdeal (ResidueField O'))
      rw [maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, ker_residue])
  refine ⟨i, j, p, hinj ?_⟩
  rw [← Scheme.Hom.comp_apply (gam (K' := K') s n N i j Φ ϰ hϰ) Φ.i p, gam_w, ← hz]
  show (chartU O N i).base ((bb s N j).base ((nub s n N j).base ((baseChangedChartFibres s n N j K').i.base p))) = _
  have : (baseChangedChartFibres s n N j K').i.base p = a := hp1
  rw [this, ha1, hw2]

end FieldPointCover
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GaussDatumBaseChange
open ProjectiveChartCoordinateFibre AffineFibreDatumConstruction

structure TraitExtensionData (l : ℕ) (O : Type) [CommRing O] [IsLocalRing O] where
  R : Type
  O' : Type
  K' : Type
  [cR : CommRing R]
  [isDomain₂ : IsDomain R]
  [sR : SH R]
  [cO : CommRing O']
  [fK : Field K']
  [chK : CharZero K']
  [aK : Algebra O' K']
  [tO : Trait O' K']
  s : Polynomial O →+* R
  n : R →+* O'
  L : Subfield K'
  pv : PreValuationRing O'
  nf : ¬ IsField O'
  pro : IsProEt (specMapOfRingHom₂ s)
  mx : (maximalIdeal R).comap s = (maximalIdeal O).map Polynomial.C
  sInj : Function.Injective s
  nInj : Function.Injective n
  nI : n.IsIntegral
  hL : ∀ a : O, a ≠ 0 → a ∈ maximalIdeal O → ∀ x : K', x ∈ L ↔ ∃ (r : R) (m : ℕ),
    x * algebraMap O' K' (n (s (Polynomial.C a))) ^ m = algebraMap O' K' (n r)
  mx' : (maximalIdeal O').comap n = maximalIdeal R
  alg : ∀ x : K', ∃ q : Polynomial (Polynomial O), q ≠ 0 ∧ q.eval₂ ((algebraMap O' K').comp (n.comp s)) x = 0
  aL : Algebra.IsAlgebraic L K'
  deg : ∀ M : IntermediateField L K', FiniteDimensional L M → ¬ l ∣ Module.finrank L M

attribute [instance] TraitExtensionData.cR TraitExtensionData.isDomain₂ TraitExtensionData.sR TraitExtensionData.cO TraitExtensionData.fK TraitExtensionData.chK TraitExtensionData.aK TraitExtensionData.tO

theorem nonempty_gaussDatum {l : ℕ} (h : GaussAlg l) (hl : l.Prime) (O K : Type) [CommRing O] [Field K] [CharZero K]
    [Algebra O K] [Trait O K] (hu : IsUnit (l : O)) (hv : PreValuationRing O) (hf : ¬ IsField O) :
    Nonempty (TraitExtensionData l O) := by
  obtain ⟨R, O', K', _, _, _, _, _, _, _, _, s, n, L, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    h hl O K hu hv hf
  exact ⟨{
    R := R
    O' := O'
    K' := K'
    s := s
    n := n
    L := L
    pv := h1
    nf := h2
    pro := h3
    mx := h4
    sInj := h5
    nInj := h6
    nI := h7
    hL := h8
    mx' := h9
    alg := h10
    aL := h11
    deg := h12 }⟩

section
variable {l : ℕ} {O : Type} [CommRing O] [IsLocalRing O] (d : TraitExtensionData l O)

abbrev eO : O →+* d.O' := d.n.comp (d.s.comp Polynomial.C)

instance isLocalHom_traitMap : IsLocalHom (eO d) where
  map_nonunit a ha := by
    by_contra hna
    have h1 : Polynomial.C a ∈ (maximalIdeal O).map Polynomial.C := Ideal.mem_map_of_mem _ hna
    rw [← d.mx] at h1
    have h2 : d.s (Polynomial.C a) ∈ (maximalIdeal d.O').comap d.n := by rw [d.mx']; exact h1
    exact h2 ha

def rk : ResidueField O →+* ResidueField d.O' := ResidueField.map (eO d)

theorem rk_comp : (rk d).comp (residue O) = (residue d.O').comp (eO d) := by
  ext a
  exact ResidueField.map_residue (eO d) a

theorem injective_algebraMap_comp_baseEmbedding : Function.Injective ((algebraMap d.O' d.K').comp (eO d)) := by
  have := Trait.fr (O := d.O') (K := d.K')
  exact (IsFractionRing.injective d.O' d.K').comp (d.nInj.comp (d.sInj.comp (Polynomial.C_injective)))

variable [IsDomain O] (K : Type) [Field K] [Algebra O K] [IsFractionRing O K]

def fk : K →+* d.K' := IsFractionRing.lift (injective_algebraMap_comp_baseEmbedding d)

theorem fractionFieldMap_algebraMap (a : O) : fk d K (algebraMap O K a) = algebraMap d.O' d.K' (eO d a) := by
  unfold fk
  exact IsFractionRing.lift_algebraMap (injective_algebraMap_comp_baseEmbedding d) a

theorem fk_comp_algebraMap : (fk d K).comp (algebraMap O K) = (algebraMap d.O' d.K').comp (eO d) :=
  RingHom.ext (fractionFieldMap_algebraMap d K)

end

variable (l : ℕ)

def ChartGenericFibreTower : Prop := ∀ (O K : Type) [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K], IsUnit (l : O) →
  PreValuationRing O → ¬ IsField O → ∀ (d : TraitExtensionData l O) (N : ℕ) (i : Fin (N + 1)) (j : Fin N) (Φ : Fib O K (ProjSpace.π O N))
  (κ : K →+* d.K') (hκ : κ.comp (algebraMap O K) = (algebraMap d.O' d.K').comp (d.n.comp (d.s.comp Polynomial.C))),
  Nonempty (Tow l (nuG d.s d.n N i j Φ κ hκ))

def GenericFibreFactorisation : Prop := ∀ (O K : Type) [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K], IsUnit (l : O) →
  PreValuationRing O → ¬ IsField O → ∀ (d : TraitExtensionData l O) (N : ℕ) (i : Fin (N + 1)) (j : Fin N) (Φ : Fib O K (ProjSpace.π O N))
  (κ : K →+* d.K') (hκ : κ.comp (algebraMap O K) = (algebraMap d.O' d.K').comp (d.n.comp (d.s.comp Polynomial.C))),
  Fac (nuG d.s d.n N i j Φ κ hκ ≫ hb d.s N i j Φ)

def SpecialFibreFactorisation : Prop := ∀ (O K : Type) [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K], IsUnit (l : O) →
  PreValuationRing O → ¬ IsField O → ∀ (d : TraitExtensionData l O) (N : ℕ) (i : Fin (N + 1)) (j : Fin N) (Φ : Fib O K (ProjSpace.π O N))
  (ϰ : ResidueField O →+* ResidueField d.O')
  (hϰ : ϰ.comp (residue O) = (residue d.O').comp (d.n.comp (d.s.comp Polynomial.C))),
  Fac (gam (K' := d.K') d.s d.n N i j Φ ϰ hϰ)

def UniqueGeometricPointLifting : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (d : TraitExtensionData l O) (N : ℕ) (j : Fin N)
  (y : GPt (baseChangedChartFibres d.s d.n N j d.K').S) (z : Sp y.Ω ⟶ Ab d.s d.n N j),
  z ≫ nub d.s d.n N j = y.x ≫ (baseChangedChartFibres d.s d.n N j d.K').i ≫ nub d.s d.n N j → z = y.x ≫ (baseChangedChartFibres d.s d.n N j d.K').i

theorem projectiveChartGeometry_of_tower_of_factorisation (hT : ChartGenericFibreTower l) (hG : GenericFibreFactorisation l) (hS : SpecialFibreFactorisation l) (hU : UniqueGeometricPointLifting l) (h : GaussAlg l) (hl : l.Prime) :
    ProjectiveChartGeometry l := by
  intro O K _ _ _ _ _ hu hv hf N
  have := Trait.fr (O := O) (K := K)
  have := Trait.dom (O := O) (K := K)
  obtain ⟨d⟩ := nonempty_gaussDatum h hl O K hu hv hf
  refine ⟨ProjectiveSpaceSmoothCharts.chart_of_isAff O N, ProjectiveSpaceSmoothCharts.smoothOfRelativeDimension_projSpace O N, ProjectiveSpaceSmoothCharts.qcqs_projectiveSpace O N, fun Φ => ?_⟩
  let σ : Fin (N + 1) × Fin N → GaussPointFibre l N d.O' d.K' Φ := fun p =>
    fibreDatumOfTower d.s d.n N p.1 p.2 Φ l d.pro d.nI (fk d K) (fk_comp_algebraMap d K) (rk d) (rk_comp d)
      (hT O K hu hv hf d N p.1 p.2 Φ (fk d K) (fk_comp_algebraMap d K)).some
      (hG O K hu hv hf d N p.1 p.2 Φ (fk d K) (fk_comp_algebraMap d K)) (hS O K hu hv hf d N p.1 p.2 Φ (rk d) (rk_comp d))
      (hU O d N p.2)
  refine ⟨d.O', d.K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Fin (N + 1) × Fin N, inferInstance, σ, ?_, d.pv, d.nf, ?_, ?_⟩
  · have := hu.map (eO d)
    simpa using this
  · rintro rfl
    infer_instance
  · intro x hx
    obtain ⟨i, j, hx⟩ := FieldPointCover.cover (K' := d.K') d.s d.n d.mx d.mx' N Φ (rk d) (rk_comp d) x hx
    exact ⟨(i, j), hx⟩

end GaussDatumBaseChange
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GenericFibreTowerSquare
open ProjectiveChartCoordinateFibre AffineFibreDatumConstruction GaussDatumBaseChange

section
variable {l : ℕ} {O : Type} [CommRing O] [IsLocalRing O] (d : TraitExtensionData l O)

def rL (a : O) (ha : a ∈ maximalIdeal O) (ha0 : a ≠ 0) : d.R →+* d.L :=
  ((algebraMap d.O' d.K').comp d.n).codRestrict d.L fun r => (d.hL a ha0 ha _).2 ⟨r, 0, by simp⟩

theorem coe_ringMapToSubfield (a : O) (ha : a ∈ maximalIdeal O) (ha0 : a ≠ 0) (r : d.R) :
    (rL d a ha ha0 r : d.K') = algebraMap d.O' d.K' (d.n r) := rfl

theorem ringMapToSubfield_injective (a : O) (ha : a ∈ maximalIdeal O) (ha0 : a ≠ 0) : Function.Injective (rL d a ha ha0) := by
  intro x y h
  have := Trait.fr (O := d.O') (K := d.K')
  have h2 := congrArg Subtype.val h
  rw [coe_ringMapToSubfield, coe_ringMapToSubfield] at h2
  exact d.nInj (IsFractionRing.injective d.O' d.K' h2)

def eL (a : O) (ha : a ∈ maximalIdeal O) (ha0 : a ≠ 0) : O →+* d.L := (rL d a ha ha0).comp (d.s.comp Polynomial.C)

theorem eL_injective (a : O) (ha : a ∈ maximalIdeal O) (ha0 : a ≠ 0) : Function.Injective (eL d a ha ha0) := by
  intro x y h
  have h2 := congrArg Subtype.val h
  exact injective_algebraMap_comp_baseEmbedding d h2

end

section
variable {l : ℕ} {O K : Type} [CommRing O] [Field K] [CharZero K] [Algebra O K] [Trait O K] (d : TraitExtensionData l O)
  (a : O) (ha : a ∈ maximalIdeal O) (ha0 : a ≠ 0)

def kL : K →+* d.L :=
  have := Trait.fr (O := O) (K := K)
  have := Trait.dom (O := O) (K := K)
  IsFractionRing.lift (eL_injective d a ha ha0)

theorem fieldMapToSubfield_algebraMap (x : O) : kL (K := K) d a ha ha0 (algebraMap O K x) = eL d a ha ha0 x := by
  have := Trait.fr (O := O) (K := K)
  have := Trait.dom (O := O) (K := K)
  exact IsFractionRing.lift_algebraMap (eL_injective d a ha ha0) x

theorem subtype_comp_fieldMapToSubfield (κ : K →+* d.K') (hκ : κ.comp (algebraMap O K) = (algebraMap d.O' d.K').comp (d.n.comp (d.s.comp Polynomial.C))) :
    (d.L.subtype).comp (kL (K := K) d a ha ha0) = κ := by
  have := Trait.fr (O := O) (K := K)
  apply IsLocalization.ringHom_ext (nonZeroDivisors O)
  ext x
  simp only [RingHom.comp_apply, fieldMapToSubfield_algebraMap]
  rw [← RingHom.comp_apply κ, hκ]
  rfl

theorem isLoc :
    letI : Algebra O d.R := (d.s.comp Polynomial.C).toAlgebra
    letI : Algebra d.R d.L := (rL d a ha ha0).toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid d.R (nonZeroDivisors O)) d.L := by
  letI : Algebra O d.R := (d.s.comp Polynomial.C).toAlgebra
  letI : Algebra d.R d.L := (rL d a ha ha0).toAlgebra
  have := Trait.dom (O := O) (K := K)
  rw [isLocalization_iff]
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} h => ⟨1, by rw [ringMapToSubfield_injective d a ha ha0 h]⟩⟩
  · obtain ⟨c, hc, hy⟩ := Submonoid.mem_map.1 y.2
    rw [isUnit_iff_ne_zero, ← hy]
    intro h0
    exact nonZeroDivisors.ne_zero hc (eL_injective d a ha ha0 (h0.trans (map_zero _).symm))
  · obtain ⟨r, m, hr⟩ := (d.hL a ha0 ha z).1 z.2
    refine ⟨(r, ⟨algebraMap O d.R (a ^ m), Submonoid.mem_map_of_mem _ (pow_mem (mem_nonZeroDivisors_of_ne_zero ha0) m)⟩), ?_⟩
    apply Subtype.ext
    show (z : d.K') * algebraMap d.O' d.K' (d.n (d.s (Polynomial.C (a ^ m)))) = algebraMap d.O' d.K' (d.n r)
    rw [← hr, map_pow, map_pow, map_pow, map_pow]

theorem sqB : IsPullback (specMapOfRingHom₂ (rL d a ha ha0)) (specMapOfRingHom₂ (kL (K := K) d a ha ha0)) (specMapOfRingHom₂ (d.s.comp Polynomial.C))
    (specMapOfRingHom₂ (algebraMap O K)) := by
  let _ : Algebra O d.R := (d.s.comp Polynomial.C).toAlgebra
  let _ : Algebra d.R d.L := (rL d a ha ha0).toAlgebra
  let _ : Algebra O d.L := (eL d a ha ha0).toAlgebra
  let _ : Algebra K d.L := (kL (K := K) d a ha ha0).toAlgebra
  have : IsScalarTower O d.R d.L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower O K d.L := IsScalarTower.of_algebraMap_eq fun x => (fieldMapToSubfield_algebraMap d a ha ha0 x).symm
  have := Trait.fr (O := O) (K := K)
  have := isLoc (K := K) d a ha ha0
  have hp := Algebra.isPushout_of_isLocalization (R := O) (S := nonZeroDivisors O) (A := K) (T := d.R) (B := d.L)
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout O d.R K d.L)

theorem nonempty_tower_genericFibreMap (hf : ¬ IsField O) (N : ℕ) (i : Fin (N + 1)) (j : Fin N) (Φ : Fib O K (ProjSpace.π O N))
    (κ : K →+* d.K') (hκ : κ.comp (algebraMap O K) = (algebraMap d.O' d.K').comp (d.n.comp (d.s.comp Polynomial.C))) :
    Nonempty (Tow l (nuG d.s d.n N i j Φ κ hκ)) := by
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ maximalIdeal O, a ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot (fun h => hf ((isField_iff_maximalIdeal_eq).2 h))
  have hA : IsPullback (gb d.s N i j Φ) (hb d.s N i j Φ ≫ Φ.fG) (chartToBase d.s N j ≫ specMapOfRingHom₂ (d.s.comp Polynomial.C))
      (specMapOfRingHom₂ (algebraMap O K)) := by
    have e : (bb d.s N j ≫ chartU O N i) ≫ ProjSpace.π O N = chartToBase d.s N j ≫ specMapOfRingHom₂ (d.s.comp Polynomial.C) := by
      have e1 : algebraMap O (MvPolynomial (Fin N) O) = (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j).comp Polynomial.C := by
        ext x; simp [ProjectiveSpaceSmoothCharts.polynomialToCoordinate]
      rw [Category.assoc, chartU_pi, e1, specMap_comp₈, specMap_comp₈, ← pullback.condition_assoc]
    rw [← e]
    exact (IsPullback.of_hasPullback _ _).paste_vert Φ.sqG
  have sB := sqB (K := K) d a ha ha0
  let tL : ChartGenericFibre d.s N i j Φ ⟶ Sp d.L := sB.lift (gb d.s N i j Φ ≫ chartToBase d.s N j) (hb d.s N i j Φ ≫ Φ.fG)
    (by rw [Category.assoc]; exact hA.w)
  have htL1 : tL ≫ specMapOfRingHom₂ (rL d a ha ha0) = gb d.s N i j Φ ≫ chartToBase d.s N j := sB.lift_fst _ _ _
  have htL2 : tL ≫ specMapOfRingHom₂ (kL (K := K) d a ha ha0) = hb d.s N i j Φ ≫ Φ.fG := sB.lift_snd _ _ _
  have hG' : IsPullback (gb d.s N i j Φ) tL (chartToBase d.s N j) (specMapOfRingHom₂ (rL d a ha ha0)) := by
    refine IsPullback.of_bot ?_ htL1.symm sB
    rw [htL2]; exact hA
  have hC : IsPullback ((baseChangedChartFibres d.s d.n N j d.K').g ≫ nub d.s d.n N j) (baseChangedChartFibres d.s d.n N j d.K').fG (chartToBase d.s N j)
      (specMapOfRingHom₂ (algebraMap d.O' d.K') ≫ specMapOfRingHom₂ d.n) :=
    (baseChangedChartFibres d.s d.n N j d.K').sqG.paste_horiz (IsPullback.of_hasPullback _ _)
  have eI : specMapOfRingHom₂ (algebraMap d.L d.K') ≫ specMapOfRingHom₂ (rL d a ha ha0) = specMapOfRingHom₂ (algebraMap d.O' d.K') ≫ specMapOfRingHom₂ d.n := by
    rw [← specMap_comp₈, ← specMap_comp₈]
    congr 1
  have eK : (algebraMap d.L d.K').comp (kL (K := K) d a ha ha0) = κ := by
    rw [← subtype_comp_fieldMapToSubfield d a ha ha0 κ hκ]
    rfl
  have ehG : hG d.s d.n N i j Φ κ hκ ≫ Φ.fG = (baseChangedChartFibres d.s d.n N j d.K').fG ≫ specMapOfRingHom₂ κ := by
    unfold hG; exact Φ.sqG.lift_snd _ _ _
  have hp : nuG d.s d.n N i j Φ κ hκ ≫ tL = (baseChangedChartFibres d.s d.n N j d.K').fG ≫ specMapOfRingHom₂ (algebraMap d.L d.K') := by
    apply sB.hom_ext
    · rw [Category.assoc, htL1, ← Category.assoc, genericFibreMap_comm, Category.assoc, Category.assoc (baseChangedChartFibres d.s d.n N j d.K').fG, eI]
      have := hC.w
      simp only [Category.assoc] at this
      exact this
    · rw [Category.assoc, htL2, ← Category.assoc, genericFibreMap_comp_eq, ehG, Category.assoc, ← specMap_comp₈, eK]
  have hsq : IsPullback (nuG d.s d.n N i j Φ κ hκ) (baseChangedChartFibres d.s d.n N j d.K').fG tL (specMapOfRingHom₂ (algebraMap d.L d.K')) := by
    refine IsPullback.of_right ?_ hp hG'
    rw [genericFibreMap_comm, eI]
    exact hC
  exact EtaleTowerBaseChange.nonempty_tower_baseChange (EtaleTowerOfField.tow_field d.L d.aL d.deg) hsq.flip

end

end GenericFibreTowerSquare

theorem pTow (l : ℕ) : GaussDatumBaseChange.ChartGenericFibreTower l := by
  intro O K _ _ _ _ _ _ _ hf d N i j Φ κ hκ
  exact GenericFibreTowerSquare.nonempty_tower_genericFibreMap d hf N i j Φ κ hκ

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GaussDatumLocalHom
open ProjectiveChartCoordinateFibre AffineFibreDatumConstruction GaussDatumBaseChange

theorem specMap_preimage {A B : Type} [CommRing A] [CommRing B] (f : Sp A ⟶ Sp B) : specMapOfRingHom₂ (Spec.preimage f).hom = f := by
  show Spec.map (CommRingCat.ofHom (Spec.preimage f).hom) = f
  rw [CommRingCat.ofHom_hom, Spec.map_preimage]

theorem specMap_injective₄ {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : specMapOfRingHom₂ f = specMapOfRingHom₂ g) : f = g := by
  have := Spec.map_injective h
  exact congrArg CommRingCat.Hom.hom this

theorem res_integral {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] (n : R →+* S)
    [IsLocalHom n] (hn : n.IsIntegral) : (ResidueField.map n).IsIntegral := by
  intro x
  obtain ⟨y, rfl⟩ := residue_surjective x
  obtain ⟨p, hp, he⟩ := hn y
  refine ⟨p.map (residue R), hp.map _, ?_⟩
  rw [Polynomial.eval₂_map, ResidueField.map_comp_residue, ← Polynomial.hom_eval₂, he, map_zero]

theorem isLocalHom_n {l : ℕ} {O : Type} [CommRing O] [IsLocalRing O] (d : TraitExtensionData l O) : IsLocalHom d.n where
  map_nonunit a ha := by
    by_contra hna
    have h2 : a ∈ (maximalIdeal d.O').comap d.n := by rw [d.mx']; exact hna
    exact h2 ha

theorem uniqueGeometricPointLifting_holds (l : ℕ) : UniqueGeometricPointLifting l := by
  intro O _ _ d N j y z h
  have := isLocalHom_n d
  apply pullback.hom_ext
  · rw [Category.assoc]; exact h
  set φ₁ := (Spec.preimage (z ≫ fb d.s d.n N j)).hom with hφ₁
  set φ₂ := (Spec.preimage ((y.x ≫ (baseChangedChartFibres d.s d.n N j d.K').i) ≫ fb d.s d.n N j)).hom with hφ₂
  set ψ₂ := (Spec.preimage (y.x ≫ (baseChangedChartFibres d.s d.n N j d.K').fS)).hom with hψ₂
  have e2 : φ₂ = ψ₂.comp (residue d.O') := by
    apply specMap_injective₄
    rw [specMap_preimage, specMap_comp₈, specMap_preimage, Category.assoc, Category.assoc]
    congr 1
    exact (baseChangedChartFibres d.s d.n N j d.K').sqS.w
  have e12 : φ₁.comp d.n = φ₂.comp d.n := by
    apply specMap_injective₄
    rw [specMap_comp₈, specMap_comp₈, specMap_preimage, specMap_preimage, Category.assoc, Category.assoc, ← pullback.condition,
      ← Category.assoc z, h]
    simp only [Category.assoc]
  have hk2 : RingHom.ker φ₂ = maximalIdeal d.O' := by
    rw [e2, ← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot ψ₂).1 ψ₂.injective, ← RingHom.ker_eq_comap_bot,
      ker_residue]
  have hk1 : RingHom.ker φ₁ = maximalIdeal d.O' := by
    rcases Trait.two (K := d.K') (RingHom.ker φ₁) (RingHom.ker_isPrime φ₁) with hb | hb
    · exfalso
      have hm : maximalIdeal d.R = ⊥ := by
        rw [← d.mx', ← hk2, RingHom.comap_ker, ← e12, ← RingHom.comap_ker, hb, ← RingHom.ker_eq_comap_bot]
        exact (RingHom.injective_iff_ker_eq_bot _).1 d.nInj
      have hR : IsField d.R := isField_iff_maximalIdeal_eq.2 hm
      let _ := d.n.toAlgebra
      have : Algebra.IsIntegral d.R d.O' := ⟨d.nI⟩
      have := Trait.dom (O := d.O') (K := d.K')
      exact d.nf (isField_of_isIntegral_of_isField' hR)
    · exact hb
  have : IsLocalHom φ₁ := ⟨fun a ha => by
    by_contra hna
    have hk : a ∈ RingHom.ker φ₁ := by rw [hk1]; exact hna
    rw [RingHom.mem_ker] at hk
    rw [hk] at ha
    exact not_isUnit_zero ha⟩
  have c1 : (ResidueField.lift φ₁).comp (residue d.O') = φ₁ := ResidueField.lift_comp_residue φ₁
  have c3 : (ResidueField.lift φ₁).comp (ResidueField.map d.n) = ψ₂.comp (ResidueField.map d.n) := by
    apply (RingHom.cancel_right (residue_surjective (R := d.R))).1
    rw [RingHom.comp_assoc, RingHom.comp_assoc, ResidueField.map_comp_residue, ← RingHom.comp_assoc,
      ← RingHom.comp_assoc, c1, ← e2, e12]
  let _ := (ResidueField.map d.n).toAlgebra
  have : Algebra.IsIntegral (ResidueField d.R) (ResidueField d.O') := ⟨res_integral d.n d.nI⟩
  have : IsSepClosed (ResidueField d.R) := SH.sep
  have c4 : ResidueField.lift φ₁ = ψ₂ :=
    IsPurelyInseparable.injective_comp_algebraMap (F := ResidueField d.R) (E := ResidueField d.O') (L := y.Ω) c3
  have c5 : φ₁ = φ₂ := by rw [← c1, c4, e2]
  calc z ≫ fb d.s d.n N j = specMapOfRingHom₂ φ₁ := (specMap_preimage _).symm
    _ = specMapOfRingHom₂ φ₂ := by rw [c5]
    _ = _ := specMap_preimage _

end GaussDatumLocalHom
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GenericPointFactorisation
open ProjectiveChartCoordinateFibre AffineFibreDatumConstruction GaussDatumBaseChange

theorem isPullback_of_factors_through_mono {C : Type*} [Category C] {P V M B D : C} {p1 : P ⟶ V} {p2 : P ⟶ D} {f : V ⟶ B} {g : D ⟶ B}
    (hP : IsPullback p1 p2 f g) (m : M ⟶ V) [Mono m] (p1' : P ⟶ M) (hp : p1' ≫ m = p1) :
    IsPullback p1' p2 (m ≫ f) g := by
  have w : p1' ≫ m ≫ f = p2 ≫ g := by rw [← Category.assoc, hp, hP.w]
  refine IsPullback.of_isLimit (c := PullbackCone.mk p1' p2 w) (PullbackCone.IsLimit.mk w
    (fun s => hP.lift (s.fst ≫ m) s.snd (by rw [Category.assoc, s.condition])) (fun s => ?_) (fun s => ?_)
    (fun s u h1 h2 => ?_))
  · apply (cancel_mono m).1
    rw [Category.assoc, hp, hP.lift_fst]
  · exact hP.lift_snd _ _ _
  · apply hP.hom_ext
    · rw [hP.lift_fst, ← hp, ← Category.assoc, h1]
    · rw [hP.lift_snd, h2]

theorem factorisation_generic_fibre (l : ℕ) : GenericFibreFactorisation l := by
  intro O K _ _ _ _ _ hu hv hf d N i j Φ κ hκ
  have := Trait.dom (O := O) (K := K)
  have := Trait.fr (O := d.O') (K := d.K')
  rw [genericFibreMap_comp_eq]
  let e : Polynomial O →+* d.K' := (algebraMap d.O' d.K').comp (d.n.comp d.s)
  have einj : Function.Injective e := (IsFractionRing.injective d.O' d.K').comp (d.nInj.comp d.sInj)
  let _ : Algebra (Polynomial O) d.K' := e.toAlgebra
  have : IsAlgClosed d.K' := Trait.cl (O := d.O')
  have : Algebra.IsAlgebraic (Polynomial O) d.K' := ⟨fun x => by
    obtain ⟨q, hq, hq0⟩ := d.alg x
    exact ⟨q, hq, hq0⟩⟩
  obtain ⟨T, o, sT, hsT, hos, ho1, ho2, ho3⟩ := generic_factor proEtFieldSt radSt (Polynomial O) d.K' einj
  have big : IsPullback ((baseChangedChartFibres d.s d.n N j d.K').g ≫ nub d.s d.n N j ≫ bb d.s N j) (baseChangedChartFibres d.s d.n N j d.K').fG
      (specMapOfRingHom₂ (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j)) (specMapOfRingHom₂ (algebraMap d.O' d.K') ≫ specMapOfRingHom₂ d.n ≫ specMapOfRingHom₂ d.s) :=
    ((baseChangedChartFibres d.s d.n N j d.K').sqG.flip.paste_vert ((IsPullback.of_hasPullback (chartToBase d.s N j) (specMapOfRingHom₂ d.n)).flip.paste_vert
      (IsPullback.of_hasPullback (specMapOfRingHom₂ d.s) (specMapOfRingHom₂ (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j))))).flip
  have hgo : IsOpenImmersion Φ.g :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion) Φ.sqG.flip (Trait.op (O := O))
  have hga : IsAffineHom Φ.g :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) Φ.sqG.flip inferInstance
  have : IsOpenImmersion (pullback.fst (chartU O N i) Φ.g) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion)
      (IsPullback.of_hasPullback (chartU O N i) Φ.g).flip hgo
  have : IsAffineHom (pullback.fst (chartU O N i) Φ.g) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback (chartU O N i) Φ.g).flip hga
  have : IsAffine (pullback (chartU O N i) Φ.g) := isAffine_of_isAffineHom (pullback.fst (chartU O N i) Φ.g)
  let hGV : (baseChangedChartFibres d.s d.n N j d.K').G ⟶ pullback (chartU O N i) Φ.g :=
    pullback.lift ((baseChangedChartFibres d.s d.n N j d.K').g ≫ nub d.s d.n N j ≫ bb d.s N j) (hG d.s d.n N i j Φ κ hκ) (by
      simp only [hG, IsPullback.lift_fst, Category.assoc])
  have hm : hGV ≫ pullback.fst (chartU O N i) Φ.g = (baseChangedChartFibres d.s d.n N j d.K').g ≫ nub d.s d.n N j ≫ bb d.s N j :=
    pullback.lift_fst _ _ _
  have sq2 := isPullback_of_factors_through_mono big (pullback.fst (chartU O N i) Φ.g) hGV hm
  have hos' : o ≫ sT = specMapOfRingHom₂ (algebraMap d.O' d.K') ≫ specMapOfRingHom₂ d.n ≫ specMapOfRingHom₂ d.s := by
    rw [hos]
    show specMapOfRingHom₂ e = _
    rw [specMap_comp₈, specMap_comp₈]
  let a : (baseChangedChartFibres d.s d.n N j d.K').G ⟶ pullback sT (pullback.fst (chartU O N i) Φ.g ≫ specMapOfRingHom₂ (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j)) :=
    pullback.lift ((baseChangedChartFibres d.s d.n N j d.K').fG ≫ o) hGV (by rw [Category.assoc, hos']; exact sq2.w.symm)
  have t := (IsPullback.of_hasPullback sT (pullback.fst (chartU O N i) Φ.g ≫ specMapOfRingHom₂ (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j))).flip
  have s' : IsPullback (a ≫ pullback.snd _ _) (baseChangedChartFibres d.s d.n N j d.K').fG
      (pullback.fst (chartU O N i) Φ.g ≫ specMapOfRingHom₂ (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j)) (o ≫ sT) := by
    rw [pullback.lift_snd, hos']; exact sq2
  have sqa := (IsPullback.of_right s' (pullback.lift_fst _ _ _) t).flip
  refine ⟨_, _, a, pullback.snd _ _, pullback.snd (chartU O N i) Φ.g, ?_,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsIntegralHom) sqa ho1,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @UniversallyInjective) sqa ho2,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective) sqa ho3,
    IsProEt.bc hsT (IsPullback.of_hasPullback _ _), inferInstance,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion)
      (IsPullback.of_hasPullback (chartU O N i) Φ.g) inferInstance⟩
  rw [← Category.assoc, pullback.lift_snd]
  exact pullback.lift_snd _ _ _

end GenericPointFactorisation
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace GaussResidueFieldAlgebraic
open ProjectiveChartCoordinateFibre AffineFibreDatumConstruction GaussDatumBaseChange

theorem polySq (O : Type) [CommRing O] [IsLocalRing O] :
    IsPullback (specMapOfRingHom₂ (algebraMap (ResidueField O) (Polynomial (ResidueField O))))
      (specMapOfRingHom₂ (Polynomial.mapRingHom (residue O))) (specMapOfRingHom₂ (residue O)) (specMapOfRingHom₂ (algebraMap O (Polynomial O))) := by
  let _ := Polynomial.algebra (R := O) (A := ResidueField O)
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout O (ResidueField O) (Polynomial O) (Polynomial (ResidueField O)))

section
variable {l : ℕ} {O : Type} [CommRing O] [IsLocalRing O] (d : TraitExtensionData l O)

def es : Polynomial (ResidueField O) →+* ResidueField d.O' :=
  Polynomial.eval₂RingHom (rk d) (residue d.O' (d.n (d.s Polynomial.X)))

theorem es_comp_mapRingHom : (es d).comp (Polynomial.mapRingHom (residue O)) = (residue d.O').comp (d.n.comp d.s) := by
  apply Polynomial.ringHom_ext
  · intro a
    have := congrArg (fun f => f a) (rk_comp d)
    simpa [es] using this
  · simp [es]

theorem es_injective : Function.Injective (es d) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  obtain ⟨p₀, rfl⟩ := Polynomial.map_surjective (residue O) residue_surjective p
  have h1 : (residue d.O') (d.n (d.s p₀)) = 0 := by
    have := congrArg (fun f => f p₀) (es_comp_mapRingHom d)
    simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom] at this
    rw [← this]; exact hp
  have h2 : p₀ ∈ (maximalIdeal O).map Polynomial.C := by
    rw [← d.mx, Ideal.mem_comap, ← d.mx', Ideal.mem_comap, ← ker_residue]
    exact h1
  have h3 : p₀ ∈ RingHom.ker (Polynomial.mapRingHom (residue O)) := by
    rw [Polynomial.ker_mapRingHom, ker_residue]; exact h2
  exact h3

end

theorem exists_dvd_all {O : Type} [CommRing O] [PreValuationRing O] [DecidableEq O] (s : Finset O)
    (hs : s.Nonempty) : ∃ c ∈ s, ∀ b ∈ s, c ∣ b := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · subst h
      exact ⟨a, by simp, fun b hb => by simp at hb; rw [hb]⟩
    obtain ⟨c, hc, hcs⟩ := ih h
    obtain ⟨e, he | he⟩ := PreValuationRing.cond' a c
    · refine ⟨a, by simp, fun b hb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact dvd_rfl
      · exact (Dvd.intro e he).trans (hcs b hb)
    · refine ⟨c, by simp [hc], fun b hb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact Dvd.intro e he
      · exact hcs b hb

theorem exists_ne_zero_eval_es_eq_zero {l : ℕ} {O : Type} [CommRing O] [IsLocalRing O] [IsDomain O] [PreValuationRing O] (d : TraitExtensionData l O)
    (xb : ResidueField d.O') : ∃ p : Polynomial (Polynomial (ResidueField O)), p ≠ 0 ∧ p.eval₂ (es d) xb = 0 := by
  classical
  obtain ⟨x, rfl⟩ := residue_surjective xb
  have := Trait.fr (O := d.O') (K := d.K')
  have := Trait.dom (O := d.O') (K := d.K')
  obtain ⟨q, hq, hq0⟩ := d.alg (algebraMap d.O' d.K' x)
  have hq1 : q.eval₂ (d.n.comp d.s) x = 0 := by
    apply IsFractionRing.injective d.O' d.K'
    rw [Polynomial.hom_eval₂, map_zero]; exact hq0
  let S : Finset O := q.support.biUnion (fun i => (q.coeff i).support.image (q.coeff i).coeff)
  have hmem : ∀ i j, (q.coeff i).coeff j ≠ 0 → (q.coeff i).coeff j ∈ S := by
    intro i j h
    have hi : q.coeff i ≠ 0 := fun h' => h (by rw [h', Polynomial.coeff_zero])
    exact Finset.mem_biUnion.2 ⟨i, Polynomial.mem_support_iff.2 hi,
      Finset.mem_image.2 ⟨j, Polynomial.mem_support_iff.2 h, rfl⟩⟩
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := Polynomial.support_nonempty.2 hq
    obtain ⟨j, hj⟩ := Polynomial.support_nonempty.2 (Polynomial.mem_support_iff.1 hi)
    exact ⟨_, hmem i j (Polynomial.mem_support_iff.1 hj)⟩
  obtain ⟨c, hcS, hc⟩ := exists_dvd_all S hS
  obtain ⟨i₀, -, j₀, hj₀, hc0⟩ : ∃ i ∈ q.support, ∃ j ∈ (q.coeff i).support, (q.coeff i).coeff j = c := by
    simpa [S] using hcS
  have hcne : c ≠ 0 := hc0 ▸ Polynomial.mem_support_iff.1 hj₀
  have hall : ∀ i j, c ∣ (q.coeff i).coeff j := by
    intro i j
    by_cases h : (q.coeff i).coeff j = 0
    · rw [h]; exact dvd_zero c
    · exact hc _ (hmem i j h)
  have hdiv : Polynomial.C (Polynomial.C c) ∣ q := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    exact hall i
  obtain ⟨q₁, hq₁⟩ := hdiv
  have hu : (q₁.coeff i₀).coeff j₀ = 1 := by
    have e1 : c * (q₁.coeff i₀).coeff j₀ = c * 1 := by
      rw [mul_one]
      conv_rhs => rw [← hc0, hq₁]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    exact mul_left_cancel₀ hcne e1
  have hq2 : q₁.eval₂ (d.n.comp d.s) x = 0 := by
    have e2 : q.eval₂ (d.n.comp d.s) x = d.n (d.s (Polynomial.C c)) * q₁.eval₂ (d.n.comp d.s) x := by
      rw [hq₁, Polynomial.eval₂_mul, Polynomial.eval₂_C]; rfl
    have hne : d.n (d.s (Polynomial.C c)) ≠ 0 := by
      intro h
      apply hcne
      apply Polynomial.C_injective
      apply d.sInj
      apply d.nInj
      rw [h, map_zero, map_zero, map_zero]
    rw [hq1] at e2
    exact (mul_eq_zero.1 e2.symm).resolve_left hne
  refine ⟨q₁.map (Polynomial.mapRingHom (residue O)), ?_, ?_⟩
  · intro h0
    have := congrArg (fun p => (p.coeff i₀).coeff j₀) h0
    simp [Polynomial.coeff_map, hu] at this
  · rw [Polynomial.eval₂_map, es_comp_mapRingHom, ← Polynomial.hom_eval₂, hq2, map_zero]

end GaussResidueFieldAlgebraic
end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory EtaleDuality IsLocalRing
noncomputable section
namespace NearbyCycles
namespace SpecialPointFactorisation
open ProjectiveChartCoordinateFibre AffineFibreDatumConstruction GaussDatumBaseChange GenericPointFactorisation GaussResidueFieldAlgebraic

theorem factorisation_special_fibre (l : ℕ) : SpecialFibreFactorisation l := by
  intro O K _ _ _ _ _ hu hv hf d N i j Φ ϰ hϰ
  have := Trait.dom (O := O) (K := K)
  have hϰ' : ϰ = rk d := by
    apply (RingHom.cancel_right (residue_surjective (R := O))).1
    rw [hϰ, rk_comp]
  subst hϰ'
  let _ : Algebra (Polynomial (ResidueField O)) (ResidueField d.O') := (es d).toAlgebra
  have : IsAlgClosed (ResidueField d.O') := Trait.cl' (O := d.O') (K := d.K')
  have : Algebra.IsAlgebraic (Polynomial (ResidueField O)) (ResidueField d.O') := ⟨fun x => by
    obtain ⟨p, hp, h0⟩ := exists_ne_zero_eval_es_eq_zero d x
    exact ⟨p, hp, h0⟩⟩
  obtain ⟨T, o, sT, hsT, hos, ho1, ho2, ho3⟩ :=
    generic_factor proEtFieldSt radSt (Polynomial (ResidueField O)) (ResidueField d.O') (es_injective d)
  have hos' : o ≫ sT = specMapOfRingHom₂ (es d) := hos
  have big : IsPullback ((baseChangedChartFibres d.s d.n N j d.K').i ≫ nub d.s d.n N j ≫ bb d.s N j) (baseChangedChartFibres d.s d.n N j d.K').fS
      (specMapOfRingHom₂ (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j)) (specMapOfRingHom₂ (residue d.O') ≫ specMapOfRingHom₂ d.n ≫ specMapOfRingHom₂ d.s) :=
    ((baseChangedChartFibres d.s d.n N j d.K').sqS.flip.paste_vert ((IsPullback.of_hasPullback (chartToBase d.s N j) (specMapOfRingHom₂ d.n)).flip.paste_vert
      (IsPullback.of_hasPullback (specMapOfRingHom₂ d.s) (specMapOfRingHom₂ (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j))))).flip
  have hci : IsClosedImmersion Φ.i :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion) Φ.sqS.flip
      (IsClosedImmersion.spec_of_surjective _ residue_surjective)
  have : IsClosedImmersion (pullback.fst (chartU O N i) Φ.i) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsClosedImmersion)
      (IsPullback.of_hasPullback (chartU O N i) Φ.i).flip hci
  have : IsAffine (pullback (chartU O N i) Φ.i) := isAffine_of_isAffineHom (pullback.fst (chartU O N i) Φ.i)
  let xS : (baseChangedChartFibres d.s d.n N j d.K').S ⟶ pullback (chartU O N i) Φ.i :=
    pullback.lift ((baseChangedChartFibres d.s d.n N j d.K').i ≫ nub d.s d.n N j ≫ bb d.s N j) (gam (K' := d.K') d.s d.n N i j Φ (rk d) hϰ)
      (by rw [gam_w]; simp only [Category.assoc])
  have hm : xS ≫ pullback.fst (chartU O N i) Φ.i = (baseChangedChartFibres d.s d.n N j d.K').i ≫ nub d.s d.n N j ≫ bb d.s N j :=
    pullback.lift_fst _ _ _
  have sq2 := isPullback_of_factors_through_mono big (pullback.fst (chartU O N i) Φ.i) xS hm
  have e3 : specMapOfRingHom₂ (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j) ≫ specMapOfRingHom₂ (algebraMap O (Polynomial O)) = chartU O N i ≫ ProjSpace.π O N := by
    have e1 : algebraMap O (MvPolynomial (Fin N) O) = (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j).comp Polynomial.C := by
      ext a; simp [ProjectiveSpaceSmoothCharts.polynomialToCoordinate]
    rw [chartU_pi, e1, specMap_comp₈ Polynomial.C (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j), Polynomial.algebraMap_eq]
  let zs : pullback (chartU O N i) Φ.i ⟶ Sp (ResidueField O) := pullback.snd _ _ ≫ Φ.fS
  let q : pullback (chartU O N i) Φ.i ⟶ Sp (Polynomial (ResidueField O)) :=
    (polySq O).lift zs (pullback.fst _ _ ≫ specMapOfRingHom₂ (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j)) (by
      simp only [zs, Category.assoc]
      rw [← Φ.sqS.w, ← pullback.condition_assoc, e3])
  have s0 := (IsPullback.of_hasPullback (chartU O N i) Φ.i).paste_vert Φ.sqS
  have s1 : IsPullback (pullback.fst (chartU O N i) Φ.i) (q ≫ specMapOfRingHom₂ (algebraMap _ _))
      (specMapOfRingHom₂ (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j) ≫ specMapOfRingHom₂ (algebraMap O (Polynomial O))) (specMapOfRingHom₂ (residue O)) := by
    rw [(polySq O).lift_fst, e3]; exact s0
  have tq := IsPullback.of_bot s1 ((polySq O).lift_snd _ _ _).symm (polySq O).flip
  have hp : xS ≫ q = (baseChangedChartFibres d.s d.n N j d.K').fS ≫ specMapOfRingHom₂ (es d) := by
    apply (polySq O).hom_ext
    · rw [Category.assoc, (polySq O).lift_fst, Category.assoc, ← specMap_comp₈]
      have e4 : (es d).comp (algebraMap (ResidueField O) (Polynomial (ResidueField O))) = rk d := by
        ext a; simp [es]
      rw [e4]
      show (xS ≫ pullback.snd _ _) ≫ Φ.fS = _
      rw [pullback.lift_snd]
      exact Φ.sqS.lift_snd _ _ _
    · rw [Category.assoc, (polySq O).lift_snd, ← Category.assoc, hm]
      simp only [Category.assoc]
      rw [← specMap_comp₈, es_comp_mapRingHom, specMap_comp₈, specMap_comp₈]
      simpa only [Category.assoc] using big.w
  have sx : IsPullback (xS ≫ pullback.fst (chartU O N i) Φ.i) (baseChangedChartFibres d.s d.n N j d.K').fS
      (specMapOfRingHom₂ (ProjectiveSpaceSmoothCharts.polynomialToCoordinate O N j)) (specMapOfRingHom₂ (es d) ≫ specMapOfRingHom₂ (Polynomial.mapRingHom (residue O))) := by
    rw [hm, ← specMap_comp₈, es_comp_mapRingHom, specMap_comp₈, specMap_comp₈]; exact big
  have sqx := IsPullback.of_right sx hp tq
  let a : (baseChangedChartFibres d.s d.n N j d.K').S ⟶ pullback sT q :=
    pullback.lift ((baseChangedChartFibres d.s d.n N j d.K').fS ≫ o) xS (by rw [Category.assoc, hos']; exact hp.symm)
  have t := (IsPullback.of_hasPullback sT q).flip
  have s' : IsPullback (a ≫ pullback.snd _ _) (baseChangedChartFibres d.s d.n N j d.K').fS q (o ≫ sT) := by
    rw [pullback.lift_snd, hos']; exact sqx
  have sqa := (IsPullback.of_right s' (pullback.lift_fst _ _ _) t).flip
  refine ⟨_, _, a, pullback.snd _ _, pullback.snd (chartU O N i) Φ.i, ?_,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsIntegralHom) sqa ho1,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @UniversallyInjective) sqa ho2,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective) sqa ho3,
    IsProEt.bc hsT (IsPullback.of_hasPullback _ _), inferInstance,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion)
      (IsPullback.of_hasPullback (chartU O N i) Φ.i) inferInstance⟩
  rw [← Category.assoc, pullback.lift_snd]
  exact pullback.lift_snd _ _ _

end SpecialPointFactorisation
end NearbyCycles
end
end
section
noncomputable section
namespace NearbyCycles

theorem projectiveChartGeometry_of_gauss (l : ℕ) (h : GaussAlg l) (hl : l.Prime) : ProjectiveChartGeometry l :=
  GaussDatumBaseChange.projectiveChartGeometry_of_tower_of_factorisation l (pTow l) (GenericPointFactorisation.factorisation_generic_fibre l) (SpecialPointFactorisation.factorisation_special_fibre l) (GaussDatumLocalHom.uniqueGeometricPointLifting_holds l) h hl

end NearbyCycles
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory EtaleDuality
noncomputable section
namespace NearbyCycles
namespace GoodSchemeFinitenessProperties
variable {Λ : Type} [Field Λ]

theorem qcqs_of_good {κ : Type} [Field κ] {X : SmallScheme₂} {f : X ⟶ Sp κ} {N : ℕ} (hg : Good Λ N f) : IsQuasiCompactSeparated X := by
  have := hg.pr
  exact { qc := QuasiCompact.compactSpace_of_compactSpace f
          sep := ⟨by rw [← terminal.comp_from f]; infer_instance⟩ }

theorem isLocallyNoetherian_of_good {κ : Type} [Field κ] {X : SmallScheme₂} {f : X ⟶ Sp κ} {N : ℕ} (hg : Good Λ N f) :
    IsLocallyNoetherian X := by
  have := hg.pr
  exact LocallyOfFiniteType.isLocallyNoetherian f

theorem locallyOfFiniteType_of_good {κ : Type} [Field κ] {X : SmallScheme₂} {f : X ⟶ Sp κ} {N : ℕ} (hg : Good Λ N f) :
    LocallyOfFiniteType f := by
  have := hg.pr
  infer_instance

theorem fac_dp {T : DerivedTensorData Λ} (h2 : DualityFunctoriality T) (hCD : ConstructibleComplexCalculus Λ) (hE : StProEt T) {X S : SmallScheme₂} [IsQuasiCompactSeparated X] [IsLocallyNoetherian X]
    (γ : S ⟶ X) (h : Fac γ) : QuasiCompact γ ∧ T.PullbackPreservesDuals γ := by
  obtain ⟨W, V, a, b, c, rfl, ha1, ha2, ha3, hb, hV, hc⟩ := h
  have : IsLocallyNoetherian V := isLocallyNoetherian_of_isOpenImmersion c
  have : IsNoetherian V := {}
  have : IsQuasiCompactSeparated V := ⟨inferInstance, inferInstance⟩
  have : IsAffineHom b := hb.isAffineHom
  have : QuasiCompact c := quasiCompact_of_compactSpace c
  have cp : ∀ {P Q : SmallScheme₂} (g : P ⟶ Q) [QuasiCompact g] (K : D Λ Q), IsConstructibleComplex K → IsConstructibleComplex ((derivedEtalePullback Λ g).obj K) :=
    fun g _ K hK => hCD.cart g (DerivedArrowOver.cartesianArrow g K) (DerivedArrowOver.cart_isCartesianOfDegree g K) hK
  exact ⟨inferInstance, h2.dp_comp a (b ≫ c) (cp _) (h2.homeo a)
    (h2.dp_comp b c (cp _) (hE b hb) (ProjectiveSpaceDualityPieces.dp_etale T c))⟩

end GoodSchemeFinitenessProperties
end NearbyCycles
end
end
