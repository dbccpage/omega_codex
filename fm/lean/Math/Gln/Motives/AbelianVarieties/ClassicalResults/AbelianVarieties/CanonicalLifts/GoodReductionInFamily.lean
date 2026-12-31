import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.AlgebraicFibre
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.WeilFiniteField
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.AbelianSchemeFibres
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.PolarisationKernel
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.KernelCardinality
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.BasePoints
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.TateModuleCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.ValuationRing
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Versality
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.HomogeneousCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.GoodLocusInvariant
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.GaloisDescent
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.Specialisation
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.TorsionPointsShort
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.TransportIso
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianExtensionOverDiscreteValuationRing

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open CategoryTheory AlgebraicGeometry MonObj Matrix GoodReductionJacobian
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar GalQ IsPrimeOver IsFrob)
open MainClauses.AbelianCuspForms (AbelianScheme IsBaseChange law homAsPoint h0 specAlong)
open MainClauses.AbelianCuspForms.PointSpecialisation (pointsAlong)
open VersalFamily (AV Fibre Univ Witness Framed OfType sp toAbelianScheme cpt)
open VersalFamily.WeilFiniteFieldFibre (cancel)

namespace FamilyNeronOggShafarevich

def Pulls {X Y : Scheme.{0}} (a : Y ⟶ X) (M : X.Modules) (N : Y.Modules) : Prop := Nonempty ((Scheme.Modules.pullback a).obj M ≅ N)

section
variable {X Y Z : Scheme.{0}} {a : Y ⟶ X} {b : Z ⟶ Y} {c : Z ⟶ X} {M : X.Modules} {N : Y.Modules} {P : Z.Modules}

theorem Pulls.comp (h : Pulls a M N) (h' : Pulls b N P) : Pulls (b ≫ a) M P :=
  ⟨((Scheme.Modules.pullbackComp b a).app M).symm ≪≫ (Scheme.Modules.pullback b).mapIso h.some ≪≫ h'.some⟩

theorem Pulls.cancel (h : Pulls a M N) (h' : Pulls c M P) (e : b ≫ a = c) : Pulls b N P := by
  subst e
  exact ⟨(Scheme.Modules.pullback b).mapIso h.some.symm ≪≫ (Scheme.Modules.pullbackComp b a).app M ≪≫ h'.some⟩
end

theorem ofType_pull {R k : Type} [CommRing R] [Field k] {𝒜 : AbelianScheme R} {φ : R →+* k} (F : Fibre 𝒜 φ) {𝓛 : 𝒜.X.left.Modules}
    (h𝓛 : Scheme.Modules.IsInvertible 𝓛) {M : F.B.X.left.Modules} (e : F.pull 𝓛 ≅ M) {g d : ℕ} (t : OfType F.B M g d) :
    OfType F.B (F.pull 𝓛) g d := by
  obtain ⟨n, 𝔓, h⟩ := t.veryAmple
  obtain ⟨𝔔, hq, -⟩ := 𝔓.exists_of_iso e.symm
  rw [← hq] at h
  refine ⟨t.dim, ⟨h𝓛.pullback F.pr, n, 𝔔, inferInstance⟩, ⟨n, 𝔔, h⟩, ?_, fun x => Iff.trans ?_ (t.kernel x)⟩
  · rw [← t.h0, VersalFamily.FramedAbelianSchemeFibres.h0_eq F 𝓛 h𝓛]
    exact ((Scheme.Modules.geomFibreH0Finrank_id_eq_finrank_sections k F.B.X.hom M t.ample.1).symm.trans
      (Scheme.Modules.geomFibreH0Finrank_eq_of_isPullback φ 𝒜.X.hom F.B.X.hom F.pr F.isBase.isPullback 𝓛 M e k (RingHom.id k))).symm
  · exact ⟨fun ⟨β⟩ => ⟨(Scheme.Modules.pullback _).mapIso e.symm ≪≫ β ≪≫ e⟩, fun ⟨β⟩ => ⟨(Scheme.Modules.pullback _).mapIso e ≪≫ β ≪≫ e.symm⟩⟩

theorem isBaseChange {g N : ℕ} {S T : Type} [CommRing S] [CommRing T] {h : S →+* T} {X : Framed g N S} {Y : Framed g N T}
    (hp : FramedPolarisedAbelianScheme.IsPullback h X Y) :
    ∃ r : (toAbelianScheme Y).X.left ⟶ (toAbelianScheme X).X.left, IsBaseChange h (toAbelianScheme X).X (toAbelianScheme Y).X r ∧ Pulls r X.pol Y.pol := by
  obtain ⟨r, hr, hmul, -, e, -⟩ := hp
  refine ⟨r, ⟨hr, fun W x y x' y' hx hy => ?_⟩, e⟩
  have h1 := congrArg Subtype.val (MainClauses.AbelianCuspForms.toPt_mul x y)
  have h2 := congrArg Subtype.val (MainClauses.AbelianCuspForms.toPt_mul x' y')
  rw [(VersalFamily.abelianScheme_fibre_properties g N T Y).2.1] at h1
  rw [(VersalFamily.abelianScheme_fibre_properties g N S X).2.1] at h2
  refine h2.trans (Eq.trans ?_ ((hmul W.hom (homAsPoint x) (homAsPoint y)).symm.trans (congrArg (· ≫ r) h1.symm)))
  exact congrArg Subtype.val (congrArg₂ (X.L.mul _) (Subtype.ext hx) (Subtype.ext hy))

theorem exists_iso {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} {X X' : Over (Spec (.of R))} [GrpObj X] [GrpObj X']
    {Y Y' : Over (Spec (.of S))} [GrpObj Y] [GrpObj Y'] {q : Y.left ⟶ X.left} {q' : Y'.left ⟶ X'.left} (h : IsBaseChange f X Y q)
    (h' : IsBaseChange f X' Y' q') (i : X' ≅ X) [IsMonHom i.hom] : ∃ j : Y ≅ Y', IsMonHom j.hom ∧ j.hom.left ≫ q' ≫ i.hom.left = q := by
  obtain ⟨a, ha, -⟩ := (MainClauses.AbelianCuspForms.base_hom _ _ _ _ _ _ _ q q' h h').2.1 i.inv
  obtain ⟨b, hb, -⟩ := (MainClauses.AbelianCuspForms.base_hom _ _ _ _ _ _ _ q' q h' h).2.1 i.hom
  have e₁ : i.inv.left ≫ i.hom.left = 𝟙 _ := congrArg (·.left) i.inv_hom_id
  have e₂ : i.hom.left ≫ i.inv.left = 𝟙 _ := congrArg (·.left) i.hom_inv_id
  have e₃ : a.left ≫ q' ≫ i.hom.left = q := by rw [← Category.assoc, ha, Category.assoc, e₁, Category.comp_id]
  refine ⟨⟨a, b, h.hom_ext ?_, h'.hom_ext ?_⟩, h.isMonHom h' i.inv a ha, e₃⟩
  · change (a.left ≫ b.left) ≫ q = 𝟙 _ ≫ q
    rw [Category.assoc, hb, e₃, Category.id_comp]
  · change (b.left ≫ a.left) ≫ q' = 𝟙 _ ≫ q'
    rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, e₂, Category.comp_id, Category.id_comp]

theorem card_of_fixed {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] [IsAlgClosed Ω] (A : AV K) (g n : ℕ)
    (hg : SmoothOfRelativeDimension g A.X.hom) (hn : (n : K) ≠ 0)
    (h : ∀ y : specAlong (algebraMap K Ω) ⟶ A.X, y ^ n = 1 → ∀ σ : Ω ≃ₐ[K] Ω, sp (σ : Ω →+* Ω) ≫ y.left = y.left) :
    Nat.card {y : A.Pt // y ^ n = 1} = n ^ (2 * g) := by
  rw [← MainClauses.AbelianCuspForms.count K Ω (algebraMap K Ω) A g n hg hn]
  let m : A.Pt →* (specAlong (algebraMap K Ω) ⟶ A.X) := pointsAlong A.X (algebraMap K K) (algebraMap K Ω) (algebraMap K Ω) rfl
  have hm : ∀ y, (m y).left = sp (algebraMap K Ω) ≫ y.left := fun _ => rfl
  have : Epi (sp (algebraMap K Ω)) := Flat.epi_of_flat_of_surjective _
  have hi : Function.Injective m := fun a b e =>
    Over.OverMorphism.ext ((cancel_epi (sp (algebraMap K Ω))).1 ((hm a).symm.trans ((congrArg (·.left) e).trans (hm b))))
  refine Nat.card_congr (Equiv.ofBijective (fun y => ⟨m y.1, by rw [← map_pow, y.2, map_one]⟩)
    ⟨fun a b e => Subtype.ext (hi (congrArg Subtype.val e)), fun ⟨y, hy⟩ => ?_⟩)
  have H : IsPullback (sp (algebraMap K Ω)) (𝟙 _) (𝟙 _) (sp (algebraMap K Ω)) := IsPullback.id_vert _
  obtain ⟨z, z₁, z₂⟩ := MainClauses.AbelianCuspForms.HomomorphismGaloisDescent.descend H A.X.hom y.left ((Over.w y).trans (Category.comp_id _).symm) fun σ s _ hs => by
    rw [Category.comp_id, Category.id_comp] at hs
    rw [hs]
    exact h y hy σ
  let z' : A.Pt := Over.homMk z (z₂.trans (Spec.map_id _).symm)
  have hz : m z' = y := Over.OverMorphism.ext z₁
  exact ⟨⟨z', hi (by rw [map_pow, hz, hy, map_one])⟩, Subtype.ext hz⟩

theorem isUnit_comap {K Ω : Type} [Field K] [Field Ω] (f : K →+* Ω) (O : ValuationSubring Ω) {n : ℕ} (h : IsUnit (n : O)) :
    IsUnit (n : O.comap f) := by
  obtain ⟨u, hu⟩ := h.exists_right_inv
  have h1 : (n : Ω) * u = 1 := by simpa using congrArg O.subtype hu
  have h2 : (n : K) ≠ 0 := fun e => left_ne_zero_of_mul_eq_one h1 (by rw [← map_natCast f, e, map_zero])
  have h3 : (n : K)⁻¹ ∈ O.comap f := by
    rw [ValuationSubring.mem_comap, map_inv₀, map_natCast, ← eq_inv_of_mul_eq_one_right h1]
    exact u.2
  refine IsUnit.of_mul_eq_one ⟨_, h3⟩ ((O.comap f).subtype_injective ?_)
  rw [map_mul, map_natCast, map_one]
  exact mul_inv_cancel₀ h2

theorem exists_point (ex : SExtend) (fr : SFrame) {g : ℕ} {U : Univ g 3} (V : VersalFamily.Versal U) {R K Ω : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Field Ω] [IsAlgClosed Ω] (h6 : IsUnit (6 : R))
    {φ : U.R →+* K} (F₀ : Fibre (toAbelianScheme U.𝒜) φ) (𝒜 : AbelianScheme R) (pr : F₀.B.X.left ⟶ 𝒜.X.left)
    (hpr : IsBaseChange (algebraMap R K) 𝒜.X F₀.B.X pr) (hg : SmoothOfRelativeDimension g 𝒜.X.hom) (e : K →+* Ω)
    (F : Fibre (toAbelianScheme U.𝒜) (e.comp φ)) : ∃ φ' : U.R →+* R, ∀ F' : Fibre (toAbelianScheme U.𝒜) ((e.comp (algebraMap R K)).comp φ'),
      ∃ j : F.B.X ≅ F'.B.X, IsMonHom j.hom ∧ Pulls j.hom.left (F'.pull U.𝒜.pol) (F.pull U.𝒜.pol) := by
  obtain ⟨𝓛, h𝓛, p₁⟩ := AbelianSchemePropertyBundle.exists_isInvertible_pullback_iso_of_isDiscreteValuationRing R K 𝒜.X.hom
    (MainClauses.AbelianCuspForms.to_bundle.2 R 𝒜) F₀.B.X.hom pr hpr.isPullback (F₀.pull U.𝒜.pol) (U.𝒜.pol_isInvertible.pullback F₀.pr)
  obtain ⟨q, hq, bq⟩ := cancel F₀.isBase F.isBase
  have b := MainClauses.AbelianCuspForms.base_change.2 _ _ _ _ _ _ _ _ _ _ hpr bq
  have p₂ : Pulls (q ≫ pr) 𝓛 (F.pull U.𝒜.pol) := Pulls.comp p₁ (Pulls.cancel ⟨Iso.refl _⟩ ⟨Iso.refl _⟩ hq)
  have h3 : ((3 : ℕ) : Ω) ≠ 0 := map_natCast (e.comp φ) 3 ▸ (U.good.1.map (e.comp φ)).ne_zero
  have t := ((VersalFamily.type VersalFamily.abelianScheme_fibre_properties VersalFamily.kernelCard g U.N 3 _ Ω U.𝒜 _ U.hN h3).2.1 F).1 (U.good.2 Ω _)
  obtain ⟨Y, i, hY, hi, p₃⟩ := fr R 𝒜 𝓛 g U.N U.hN h6 hg h𝓛 (ex R Ω 𝒜 𝓛 g _ ⟨F.B, _, b⟩ h6 hg h𝓛
    (e.injective.comp (IsFractionRing.injective R K)) (ofType_pull ⟨F.B, _, b⟩ h𝓛 p₂.some t))
  obtain ⟨φ', hp⟩ := (VersalFamily.versal VersalFamily.coords VersalFamily.invariant g 3 U V R Y).1 hY
  obtain ⟨r, br, p₄⟩ := isBaseChange hp
  refine ⟨φ', fun F' => ?_⟩
  obtain ⟨q', hq', bq'⟩ := cancel br F'.isBase
  obtain ⟨j, hj, ej⟩ := exists_iso b bq' i
  exact ⟨j, hj, Pulls.cancel (Pulls.comp p₃ (p₄.cancel ⟨Iso.refl _⟩ hq')) p₂ ej⟩

end FamilyNeronOggShafarevich
open FamilyNeronOggShafarevich

theorem hGoodRed (ℓ : ℕ) [Fact ℓ.Prime] (ine : AInertia) (nos : NeronOggShafarevichCriterion) (ex : SExtend) (fr : SFrame) (iso : FibreIsomorphismFrameChange ℓ) : HGoodRed ℓ := by
  rintro W g p v x e hv le on ⟨K, fin, mem, un⟩
  have le' : ℓ + 3 + 1 ≤ p := le
  have h1 : 1 < ℓ := (Fact.out : ℓ.Prime).one_lt
  obtain ⟨O, hO, -, unit, -⟩ := VersalFamily.val p v hv
  obtain ⟨L, hL, inert, _, _, _⟩ := ine p v O K hv hO fin
  have uℓ := isUnit_comap (algebraMap L Qbar) O (unit ℓ fun h => by have := Nat.le_of_dvd (by omega) h; omega)
  have u6 := isUnit_comap (algebraMap L Qbar) O (unit 6 fun h => by
    have := Nat.le_of_dvd (by omega) h
    obtain rfl : p = 6 := by omega
    exact absurd hv.prime (by norm_num))
  obtain ⟨φ, hφ⟩ := (((VersalFamily.on g 3 (W.U g)).2 L).1 fun i => ⟨x i, hL (mem i)⟩).1 fun f hf => L.val.injective
    ((DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i => (⟨x i, hL (mem i)⟩ : L)) L.val) f).trans ((on f hf).trans (map_zero _).symm))
  obtain rfl : x = (W.U g).co ((algebraMap L Qbar).comp φ) := funext fun i => congrArg Subtype.val (congrFun hφ i).symm
  obtain ⟨⟨F₀⟩, hF⟩ := (VersalFamily.abelianScheme_fibre_properties g _ _ (W.U g).𝒜).2.2 L φ
  obtain ⟨c, hc⟩ := VersalFamily.NumberFieldFibreAlgebraic.exists_points F₀ ((W.D g).fq ((algebraMap L Qbar).comp φ))
  obtain ⟨𝒜, pr, hpr, hg⟩ := nos (O.comap (algebraMap L Qbar)) L F₀.B g ℓ h1 uℓ (hF F₀).1 fun j =>
    card_of_fixed (Ω := Qbar) F₀.B g _ (hF F₀).1 (Nat.cast_ne_zero.2 (pow_ne_zero _ (by omega))) fun y hy σ => by
      obtain ⟨z, rfl⟩ := c.surjective y
      obtain ⟨a, rfl⟩ := ((VersalFamily.lift ℓ g _ ((W.D g).tate ((algebraMap L Qbar).comp φ))).2.2.1 z).2
        ⟨j, c.map_eq_one_iff.1 ((map_pow c _ _).trans hy)⟩
      have fix : σ.restrictScalars ℚ ∈ L.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha => σ.commutes ⟨a, ha⟩
      have one : (W.D g).gal _ _ = 1 := un _ (IntermediateField.fixingSubgroup_le hL fix) (inert _ fix)
      have hr : ((σ.restrictScalars ℚ : GalQ) : Qbar →+* Qbar) = (σ : Qbar →+* Qbar) := rfl
      have hs : (σ : Qbar →+* Qbar).comp (algebraMap L Qbar) = algebraMap L Qbar := RingHom.ext σ.commutes
      have h := (W.D g).gal_spec (σ.restrictScalars ℚ) ((algebraMap L Qbar).comp φ) a
      have m1 : (1 : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ_[ℓ]).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = 1 := Matrix.map_one _ rfl rfl
      rw [one, hr, ← RingHom.comp_assoc, hs, m1, one_mulVec] at h
      refine F₀.isBase.isPullback.hom_ext ((Category.assoc _ _ _).trans ?_) ((Category.assoc _ _ _).trans ?_)
      · exact (congrArg (sp (σ : Qbar →+* Qbar) ≫ ·) (hc _)).trans (h.symm.trans (hc _).symm)
      · refine (congrArg (sp (σ : Qbar →+* Qbar) ≫ ·) (Over.w (c _))).trans (Eq.trans ?_ (Over.w (c _)).symm)
        exact (Spec.map_comp (CommRingCat.ofHom (algebraMap L Qbar)) (CommRingCat.ofHom (σ : Qbar →+* Qbar))).symm.trans (congrArg sp hs)
  obtain ⟨φ', h⟩ := exists_point ex fr (W.versal g) (by simpa using u6) F₀ 𝒜 pr hpr hg (e.comp (algebraMap L Qbar)) ((W.D g).fc _)
  obtain ⟨j, hj, pj⟩ := h ((W.D g).fc _)
  obtain ⟨u, s, m⟩ := iso 3 W g _ _ j hj pj
  exact ⟨(W.U g).co (((algebraMap L Qbar).comp (algebraMap _ L)).comp φ'), u, s, (((VersalFamily.on g 3 (W.U g)).2 Qbar).1 _).2 ⟨_, rfl⟩,
    fun i => (hO _).1 ((W.U g).co φ' i).2, m⟩

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
