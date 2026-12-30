import Gln.Results.AllFields.NormalCone.ReductionToSmooth
import Gln.Results.AllFields.NormalCrossings.Statement
import Gln.Results.AllFields.WeightFiltration.GradedPieces
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.GeometricDual
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.Main

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Filter

namespace MainClauses.ArithmeticGeometry.Mixed

open _root_.MainClauses.ArithmeticGeometry.PureGeometricRepresentations Gr ToSmooth

namespace DeRham

variable {k : CharactersWithLocalConditions.Fld} {ℓ r : ℕ} [Fact ℓ.Prime] {A B : OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ]} {R : Rep k ℓ r}

def dualSpace (A : OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ]) : OperatorSpace Gal(CharactersWithLocalConditions.Qb/k) ℚ_[ℓ] := ⟨.of ℚ_[ℓ] (Module.Dual ℚ_[ℓ] A.V), fun g => Module.Dual.transpose (R := ℚ_[ℓ]) (A.act g⁻¹)⟩

theorem hasMatrix_dual (h : A.HasMatrix R) : (dualSpace A).HasMatrix (dual R) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b.dualBasis, fun g => ?_⟩
  change ((R g)⁻¹).val.transpose = (LinearMap.toMatrix b.dualBasis b.dualBasis (Module.Dual.transpose (R := ℚ_[ℓ]) (A.act g⁻¹))).map _
  rw [← map_inv, hb, LinearMap.toMatrix_transpose, Matrix.transpose_map]

theorem pairing (rep : IsRep B) (d : ℕ) (β : A.V →ₗ[ℚ_[ℓ]] B.V →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (inj : Function.Injective β)
    (h : ∀ g x y, cyclotomic k ℓ g ^ d * β (A.act g x) (B.act g y) = β x y) : A.IsSubquotient (negTateTwist (dualSpace B) d) := by
  refine filt.inj (B := negTateTwist (dualSpace B) d) β (fun g x => LinearMap.ext fun y => ?_) inj
  have back : B.act g (B.act g⁻¹ y) = y := by
    have := LinearMap.congr_fun (rep.2.2 g g⁻¹) y
    rw [mul_inv_cancel, rep.2.1] at this
    exact this.symm
  change β (A.act g x) y = (cyclotomic k ℓ g)⁻¹ ^ (d : ℤ) * β x (B.act g⁻¹ y)
  rw [← h g x, back, zpow_natCast, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero d (cyclotomic_ne_zero g))]

variable [NumberField k] {c : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k}

variable (c A) in
def IsGeo : Prop := ∃ (r : ℕ) (R : Rep k ℓ r), A.HasMatrix R ∧ Geo c R

theorem IsGeo.geo (h : IsGeo B c) (sq : A.IsSubquotient B) (m : A.HasMatrix R) : Geo c R :=
  have ⟨n, T, t, g⟩ := h
  ((st_image k c ℓ r n R T).2 (isImage sq t m)).1 g

theorem IsGeo.rep (h : IsGeo A c) : IsRep A :=
  have ⟨_, _, t, _⟩ := h
  isRep t

theorem IsGeo.sq (h : IsGeo B c) (sq : A.IsSubquotient B) : IsGeo A c :=
  have ⟨n, T, t⟩ := (h.rep.sq sq).matrix
  ⟨n, T, t, h.geo sq t⟩

theorem IsGeo.twist (h : IsGeo A c) (m : ℤ) : IsGeo (negTateTwist A m) c :=
  have ⟨n, T, t, g⟩ := h
  have ⟨T', tw⟩ := (st_twist k c ℓ n T m).1
  ⟨n, T', hasMatrix_tate t tw, ((st_twist k c ℓ n T m).2 T' tw).1 g⟩

theorem IsGeo.dual (h : IsGeo A c) : IsGeo (dualSpace A) c :=
  have ⟨n, _, t, g⟩ := h
  ⟨n, _, hasMatrix_dual t, DualFunctionalEquation.st_geometric k ℓ n _ g⟩

variable (core : St_Core) (all : St_All) (cont : St_Cont) (un : Unramified)
include core all cont un

theorem covered {Y : Scheme.{0}} (g : Y ⟶ Spec (.of k)) [IsProper g] (Q) (W : Y.Opens) (hQ : IsSmoothFamily Q g) (cov : IsCovered Q W) (i : ℕ) :
    IsGeo (relative g W ℓ i) c := by
  have hg : IsSeparatedOfFiniteType g := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨r, R, h, hc⟩ := (cont k ℓ g W hg (fun i => (all k ℓ g W hg i).elim fun _ x => x.1) i).2
  refine ⟨r, R, h, (st_geo k c ℓ r R).1.2 ⟨hc, ?_, core k ℓ g Q W hQ cov i r R c h⟩⟩
  obtain ⟨b, hb⟩ := h
  refine ((eventually_cofinite.1 ((un k Y g W hg).and (FontaineMazurTheory.Checks.DeRhamExamples.eventually_notMem ℓ k))).image HeightOneSpectrum.asIdeal).subset
    fun 𝔭 ⟨𝔓, max, lies, s, hs, ne⟩ => ?_
  have : 𝔭.IsMaximal := lies.over ▸ Ideal.isMaximal_under_of_isIntegral_of_isMaximal 𝔓
  refine ⟨⟨𝔭, this.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField this (RingOfIntegers.not_isField k)⟩,
    fun ⟨x, away⟩ => ne (Units.ext ((hb s).trans ?_)), rfl⟩
  rw [(x ℓ i away).2 𝔓 max lies s hs]
  exact mat_id b

variable (sp : St_Spaces) (nc : Resolution.St_NormalCrossings) (family : SchemeModifications.St_family)
include sp nc family

theorem compact (X : Variety k) (hX : IsIntegral X.Y) (U : X.Y.Opens) (ne : (U : Set X.Y).Nonempty) (i : ℕ) : IsGeo (relative X.g U ℓ i) c := by
  have := X.variety.1
  have := X.variety.isProper
  obtain ⟨Y, π, n, D, -, var, iso, snc, eq⟩ := nc k X.Y X.g X.d U hX X.variety.2 ne
    (by simpa using (inferInstance : SmoothOfRelativeDimension (0 + X.d) (U.ι ≫ X.g)))
  obtain ⟨Q, q1, q2, q3, q4⟩ := family k Y _ X.d n D var snc
  have := var.isProper
  have : IsProper π := .of_comp π X.g
  obtain ⟨e, he⟩ := (sp k ℓ).exc X.g π U i ⟨inferInstance, inferInstance, inferInstance⟩ (SchemeModifications.isRelProj var (𝟙 Y) π (Category.id_comp _)) iso
  refine (covered core all cont un (π ≫ X.g) Q _ ⟨⟨fun Z c h => (q1 Z c h).1, q2, q3⟩, fun Z c h => (q1 Z c h).2⟩
    ⟨n, _, _, fun a => q4 a ⊤ isClosed_univ, ?_⟩ i).sq (filt.inj _ he e.injective)
  have range (a) (V : (D a).subscheme.Opens) : Set.range (V.ι ≫ (D a).subschemeι) = (D a).subschemeι '' V := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
  simp only [range, eq, ← Scheme.IdealSheafData.range_subschemeι, TopologicalSpace.Opens.coe_top, Set.image_univ]

theorem opens (Y : Variety k) (hY : IsIntegral Y.Y) {O : Scheme.{0}} [Nonempty O] (j : O ⟶ Y.Y) [IsOpenImmersion j] (i : ℕ) : IsGeo (cohomology (j ≫ Y.g) ℓ i) c := by
  have h (i') : IsGeo (relative Y.g j.opensRange ℓ i') c := compact core all cont un sp nc family Y hY _ (Set.range_nonempty _) i'
  obtain le | lt := le_or_gt i (2 * Y.d)
  · obtain ⟨β, bij, hβ⟩ := (sp k ℓ).dual Y O j i (2 * Y.d - i) (by omega)
    exact ((h _).dual.twist Y.d).sq (pairing (h _).rep Y.d β bij.1 hβ)
  · have := (sp k ℓ).vanish Y j i lt
    exact (h 0).sq (filt.inj 0 (fun g _ => (map_zero _).symm) (Function.injective_of_subsingleton _))

theorem smooth {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (hf : IsSeparatedOfFiniteType f) [IsIntegral X] [Smooth f] (i : ℕ) : IsGeo (cohomology f ℓ i) c := by
  obtain ⟨d, Y, O, g, j, π, W, hg, hY, _, _, w, -, hm, hX, -⟩ := Proper.modification k f hf inferInstance
  have h : IsGeo (cohomology (j ≫ g) ℓ i) c := opens core all cont un sp nc family ⟨Y, g, d, hg⟩ hY j i
  rw [w] at h
  obtain ⟨e, he⟩ := (sp k ℓ).top f i
  exact (h.sq ((sp k ℓ).inj f d π W i hf (Chow.Dimension.smoothOfRelativeDimension f d hX) hm)).sq (filt.surj _ he e.surjective)

end DeRham

open DeRham in
theorem deRham (red : St_ToSmooth) (sp : St_Spaces) (nc : Resolution.St_NormalCrossings) (family : SchemeModifications.St_family) (core : St_Core) (all : St_All) (cont : St_Cont)
    (un : Unramified) : KisinDeRhamStatement := by
  intro k _ ℓ _ X f U hf i r R c h
  obtain ⟨O, g, m, hg, _, _, sq⟩ := red k f U hf
  have geo := ((DeRham.smooth core all cont un sp nc family (c := c) g hg _).sq (sq ℓ i)).twist (-m)
  rw [tate_tate, add_neg_cancel, tate_zero] at geo
  exact ((st_geo k c ℓ r R).1.1 (geo.geo (filt.inj .id (fun _ _ => rfl) Function.injective_id) h)).2.2

end MainClauses.ArithmeticGeometry.Mixed
