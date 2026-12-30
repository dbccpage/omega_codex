import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.UnramifiedCoordinatesTorsion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.FramedPolarised.PullbackExists
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Torsion.JacobianTorsionFiniteEtaleSubscheme

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian MvPolynomial
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar Family)
open VersalFamily (Framed sp PP IsCoords Univ Versal Data)

namespace GenericTorsionScheme

theorem lift_torsion {g N : ℕ} {S T : Type} [CommRing S] [CommRing T] {h : S →+* T} {Y : Framed g N S} {Y' : Framed g N T}
    (H : FramedPolarisedAbelianScheme.IsPullback h Y Y') {W : Scheme.{0}} (t' : W ⟶ Spec (.of T)) (t : W ⟶ Spec (.of S))
    (ht : t' ≫ sp h = t) (n : ℕ) (x : SchemeHomOver t Y.f) (hx : Y.L.nsmul t n x = Y.L.one t) :
    ∃ y : SchemeHomOver t' Y'.f, Y'.L.nsmul t' n y = Y'.L.one t' ∧
      (y.1 ≫ Y'.frame.toProj) ≫ pmap h N = x.1 ≫ Y.frame.toProj := by
  subst ht
  obtain ⟨gA, hg, hmul, -, -, hp⟩ := H
  let F (y : SchemeHomOver t' Y'.f) : SchemeHomOver (t' ≫ sp h) Y.f :=
    ⟨y.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, y.2]⟩
  have hF (a b) : F (Y'.L.mul t' a b) = Y.L.mul _ (F a) (F b) := Subtype.ext (hmul t' a b)
  have h1 : F (Y'.L.one t') = Y.L.one _ := by
    let _ := Y'.L.pointGroup t'
    let _ := Y.L.pointGroup (t' ≫ sp h)
    exact map_one (MonoidHom.mk' F hF)
  have hn (y) (k : ℕ) : F (Y'.L.nsmul t' k y) = Y.L.nsmul _ k (F y) := by
    induction k with
    | zero => rw [Y'.L.nsmul_zero, Y.L.nsmul_zero, h1]
    | succ k ih => rw [Y'.L.nsmul_succ, Y.L.nsmul_succ, hF, ih]
  have hi (a b) (e : F a = F b) : a = b := Subtype.ext (hg.hom_ext (congrArg Subtype.val e) (a.2.trans b.2.symm))
  let y : SchemeHomOver t' Y'.f := ⟨hg.lift x.1 t' x.2, hg.lift_snd _ _ _⟩
  have hy : y.1 ≫ gA = x.1 := hg.lift_fst _ _ _
  refine ⟨y, hi _ _ ?_, ?_⟩
  · rw [hn, h1, show F y = x from Subtype.ext hy, hx]
  · rw [Category.assoc, ← hy, Category.assoc]
    exact congrArg (y.1 ≫ ·) hp

variable {ℓ : ℕ} [Fact ℓ.Prime] {g d : ℕ} {U : Univ g d} {ζ : ℕ → Qbar} {ε : ℤ} {D : Data ℓ U ζ ε} {Φ : Frames D.family d}

theorem pt_torsion (L : Link Φ) (z) {N : ℕ} (hN : 0 < N) (a : HomologyBasisIndex g → ℤ) :
    U.𝒜.L.nsmul _ N (L.pt z ((Φ.fr z).Ω fun i => a i / N)) = U.𝒜.L.one _ := by
  have h1 : L.pt z 0 = U.𝒜.L.one _ := by
    let _ := U.𝒜.L.pointGroup (sp (L.φ z))
    exact map_one (MonoidHom.mk' (fun v : Multiplicative (AppellHumbert₂.E g) => L.pt z v.toAdd) fun v w => L.add z _ _)
  have hn (v) (k : ℕ) : L.pt z (k • v) = U.𝒜.L.nsmul _ k (L.pt z v) := by
    induction k with
    | zero => rw [zero_nsmul, h1, U.𝒜.L.nsmul_zero]
    | succ k ih => rw [succ_nsmul, L.add, ih, U.𝒜.L.nsmul_succ]
  rw [← hn, ← h1, L.eq_iff]
  refine ⟨a, ?_⟩
  rw [zero_add, ← map_nsmul, AppellHumbert₂.lat]
  congr 1
  funext i
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp only [Pi.smul_apply, nsmul_eq_mul]
  field_simp

def toBase (U : Univ g d) : U.R →+* MvPolynomial (Fin U.m) ℚ ⧸ U.base :=
  Ideal.quotientMap U.base (MvPolynomial.map (Int.castRingHom ℚ)) (Ideal.map_le_iff_le_comap.1 Ideal.le_radical)

def ev (z : Pts D.family) : MvPolynomial (Fin U.m) ℚ ⧸ U.base →+* ℂ :=
  Ideal.Quotient.lift U.base (aeval (z.1 : Fin U.m → ℂ) : MvPolynomial (Fin U.m) ℚ →ₐ[ℚ] ℂ).toRingHom z.2

theorem ev_comp (L : Link Φ) (z) : (ev z).comp (toBase U) = L.φ z := by
  refine Ideal.Quotient.ringHom_ext (ringHom_ext' (RingHom.ext_int _ _) fun i => ?_)
  refine Eq.trans ?_ (congrFun (L.co z) i).symm
  have (x : Fin U.m → ℂ) : aeval x (MvPolynomial.map (Int.castRingHom ℚ) (X i)) = x i := by rw [map_X, aeval_X]
  exact this z.1

end GenericTorsionScheme
open GenericTorsionScheme

theorem sTorsion : VersalFamilyInputs → SPoints → SLocal → STorsion := by
  intro _ hP hL ℓ _ g d U ζ ε D Φ _ L N hN
  obtain ⟨Y, hY⟩ := FramedPolarisedAbelianScheme.exists_framedPolarised_isPullback (toBase U) U.𝒜
  have hu : IsUnit (N : MvPolynomial (Fin U.m) ℚ ⧸ U.base) := by
    have := (Nat.cast_ne_zero.2 hN.ne' : (N : ℚ) ≠ 0).isUnit.map (algebraMap ℚ (MvPolynomial (Fin U.m) ℚ ⧸ U.base))
    rwa [map_natCast] at this
  obtain ⟨B, _, _, _, _, ι, hι, _, hB⟩ := AbelianSchemePropertyBundle.exists_finite_etale_isClosedImmersion_nsmul_eq_one_iff_of_isUnit
    Y.L Y.comm Y.bundle g Y.dim_fibre N hN hu
  have hβ (z : Pts D.family) (a : HomologyBasisIndex g → ℤ) : ∃ β : B →+* ℂ, β.comp (algebraMap _ B) = ev z ∧
      IsCoords (sp β ≫ ι ≫ Y.frame.toProj) ((Φ.fr z).tors N a) := by
    obtain ⟨y, hy, hc⟩ := lift_torsion hY (sp (ev z)) (sp (L.φ z)) (by rw [← Spec.map_comp, ← ev_comp]; rfl) N _ (pt_torsion L z hN a)
    obtain ⟨s, hs⟩ := (hB _ _ y).1 hy
    obtain ⟨β, rfl⟩ := Spec.map_surjective s
    refine ⟨β.hom, ?_, ?_⟩
    · have := y.2
      rw [← hs, Category.assoc, hι, ← Spec.map_comp] at this
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
    · rw [← Category.assoc, show sp β.hom ≫ ι = y.1 from hs]
      refine (hP.2.1 _ _ ℂ U.N (toBase U) _ _).2 ?_
      rw [hc]
      exact L.coords z _
  choose β hβ hc using hβ
  have := Y.frame_isClosedImmersion
  obtain ⟨⟨r, o, ho⟩, h₂⟩ := hL _ B U.N (algebraMap _ B) (ι ≫ Y.frame.toProj) (by rw [Category.assoc, Y.frame.toProj_π, hι])
  let i₁ : Algebra (MvPolynomial (Fin U.m) ℚ) B := ((algebraMap _ B).comp (Ideal.Quotient.mk U.base)).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin U.m) ℚ) (MvPolynomial (Fin U.m) ℚ ⧸ U.base) B := .of_algebraMap_eq' rfl
  have i₂ : Module.Finite (MvPolynomial (Fin U.m) ℚ) B := .trans (MvPolynomial (Fin U.m) ℚ ⧸ U.base) B
  have i₃ : Algebra.FormallyUnramified (MvPolynomial (Fin U.m) ℚ) B := .comp _ (MvPolynomial (Fin U.m) ℚ ⧸ U.base) B
  refine @UnramifiedTorsionCoordinates.torsion_of ℓ _ g d _ Φ N B _ i₁ i₂ i₃ β
    (fun z a p => RingHom.congr_fun (hβ z a) (Ideal.Quotient.mk U.base p)) (fun b i => ?_) ⟨r, o, fun z a => ?_⟩
  · obtain ⟨e, G, hG, h⟩ := h₂ inferInstance b i
    obtain ⟨G', hG', rfl⟩ := UnramifiedTorsionCoordinates.lift_form (Ideal.Quotient.mk U.base) Ideal.Quotient.mk_surjective hG
    refine ⟨e, G', hG', fun z a => (h ℂ (β z a) _ (hc z a)).trans ?_⟩
    rw [hβ]
    exact (eval₂_map _ _ _ _).trans (eval₂_eq_eval_map _ _ _)
  · obtain ⟨h, j, i, hj⟩ := ho ℂ (β z a) _ (hc z a)
    exact ⟨h, j, i, hj.ne_zero⟩

end AbelianMotives.ClassicalResults₂.SiegelFamily
