import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.AdditionGraphClosed
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.HomogeneousCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.AbelianSchemeFibres
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.HomomorphismLatticeLinear
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.HomogeneousCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.FibreLine
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Pullback
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Sections

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix NeronModelInfra GoodReductionJacobian
open ShtukaTheory.Abelian (HomologyBasisIndex Same intMat)
open VersalFamily (AV Framed sp IsCoords Unif E)
open ComplexMultiplication (Mx)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Iso
open AppellHumbert₂ (pb CPt)

theorem exists_matrix {O A M κ : Type} [CommRing O] [CommRing A] [AddCommGroup M] [Module A M] [Fintype κ] [DecidableEq κ] (k : O →+* A)
    (σ τ : κ → M) (hσ : Function.Bijective fun c : κ → O => ∑ i, k (c i) • σ i) (hτ : Function.Surjective fun c : κ → O => ∑ i, k (c i) • τ i) :
    ∃ U : Matrix κ κ O, IsUnit U ∧ ∀ i, τ i = ∑ j, k (U i j) • σ j := by
  choose U hU using fun i => hσ.2 (τ i)
  choose V hV using fun i => hτ (σ i)
  refine ⟨.of U, (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse (B := .of V) (funext fun i => hσ.1 ?_)),
    fun i => (hU i).symm⟩
  have h : ∑ j, k ((1 : Matrix κ κ O) i j) • σ j = σ i := by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Matrix.one_apply_ne' hj, map_zero, zero_smul]) (by simp), Matrix.one_apply_eq,
      map_one, one_smul]
  refine Eq.trans ?_ ((hV i).trans h.symm)
  simp only [← hU, Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

theorem val_const {Z : Scheme.{0}} (f : Z ⟶ Spec (.of ℂ)) (y : CPt Z) (hy : y ≫ f = 𝟙 _) (c : ℂ) :
    AppellHumbert₂.val y ⊤ ((f.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of ℂ)).inv.hom c)) = c := by
  have hx : AppellHumbert₂.In y ⊤ := le_top
  have h0 (u : Spec (.of ℂ) ⟶ Spec (.of ℂ)) (hu : u = 𝟙 _) (e) : u.appLE ⊤ ⊤ e = 𝟙 _ := by
    subst hu
    exact Scheme.Hom.appLE_eq_app _
  have h1 : f.appLE ⊤ ⊤ le_top ≫ y.appLE ⊤ ⊤ hx = 𝟙 _ :=
    (Scheme.Hom.appLE_comp_appLE y f ⊤ ⊤ ⊤ le_top hx).trans (h0 _ hy _)
  have h2 : (Scheme.ΓSpecIso (.of ℂ)).inv ≫ (f.appLE ⊤ ⊤ le_top ≫ y.appLE ⊤ ⊤ hx) ≫ (Scheme.ΓSpecIso (.of ℂ)).hom = 𝟙 _ := by
    rw [h1, Category.id_comp, CategoryTheory.Iso.inv_hom_id]
  rw [AppellHumbert₂.val, dite_eq_left hx]
  exact congrArg (fun φ : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => φ.hom c) h2

theorem two_frames {g N : ℕ} {R : Type} [CommRing R] (X : Framed g N R) (ψ ψ' : R →+* ℂ) {Z : Scheme.{0}} (f : Z ⟶ Spec (.of ℂ))
    (p p' : Z ⟶ X.A) (hp : IsPullback p f X.f (sp ψ)) (hp' : IsPullback p' f X.f (sp ψ')) (c : pb p' X.pol ≅ pb p X.pol) :
    ∃ U : HomogeneousSquareMatrix N ℂ, IsUnit U ∧ ∀ y : CPt Z, y ≫ f = 𝟙 _ → ∃ P, IsCoords ((y ≫ p) ≫ X.frame.toProj) P ∧
      IsCoords ((y ≫ p') ≫ X.frame.toProj) (U *ᵥ P) := by
  have hb := (AbelianSchemePropertyBundle.sections_finite_projective_basis_pullback_universe_zero X.L X.bundle X.pol
    X.pol_isInvertible X.pol_veryAmple).2.2.1 X.frame.σ X.frame_basis ℂ
  let σ : Fin (N + 1) → Γ(pb p X.pol, ⊤) := fun i => Scheme.Modules.pullbackLocalSection p (X.frame.σ i)
  let σ' : Fin (N + 1) → Γ(pb p' X.pol, ⊤) := fun i => Scheme.Modules.pullbackLocalSection p' (X.frame.σ i)
  let k : ℂ →+* Γ(Z, ⊤) := (f.appLE ⊤ ⊤ le_top).hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom
  have hσ : Function.Bijective fun a : Fin (N + 1) → ℂ => ∑ i, k (a i) • σ i := hb ψ Z f p hp
  have hσ' : Function.Bijective fun a : Fin (N + 1) → ℂ => ∑ i, k (a i) • σ' i := hb ψ' Z f p' hp'
  obtain ⟨U, hU, hτ⟩ := exists_matrix k σ (fun i => c.hom.app ⊤ (σ' i)) hσ fun s => by
    obtain ⟨a, ha⟩ := hσ'.2 (c.inv.app ⊤ s)
    have h1 : c.hom.app ⊤ (c.inv.app ⊤ s) = s := congrArg (fun j : pb p X.pol ⟶ pb p X.pol => j.app ⊤ s) c.inv_hom_id
    refine ⟨a, Eq.trans ?_ ((congrArg (c.hom.app ⊤) ha).trans h1)⟩
    simp only [map_sum, Scheme.Modules.Hom.app_smul]
  refine ⟨U, hU, fun y hy => ?_⟩
  obtain ⟨V, s, hs, hV⟩ := AppellHumbert₂.line.exists_frame y (X.pol_isInvertible.pullback p)
  obtain ⟨ε, hε, -⟩ := AppellHumbert₂.line.exists_ev hs hV
  refine ⟨fun i => ε ⊤ (σ i), AppellHumbert₂.Lift.isCoords AppellHumbert₂.line X.frame ((AppellHumbert₂.pull AppellHumbert₂.line).push p X.pol_isInvertible hε).1, ?_⟩
  have h2 : (U *ᵥ fun i => ε ⊤ (σ i)) = fun i => ε ⊤ (c.hom.app ⊤ (σ' i)) := funext fun i => by
    rw [hτ, AppellHumbert₂.Sections.ev_sum hε]
    change ∑ j, U i j * ε ⊤ (σ j) = _
    exact Finset.sum_congr rfl fun j _ => ((hε.smul ⊤ (k (U i j)) (σ j)).trans (congrArg (· * _) (val_const f y hy (U i j)))).symm
  rw [h2]
  exact AppellHumbert₂.Lift.isCoords AppellHumbert₂.line X.frame ((AppellHumbert₂.pull AppellHumbert₂.line).push p' X.pol_isInvertible (AppellHumbert₂.line.iso c hε)).1

open MonObj in
theorem eq_one {g : ℕ} {B : AV ℂ} (u : Unif B g) (t : Mx g ℤ)
    (h : ∀ a, u.e (.ofAdd (u.period (intMat ℝ t *ᵥ a))) = u.e (.ofAdd (u.period a))) : t = 1 := by
  have h1 (a : HomologyBasisIndex g → ℝ) (i) : ∃ k : ℤ, (intMat ℝ t *ᵥ a - a) i = k := by
    refine (u.ker _).1 ?_ i
    rw [map_sub, ofAdd_sub, map_div, h, div_self']
  ext i j
  by_contra hne
  have h2 : ((t i j - (1 : Mx g ℤ) i j : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 hne)
  have h3 (x : ℝ) : (intMat ℝ t *ᵥ Pi.single j x - Pi.single j x : HomologyBasisIndex g → ℝ) i = ((t i j - (1 : Mx g ℤ) i j : ℤ) : ℝ) * x := by
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply, sub_mul, mul_comm x]
  obtain ⟨k, hk⟩ := h1 (Pi.single j (((t i j - (1 : Mx g ℤ) i j : ℤ) : ℝ)⁻¹ * 2⁻¹)) i
  rw [h3, mul_inv_cancel_left₀ h2] at hk
  have h4 : (1 : ℤ) = 2 * k := by
    have : (1 : ℝ) = 2 * k := by rw [← hk]; norm_num
    exact_mod_cast this
  omega

theorem exists_linear {g : ℕ} {B B' : AV ℂ} (u : Unif B g) (u' : Unif B' g) (i : B.X ≅ B'.X) (hB : SmoothOfRelativeDimension g B.X.hom)
    (hB' : SmoothOfRelativeDimension g B'.X.hom) (hi : IsMonHom i.hom) : ∃ (s : Mx g ℤ) (L : E g →L[ℂ] E g), IsUnit s ∧
      (∀ a, L (u.period a) = u'.period (intMat ℝ s *ᵥ a)) ∧ ∀ w, u'.e (.ofAdd (L w)) = u.e (.ofAdd w) ≫ i.hom := by
  obtain ⟨s, L, h₁, h₂⟩ := VersalFamily.linear g g B B' u u' i.hom hB hB' hi
  obtain ⟨s', L', h₃, h₄⟩ := VersalFamily.linear g g B' B u' u i.inv hB' hB inferInstance
  refine ⟨s, L, (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse (B := s') (eq_one u _ fun a => ?_)), h₁, h₂⟩
  have hm : intMat ℝ (s' * s) = intMat ℝ s' * intMat ℝ s := map_mul (Int.castRingHom ℝ).mapMatrix s' s
  rw [hm, ← mulVec_mulVec, ← h₃, h₄, ← h₁, h₂, Category.assoc, i.hom_inv_id, Category.comp_id]

end Iso

theorem sIso (ℓ : ℕ) [Fact ℓ.Prime] : FibreIsomorphismFrameChange ℓ := by
  rintro d W g φ φ' i hi ⟨c⟩
  have hd (ψ) := (((VersalFamily.abelianScheme_fibre_properties g _ _ (W.U g).𝒜).2.2 ℂ ψ).2 ((W.D g).fc ψ)).1
  obtain ⟨s, L, hs, h₁, h₂⟩ := Iso.exists_linear ((W.D g).unif φ) ((W.D g).unif φ') i (hd φ) (hd φ') hi
  have h₃ : CategoryTheory.IsIso i.hom.left := Functor.map_isIso (Over.forget _) i.hom
  have h₄ := (IsPullback.of_horiz_isIso (fst := i.hom.left) (snd := ((W.D g).fc φ).B.X.hom) (f := ((W.D g).fc φ').B.X.hom) (g := 𝟙 _)
    ⟨(Over.w _).trans (Category.comp_id _).symm⟩).paste_horiz ((W.D g).fc φ').isBase.isPullback
  rw [Category.id_comp] at h₄
  obtain ⟨γ, hγ, H⟩ := Iso.two_frames (W.U g).𝒜 φ φ' ((W.D g).fc φ).B.X.hom ((W.D g).fc φ).pr (i.hom.left ≫ ((W.D g).fc φ').pr)
    ((W.D g).fc φ).isBase.isPullback h₄ (((Scheme.Modules.pullbackComp i.hom.left ((W.D g).fc φ').pr).app _).symm ≪≫ c)
  have h₅ (a) : L ((W.D g).period ((W.U g).co φ) a) = (W.D g).period ((W.U g).co φ') (intMat ℝ s *ᵥ a) := by
    rw [(W.D g).period_spec, (W.D g).period_spec, h₁]
  have h₆ (w) : Same (γ *ᵥ (W.D g).theta ((W.U g).co φ) w) ((W.D g).theta ((W.U g).co φ') (L w)) := by
    obtain ⟨P, h₇, h₈⟩ := H (((W.D g).unif φ).e (.ofAdd w)).left ((Over.w _).trans (Spec.map_id _))
    have h₉ : (((W.D g).unif φ).e (.ofAdd w)).left ≫ i.hom.left ≫ ((W.D g).fc φ').pr = (W.D g).up φ' (L w) :=
      (Category.assoc _ _ _).symm.trans (congrArg ((W.D g).fc φ').pt (h₂ w)).symm
    obtain ⟨hne, e, he⟩ := SiegelFamily.AdditionGraphClosed.same_of_coords VersalFamily.coords ((W.D g).theta_spec φ w) h₇
    obtain ⟨hne', e', he'⟩ := SiegelFamily.AdditionGraphClosed.same_of_coords VersalFamily.coords
      ((congrArg (fun t => IsCoords (t ≫ (W.U g).𝒜.frame.toProj) (γ *ᵥ P)) h₉).mp h₈) ((W.D g).theta_spec φ' (L w))
    have he₀ : e ≠ 0 := fun h => hne (by rw [he, h, zero_smul])
    rw [he, mulVec_smul]
    exact ⟨smul_ne_zero he₀ hne', e * e', by rw [mul_smul, ← he']⟩
  refine ⟨γ, s, hs, hγ, ⟨L, h₅⟩, fun a => ?_⟩
  rw [add_zero]
  exact (congrArg (fun w => Same _ ((W.D g).theta ((W.U g).co φ') w)) (h₅ a)).mp (h₆ _)

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
