import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.SmoothIrreducible

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open ShtukaTheory.Abelian (Qbar Same)
open SiegelFamily (Frames Pts Link)
open SiegelFamily.AdditionGraphClosed (over_π coords_of_same same_of_coords sp_comp)
open VersalFamily (sp IsCoords Univ Data Fibre)

namespace DpOver

variable {ℓ : ℕ} [Fact ℓ.Prime] {g d : ℕ} {U : Univ g d} {ζ : ℕ → Qbar} {ε : ℤ} {D : Data ℓ U ζ ε} {Φ : Frames D.family d}

theorem eq_of_coords (hc : VersalFamily.LCoords) {s t : Spec (.of ℂ) ⟶ U.𝒜.A} {P} (h : s ≫ U.𝒜.f = t ≫ U.𝒜.f)
    (hs : IsCoords (s ≫ U.𝒜.frame.toProj) P) (ht : IsCoords (t ≫ U.𝒜.frame.toProj) P) : s = t := by
  have := U.𝒜.frame_isClosedImmersion
  refine (cancel_mono U.𝒜.frame.toProj).1 (((hc U.R ℂ U.N).2.2.2 _ _ _ _ hs ht ?_).2 ⟨1, by simp⟩)
  rw [Category.assoc, Category.assoc, U.𝒜.frame.toProj_π, h]

theorem pt_eq (hc : VersalFamily.LCoords) (L : Link Φ) (z : Pts D.family) (w) : (L.pt z w).1 = D.toChoice.up (L.φ z) w := by
  have h := D.theta_spec (L.φ z) w
  rw [L.co] at h
  refine eq_of_coords hc ((L.pt z w).2.trans (Eq.symm ?_)) (coords_of_same (L.coords z w) (Φ.theta z w)) h
  have e := (D.fc (L.φ z)).isBase.isPullback.w
  refine (Category.assoc _ _ _).trans ((congrArg (((D.unif (L.φ z)).e (.ofAdd w)).left ≫ ·) e).trans ?_)
  exact (CategoryTheory.Over.w_assoc ((D.unif (L.φ z)).e (.ofAdd w)) _).trans (sp_comp (L.φ z) (algebraMap ℂ ℂ))

theorem conjugate_point_iff_scheme_point (hc : VersalFamily.LCoords) (L : Link Φ) (z : Pts D.family) {σ : Aut} (h : sp σ.toRingHom ≫ sp (L.φ z) = sp (L.φ z)) (w w') :
    IsGaloisConjugatePoint (Φ.fr z) σ w w' ↔ (L.pt z w').1 = sp σ.toRingHom ≫ (L.pt z w).1 := by
  have k := (hc U.R ℂ U.N).2.1 ℂ σ.toRingHom _ _ (L.coords z w)
  rw [← Category.assoc] at k
  refine ⟨fun c => eq_of_coords hc ?_ (coords_of_same (L.coords z w') c) k, fun e => same_of_coords hc k (e ▸ L.coords z w')⟩
  rw [Category.assoc, (L.pt z w).2, (L.pt z w').2, h]

end DpOver
open DpOver

theorem sOver (hc : VersalFamily.LCoords) (hs : VersalFamily.AbelianSchemeFibreProperties) (ho : VersalFamily.LOn) (q : SiegelFamily.SEquations) (h₁ : VersalFamily.ChowLatticeMapIsHomomorphism) (h₂ : VersalFamily.LLinear) : MemberDefinedOverCoordinateField := by
  intro ℓ _ g d U ζ ε D Φ V L z k hz
  obtain ⟨Q⟩ := q ℓ g d U ζ ε D Φ V L
  have fx {σ : Aut} (h : Fix k σ) : σ.toRingHom.comp (L.φ z) = L.φ z := (ho g d U).1 ℂ (funext fun i => by
    have := h _ (hz i)
    rw [← L.co z] at this
    exact this)
  have fs {σ : Aut} (h : Fix k σ) : sp σ.toRingHom ≫ sp (L.φ z) = sp (L.φ z) := (sp_comp _ _).trans (congrArg sp (fx h))
  refine ⟨Φ.two, Φ.card, ⟨Q.D, Q.hilb z⟩, fun {σ} h w => ?_, fun {σ v v' w w'} h a b => ?_, fun {σ f M} h hM => ?_⟩
  · obtain ⟨w', e⟩ := L.surj z (GoodReductionJacobian.schemeHomOverComp (sp σ.toRingHom) (fs h) (L.pt z w))
    exact ⟨w', (conjugate_point_iff_scheme_point hc L z (fs h) w w').2 (congrArg Subtype.val e)⟩
  · have a' : GoodReductionJacobian.schemeHomOverComp (sp σ.toRingHom) (fs h) (L.pt z v) = L.pt z v' :=
      Subtype.ext ((conjugate_point_iff_scheme_point hc L z (fs h) v v').1 a).symm
    have b' : GoodReductionJacobian.schemeHomOverComp (sp σ.toRingHom) (fs h) (L.pt z w) = L.pt z w' :=
      Subtype.ext ((conjugate_point_iff_scheme_point hc L z (fs h) w w').1 b).symm
    have := U.𝒜.L.mul_natural _ _ (sp σ.toRingHom) (fs h) (L.pt z v) (L.pt z w)
    rw [a', b', ← L.add, ← L.add] at this
    exact (conjugate_point_iff_scheme_point hc L z (fs h) _ _).2 (congrArg Subtype.val this).symm
  · have p : (Φ.fr z).Ω = (D.unif (L.φ z)).period := by
      rw [Φ.period, ← D.period_spec, L.co]; rfl
    have s := (((hs g _ _ U.𝒜).2.2 ℂ (L.φ z)).2 (D.fc (L.φ z))).1
    rw [p] at hM ⊢
    obtain ⟨Ψ, m, hΨ⟩ := h₁ g g _ _ (D.unif (L.φ z)) (D.unif (L.φ z)) f M s s hM
    let F' : Fibre (VersalFamily.toAbelianScheme U.𝒜) (σ.toRingHom.comp (L.φ z)) := ⟨(D.fc (L.φ z)).B, (D.fc (L.φ z)).pr, by
      rw [fx h]; exact (D.fc (L.φ z)).isBase⟩
    obtain ⟨Ψ', m', mv⟩ := VersalFamily.ToriHomEmbeddingRigidity.exists_move σ.toRingHom (D.fc (L.φ z)) (D.fc (L.φ z)) F' F' Ψ m
    obtain ⟨f', M', h', hΨ'⟩ := h₂ g g _ _ (D.unif (L.φ z)) (D.unif (L.φ z)) Ψ' s s m'
    refine ⟨f', M', h', fun w w' c => (conjugate_point_iff_scheme_point hc L z (fs h) _ _).2 ?_⟩
    have c' := (conjugate_point_iff_scheme_point hc L z (fs h) w w').1 c
    rw [pt_eq hc, pt_eq hc] at c' ⊢
    exact (congrArg (D.fc (L.φ z)).pt (hΨ' w')).trans ((mv _ _ c').trans
      (congrArg (fun y => sp σ.toRingHom ≫ (D.fc (L.φ z)).pt y) (hΨ w).symm))

theorem over_holds : MemberDefinedOverCoordinateField := sOver VersalFamily.coords VersalFamily.abelianScheme_fibre_properties VersalFamily.on
  (SiegelFamily.sEquations SiegelFamily.complexMultiplicationInputs_holds₂ SiegelFamily.sHilb SiegelFamily.points_holds SiegelFamily.sOpen' (SiegelFamily.sLocal SiegelFamily.complexMultiplicationInputs_holds₂)) VersalFamily.chow_holds VersalFamily.linear

end AbelianMotives.ClassicalResults₂.PeriodTheorem
