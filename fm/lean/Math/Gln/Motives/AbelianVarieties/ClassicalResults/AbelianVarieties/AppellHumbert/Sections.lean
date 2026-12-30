import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.Defs
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjPresentation.PreimageBasicOpen
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.ExistsFrameMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.RationalPoints.SectionThroughClosedPoint
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.ReducedOfSmooth

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open ShtukaTheory.Abelian CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
  NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation AlgebraicGeometry.RiemannForm
open scoped Classical

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Sections

variable {A B : Scheme.{0}}

theorem in_iff (x : CPt A) (U : A.Opens) : In x U ↔ x (IsLocalRing.closedPoint ℂ) ∈ U := by
  constructor
  · intro h
    exact h (Set.mem_univ (IsLocalRing.closedPoint ℂ))
  · intro h p _
    have hp : p = IsLocalRing.closedPoint ℂ := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    subst hp
    exact h

theorem in_top (x : CPt A) : In x ⊤ := fun _ _ => trivial

theorem val_ne_iff {x : CPt A} {U : A.Opens} (h : In x U) (a : Γ(A, U)) : val x U a ≠ 0 ↔ In x (A.basicOpen a) := by
  have hb := Scheme.basicOpen_appLE x ⊤ U h a
  rw [top_inf_eq] at hb
  have hv : val x U a = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (x.appLE U ⊤ h a) := dif_pos h
  have hinv : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (val x U a) = x.appLE U ⊤ h a := by
    rw [hv, ← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
  constructor
  · intro hne
    have hu : IsUnit (x.appLE U ⊤ h a) := by
      rw [← hinv]
      exact (IsUnit.mk0 _ hne).map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
    rw [Scheme.basicOpen_of_isUnit _ hu] at hb
    exact hb.le
  · intro hin h0
    rw [h0, map_zero] at hinv
    rw [← hinv, Scheme.basicOpen_zero] at hb
    have : (⊤ : (Spec (CommRingCat.of ℂ)).Opens) ≤ ⊥ := hb ▸ hin
    exact this (Set.mem_univ (IsLocalRing.closedPoint ℂ))

theorem val_comp (x : CPt A) (φ : A ⟶ B) (U : B.Opens) (a : Γ(B, U)) :
    val (x ≫ φ) U a = val x (φ ⁻¹ᵁ U) (φ.app U a) := by
  by_cases h : In (x ≫ φ) U
  · have h' : In x (φ ⁻¹ᵁ U) := h
    have hv : val (x ≫ φ) U a = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((x ≫ φ).appLE U ⊤ h a) := dif_pos h
    have hv' : val x (φ ⁻¹ᵁ U) (φ.app U a) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (x.appLE (φ ⁻¹ᵁ U) ⊤ h' (φ.app U a)) := dif_pos h'
    rw [hv, hv', Scheme.Hom.comp_appLE, CommRingCat.comp_apply]
  · have h' : ¬ In x (φ ⁻¹ᵁ U) := h
    have hv : val (x ≫ φ) U a = 0 := dif_neg h
    have hv' : val x (φ ⁻¹ᵁ U) (φ.app U a) = 0 := dif_neg h'
    rw [hv, hv']

theorem eq_zero_of_val {g : ℕ} (X : AV g) (U : X.A.Opens) (a : Γ(X.A, U))
    (h : ∀ x : Pt X.f, In x.1 U → val x.1 U a = 0) : a = 0 := by
  have := X.bundle.smooth
  have : IsReduced X.A := isReduced_of_smooth_of_field X.f
  have : JacobsonSpace X.A := LocallyOfFiniteType.jacobsonSpace X.f
  apply eq_zero_of_basicOpen_eq_bot
  rw [← TopologicalSpace.Opens.not_nonempty_iff_eq_bot]
  intro hne
  obtain ⟨p, hp, hc⟩ := nonempty_inter_closedPoints hne (X.A.basicOpen a).isOpen.isLocallyClosed
  obtain ⟨z, hz⟩ := exists_over_hom_base_closedPoint_eq_of_isClosed_singleton ℂ X.f p hc
  let x : Pt X.f := ⟨z.left, (Over.w z).trans (Spec.map_id _).symm⟩
  have hx : In x.1 (X.A.basicOpen a) := (in_iff _ _).2 (hz ▸ hp)
  have hU : In x.1 U := (in_iff _ _).2 (X.A.basicOpen_le a ((in_iff _ _).1 hx))
  exact (val_ne_iff hU a).2 hx (h x hU)

theorem eq_zero (h1 : StLine) {g : ℕ} {X : AV g} {𝓛 : X.A.Modules} (s : Γ(𝓛, ⊤)) (hL : IsInvertible 𝓛)
    (h : ∀ x : Pt X.f, ∃ ε, IsEv x.1 𝓛 ε ∧ ε ⊤ s = 0) : s = 0 := by
  choose U t hU ht using hL.exists_isFrameOn_monoidalV2
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨𝓛.presheaf, 𝓛.isSheaf⟩ : TopCat.Sheaf Ab X.A) U ⊤ (fun _ => homOfLE le_top)
    (fun p _ => TopologicalSpace.Opens.mem_iSup.2 ⟨p, hU p⟩) s 0 fun p => ?_
  change 𝓛.presheaf.map (homOfLE (le_top : U p ≤ ⊤)).op s = 𝓛.presheaf.map (homOfLE (le_top : U p ≤ ⊤)).op 0
  rw [map_zero]
  obtain ⟨a, ha⟩ := (ht p le_rfl le_rfl).2 (𝓛.presheaf.map (homOfLE (le_top : U p ≤ ⊤)).op s)
  have ha' : a • 𝓛.presheaf.map (homOfLE (le_refl (U p))).op (t p) =
    𝓛.presheaf.map (homOfLE (le_top : U p ≤ ⊤)).op s := ha
  have h0 : a = 0 := by
    refine eq_zero_of_val X _ a fun x hx => ?_
    obtain ⟨ε, hε, hs⟩ := h x
    have e := congrArg (ε (U p)) ha'
    rw [hε.smul, hε.res _ _ _ _ hx, hε.res _ _ _ _ hx, hs] at e
    exact (mul_eq_zero.1 e).resolve_right (h1.frame_ne (ht p) hx hε)
  rw [← ha', h0, zero_smul]

theorem ev_sum {x : CPt A} {𝓛 : A.Modules} {ε : SectionEvaluation₂ 𝓛} (hε : IsEv x 𝓛 ε) (U : A.Opens) {ι : Type} (S : Finset ι)
    (s : ι → Γ(𝓛, U)) : ε U (∑ i ∈ S, s i) = ∑ i ∈ S, ε U (s i) :=
  map_sum (AddMonoidHom.mk' (ε U) (hε.add U)) s S

theorem indep (h1 : StLine) (h4 : StUnif) {g : ℕ} {X : AV g} {u : Unif X} {𝓛 : X.A.Modules} {τ : E g → SectionEvaluation₂ 𝓛} {m : ℕ}
    (σ : Fin m → Γ(𝓛, ⊤)) (hL : IsInvertible 𝓛) (hτ : TrivOn Set.univ u.e 𝓛 τ) (hσ : X.Indep σ) :
    LinearIndependent ℂ fun i v => τ v ⊤ (σ i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have : c = 0 := by
    refine hσ c (eq_zero h1 _ hL fun x => ?_)
    obtain ⟨v, rfl⟩ := u.surj x
    have hε := hτ.isEv v trivial
    refine ⟨τ v, hε, ?_⟩
    rw [ev_sum hε]
    have e := congrFun hc v
    rw [Finset.sum_apply] at e
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e
    rw [hε.smul, h4.const]
    rfl
  exact fun i => congrFun this i

section Coord

variable {f : A ⟶ Spec (CommRingCat.of ℂ)} {𝓛 : A.Modules} {N : ℕ} (P : ProjPresentation 𝓛 f N) {x : CPt A} {ε : SectionEvaluation₂ 𝓛}

abbrev chart (N : ℕ) (i : Fin (N + 1)) :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (MvPolynomial.X i)

theorem ne_of_in (h1 : StLine) (hε : IsEv x 𝓛 ε) {i : Fin (N + 1)} (hi : In (x ≫ P.toProj) (chart N i)) :
    ε ⊤ (P.σ i) ≠ 0 := by
  have hi' : In x (P.toProj ⁻¹ᵁ chart N i) := hi
  have hf : IsFrameOn (P.σ i) (P.toProj ⁻¹ᵁ chart N i) := fun W _ hW => P.frame i W hW
  have := h1.frame_ne (hf.map (homOfLE (le_top : P.toProj ⁻¹ᵁ chart N i ≤ ⊤))) hi' hε
  rwa [hε.res _ _ _ _ hi'] at this

theorem val_ratio (hε : IsEv x 𝓛 ε) {i : Fin (N + 1)} (hi : In (x ≫ P.toProj) (chart N i)) (j : Fin (N + 1)) :
    val (x ≫ P.toProj) (chart N i) (Proj.awayToSection _ (MvPolynomial.X i) (ProjSpace.ratio ℂ N i j)) * ε ⊤ (P.σ i) =
      ε ⊤ (P.σ j) := by
  have hi' : In x (P.toProj ⁻¹ᵁ chart N i) := hi
  have e := congrArg (ε _) (P.app_ratio_smul i j)
  rw [hε.smul, hε.res _ _ _ _ hi', hε.res _ _ _ _ hi'] at e
  rw [val_comp]
  exact e

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_ProjPresentation_mem_preimage_basicOpen_iff.AlgebraicGeometry.Scheme.Modules.PresChart
  (exists_mem_basicOpen_X isUnit_germ_ratio_iff)

theorem exists_in : ∃ i, In (x ≫ P.toProj) (chart N i) := by
  obtain ⟨i, hi⟩ := exists_mem_basicOpen_X ℂ N ((x ≫ P.toProj) (IsLocalRing.closedPoint ℂ))
  exact ⟨i, (in_iff _ _).2 hi⟩

theorem in_of_ne (hε : IsEv x 𝓛 ε) {i : Fin (N + 1)} (hi : ε ⊤ (P.σ i) ≠ 0) : In (x ≫ P.toProj) (chart N i) := by
  obtain ⟨j, hj⟩ := exists_in P (x := x)
  rw [← val_ratio P hε hj i] at hi
  have hb := (in_iff _ _).1 ((val_ne_iff hj _).1 (left_ne_zero_of_mul hi))
  have hj' := (in_iff _ _).1 hj
  rw [Scheme.mem_basicOpen _ _ _ hj'] at hb
  exact (in_iff _ _).2 ((isUnit_germ_ratio_iff ℂ N i j _ hj').1 hb)

end Coord

end Sections

open Sections in
theorem sections (h1 : StLine) (h4 : StUnif) : StSections where
  eq_zero s hL h := Sections.eq_zero h1 s hL h
  indep σ hL hτ hσ := Sections.indep h1 h4 σ hL hτ hσ
  coord P _ _ hε := by
    refine ⟨?_, fun i => ⟨⟨in_of_ne P hε, ne_of_in P h1 hε⟩, fun j hi => ?_⟩⟩
    · obtain ⟨i, hi⟩ := exists_in P
      exact ⟨i, ne_of_in P h1 hε hi⟩
    · exact eq_div_of_mul_eq hi (val_ratio P hε (in_of_ne P hε hi) j)

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
