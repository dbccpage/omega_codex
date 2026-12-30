import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.SchemeStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.WeilPairingComparison
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.ClosedImage
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.DifferenceMorphism
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.KoizumiNormalGeneration
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Main

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
open ShtukaTheory.Abelian (HomologyBasisIndex Same)
open VersalFamily (sp PP IsCoords)
open AppellHumbert₂ (In val CPt)
open SiegelFamily SiegelFamily.PolarisedTorusMember

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Riemann

theorem exists_quotient {n k : ℕ} (hk : 0 < k) {p q : MvPolynomial (Fin (n + 1)) ℂ} (hp : p.IsHomogeneous k) (hq : q.IsHomogeneous k) :
    ∃ (U : (PP ℂ n).Opens) (s : Γ(PP ℂ n, U)), ∀ (y : CPt (PP ℂ n)) (x : Fin (n + 1) → ℂ), y ≫ ProjSpace.π ℂ n = 𝟙 _ → IsCoords y x →
      (In y U ↔ eval x q ≠ 0) ∧ (eval x q ≠ 0 → val y U s = eval x p / eval x q) := by
  have hq' : q ∈ homogeneousSubmodule (Fin (n + 1)) ℂ k := hq
  have hp' : p ∈ homogeneousSubmodule (Fin (n + 1)) ℂ k := hp
  have hp1 : p ∈ homogeneousSubmodule (Fin (n + 1)) ℂ (1 • k) := by rwa [one_smul]
  obtain ⟨s, hs⟩ := DifferenceMorphism.exists_chart (Proj.awayι _ q hq' hk) (Away.mk _ hq' 1 p hp1)
  refine ⟨_, s, fun y x hy hx => ⟨?_, fun h0 => ?_⟩⟩
  · rw [AppellHumbert₂.Sections.in_iff, Proj.opensRange_awayι]
    exact AnalyticImageIntegral.mem_basicOpen_iff hy hx hk hq
  obtain ⟨i, ψ, rfl, hu, hr⟩ := hx
  have hX := ProjSpace.X_mem_one ℂ n i
  have hψ : ψ.comp (algebraMap ℂ _) = RingHom.id ℂ := by
    rw [Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp, ← AnalyticImageIntegral.specMap_id_field] at hy
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hy)
  have h3 {r : MvPolynomial (Fin (n + 1)) ℂ} (hr' : r ∈ homogeneousSubmodule (Fin (n + 1)) ℂ k) :
      eval x r = ψ (Away.isLocalizationElem hX hr') * x i ^ k := by
    have h1 : r.IsHomogeneous k := hr'
    have h2 : Away.isLocalizationElem hX hr' = eval₂ (algebraMap ℂ _) (ProjSpace.ratio ℂ n i) (r ^ 1) :=
      AnalyticImageIntegral.mk_eq_eval₂ i (by simpa using h1) _
    rw [h2, pow_one, eval₂_comp_left, ← AnalyticImageIntegral.eval₂_scale _ _ _ h1, hψ, eval₂_id]
    exact congrArg (fun t => eval t r) (funext fun j => (hr j).symm)
  have ht : IsUnit (ψ (Away.isLocalizationElem hX hq')) := IsUnit.mk0 _ (left_ne_zero_of_mul (h3 hq' ▸ h0))
  obtain ⟨χ, hχ⟩ : ∃ χ : Away (homogeneousSubmodule (Fin (n + 1)) ℂ) (X i * q) →+* ℂ, χ.comp (awayMap _ hq' rfl) = ψ := by
    let := (awayMap (homogeneousSubmodule (Fin (n + 1)) ℂ) hq' (rfl : X i * q = X i * q)).toAlgebra
    have := Away.isLocalization_mul hX hq' (rfl : X i * q = X i * q) one_ne_zero
    exact ⟨IsLocalization.Away.lift _ ht, IsLocalization.Away.lift_comp _ ht⟩
  have e : sp ψ ≫ Proj.awayι _ (X i) hX one_pos = sp (χ.comp (awayMap _ hX (mul_comm (X i) q))) ≫ Proj.awayι _ q hq' hk := by
    rw [← hχ, sp, sp, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
      Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]
    rfl
  have e' : awayMap _ hX (mul_comm (X i) q) (Away.mk _ hq' 1 p hp1) * awayMap _ hq' rfl (Away.isLocalizationElem hX hq') =
      awayMap _ hq' rfl (Away.isLocalizationElem hX hp') := by
    apply HomogeneousLocalization.val_injective
    simp only [val_mul, awayMap_mk, Away.val_mk, Localization.mk_mul]
    rw [Localization.mk_eq_mk_iff]
    refine Localization.r_of_eq ?_
    simp only [Submonoid.coe_mul]
    ring
  rw [e, hs, eq_div_iff h0, h3 hq', h3 hp', ← mul_assoc, ← hχ]
  exact congrArg (· * x i ^ k) ((map_mul χ _ _).symm.trans (congrArg χ e'))

theorem exists_witness_of_groupLaw {g : ℕ} (A : AppellHumbert₂.AV g) (u : AppellHumbert₂.Unif A) : ∃ (Y : VersalFamily.AV ℂ) (w : VersalFamily.Unif Y g) (j : Y.X.left ⟶ A.A),
    SmoothOfRelativeDimension g Y.X.hom ∧ w.period = u.Ω ∧ ∀ a, (upt w a).left ≫ j = u.e (u.Ω a) := by
  obtain ⟨h₁, h₂, hL⟩ := MainClauses.AbelianCuspForms.of_bundle.1 ℂ A.A A.f A.L A.bundle
  let Y : VersalFamily.AV ℂ := @MainClauses.AbelianCuspForms.AbelianVariety.mk ℂ _ (Over.mk A.f) A.L.grpObjOverMk h₁ h₂
  obtain ⟨g', hg, -, -⟩ := MainClauses.AbelianCuspForms.dimension ℂ Y
  have e : g' = g := by
    have := ((MainClauses.AbelianCuspForms.to_bundle.1 ℂ Y).2.2.2 g' hg (IsLocalRing.closedPoint ℂ)).symm.trans (A.dim (IsLocalRing.closedPoint ℂ))
    exact_mod_cast this
  subst e
  have hL' : (AppellHumbert₂.abelianVarietyOf Y hg).L = A.L := hL
  let u' : AppellHumbert₂.Unif (AppellHumbert₂.abelianVarietyOf Y hg) := ⟨u.Ω, u.pt, u.surj, fun v w => by rw [hL']; exact u.add v w, u.eq_iff, u.hol, u.chart⟩
  exact ⟨Y, AppellHumbert₂.Bridge.toPeriodUniformisation u', 𝟙 A.A, hg, rfl, fun a => Category.comp_id _⟩

end Riemann
open Riemann

theorem stRiemann_of (hS : StSeries) (h₀ : ANormal) (h₁ : ChowTheoremLevelThree) (h₂ : AdditionFormulasLevelThree) (h₃ : AFrame) (h₄ : SImage) (h₅ : SGroup) (h₆ : ImageUniformisedByTorus) :
    StRiemann := by
  intro g τ hτ
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = 3 ^ g := ⟨3 ^ g - 1, Nat.sub_add_cancel (Nat.one_le_pow _ _ three_pos)⟩
  obtain ⟨e⟩ : Nonempty (Fin (n + 1) ≃ (Fin g → Fin 3)) := Fintype.card_eq.1 (by simp [hn])
  obtain ⟨γ, hm⟩ : ∃ γ, Good ((τ, 0, γ) : Par g n 3) :=
    ⟨Pi.basisFun ℂ _ ∘ e, hτ, (Pi.basisFun ℂ _).linearIndependent.comp e e.injective⟩
  set m : Par g n 3 := (τ, 0, γ)
  obtain ⟨F, -, -, ⟨hstd, L, hL⟩, hF⟩ := h₃ g n m hn hm
  have hsame (z) : Same (ProjectiveMapComplex m z) (F.θ (L z)) := by
    obtain ⟨a, rfl⟩ := (((hS g).2.2 3 0 three_pos).2 m.1 hm.1).1.2 z
    rw [← hL]
    exact hF a
  obtain ⟨I⟩ := h₄ g n (ProjectiveMapComplex m) (analytic hS m three_pos hm) (fun z => (hsame z).1) (h₁ g n m hn hm)
  obtain ⟨law, hc, hb, hadd⟩ := h₅ _ n (ProjectiveMapComplex m) I (h₂ g n m hn hm)
  have hco (w) : IsCoords ((I.pt (L.symm w)).1 ≫ I.ι) (F.θ w) := by
    have := coords_of_same (I.coords (L.symm w)) (hsame _)
    rwa [L.apply_symm_apply] at this
  obtain ⟨hd, u, hΩ, hu⟩ := h₆ g n 3 F ⟨I.Z, I.ι, I.closed, I.integral, fun w => I.pt (L.symm w), I.surj.comp L.symm.surjective, hco⟩
    law hc hb fun z w => (congrArg I.pt (map_add L.symm z w)).trans (hadd _ _)
  obtain ⟨Y, w, j, hY, hw, hj⟩ := exists_witness_of_groupLaw _ u
  rw [funext (chg_one F.Ω), ← hΩ] at hstd hL
  have hpt (a) : (upt w a).left ≫ j ≫ I.ι = (I.pt (pos τ a)).1 ≫ I.ι := by
    have h1 : (upt w a).left ≫ j = (I.pt (L.symm (u.Ω a))).1 := (hj a).trans (hu _)
    rw [hL, L.symm_apply_apply] at h1
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ I.ι) h1)
  have form (c c' : Fin g → Fin 4) : ∃ Q : MvPolynomial (Fin (n + 1)) ℂ, Q.IsHomogeneous 4 ∧
      ∀ z, eval (ProjectiveMapComplex m z) Q = classicalThetaSeries 4 c τ z * classicalThetaSeries 4 c' τ z * classicalThetaSeries 4 c' τ z := by
    have cl (c : Fin g → Fin 4) := (((hS g).2.2 4 c four_pos).2 τ hτ).2 0
    have k := KoizumiNormalGeneration.cl_mul (w := 0) (by simp) (KoizumiNormalGeneration.cl_mul (w := 0) (by simp) (cl c) (cl c')) (cl c')
    obtain ⟨Q, hQ, h⟩ := h₀ g n m hn hm 4 _ four_pos k
    exact ⟨Q, hQ, fun z => by simpa using (h z).symm⟩
  refine ⟨Y, w, hY, hw ▸ ⟨hstd, L, hL⟩, fun c c' => ?_⟩
  obtain ⟨p, hp, ep⟩ := form c c'
  obtain ⟨q, hq, eq⟩ := form c' c'
  obtain ⟨U, s, hs⟩ := exists_quotient four_pos hp hq
  refine ⟨(j ≫ I.ι) ⁻¹ᵁ U, (j ≫ I.ι).app U s, fun a => ?_⟩
  obtain ⟨k₁, k₂⟩ := hs _ _ ((Category.assoc _ _ _).trans (I.pt (pos τ a)).2) (I.coords _)
  rw [← hpt, eq] at k₁ k₂
  rw [AppellHumbert₂.Sections.val_comp, ep] at k₂
  have h0 := Complex.exp_ne_zero (4 * Real.pi * Complex.I * quad τ a)
  refine ⟨k₁.trans (by simp [P]), fun h => ?_⟩
  have h1 : classicalThetaSeries 4 c' τ (pos τ a) ≠ 0 := right_ne_zero_of_mul h
  refine (k₂ (mul_ne_zero (mul_ne_zero h1 h1) h1)).trans ?_
  rw [P, P, mul_div_mul_left _ _ h0, mul_div_mul_right _ _ h1, mul_div_mul_right _ _ h1]

end AbelianMotives.ClassicalResults₂.HalfTwist₂
