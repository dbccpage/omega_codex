import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Algebraisation.Defs

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian Matrix
open ShtukaTheory.Abelian (HomologyBasisIndex Same intMat)
open VersalFamily (Framed sp PP IsCoords)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace PolarisedTorusMember

theorem mul_congr {R : Type} [CommRing R] {A T : Scheme.{0}} {f : A ⟶ Spec (.of R)} (L : RelativeGroupLaw R f)
    {t t' : T ⟶ Spec (.of R)} (x : SchemeHomOver t f) (x' : SchemeHomOver t' f) (hx : x.1 = x'.1) :
    (L.mul t x x).1 = (L.mul t' x' x').1 := by
  obtain rfl : t = t' := by rw [← x.2, hx, x'.2]
  rw [Subtype.ext hx]

theorem eq_one {R : Type} [CommRing R] {A T : Scheme.{0}} {f : A ⟶ Spec (.of R)} (L : RelativeGroupLaw R f)
    {t : T ⟶ Spec (.of R)} (x : SchemeHomOver t f) (h : L.mul t x x = x) : x = L.one t := by
  have := L.mul_assoc t (L.inv t x) x x
  rw [h, L.inv_mul_cancel, L.one_mul] at this
  exact this

theorem same_of_coords (hC : VersalFamily.LCoords) {R : Type} [CommRing R] {n : ℕ} {y : Spec (.of ℂ) ⟶ PP R n} {P Q : Fin (n + 1) → ℂ}
    (h : IsCoords y P) (h' : IsCoords y Q) : Same P Q := by
  obtain ⟨c, hc⟩ := ((hC R ℂ n).2.2.2 y y P Q h h' rfl).1 rfl
  obtain ⟨i, -, -, h, -⟩ := h
  exact ⟨fun h0 => h.ne_zero (congrFun h0 i), c, hc⟩

theorem coords_of_same {R : Type} [CommRing R] {n : ℕ} {y : Spec (.of ℂ) ⟶ PP R n} {P Q : Fin (n + 1) → ℂ}
    (h : IsCoords y P) (hs : Same P Q) : IsCoords y Q := by
  obtain ⟨i, ψ, h1, h2, h3⟩ := h
  obtain ⟨-, c, rfl⟩ := hs
  have h4 : c * Q i ≠ 0 := h2.ne_zero
  refine ⟨i, ψ, h1, IsUnit.mk0 _ (right_ne_zero_of_mul h4), fun j => mul_left_cancel₀ (left_ne_zero_of_mul h4) ?_⟩
  have h5 : _ * (c * Q i) = c * Q j := h3 j
  rw [← h5]
  ring

theorem fibre (hC : VersalFamily.LCoords) (hP : SPoints) {g N : ℕ} {R : Type} [CommRing R] {𝒜 : Framed g N R} {φ : R →+* ℂ}
    {Y : Framed g N ℂ} (hY : FramedPolarisedAbelianScheme.IsPullback φ 𝒜 Y) {θ : AppellHumbert₂.E g → Fin (N + 1) → ℂ}
    (p : AppellHumbert₂.E g → SchemeHomOver (sp φ) 𝒜.f) (hs : Function.Surjective p) (h0 : 𝒜.L.mul _ (p 0) (p 0) = p 0)
    (hc : ∀ w, IsCoords ((p w).1 ≫ 𝒜.frame.toProj) (θ w)) :
    (∀ (y : SchemeHomOver (𝟙 _) Y.f) (P), IsCoords (y.1 ≫ Y.frame.toProj) P → ∃ w, Same P (θ w)) ∧
      ∀ P, IsCoords (origin Y) P → Same P (θ 0) := by
  obtain ⟨G, hG, hmul, -, -, hfr⟩ := hY
  have hfr' : Y.frame.toProj ≫ pmap φ N = G ≫ 𝒜.frame.toProj := hfr
  obtain ⟨q, hq⟩ : ∃ q : SchemeHomOver (𝟙 _) Y.f → SchemeHomOver (sp φ) 𝒜.f, ∀ y, (q y).1 = y.1 ≫ G :=
    ⟨fun y => ⟨y.1 ≫ G, by rw [Category.assoc, hG.w, ← Category.assoc, y.2, Category.id_comp]⟩, fun _ => rfl⟩
  have key (y : SchemeHomOver (𝟙 _) Y.f) (P w) (e : p w = q y) (h : IsCoords (y.1 ≫ Y.frame.toProj) P) : Same P (θ w) := by
    rw [hP.2.1 R ℂ ℂ N φ, Category.assoc, hfr', ← Category.assoc, ← hq, ← e] at h
    exact same_of_coords hC h (hc w)
  refine ⟨fun y P h => ?_, fun P h => key (Y.L.one _) P 0 ((eq_one _ _ h0).trans (eq_one _ _ (Subtype.ext ?_)).symm) h⟩
  · obtain ⟨w, e⟩ := hs (q y)
    exact ⟨w, key y P w e h⟩
  · have h1 := hmul (𝟙 _) (Y.L.one _) (Y.L.one _)
    rw [Y.L.one_mul] at h1
    exact ((hq _).trans (h1.trans (mul_congr 𝒜.L _ _ (hq _).symm))).symm

theorem analytic (hS : StSeries) {g n d : ℕ} (m : Par g n d) (hd : 0 < d) (hm : Good m) (z) : AnalyticAt ℂ (ProjectiveMapComplex m) z := by
  refine analyticAt_pi_iff.2 fun i => Finset.analyticAt_fun_sum _ fun c _ => analyticAt_const.mul ?_
  have h := ((hS g).2.2 d c hd).1 (m.1, z + m.2.1) hm.1
  have h' : AnalyticAt ℂ (fun w : Fin g → ℂ => (m.1, w + m.2.1)) z := analyticAt_const.prod (analyticAt_id.add analyticAt_const)
  exact AnalyticAt.comp (f := fun w : Fin g → ℂ => (m.1, w + m.2.1)) h h'

theorem framed (hS : StSeries) (h₁ : ChowTheoremLevelThree) (h₂ : AdditionFormulasLevelThree) (h₃ : AFrame) (h₄ : SImage) (h₅ : SGroup) (h₆ : ImageUniformisedByTorus) (h₇ : SFramed)
    {g n : ℕ} (m : Par g n 3) (hn : n + 1 = 3 ^ g) (hm : Good m) : ∃ Y : Framed g n ℂ, VersalFamily.Good 3 Y ∧
      (∀ z, ∃ y : SchemeHomOver (𝟙 _) Y.f, IsCoords (y.1 ≫ Y.frame.toProj) (ProjectiveMapComplex m z)) ∧ IsCoords (origin Y) (ProjectiveMapComplex m 0) := by
  obtain ⟨F, -, -, ⟨-, L, hL⟩, hF⟩ := h₃ g n m hn hm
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
  obtain ⟨Y, j, hY, hj, h0⟩ := h₇ g n 3 F _ u I.ι three_pos hn I.closed rfl hΩ fun w => hu w ▸ hco w
  have hz (z) : ((I.pt z).1 ≫ j.hom) ≫ Y.frame.toProj = (I.pt z).1 ≫ I.ι :=
    (Category.assoc _ _ _).trans (congrArg _ hj)
  refine ⟨Y, hY, fun z => ⟨⟨(I.pt z).1 ≫ j.hom, ?_⟩, ?_⟩, ?_⟩
  · rw [← Y.frame.toProj_π, ← Category.assoc, hz, Category.assoc]
    exact (I.pt z).2
  · exact (congrArg (IsCoords · (ProjectiveMapComplex m z)) (hz z)).mpr (I.coords z)
  · have h1 : u.e 0 = (I.pt 0).1 := (hu 0).trans (congrArg (fun z => (I.pt z).1) (map_zero L.symm))
    rw [h0, h1]
    exact I.coords 0

theorem chg_mul {g : ℕ} (Ω : AppellHumbert₂.Period g) (T Q : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) (a) : chg Ω (T * Q) a = chg Ω T (intMat ℝ Q *ᵥ a) := by
  have h : intMat ℝ (T * Q) = intMat ℝ T * intMat ℝ Q := Matrix.map_mul (f := Int.castRingHom ℝ)
  rw [chg, chg, h, mulVec_mulVec]

theorem chg_one {g : ℕ} (Ω : AppellHumbert₂.Period g) (a) : chg Ω 1 a = Ω a := by
  have h : intMat ℝ (1 : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [chg, h, one_mulVec]

theorem exists_std (hS : AppellHumbert₂.StSymplectic) {g : ℕ} {Ω : AppellHumbert₂.Period g} (hΩ : AppellHumbert₂.Principal Ω) : ∃ Q, IsUnit Q ∧ Std (chg Ω Q) := by
  obtain ⟨ψ, h1, hψ⟩ := hΩ
  obtain ⟨Q, hQ, hJ⟩ := hS g ψ (by
    ext i j
    have h1 := hψ (Pi.single i 1) (Pi.single j 1)
    have h2 := hψ (Pi.single j 1) (Pi.single i 1)
    rw [← inner_conj_symm, Complex.conj_im, h1] at h2
    have h3 : -(ψ i j : ℝ) = ψ j i := by simpa using h2
    have h4 : -ψ i j = ψ j i := by exact_mod_cast h3
    exact h4.symm) (h1 ▸ isUnit_one)
  refine ⟨Q, (isUnit_iff_isUnit_det Q).2 hQ, fun a b => ?_⟩
  have h2 : (intMat ℝ Q)ᵀ * intMat ℝ ψ * intMat ℝ Q = J (Fin g) ℝ := by
    have h3 := congrArg (fun M => M.map (Int.castRingHom ℝ)) hJ
    simp only [Matrix.map_mul] at h3
    refine h3.trans ?_
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply]
  rw [chg, chg, hψ, ← h2, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]

theorem norm_eq {g : ℕ} (L : AppellHumbert₂.E g ≃L[ℂ] AppellHumbert₂.E g) (h : ∀ x y, (inner ℂ (L x) (L y)).im = (inner ℂ x y).im) (x) : ‖L x‖ = ‖x‖ := by
  have h1 := h x (Complex.I • x)
  rw [map_smul, inner_smul_right, inner_smul_right, Complex.I_mul_im, Complex.I_mul_im] at h1
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) x]
  exact congrArg _ h1

end PolarisedTorusMember
open PolarisedTorusMember

theorem an : VersalFamilyInputs → SPoints → StSeries → StHom → ChowTheoremLevelThree → AdditionFormulasLevelThree → AFrame → SImage → SGroup → ImageUniformisedByTorus → SFramed → GoodLevelThreeParametersRealised := by
  rintro ⟨hC, -, -, -, hV, -⟩ hP hS hH h₁ h₂ h₃ h₄ h₅ h₆ h₇ ℓ _ g d U ζ ε D Φ W L rfl m hm
  obtain ⟨Y, hY, hz, h0⟩ := framed hS h₁ h₂ h₃ h₄ h₅ h₆ h₇ (n := U.N) m U.hN hm
  obtain ⟨φ, hφ⟩ := (hV g 3 U W ℂ Y).1 hY
  obtain ⟨z, rfl⟩ := L.φ.surjective φ
  obtain ⟨k₁, k₂⟩ := fibre hC hP hφ (L.pt z) (L.surj z) ((L.add z 0 0).symm.trans (congrArg _ (add_zero 0))) (L.coords z)
  refine ⟨z, hH g _ 3 (Φ.fr z) m three_pos hm (fun a => ?_) ?_⟩
  · obtain ⟨y, hy⟩ := hz (pos m.1 a)
    exact k₁ y _ hy
  · have : pos m.1 0 = 0 := by
      funext i
      simp [pos]
    rw [Pt, this]
    exact k₂ _ h0

theorem principal_torus_mem_family_of_period : AppellHumbert₂.StSymplectic → StPeriod → GoodLevelThreeParametersRealised → PrincipalTorusInLevelThreeFamily := by
  intro hS hP hA ℓ _ g d U ζ ε D Φ W K hd Ω hΩ
  obtain ⟨_, ⟨Q, rfl⟩, hQ⟩ := exists_std hS hΩ
  obtain ⟨⟨per, hper⟩, -⟩ := hP g
  obtain ⟨A, hAQ⟩ : ∃ A : (HomologyBasisIndex g → ℝ) →L[ℝ] AppellHumbert₂.E g, ⇑A = chg Ω Q.1 :=
    ⟨LinearMap.toContinuousLinearMap (Ω.toLinearMap ∘ₗ mulVecLin (intMat ℝ Q.1)), rfl⟩
  obtain ⟨hτ, ⟨-, L₁, hL₁⟩, -⟩ := hper A (hAQ ▸ hQ)
  obtain ⟨e⟩ : Nonempty (Fin (D.family.n + 1) ≃ (Fin g → Fin d)) := Fintype.card_eq.1 (by simp [Φ.card])
  obtain ⟨z, T, -, hT, ⟨hstd, L₂, hL₂⟩, -⟩ := hA ℓ g d U ζ ε D Φ W K hd (per A, 0, Pi.basisFun ℂ _ ∘ e)
    ⟨hτ, (Pi.basisFun ℂ _).linearIndependent.comp e e.injective⟩
  have h1 (a) : chg (Φ.fr z).Ω T a = (L₁.symm.trans L₂) (chg Ω Q.1 a) := by
    rw [hL₂, ← hAQ, hL₁]
    simp
  have h2 (a) : chg Ω Q.1 (intMat ℝ (Q⁻¹).1 *ᵥ a) = Ω a := by rw [← chg_mul, Units.mul_inv, chg_one]
  have h3 := norm_eq (L₁.symm.trans L₂) fun x y => by
    obtain ⟨a, rfl⟩ := Ω.surjective x
    obtain ⟨b, rfl⟩ := Ω.surjective y
    rw [← h2 a, ← h2 b, ← h1, ← h1, hstd, hQ]
  refine ⟨z, T * (Q⁻¹).1, ⟨(L₁.symm.trans L₂).toLinearEquiv, h3⟩, hT.mul (Q⁻¹).isUnit, fun a => ?_⟩
  rw [← Φ.period z, chg_mul, h1, h2]
  rfl

end AbelianMotives.ClassicalResults₂.SiegelFamily
