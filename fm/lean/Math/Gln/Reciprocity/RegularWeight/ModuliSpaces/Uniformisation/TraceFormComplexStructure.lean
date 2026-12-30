import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.AnalyticData
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.RationalForm
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.ComplexTorusLattice
import Gln.Reciprocity.RegularWeight.ModuliSpaces.Uniformisation.MajorantPositivity
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open NumberField Matrix Complex
noncomputable section
namespace IwahoriModel.TraceFormUniformisation
open _root_.UnitaryCusps _root_.IwahoriModel.UnIff
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup in
theorem adele_div {a : Ad F} (h : ∀ n : ℕ, 0 < n → ∃ r ∈ finiteIntegralAdeles F, a = n • r) : a = 0 := by
  refine FiniteAdeleRing.ext _ fun u => ?_
  by_contra c
  have p0 : 0 < Ideal.absNorm u.asIdeal := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 u.ne_bot)
  have p1 : Valued.v ((Ideal.absNorm u.asIdeal : ℕ) : Ew F u) < 1 := by
    rw [← map_natCast (algebraMap F (Ew F u)), v_alg, ← map_natCast (algebraMap (𝓞 F) F),
      HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact Ideal.absNorm_mem _
  obtain ⟨n, hn⟩ := exists_pow_lt₀ p1 (Units.mk0 (Valued.v (a u)) ((Valuation.ne_zero_iff _).2 c))
  obtain ⟨r, hr, rfl⟩ := h _ (pow_pos p0 n)
  refine hn.not_ge ?_
  rw [Units.val_mk0, ← ev_apply, map_nsmul, nsmul_eq_mul, map_mul, Nat.cast_pow, map_pow]
  exact mul_le_of_le_one_right' (hr u)
theorem lam_div (c : UnitaryPELSetting F) {a : c.D.V} (h : ∀ n : ℕ, 0 < n → ∃ l ∈ c.D.Λ, a = n • l) : a = 0 := by
  obtain ⟨M, hM, hK⟩ := DefiniteUnitaryGroup.den_cpt (omH F) isOpen_integralAdelicVectors exists_nsmul_mem_integralAdelicVectors c.Λ_cpt
  have e : c.eV (M • a) = 0 := by
    rw [map_nsmul]
    funext i
    refine adele_div fun n hn => ?_
    obtain ⟨l, hl, rfl⟩ := h n hn
    refine ⟨(M • c.eV l) i, hK _ ⟨l, hl, rfl⟩ i (Set.mem_univ _), ?_⟩
    rw [map_nsmul, smul_comm]; rfl
  have e' : M • a = 0 := c.eV.injective (by rw [e, map_zero])
  rw [← Nat.cast_smul_eq_nsmul ℚ] at e'
  exact (smul_eq_zero.1 e').resolve_left (Nat.cast_ne_zero.2 hM.ne')
theorem add_lam (c : UnitaryPELSetting F) (f : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ c.D.V) (h : ∀ y, f y ∈ c.D.Λ) (y) : f y = 0 :=
  lam_div c fun n hn => ⟨f ((n : F)⁻¹ • y), h _, by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul F, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_smul]⟩
theorem xi_ne (c : UnitaryPELSetting F) : c.ξ ≠ 0 := fun h => by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  simpa [h] using c.ξ_im w
theorem trace_one {b : F} (hb : b ≠ 0) : ∃ a : F, Algebra.trace ℚ F (b * a) = 1 := by
  refine ⟨b⁻¹ * algebraMap ℚ F (Module.finrank ℚ F : ℚ)⁻¹, ?_⟩
  rw [mul_inv_cancel_left₀ hb, Algebra.trace_algebraMap, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]
theorem dot_single (M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F) (a : F) (i j) :
    star (Pi.single i (star a) : UnitaryLift.EvenUnitaryIndex Rank.r → F) ⬝ᵥ (M *ᵥ Pi.single j 1) = a * M i j := by
  have : star (Pi.single i (star a) : UnitaryLift.EvenUnitaryIndex Rank.r → F) = Pi.single i a := by
    funext k; rcases eq_or_ne k i with rfl | hk <;> simp [*]
  rw [this, Matrix.mulVec_single_one, single_dotProduct]; rfl
theorem trace_form_zero {ξ : F} (hξ : ξ ≠ 0) {M : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F}
    (h : ∀ y y', Algebra.trace ℚ F (ξ * (star y ⬝ᵥ (M *ᵥ y'))) = 0) : M = 0 := by
  ext i j
  by_contra n
  obtain ⟨a, ha⟩ := trace_one (mul_ne_zero hξ n)
  have := h (Pi.single i (star a)) (Pi.single j 1)
  rw [dot_single, show ξ * (a * M i j) = ξ * M i j * a by ring, ha] at this
  exact one_ne_zero this
theorem form_one (c : UnitaryPELSetting F) : ∃ y y', Algebra.trace ℚ F (scaledHermitianForm c y y') = 1 := by
  have n : (UnitaryLift.EvenFormMatrix Rank.r F) (Sum.inl ⟨0, Rank.pos⟩) (Sum.inr ⟨0, Rank.pos⟩) ≠ 0 := by simp [UnitaryLift.EvenFormMatrix]
  obtain ⟨a, ha⟩ := trace_one (mul_ne_zero (xi_ne c) n)
  refine ⟨Pi.single (Sum.inl ⟨0, Rank.pos⟩) (star a), Pi.single (Sum.inr ⟨0, Rank.pos⟩) 1, ?_⟩
  rw [scaledHermitianForm, dot_single, ← ha]; congr 1; ring
theorem sim_map {γ : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F} {t : ℚ} (h : γᴴ * UnitaryLift.EvenFormMatrix Rank.r F * γ = (t : F) • UnitaryLift.EvenFormMatrix Rank.r F)
    (w : InfinitePlace F) : (γ.map w.embedding)ᴴ * Sfm ℂ * γ.map w.embedding = (t : ℂ) • Sfm ℂ := by
  have := congrArg (fun M => M.map w.embedding) h
  simp only [Matrix.map_mul, ComplexPointsUniformised.conjTranspose_map_complexEmbedding, sh_map, Matrix.map_smul' _ _ _ (map_mul _)] at this
  rw [this, map_ratCast]
theorem projection_mul_self_eq {z : Matrix BlockIndex₅ (Fin Rank.r) ℂ} (hN : IsUnit (zᴴ * Sfm ℂ * z).det) : frameOrthogonalProjection z * z = z := by
  have : (zᴴ * Sfm ℂ * z)⁻¹ * (zᴴ * Sfm ℂ * z) = 1 := Matrix.nonsing_inv_mul _ hN
  calc frameOrthogonalProjection z * z = z * ((zᴴ * Sfm ℂ * z)⁻¹ * (zᴴ * Sfm ℂ * z)) := by simp only [frameOrthogonalProjection, Matrix.mul_assoc]
    _ = z := by rw [this, Matrix.mul_one]
theorem proj_of_J {z z' : Matrix BlockIndex₅ (Fin Rank.r) ℂ} {D : Matrix BlockIndex₅ BlockIndex₅ ℂ} (hJ : D * planeComplexStructure z = planeComplexStructure z' * D) :
    D * frameOrthogonalProjection z = frameOrthogonalProjection z' * D := by
  unfold planeComplexStructure at hJ
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul] at hJ
  have h1 := smul_right_injective _ I_ne_zero hJ
  have h2 := sub_left_injective h1
  exact smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) h2
theorem frame_of_J {z z' : Matrix BlockIndex₅ (Fin Rank.r) ℂ} {D G : Matrix BlockIndex₅ BlockIndex₅ ℂ} (hDG : D * G = 1)
    (hN' : IsUnit (z'ᴴ * Sfm ℂ * z').det) (hJ : D * planeComplexStructure z = planeComplexStructure z' * D) :
    ∃ h : Matrix (Fin Rank.r) (Fin Rank.r) ℂ, h.det ≠ 0 ∧ z' = D * z * h := by
  have e : z' = D * z * ((zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ * G * z') := by
    calc z' = frameOrthogonalProjection z' * D * G * z' := by rw [Matrix.mul_assoc _ D, hDG, Matrix.mul_one, projection_mul_self_eq hN']
      _ = D * frameOrthogonalProjection z * G * z' := by rw [proj_of_J hJ]
      _ = _ := by simp only [frameOrthogonalProjection, Matrix.mul_assoc]
  refine ⟨_, fun h0 => ?_, e⟩
  have : z'ᴴ * Sfm ℂ * z' = z'ᴴ * Sfm ℂ * (D * z) * ((zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ * G * z') := by
    rw [Matrix.mul_assoc _ (D * z)]; exact congrArg _ e
  rw [this, det_mul, h0, mul_zero] at hN'
  exact not_isUnit_zero hN'
theorem proj_frame {z : Matrix BlockIndex₅ (Fin Rank.r) ℂ} {D : Matrix BlockIndex₅ BlockIndex₅ ℂ} {h : Matrix (Fin Rank.r) (Fin Rank.r) ℂ} {c : ℂ}
    (hc : c ≠ 0) (hD : Dᴴ * Sfm ℂ * D = c • Sfm ℂ) (hN : IsUnit (zᴴ * Sfm ℂ * z).det) (hh : IsUnit h.det) :
    frameOrthogonalProjection (D * z * h) * D = D * frameOrthogonalProjection z := by
  set N := zᴴ * Sfm ℂ * z with hNd
  have e0 : (D * z * h)ᴴ * Sfm ℂ * D = c • (hᴴ * (zᴴ * Sfm ℂ)) := by
    rw [conjTranspose_mul, conjTranspose_mul]
    calc _ = hᴴ * (zᴴ * (Dᴴ * Sfm ℂ * D)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hD, Matrix.mul_smul, Matrix.mul_smul]
  have e1 : (D * z * h)ᴴ * Sfm ℂ * (D * z * h) = c • (hᴴ * N * h) := by
    calc _ = ((D * z * h)ᴴ * Sfm ℂ * D) * z * h := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [e0]; simp only [Matrix.smul_mul, Matrix.mul_assoc, hNd]
  have hh' : IsUnit (hᴴ).det := by rw [det_conjTranspose]; exact hh.star
  have i1 : h⁻¹ * h = 1 := Matrix.nonsing_inv_mul _ hh
  have i2 : h * h⁻¹ = 1 := Matrix.mul_nonsing_inv _ hh
  have i3 : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul _ hN
  have i4 : (hᴴ)⁻¹ * hᴴ = 1 := Matrix.nonsing_inv_mul _ hh'
  have e2 : (c • (hᴴ * N * h))⁻¹ = c⁻¹ • (h⁻¹ * N⁻¹ * (hᴴ)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    calc _ = h⁻¹ * (N⁻¹ * (((hᴴ)⁻¹ * hᴴ) * N)) * h := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [i4, Matrix.one_mul, i3, Matrix.mul_one, i1]
  calc frameOrthogonalProjection (D * z * h) * D = D * z * h * (c⁻¹ • (h⁻¹ * N⁻¹ * (hᴴ)⁻¹)) * ((D * z * h)ᴴ * Sfm ℂ * D) := by
        rw [frameOrthogonalProjection, e1, e2]; simp only [Matrix.mul_assoc]
    _ = D * z * (h * h⁻¹) * N⁻¹ * ((hᴴ)⁻¹ * hᴴ) * (zᴴ * Sfm ℂ) := by
        rw [e0]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.mul_assoc]
    _ = D * frameOrthogonalProjection z := by rw [i2, i4, Matrix.mul_one, Matrix.mul_one, frameOrthogonalProjection, ← hNd]; simp only [Matrix.mul_assoc]
theorem J_frame {z : Matrix BlockIndex₅ (Fin Rank.r) ℂ} {D : Matrix BlockIndex₅ BlockIndex₅ ℂ} {h : Matrix (Fin Rank.r) (Fin Rank.r) ℂ} {c : ℂ}
    (hc : c ≠ 0) (hD : Dᴴ * Sfm ℂ * D = c • Sfm ℂ) (hN : IsUnit (zᴴ * Sfm ℂ * z).det) (hh : IsUnit h.det) :
    planeComplexStructure (D * z * h) * D = D * planeComplexStructure z := by
  unfold planeComplexStructure
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    proj_frame hc hD hN hh]
theorem traceForm_similitude_apply (c : UnitaryPELSetting F) {γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} {t : ℚ} (h : γ.valᴴ * UnitaryLift.EvenFormMatrix Rank.r F * γ.val = (t : F) • UnitaryLift.EvenFormMatrix Rank.r F)
    (v v' : HSp F) : archRiemannForm c (ComplexPointsUniformised.gR γ v) (ComplexPointsUniformised.gR γ v') = t * archRiemannForm c v v' := by
  rw [archRiemannForm_apply, archRiemannForm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have e : star (ComplexPointsUniformised.gR γ v w) ⬝ᵥ (Sfm ℂ *ᵥ ComplexPointsUniformised.gR γ v' w) = (t : ℂ) * (star (v w) ⬝ᵥ (Sfm ℂ *ᵥ v' w)) := by
    change star (γ.val.map w.embedding *ᵥ v w) ⬝ᵥ (Sfm ℂ *ᵥ (γ.val.map w.embedding *ᵥ v' w)) = _
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, sim_map h, smul_mulVec,
      dotProduct_smul, smul_eq_mul]
  set X := star (v w) ⬝ᵥ (Sfm ℂ *ᵥ v' w)
  have e2 : w.embedding c.ξ * ((t : ℂ) * X) = ((t : ℝ) : ℂ) * (w.embedding c.ξ * X) := by push_cast; ring
  rw [placePairing, placePairing, e, e2, re_ofReal_mul]; ring
end IwahoriModel.TraceFormUniformisation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
open Complex Multiplicative
noncomputable section
namespace IwahoriModel.TraceFormUniformisation
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Un _root_.UnitaryShimuraModels.Cl _root_.UnitaryShimuraModels.Lvc _root_.UnitaryCusps _root_.IwahoriModel.UnIff _root_.IwahoriModel.ComplexPointsUniformised
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
structure PtData (c : UnitaryPELSetting F) (p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC) (Z : UnitaryCusps.InfiniteFrame F) (x : GUa F) (s : ℝ) where
  Γ : Submodule ℤ (Fin c.D.g → ℂ)
  e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)
  h : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e
  jR : HSp F ≃ₗ[ℝ] (Fin c.D.g → ℂ)
  hJ : ∀ v, jR (frameComplexStructure Z v) = -(I • jR v)
  mem : ∀ y, jR (archimedeanEmbeddingVector y) ∈ Γ ↔ thetaX c x y ∈ c.D.Λ
  all : ∀ z ∈ Γ, ∃ y, jR (archimedeanEmbeddingVector y) = z
  eta : ∀ y, p.μ.η (thetaX c x y) = pt h (jR (archimedeanEmbeddingVector y))
  E : (Fin c.D.g → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) →ₗ[ℝ] ℝ
  rf : UnitarySimilitudeShimura.RForm Γ E
  pe : UnitarySimilitudeShimura.HasWeilPairingOfForm s p.X.f p.X.L Γ e p.L E
  r : ℚ
  r_pos : 0 < r
  form : ∀ v v', E (jR v) (jR v') = r * archRiemannForm c v v'
theorem form_ext {B B' : HSp F →ₗ[ℝ] HSp F →ₗ[ℝ] ℝ} (h : ∀ y y', B (archimedeanEmbeddingVector y) (archimedeanEmbeddingVector y') = B' (archimedeanEmbeddingVector y) (archimedeanEmbeddingVector y')) :
    B = B' :=
  LinearMap.ext_on span_range_archEmbedding_eq_top (by
    rintro _ ⟨y, rfl⟩
    exact LinearMap.ext_on span_range_archEmbedding_eq_top (by rintro _ ⟨y', rfl⟩; exact h y y'))
theorem zero_of_rat {b : ℝ} (h : ∀ t : ℚ, ∃ k : ℤ, (t : ℝ) * b = k) : b = 0 := by
  obtain ⟨k, hk⟩ := h 1
  rw [Rat.cast_one, one_mul] at hk
  by_contra n
  have k0 : (k : ℝ) ≠ 0 := hk ▸ n
  obtain ⟨l, hl⟩ := h (1 / (2 * k))
  rw [hk] at hl
  push_cast at hl
  have : (1 : ℝ) = 2 * l := by field_simp at hl; linarith
  have : (1 : ℤ) = 2 * l := by exact_mod_cast this
  omega
section
variable {c : UnitaryPELSetting F} {p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC} {x : GUa F} {Γ : Submodule ℤ (Fin c.D.g → ℂ)}
  {e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)}
theorem weil_theta (h : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e) {s : ℝ} {E : (Fin c.D.g → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) →ₗ[ℝ] ℝ}
    {ζ : Multiplicative RatModInt →* ℂˣ}
    (hz : ∀ (a a' : c.D.V) (z z' : Fin c.D.g → ℂ), p.μ.η a = pt h z → p.μ.η a' = pt h z' →
      ∀ n : ℕ, 0 < n → n • z ∈ Γ → n • z' ∈ Γ →
      (ζ (ofAdd (c.D.ψ (n • a) a')) : ℂ) = exp (2 * Real.pi * I * (s * (n * E z z') : ℝ)))
    (jm : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (Fin c.D.g → ℂ)) (tor : ∀ y, ∃ n : ℕ, 0 < n ∧ n • jm y ∈ Γ)
    (eta : ∀ y, p.μ.η (thetaX c x y) = pt h (jm y)) (y y') :
    (ζ (ofAdd (c.D.ψ (thetaX c x y) (thetaX c x y'))) : ℂ) = exp (2 * Real.pi * I * (s * E (jm y) (jm y') : ℝ)) := by
  obtain ⟨n, hn, k⟩ := tor y
  obtain ⟨n', hn', k'⟩ := tor y'
  have hm := Nat.mul_pos hn hn'
  replace k : (n * n') • jm y ∈ Γ := by rw [mul_comm, mul_smul]; exact Γ.nsmul_mem k _
  replace k' : (n * n') • jm y' ∈ Γ := by rw [mul_smul]; exact Γ.nsmul_mem k' _
  generalize n * n' = m at *
  have dv : ∀ y : UnitaryLift.EvenUnitaryIndex Rank.r → F, ∃ y₁, m • y₁ = y := fun y =>
    ⟨(m : F)⁻¹ • y, by rw [← Nat.cast_smul_eq_nsmul F, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_smul]⟩
  obtain ⟨y, rfl⟩ := dv y
  obtain ⟨y', rfl⟩ := dv y'
  rw [map_nsmul, ← mul_smul] at k k'
  have := hz _ _ _ _ (eta y) (eta y') _ (Nat.mul_pos hm hm) k k'
  simp only [map_nsmul, AddMonoidHom.nsmul_apply, LinearMap.smul_apply, mul_smul] at this ⊢
  rw [this]; congr 1; simp only [nsmul_eq_mul]; push_cast; ring
end
theorem form_mult (A : (UnitaryLift.EvenUnitaryIndex Rank.r → F) → (UnitaryLift.EvenUnitaryIndex Rank.r → F) → ℚ) (B : (UnitaryLift.EvenUnitaryIndex Rank.r → F) → (UnitaryLift.EvenUnitaryIndex Rank.r → F) → ℝ)
    (sA : ∀ (t : ℚ) y y', A (t • y) y' = t * A y y') (sB : ∀ (t : ℚ) y y', B (t • y) y' = t * B y y')
    {s : ℝ} (hs : s = 1 ∨ s = -1)
    (P : ∀ y y' y₂ y₂', A y y' = A y₂ y₂' → ∃ k : ℤ, s * B y y' = s * B y₂ y₂' + k)
    {y₀ y₀' : UnitaryLift.EvenUnitaryIndex Rank.r → F} (h1 : A y₀ y₀' = 1) (y y') : B y y' = B y₀ y₀' * A y y' := by
  have s0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have : s * (B y y' - B y₀ y₀' * A y y') = 0 := zero_of_rat fun t => by
    obtain ⟨k, hk⟩ := P (t • y) y' ((t * A y y') • y₀) y₀' (by rw [sA, sA, h1, mul_one])
    refine ⟨k, ?_⟩
    rw [sB, sB] at hk
    push_cast at hk
    linear_combination hk
  have := (mul_eq_zero.1 this).resolve_left s0
  linarith
theorem ex_data (un0 : DifferentialInducesHom) {s : ℝ} (hs : s = 1 ∨ s = -1) (un1 : UnitarySimilitudeShimura.WeilPairingFromForm s) (ent : IwahoriModel.SG.Entry) {c : UnitaryPELSetting F}
    {p : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC} {Z : UnitaryCusps.InfiniteFrame F} {x : GUa F} (hZ : IsNeg Z) (hU : IsUniformisedBy c p Z x) :
    Nonempty (PtData c p Z x s) := by
  obtain ⟨Γ, e, jR, h, hJ, mem, all, eta⟩ := hU
  have hJ' : ∀ v, jR (frameComplexStructure Z v) = -(I • jR v) := fun v => by
    rw [← hJ]; congr 1
  have eta' : ∀ y, p.μ.η (thetaX c x y) = pt h (jR (archimedeanEmbeddingVector y)) := fun y =>
    Subtype.ext ((eta y).trans (pt_val h _).symm)
  obtain ⟨E, rf, pe⟩ := exists_riemannForm_pairing c p h un0 hs un1 ent
  obtain ⟨ζ, hζ, hz⟩ := exists_weilPairing_eq_exp_riemannForm c p h pe
  let jm : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (Fin c.D.g → ℂ) := jR.toLinearMap.toAddMonoidHom.comp archEmbeddingAddHom
  have jacquetMap_equivariant : ∀ y, jm y = jR (archimedeanEmbeddingVector y) := fun y => rfl
  have tor : ∀ y, ∃ n : ℕ, 0 < n ∧ n • jm y ∈ Γ := fun y => by
    obtain ⟨n, hn, k⟩ := torsion_exists_nsmul_mem_adelicPullbackLattice c x y
    exact ⟨n, hn, by rw [← map_nsmul]; exact (mem _).2 k⟩
  have W := weil_theta (x := x) h hz jm tor eta'
  obtain ⟨q, u, hq, hu⟩ := form_split c x
  let A : (UnitaryLift.EvenUnitaryIndex Rank.r → F) → (UnitaryLift.EvenUnitaryIndex Rank.r → F) → ℚ := fun y y' => q * Algebra.trace ℚ F (scaledHermitianForm c y y')
  let B : (UnitaryLift.EvenUnitaryIndex Rank.r → F) → (UnitaryLift.EvenUnitaryIndex Rank.r → F) → ℝ := fun y y' => E (jm y) (jm y')
  have hA : ∀ y y', (A y y' : ℝ) = q * archRiemannForm c (archimedeanEmbeddingVector y) (archimedeanEmbeddingVector y') := fun y y' => by
    simp only [A]; push_cast; rw [archRiemannForm_archEmbedding]
  have sA : ∀ (t : ℚ) y y', A (t • y) y' = t * A y y' := fun t y y' => by
    have : ((A (t • y) y' : ℚ) : ℝ) = ((t * A y y' : ℚ) : ℝ) := by
      push_cast; rw [hA, hA, archEmbedding_rat_smul_real, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    exact_mod_cast this
  have sB : ∀ (t : ℚ) y y', B (t • y) y' = t * B y y' := fun t y y' => by
    simp only [B, jacquetMap_equivariant]
    rw [archEmbedding_rat_smul_real, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have P : ∀ y y' y₂ y₂', A y y' = A y₂ y₂' → ∃ k : ℤ, s * B y y' = s * B y₂ y₂' + k := fun y y' y₂ y₂' hh => by
    have e1 : c.D.ψ (thetaX c x y) (thetaX c x y') = c.D.ψ (thetaX c x y₂) (thetaX c x y₂') := by
      rw [hu, hu]; exact congrArg _ (congrArg _ hh)
    have e2 := (W y y').symm.trans ((congrArg (fun a => (ζ (ofAdd a) : ℂ)) e1).trans (W y₂ y₂'))
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 e2
    refine ⟨k, ?_⟩
    have n0 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have : ((s * B y y' : ℝ) : ℂ) = ((s * B y₂ y₂' + k : ℝ) : ℂ) := by
      apply mul_left_cancel₀ n0
      push_cast at hk ⊢
      linear_combination hk
    exact_mod_cast this
  obtain ⟨y₀, y₀', h1⟩ := form_one c
  have h2 : A ((q⁻¹ : ℚ) • y₀) y₀' = 1 := by
    rw [sA]; simp only [A]; rw [h1, mul_one, inv_mul_cancel₀ hq.ne']
  set y₁ := (q⁻¹ : ℚ) • y₀ with hy₁
  have key := form_mult A B sA sB hs P h2
  set r₀ := B y₁ y₀' with hr₀
  have hf := form_ext (B := E.compl₁₂ jR.toLinearMap jR.toLinearMap) (B' := (r₀ * q) • archRiemannForm c) fun y y' => by
    have := key y y'
    rw [hA] at this
    simp only [LinearMap.compl₁₂_apply, LinearMap.smul_apply, smul_eq_mul, LinearEquiv.coe_coe]
    rw [← jacquetMap_equivariant, ← jacquetMap_equivariant]
    exact this.trans (by ring)
  have hform : ∀ v v', E (jR v) (jR v') = r₀ * q * archRiemannForm c v v' := fun v v' => by
    simpa using LinearMap.congr_fun₂ hf v v'
  have hv : archimedeanEmbeddingVector y₁ ≠ 0 := fun e0 => by
    have := hA y₁ y₀'
    rw [h2, e0] at this
    simp at this
  have pos := archRiemannForm_neg_complexStructure_pos hZ c hv
  have a := rf.2 (jR (archimedeanEmbeddingVector y₁)) (by simpa using hv)
  rw [show I • jR (archimedeanEmbeddingVector y₁) = jR (-(frameComplexStructure Z (archimedeanEmbeddingVector y₁))) by rw [map_neg, hJ', neg_neg], hform] at a
  have rq : 0 < r₀ * q := pos_of_mul_pos_left a pos.le
  obtain ⟨n, hn, k⟩ := tor y₁
  obtain ⟨n', hn', k'⟩ := tor y₀'
  obtain ⟨z, hzz⟩ := rf.1.int _ k _ k'
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have n0' : (n' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn'.ne'
  have e3 : r₀ = z / (n * n') := by
    rw [map_nsmul, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at hzz
    rw [eq_div_iff (mul_ne_zero n0 n0')]
    rw [hr₀]; simp only [B]
    linear_combination hzz
  have e4 : (((z / (n * n') * q : ℚ)) : ℝ) = r₀ * q := by rw [e3]; push_cast; ring
  exact ⟨⟨Γ, e, h, jR, hJ', mem, all, eta', E, rf, pe, z / (n * n') * q, by
    have : (0 : ℝ) < ((z / (n * n') * q : ℚ) : ℝ) := e4 ▸ rq
    exact_mod_cast this, fun v v' => by rw [hform, e4]⟩⟩
end IwahoriModel.TraceFormUniformisation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
open Complex Matrix
noncomputable section
namespace IwahoriModel.TraceFormUniformisation
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Un _root_.UnitaryShimuraModels.Cl _root_.UnitaryCusps _root_.IwahoriModel.UnIff
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitaryPELSetting F} {p p' : IwahoriModel.SG.InfiniteLevelPoint c.D c.sC}
  {Z Z' : UnitaryCusps.InfiniteFrame F} {x x' : GUa F} {s : ℝ}
theorem realEmbedding_injective : Function.Injective (archimedeanEmbeddingVector : (UnitaryLift.EvenUnitaryIndex Rank.r → F) → HSp F) := fun a b h => by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  funext i
  exact w.embedding.injective (congrFun (congrFun h w) i)
theorem finiteAdeles_nontrivial : Nontrivial (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
  obtain ⟨P, h1, h2⟩ := Ring.not_isField_iff_exists_prime.1 (RingOfIntegers.not_isField F)
  exact (DefiniteUnitaryGroup.ev (E := F) ⟨P, h2, h1⟩).toRingHom.domain_nontrivial
theorem rationalVector_injective : Function.Injective (rationalToAdelicVector : (UnitaryLift.EvenUnitaryIndex Rank.r → F) → UnitaryLift.EvenUnitaryIndex Rank.r → AutomorphicRepresentationsGL.FiniteAdeles₄ F) := fun a b h => by
  have := finiteAdeles_nontrivial (F := F)
  funext i
  exact (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).injective (congrFun h i)
def PtData.rationalPointMap (u : PtData c p Z x s) : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (Fin c.D.g → ℂ) :=
  u.jR.toLinearMap.toAddMonoidHom.comp archEmbeddingAddHom
theorem PtData.rationalPointMap_apply (u : PtData c p Z x s) (y) : u.rationalPointMap y = u.jR (archimedeanEmbeddingVector y) := rfl
theorem PtData.rationalPointMap_injective (u : PtData c p Z x s) : Function.Injective u.rationalPointMap := u.jR.injective.comp realEmbedding_injective
theorem PtData.torsion (u : PtData c p Z x s) (y) : ∃ n : ℕ, 0 < n ∧ n • u.rationalPointMap y ∈ u.Γ := by
  obtain ⟨n, hn, k⟩ := torsion_exists_nsmul_mem_adelicPullbackLattice c x y
  exact ⟨n, hn, by rw [← map_nsmul]; exact (u.mem _).2 k⟩
theorem ex_map {u : PtData c p Z x s} {u' : PtData c p' Z' x' s} {T φ} (i : Ind u.h u'.h T φ) :
    ∃ G : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (UnitaryLift.EvenUnitaryIndex Rank.r → F), ∀ y, T (u.rationalPointMap y) = u'.rationalPointMap (G y) := by
  have ex : ∀ y, ∃ y', T (u.rationalPointMap y) = u'.rationalPointMap y' := fun y => by
    obtain ⟨n, hn, k⟩ := u.torsion y
    obtain ⟨y₁, e⟩ := u'.all _ (i.mem k)
    have n0 : (n : F) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have n1 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    refine ⟨(n : F)⁻¹ • y₁, smul_right_injective _ n1 ?_⟩
    change (n : ℂ) • _ = (n : ℂ) • _
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul T, ← e, ← u'.rationalPointMap_apply, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul F, smul_smul, mul_inv_cancel₀ n0, one_smul]
  choose G hG using ex
  refine ⟨AddMonoidHom.mk' G fun a b => u'.rationalPointMap_injective ?_, hG⟩
  rw [← hG, map_add, map_add, map_add, hG, hG]
theorem theta_of_rel {u : PtData c p Z x s} {u' : PtData c p' Z' x' s} {T φ} (i : Ind u.h u'.h T φ)
    {G : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (UnitaryLift.EvenUnitaryIndex Rank.r → F)} (hG : ∀ y, T (u.rationalPointMap y) = u'.rationalPointMap (G y)) {δ : c.D.G} {m : ℕ}
    (hφ : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)) (y) :
    thetaX c x' (G y) = m • δ⁻¹ • thetaX c x y := by
  let f : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ c.D.V := (thetaX c x').comp G -
    m • (DistribSMul.toAddMonoidHom c.D.V δ⁻¹).comp (thetaX c x)
  have hf : ∀ y, f y ∈ c.D.Λ := fun y => by
    rw [← p'.μ.ker]
    have a := hφ (δ⁻¹ • thetaX c x y)
    rw [smul_inv_smul, u.eta, i] at a
    change p'.μ.η (thetaX c x' (G y) - m • δ⁻¹ • thetaX c x y) = 0
    rw [map_sub, u'.eta, ← a, sub_eq_zero]
    exact congrArg _ (hG y).symm
  exact sub_eq_zero.1 (add_lam c f hf y)
theorem rat_of_theta {G : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (UnitaryLift.EvenUnitaryIndex Rank.r → F)} {δ : c.D.G} {m : ℕ}
    (h : ∀ y, thetaX c x' (G y) = m • δ⁻¹ • thetaX c x y) (y) :
    rationalToAdelicVector (G y) = m • ((x' * (c.eG δ)⁻¹ * x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector y) := by
  have := congrArg c.eV (h y)
  rw [map_nsmul, c.groupEquiv_smul] at this
  simp only [thetaX, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.apply_symm_apply] at this
  calc rationalToAdelicVector (G y) = x'.1.val *ᵥ ((x'⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector (G y)) := by
        rw [mulVec_mulVec, ← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; simp
    _ = _ := by
        rw [this, mulVec_smul, map_inv]
        simp only [Subgroup.coe_mul, Units.val_mul, mulVec_mulVec, Matrix.mul_assoc]
theorem rat_matrix {G : (UnitaryLift.EvenUnitaryIndex Rank.r → F) →+ (UnitaryLift.EvenUnitaryIndex Rank.r → F)} {M : GL (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} {m : ℕ} (hm : 0 < m)
    (h : ∀ y, rationalToAdelicVector (G y) = m • (M.val *ᵥ rationalToAdelicVector y)) :
    ∃ γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F, rationalToAdelicGL₂ γ = M ∧ ∀ y, G y = m • (γ.val *ᵥ y) := by
  have m0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have h1 : ∀ y, rationalToAdelicVector ((m : F)⁻¹ • G y) = M.val *ᵥ rationalToAdelicVector y := fun y => by
    rw [adelicEmbedding_smul, h, ← Nat.cast_smul_eq_nsmul (AutomorphicRepresentationsGL.FiniteAdeles₄ F), smul_smul, ← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)),
      ← map_mul, inv_mul_cancel₀ m0, map_one, one_smul]
  have lin : ∀ (a : F) y, (m : F)⁻¹ • G (a • y) = a • (m : F)⁻¹ • G y := fun a y => rationalVector_injective (by
    rw [h1, adelicEmbedding_smul a y, adelicEmbedding_smul a ((m : F)⁻¹ • G y), h1, mulVec_smul])
  let γ₀ : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F := Matrix.of fun i j => ((m : F)⁻¹ • G (Pi.single j 1)) i
  have hg : ∀ y, (m : F)⁻¹ • G y = γ₀ *ᵥ y := fun y => by
    have e : y = ∑ j, y j • (Pi.single j (1 : F) : UnitaryLift.EvenUnitaryIndex Rank.r → F) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [e, map_sum, Finset.smul_sum]
    funext i
    simp only [Finset.sum_apply, lin, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, γ₀, Matrix.of_apply, mul_comm]
  have hM : γ₀.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = M.val := by
    refine Matrix.ext fun i j => ?_
    have a := congrFun (h1 (Pi.single j 1)) i
    have b : rationalToAdelicVector (Pi.single j (1 : F) : UnitaryLift.EvenUnitaryIndex Rank.r → F) = Pi.single j 1 := by
      funext k; rcases eq_or_ne k j with rfl | hk <;> simp [rationalToAdelicVector, *]
    rw [b, Matrix.mulVec_single_one] at a
    exact a
  have d : IsUnit (γ₀.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))).det := by
    rw [hM]; exact (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
  have d0 : γ₀.det ≠ 0 := fun e => by
    have := finiteAdeles_nontrivial (F := F)
    have := RingHom.map_det (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) γ₀
    rw [e, map_zero] at this
    have z : (γ₀.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))).det = 0 := this.symm
    rw [z] at d
    exact not_isUnit_zero d
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero γ₀ d0, Units.ext hM, fun y => ?_⟩
  change _ = m • (γ₀ *ᵥ y)
  rw [← hg, ← Nat.cast_smul_eq_nsmul F, smul_smul, mul_inv_cancel₀ m0, one_smul]
theorem trace_rat (t : ℚ) (b : F) : Algebra.trace ℚ F ((t : F) * b) = t * Algebra.trace ℚ F b := by
  rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem sim_of_form (c : UnitaryPELSetting F) {γ : GL (UnitaryLift.EvenUnitaryIndex Rank.r) F} {a b : ℚ} (ha : a ≠ 0)
    (h : ∀ y y', a * Algebra.trace ℚ F (scaledHermitianForm c (γ.val *ᵥ y) (γ.val *ᵥ y')) = b * Algebra.trace ℚ F (scaledHermitianForm c y y')) :
    γ.valᴴ * UnitaryLift.EvenFormMatrix Rank.r F * γ.val = ((b / a : ℚ) : F) • UnitaryLift.EvenFormMatrix Rank.r F := by
  set A := γ.valᴴ * UnitaryLift.EvenFormMatrix Rank.r F * γ.val with hA
  have e : ∀ y y', star (γ.val *ᵥ y) ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r F *ᵥ (γ.val *ᵥ y')) = star y ⬝ᵥ (A *ᵥ y') := fun y y' => by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hA]
  have z : (a : F) • A - (b : F) • UnitaryLift.EvenFormMatrix Rank.r F = 0 := trace_form_zero (xi_ne c) fun y y' => by
    have := h y y'
    rw [scaledHermitianForm, scaledHermitianForm, e] at this
    rw [sub_mulVec, smul_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, mul_sub, show c.ξ * ((a : F) * (star y ⬝ᵥ (A *ᵥ y'))) = (a : F) * (c.ξ * (star y ⬝ᵥ (A *ᵥ y'))) by ring,
      show c.ξ * ((b : F) * (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r F *ᵥ y'))) = (b : F) * (c.ξ * (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix Rank.r F *ᵥ y'))) by ring,
      map_sub, trace_rat, trace_rat, this, sub_self]
  have a0 : (a : F) ≠ 0 := by exact_mod_cast ha
  rw [sub_eq_zero] at z
  calc A = (a : F)⁻¹ • (a : F) • A := by rw [smul_smul, inv_mul_cancel₀ a0, one_smul]
    _ = _ := by rw [z, smul_smul]; push_cast; rw [div_eq_inv_mul]
theorem rel_fwd (un0 : DifferentialInducesHom) (hs : s = 1 ∨ s = -1) (u : PtData c p Z x s) (u' : PtData c p' Z' x' s) (hZ' : IsNeg Z')
    {δ : c.D.G} (H : IwahoriModel.SG.Rel δ p p') :
    ∃ γ ∈ GUq F, (∃ h : UnitaryCusps.PlacewiseMatrix F, UnitaryCusps.placeDetProduct h ≠ 0 ∧ Z' = UnitaryCusps.changeFrame₂ (UnitaryCusps.actF γ.val Z) h) ∧
      x'.1 = rationalToAdelicGL₂ γ * x.1 * (c.eG δ).1 := by
  obtain ⟨m, n, n', φ, hm, hn, hn', ol, cl, hφ⟩ := H
  obtain ⟨T, i⟩ := ex_ind u.h u'.h un0 φ
  have hE : ∀ z w, (n' : ℝ) * u'.E (T z) (T w) = n * u.E z w := fun z w =>
    form_of_cl u.h hs p.inv (invertible_pullback _ p'.inv) u.pe (pairing_pullback p'.inv u'.pe i) hn hn' cl z w
  obtain ⟨G, hG⟩ := ex_map i
  obtain ⟨γ, hγ, hy⟩ := rat_matrix hm (rat_of_theta (theta_of_rel i hG hφ))
  have hTj : ∀ y, T (u.rationalPointMap y) = m • u'.rationalPointMap (γ.val *ᵥ y) := fun y => by rw [hG, hy, map_nsmul]
  have q0 := u.r_pos
  have q0' := u'.r_pos
  have hf : ∀ y y', ((n' * u'.r * m ^ 2 : ℚ)) * Algebra.trace ℚ F (scaledHermitianForm c (γ.val *ᵥ y) (γ.val *ᵥ y')) =
      (n * u.r) * Algebra.trace ℚ F (scaledHermitianForm c y y') := fun y y' => by
    have a := hE (u.rationalPointMap y) (u.rationalPointMap y')
    rw [hTj, hTj, map_nsmul, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul, PtData.rationalPointMap_apply,
      PtData.rationalPointMap_apply, PtData.rationalPointMap_apply, PtData.rationalPointMap_apply, u'.form, u.form, archRiemannForm_archEmbedding, archRiemannForm_archEmbedding] at a
    have : (((n' * u'.r * m ^ 2 : ℚ) * Algebra.trace ℚ F (scaledHermitianForm c (γ.val *ᵥ y) (γ.val *ᵥ y')) : ℚ) : ℝ) =
        (((n * u.r) * Algebra.trace ℚ F (scaledHermitianForm c y y') : ℚ) : ℝ) := by
      push_cast; linear_combination a
    exact_mod_cast this
  have hTR : ∀ v, T (u.jR v) = m • u'.jR (ComplexPointsUniformised.gR γ v) := fun v => by
    have := LinearMap.ext_on span_range_archEmbedding_eq_top (f := T.restrictScalars ℝ ∘ₗ u.jR.toLinearMap)
      (g := (m : ℝ) • (u'.jR.toLinearMap ∘ₗ (ComplexPointsUniformised.gR γ).toLinearMap)) (by
        rintro _ ⟨y, rfl⟩
        change T (u.rationalPointMap y) = (m : ℝ) • u'.jR (ComplexPointsUniformised.gR γ (archimedeanEmbeddingVector y))
        rw [hTj, ComplexPointsUniformised.realAction_archEmbedding, Nat.cast_smul_eq_nsmul]; rfl)
    have := LinearMap.congr_fun this v
    change T (u.jR v) = (m : ℝ) • u'.jR (ComplexPointsUniformised.gR γ v) at this
    rwa [Nat.cast_smul_eq_nsmul] at this
  have m1 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hJ : ∀ v, ComplexPointsUniformised.gR γ (frameComplexStructure Z v) = frameComplexStructure Z' (ComplexPointsUniformised.gR γ v) := fun v => by
    apply u'.jR.injective
    have a := hTR (frameComplexStructure Z v)
    rw [u.hJ, map_neg, map_smul, hTR] at a
    rw [u'.hJ]
    apply smul_right_injective _ m1
    change (m : ℂ) • _ = (m : ℂ) • _
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← a, smul_neg, smul_comm]
  have hw : ∀ w, γ.val.map w.embedding * planeComplexStructure (Z w) = planeComplexStructure (Z' w) * γ.val.map w.embedding := fun w => by
    classical
    refine Matrix.mulVec_injective (funext fun t => ?_)
    have := congrFun (hJ (Pi.single w t)) w
    change γ.val.map w.embedding *ᵥ (planeComplexStructure (Z w) *ᵥ (Pi.single w t : HSp F) w) =
      planeComplexStructure (Z' w) *ᵥ (γ.val.map w.embedding *ᵥ (Pi.single w t : HSp F) w) at this
    rw [Pi.single_eq_same] at this
    rwa [← mulVec_mulVec, ← mulVec_mulVec]
  have fr := fun w => frame_of_J (D := γ.val.map w.embedding) (G := (γ⁻¹).val.map w.embedding) (z := Z w) (z' := Z' w)
    (by rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel]; simp) (det_unit (hZ' w)) (hw w)
  choose h h0 h1 using fr
  have a0 : (n' * u'.r * m ^ 2 : ℚ) ≠ 0 := by
    have : (0 : ℚ) < n' := Nat.cast_pos.2 hn'
    have : (0 : ℚ) < m := Nat.cast_pos.2 hm
    positivity
  have n0 : (0 : ℚ) < n := Nat.cast_pos.2 hn
  have n0' : (0 : ℚ) < n' := Nat.cast_pos.2 hn'
  have m0 : (0 : ℚ) < m := Nat.cast_pos.2 hm
  refine ⟨γ, ⟨(n * u.r) / (n' * u'.r * m ^ 2), by positivity, sim_of_form c a0 hf⟩,
    ⟨h, Finset.prod_ne_zero_iff.2 fun w _ => h0 w, funext h1⟩, ?_⟩
  rw [hγ]
  change x'.1 = ((x' * (c.eG δ)⁻¹ * x⁻¹) * x * c.eG δ : GUa F).1
  congr 1; group
end IwahoriModel.TraceFormUniformisation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
noncomputable section
namespace IwahoriModel.UnIff
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {c : UnitaryPELSetting F} {Z : UnitaryCusps.InfiniteFrame F} {x : GUa F} (C : Torus c Z x)
variable {X : AbS ℂ c.D.g} {e : _} (h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g C.Γ e)
theorem hom_uniq {T : (Fin c.D.g → ℂ) →ₗ[ℂ] (Fin c.D.g → ℂ)} {u v : Hom X X} (hu : Un.Ind h h T u)
    (hv : Un.Ind h h T v) : u = v :=
  HeckeRelationCalculus.ptDet rigid_holds₂ u v fun x _ _ _ => by
    obtain ⟨z, rfl⟩ := Un.pt_surj h x
    rw [hu z, hv z]
theorem exists_i : ∃ i : c.D.O →+* End X, ∀ b, Un.Ind h h (C.T b) (End.h (i b)) := by
  choose φ hφ using fun b => Un.ex_hom h h (C.T b) (fun z hz => T_mem C b hz)
  have h1 : φ 1 = Hom.id X := hom_uniq C h (hφ 1) fun z => by
    rw [map_one]
    exact Subtype.ext (Category.comp_id _)
  have h2 : ∀ a b, φ (a * b) = Hom.comp (φ a) (φ b) := fun a b => hom_uniq C h (hφ _) fun z => by
    rw [Hom.comp_app, hφ b, hφ a, map_mul]; rfl
  have h3 : ∀ a b, φ (a + b) = φ a + φ b := fun a b => hom_uniq C h (hφ _) fun z => by
    rw [Hom.add_app, hφ a, hφ b, map_add, LinearMap.add_apply, map_add]
  exact ⟨RingHom.mk' { toFun := φ, map_one' := h1, map_mul' := h2 } h3, hφ⟩
abbrev scaledTraceFormValue (y y' : UnitaryLift.EvenUnitaryIndex Rank.r → F) : ℚ := C.q * Algebra.trace ℚ F (scaledHermitianForm c y y')
theorem psi_val {y y' : c.D.V} {yB yB' : UnitaryLift.EvenUnitaryIndex Rank.r → F} (m : ℕ) (h1 : y - thetaX c x yB ∈ c.D.Λ)
    (h2 : y' - thetaX c x yB' ∈ c.D.Λ) (hy : m • y ∈ c.D.Λ) (hy' : m • y' ∈ c.D.Λ) :
    c.D.ψ (m • y) y' = C.u ((((m : ℚ) * scaledTraceFormValue C yB yB' : ℚ) : ℚ) : RatModInt) := by
  obtain ⟨l, rfl⟩ : ∃ l, y = thetaX c x yB + l := ⟨y - thetaX c x yB, by abel⟩
  obtain ⟨l', rfl⟩ : ∃ l', y' = thetaX c x yB' + l' := ⟨y' - thetaX c x yB', by abel⟩
  have h1' : l ∈ c.D.Λ := by simpa using h1
  have h2' : l' ∈ c.D.Λ := by simpa using h2
  have a1 : c.D.ψ (m • (thetaX c x yB + l)) l' = 0 := (c.D.perf _).1 hy _ h2'
  have a2 : m • thetaX c x yB' ∈ c.D.Λ := by
    have := c.D.Λ.sub_mem hy' (Submodule.smul_of_tower_mem _ m h2')
    rwa [smul_add, add_sub_cancel_right] at this
  have a3 : c.D.ψ l (m • thetaX c x yB') = 0 := (c.D.perf _).1 h1' _ a2
  have a4 : m • c.D.ψ l (thetaX c x yB') = 0 := by rw [← map_nsmul]; exact a3
  rw [map_add, a1, add_zero, smul_add, map_add, AddMonoidHom.add_apply, map_nsmul, AddMonoidHom.nsmul_apply,
    map_nsmul, AddMonoidHom.nsmul_apply, a4, add_zero, C.form, ← map_nsmul]
  congr 1
theorem torusPoint_latticeMap_eq_zero_iff {y : UnitaryLift.EvenUnitaryIndex Rank.r → F} : Un.pt h (C.torusLatticeMap y) = 0 ↔ thetaX c x y ∈ c.D.Λ := by
  rw [Un.pt_zero, Torus.torusLatticeMap_apply, C.mem]
theorem exists_eta : ∃ η : c.D.V →+ X.P ℂ, ∀ y yB, y - thetaX c x yB ∈ c.D.Λ → η y = Un.pt h (C.torusLatticeMap yB) := by
  choose lf hlf using C.dn
  have key : ∀ yB yB', thetaX c x yB - thetaX c x yB' ∈ c.D.Λ → Un.pt h (C.torusLatticeMap yB) = Un.pt h (C.torusLatticeMap yB') :=
    fun a b hab => by
      rw [← sub_eq_zero, ← map_sub, ← map_sub, torusPoint_latticeMap_eq_zero_iff C h, map_sub]
      exact hab
  refine ⟨AddMonoidHom.mk' (fun y => Un.pt h (C.torusLatticeMap (lf y))) fun a b => ?_, fun y yB hy => key _ _ ?_⟩
  · rw [← map_add, ← map_add]
    refine key _ _ ?_
    have := c.D.Λ.sub_mem (c.D.Λ.add_mem (hlf a) (hlf b)) (hlf (a + b))
    convert this using 1
    simp only [map_add]; abel
  · have := c.D.Λ.sub_mem hy (hlf y)
    convert this using 1
    abel
end IwahoriModel.UnIff
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
noncomputable section
namespace IwahoriModel.UnIff
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {c : UnitaryPELSetting F} {Z : UnitaryCusps.InfiniteFrame F} {x : GUa F} (C : Torus c Z x)
variable {X : AbS ℂ c.D.g} {e : _} (h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g C.Γ e)
theorem exists_mark (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) (i : c.D.O →+* End X)
    (hi : ∀ b, Un.Ind h h (C.T b) (End.h (i b))) {M : X.A.Modules} (hp : UnitarySimilitudeShimura.HasWeilPairingOfForm sg X.f X.L C.Γ e M C.E) :
    ∃ μ : IwahoriModel.SG.Mark c.D X i M 1, ∀ y, μ.η (thetaX c x y) = Un.pt h (C.torusLatticeMap y) := by
  obtain ⟨η, hη⟩ := exists_eta C h
  obtain ⟨ζ, ζi, hζ⟩ := UniformisationSurjectivity.exists_zeta C.u sg hsg
  have hj0 : ∀ y, η (thetaX c x y) = Un.pt h (C.torusLatticeMap y) := fun y => hη _ y (by simp [c.D.Λ.zero_mem])
  refine ⟨⟨η, fun b y => ?_, fun y => ?_, fun x n hn hx => ?_, ζ, ζi, fun m y y' hm hy hy' => ?_⟩, hj0⟩
  · obtain ⟨yB, hB⟩ := C.dn y
    have h1 : b • y - thetaX c x (((c.eO b : 𝓞 F) : F) • yB) ∈ c.D.Λ := by
      rw [thetaX_lin, ← smul_sub]
      exact c.D.Λ.smul_mem b hB
    rw [hη _ _ h1, hη _ _ hB, orderActionOnPoints, hi b, Torus.torusLatticeMap_apply, Torus.torusLatticeMap_apply, C.ActionOnEmbedding]
  · obtain ⟨yB, hB⟩ := C.dn y
    rw [hη _ _ hB, torusPoint_latticeMap_eq_zero_iff C h]
    constructor
    · intro hh
      have := c.D.Λ.add_mem hB hh
      simpa using this
    · intro hh
      have := c.D.Λ.sub_mem hh hB
      simpa using this
  · obtain ⟨a, ha, rfl⟩ := Un.tors_pt h hn hx
    obtain ⟨l, rfl⟩ := C.all a ha
    refine ⟨thetaX c x ((n : ℚ)⁻¹ • l), ?_⟩
    rw [hj0]
    congr 1
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have e1 : l = n • ((n : ℚ)⁻¹ • l) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [Torus.torusLatticeMap_apply]
    nth_rw 2 [e1]
    rw [← C.torusLatticeMap_apply (n • ((n : ℚ)⁻¹ • l)), map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn', one_smul]
    rfl
  · rw [one_mul]
    obtain ⟨yB, hB⟩ := C.dn y
    obtain ⟨yB', hB'⟩ := C.dn y'
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have mem : ∀ {y : c.D.V} {yB : UnitaryLift.EvenUnitaryIndex Rank.r → F}, y - thetaX c x yB ∈ c.D.Λ → m • y ∈ c.D.Λ →
        C.torusLatticeMap (m • yB) ∈ C.Γ := fun {y yB} h1 h2 => by
      rw [Torus.torusLatticeMap_apply, C.mem, map_nsmul]
      have := c.D.Λ.sub_mem h2 (Submodule.smul_of_tower_mem _ m h1)
      rwa [smul_sub, sub_sub_cancel] at this
    have pe : ∀ yB : UnitaryLift.EvenUnitaryIndex Rank.r → F, (m : ℂ)⁻¹ • C.torusLatticeMap (m • yB) = C.torusLatticeMap yB := fun yB => by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hm', one_smul]
    have W := Un.pair_W h hp hm (mem hB hy) (mem hB' hy')
    rw [pe, pe] at W
    rw [hη _ _ hB, hη _ _ hB', psi_val C m hB hB' hy hy', hζ]
    have e2 : C.E (C.torusLatticeMap (m • yB)) (C.torusLatticeMap (m • yB')) = (m : ℝ) * (m : ℝ) * C.E (C.torusLatticeMap yB) (C.torusLatticeMap yB') := by
      have s1 : ∀ y : UnitaryLift.EvenUnitaryIndex Rank.r → F, C.torusLatticeMap (m • y) = (m : ℝ) • C.torusLatticeMap y := fun y => by
        rw [map_nsmul, Nat.cast_smul_eq_nsmul]
      simp only [s1, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    have e3 : sg * C.E (C.torusLatticeMap (m • yB)) (C.torusLatticeMap (m • yB')) / (m : ℝ) =
        sg * ((((m : ℚ) * scaledTraceFormValue C yB yB' : ℚ) : ℚ) : ℝ) := by
      rw [e2, Torus.torusLatticeMap_apply, Torus.torusLatticeMap_apply, C.RiemannFormOnEmbedding]
      push_cast
      field_simp
    rw [e3] at W
    exact W
theorem kottwitzCondition_of_uniformisation (un0 : DifferentialInducesHom) {i : c.D.O →+* End X} (hi : ∀ b, Un.Ind h h (C.T b) (End.h (i b)))
    (d : X.Lie) (ℓ : d.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)) (hl : IsLieDifferentialOfUniformization d C.Γ e ℓ) : IwahoriModel.SG.KottwitzCondition c.D c.sC X i := by
  let Dv : c.D.O →+* Module.End ℂ d.V := RingHom.mk'
    { toFun := fun b => ℓ.symm.toLinearMap ∘ₗ (C.T b) ∘ₗ ℓ.toLinearMap
      map_one' := LinearMap.ext fun v => by simp
      map_mul' := fun a b => LinearMap.ext fun v => by simp }
    fun a b => LinearMap.ext fun v => by simp
  have hv : ∀ b v, ℓ (Dv b v) = C.T b (ℓ v) := fun b v => by
    change ℓ (ℓ.symm _) = _
    simp
  have hD : ∀ b, Lie.IsDifferentialOf d d (End.h (i b)) (Dv b) := fun b => by
    obtain ⟨D, hD, -⟩ := lieD_holds ℂ c.D.g c.D.g X X d d (End.h (i b))
    have ind := Un.ind_of h h un0 hl hl hD
    have e1 := Un.Ind.uniq ind (hi b)
    have e2 : D = Dv b := LinearMap.ext fun v => by
      apply ℓ.injective
      rw [hv, ← e1]
      simp
    rwa [← e2]
  refine ⟨d, Dv, hD, fun j 𝔭 => ?_⟩
  set K := Dv c.D.α - c.sC (c.D.τ j c.D.α) • (1 : Module.End ℂ d.V) with hK
  have hm : Submodule.map ℓ.toLinearMap (LinearMap.ker K) =
      LinearMap.ker (C.T c.D.α - c.sC (c.D.τ j c.D.α) • (1 : Module.End ℂ _)) := by
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_ker, hK, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_eq_zero]
    constructor
    · rintro ⟨v, hv', rfl⟩
      change C.T _ (ℓ v) = _ • ℓ v
      rw [← hv, hv', map_smul]
    · intro hz
      refine ⟨ℓ.symm z, ?_, by simp⟩
      apply ℓ.injective
      simp [hv, hz]
  rw [Module.rankAtStalk_eq_finrank_of_free]
  have h1 := LinearEquiv.finrank_map_eq ℓ (LinearMap.ker K)
  rw [← h1]
  change Module.finrank ℂ (Submodule.map ℓ.toLinearMap (LinearMap.ker K)) = _
  rw [hm, C.kt j]
end IwahoriModel.UnIff
end
end
