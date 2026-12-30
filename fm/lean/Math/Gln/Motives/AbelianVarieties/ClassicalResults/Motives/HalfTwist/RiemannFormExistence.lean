import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.SchemeStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.WeilPairingTheorems
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.WeilPairingComparison
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.KernelCardinality
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.Polarisation
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.LineBundleSections

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open CategoryTheory AlgebraicGeometry Matrix Complex MonObj
open ShtukaTheory.Abelian (HomologyBasisIndex intMat)
open AppellHumbert₂ (E lat)

namespace HtForm

theorem ext_form {n : Type} [Fintype n] [DecidableEq n] {M N : Matrix n n ℝ} (h : ∀ a b, a ⬝ᵥ M *ᵥ b = a ⬝ᵥ N *ᵥ b) : M = N := by
  ext i j
  simpa using h (Pi.single i 1) (Pi.single j 1)

theorem pol_of {n : Type} [Fintype n] [DecidableEq n] {g : ℕ} {ψ j : Matrix n n ℝ} {T : E g →L[ℂ] E g} (A : (n → ℝ) →ₗ[ℝ] E g)
    (hA : Function.Injective A) (hj : ∀ a, A (j *ᵥ a) = I • A a) (hT : AppellHumbert₂.Herm T) (hp : ∀ v, v ≠ 0 → 0 < (inner ℂ v (T v)).re)
    (hψ : ∀ a b, (inner ℂ (A a) (T (A b))).im = a ⬝ᵥ ψ *ᵥ b) : Pol ψ j := by
  refine ⟨ext_form fun a b => congrArg _ (hA ?_), ext_form fun a b => ?_, ext_form fun a b => ?_, fun a ha => ?_⟩
  · rw [← mulVec_mulVec, hj, hj, smul_smul, I_mul_I, neg_mulVec, one_mulVec, map_neg, neg_one_smul]
  · rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, neg_mulVec, dotProduct_neg, ← hψ, ← hψ, ← inner_conj_symm, conj_im, hT]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← hψ, ← hψ, hj, hj, _root_.map_smul, inner_smul_left,
      inner_smul_right]
    simp
  · rw [← hψ, hj, _root_.map_smul, inner_smul_right, I_mul_im]
    exact hp _ fun h => ha (hA (h.trans (map_zero A).symm))

theorem definite {g : ℕ} {Ω : AppellHumbert₂.Period g} {T : E g →L[ℂ] E g} {ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℝ} (hH : AppellHumbert₂.Herm T)
    (hpos : ∀ v, 0 ≤ (inner ℂ v (T v)).re) (hψ : ∀ a b, (inner ℂ (Ω a) (T (Ω b))).im = a ⬝ᵥ ψ *ᵥ b) (hd : ψ.det ≠ 0) (v) (hv : v ≠ 0) :
    0 < (inner ℂ v (T v)).re := by
  have hT : 0 ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr ⟨hH, fun x => by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, hH]
    exact hpos x⟩
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT
  have hin : ∀ x y, inner ℂ (R x) (R y) = inner ℂ x (T y) := fun x y => by
    rw [hR, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have h2 : (inner ℂ (R v) (R v)).re = ‖R v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← hin, h2]
  refine pow_pos (norm_pos_iff.2 fun h => hv ?_) 2
  obtain ⟨b, rfl⟩ := Ω.surjective v
  have h0 : ψ *ᵥ b = 0 := dotProduct_self_eq_zero.mp (by rw [← hψ, ← hin, h]; simp)
  rw [eq_zero_of_mulVec_eq_zero hd h0, map_zero]

theorem exists_form {B : VersalFamily.AV ℂ} {g : ℕ} (h : SmoothOfRelativeDimension g B.X.hom) (u : VersalFamily.Unif B g) :
    ∃ (T : E g →L[ℂ] E g) (ψ : Matrix (HomologyBasisIndex g) (HomologyBasisIndex g) ℤ), AppellHumbert₂.Herm T ∧ (∀ v, v ≠ 0 → 0 < (inner ℂ v (T v)).re) ∧
      ∀ a b, (inner ℂ (u.period a) (T (u.period b))).im = a ⬝ᵥ intMat ℝ ψ *ᵥ b := by
  obtain ⟨𝓛, h𝓛, -⟩ := MainClauses.AbelianCuspForms.FiniteExtensionDescent.exists_symmetric B
  have h0 : 0 < MainClauses.AbelianCuspForms.h0 B 𝓛 := (MainClauses.AbelianCuspForms.theta_kernel ℂ B 𝓛 h𝓛).1
  obtain ⟨s, hs⟩ : ∃ s : Γ(𝓛, ⊤), s ≠ 0 := by
    let : Algebra ℂ Γ(B.X.left, ⊤) := ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ B.X.hom.appLE ⊤ ⊤ le_top).hom.toAlgebra
    let : Module ℂ Γ(𝓛, ⊤) := Module.compHom _ (algebraMap ℂ Γ(B.X.left, ⊤))
    have : Nontrivial Γ(𝓛, ⊤) := Module.nontrivial_of_finrank_pos (R := ℂ) h0
    exact exists_ne 0
  obtain ⟨u', hΩ, hp⟩ := AppellHumbert₂.exists_uniformisation_of_witness AppellHumbert₂.unif u h
  obtain ⟨T, χ, τ, hu⟩ := AppellHumbert₂.appellHumbert g _ u' 𝓛 h𝓛.1
  have hθ := AppellHumbert₂.stFunctor.theta (X := AppellHumbert₂.abelianVarietyOf B h) (𝓛 := 𝓛) s hu
  have hne : (fun v => τ v ⊤ s) ≠ 0 := fun H => hs <| AppellHumbert₂.stSections.eq_zero (X := AppellHumbert₂.abelianVarietyOf B h) (𝓛 := 𝓛) s hu.inv fun x => by
    obtain ⟨v, rfl⟩ := u'.surj x
    exact ⟨τ v, hu.triv.isEv v trivial, congrFun H v⟩
  have hpos := AppellHumbert₂.positive g u'.Ω T _ hu.herm hθ.diff hne fun a v => by
    rw [hθ.shift, _root_.mul_assoc, norm_mul, hu.norm, _root_.one_mul]
  obtain ⟨ψ, hψ⟩ := AppellHumbert₂.PrincipalAux.exists_matrix u'.Ω T (AppellHumbert₂.stFunctor.semi hu).1
  refine ⟨T, ψ, hu.herm, definite hu.herm hpos hψ fun hd => ?_, hΩ ▸ hψ⟩
  have hd' : ψ.det = 0 := by
    have : (ψ.det : ℝ) = 0 := ((Int.castRingHom ℝ).map_det ψ).trans hd
    exact_mod_cast this
  obtain ⟨b, hb, e⟩ := exists_mulVec_eq_zero_iff.2 hd'
  obtain ⟨K, hK, hmem⟩ := VersalFamily.kernelCard ℂ B 𝓛 h𝓛 (Nat.cast_ne_zero.2 h0.ne')
  have hN : 0 < Nat.card K := hK ▸ pow_pos h0 2
  refine hb (funext fun i => ?_)
  have k := (AppellHumbert₂.stKernel.torsion (Nat.card K * ((b i).natAbs + 1)) b hu (Nat.mul_pos hN (Nat.succ_pos _))).2 fun a =>
    ⟨0, by rw [lat, lat, hψ, AppellHumbert₂.Bridge.cast_form, e]; simp⟩
  rw [hp, hΩ] at k
  have k₁ := congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, (hmem _).2 k⟩ : K)))
  rw [Subgroup.coe_pow, Subgroup.coe_one, ← map_pow, ← ofAdd_nsmul, ← map_nsmul, u.ker] at k₁
  obtain ⟨m, hm⟩ := k₁ i
  have hN' : (Nat.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h1 : (((b i).natAbs + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have h2 : (b i : ℝ) = (((((b i).natAbs + 1 : ℕ) : ℤ) * m : ℤ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_natCast, ← hm, Pi.smul_apply, nsmul_eq_mul, Nat.cast_mul]
    field_simp
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨m, Int.cast_injective h2⟩ (Nat.lt_succ_self _)

end HtForm
open HtForm

theorem stForm : StForm := by
  intro n _ _ j X
  obtain ⟨T, ψ, hT, hp, hψ⟩ := exists_form X.dim X.u
  have mul {l m n : Type} [Fintype m] (a : Matrix l m ℚ) (b : Matrix m n ℚ) : rat ℝ (a * b) = rat ℝ a * rat ℝ b :=
    Matrix.map_mul (f := Rat.castHom ℝ)
  have h1 : rat ℝ X.b' * rat ℝ X.b = 1 := by
    rw [← mul, X.left]
    exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have h2 : rat ℝ (X.bᵀ * intMat ℚ ψ * X.b) = (rat ℝ X.b)ᵀ * intMat ℝ ψ * rat ℝ X.b := by
    have : rat ℝ (intMat ℚ ψ) = intMat ℝ ψ := Matrix.ext fun a b => Rat.cast_intCast _
    rw [mul, mul, this]
    rfl
  refine ⟨X.bᵀ * intMat ℚ ψ * X.b, pol_of (X.u.period.toLinearMap ∘ₗ mulVecLin (rat ℝ X.b)) (fun a b h => ?_) X.cx hT hp fun a b => ?_⟩
  · have : rat ℝ X.b *ᵥ a = rat ℝ X.b *ᵥ b := X.u.period.injective h
    rw [← one_mulVec a, ← h1, ← mulVec_mulVec, this, mulVec_mulVec, h1, one_mulVec]
  · rw [h2, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    exact hψ _ _

end AbelianMotives.ClassicalResults₂.HalfTwist₂
