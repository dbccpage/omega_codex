import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.InjectiveChart
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.RelativeTangentSpace
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Defs
import Gln.Reciprocity.RegularWeight.Algebra.Polynomials.IntegralExtensionHomomorphism
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.RealPlaceConjugation
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem c_sq (D : GlobalLiftingData l E m) (hD : D.Ok) (v : InfinitePlace D.F) :
    (D.c v : G) * D.c v = 1 := by
  obtain ⟨φ, -, h⟩ := hD.conj v
  refine AlgEquiv.ext fun z => φ.injective ?_
  change φ ((D.c v : G) ((D.c v : G) z)) = φ z
  rw [h, h, Complex.conj_conj]

theorem complexConj_not_mem_gal (D : GlobalLiftingData l E m) (hD : D.Ok) (v : InfinitePlace D.F) : (D.c v : G) ∉ Gal D.L := by
  obtain ⟨φ, -, h⟩ := hD.conj v
  exact hD.cm.cx _ ⟨φ, h⟩

theorem eq_one_or_eq_of_mem_zpowers_involution {c g : G} (hc : c * c = 1) (hg : g ∈ Subgroup.zpowers c) : g = 1 ∨ g = c := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
  have hi : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  clear hg
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one]
    rcases ih with h | h <;> rw [h]
    · simp
    · simp [hc]
  | pred k ih =>
    rw [zpow_sub_one, hi]
    rcases ih with h | h <;> rw [h]
    · simp
    · simp [hc]

end FramedDeformation.RealPlaceConjugation
end
end
section

open scoped Matrix
open IsLocalRing

noncomputable section
namespace FramedDeformation.AntidiagonalInvolution
variable {m : ℕ} {A : Type} [CommRing A]

theorem anti_sq (B B' : Matrix (Fin m) (Fin m) A) :
    Matrix.fromBlocks 0 B B' 0 * Matrix.fromBlocks 0 B B' 0 = Matrix.fromBlocks (B * B') 0 0 (B' * B) := by
  simp [Matrix.fromBlocks_multiply]

theorem anti_orth (B B' : Matrix (Fin m) (Fin m) A) :
    Matrix.fromBlocks 0 B B' 0 * FramedDeformation.SplitSymmetricForm m A * (Matrix.fromBlocks 0 B B' 0)ᵀ =
      Matrix.fromBlocks 0 (B * B'ᵀ) (B' * Bᵀ) 0 := by
  simp [FramedDeformation.SplitSymmetricForm, Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose]

theorem anti_facts {B B' : Matrix (Fin m) (Fin m) A}
    (hsq : Matrix.fromBlocks 0 B B' 0 * Matrix.fromBlocks 0 B B' 0 = 1)
    (ho : Matrix.fromBlocks 0 B B' 0 * FramedDeformation.SplitSymmetricForm m A * (Matrix.fromBlocks 0 B B' 0)ᵀ = FramedDeformation.SplitSymmetricForm m A) :
    Bᵀ = B ∧ B * B' = 1 ∧ B' * B = 1 := by
  rw [anti_sq, ← Matrix.fromBlocks_one] at hsq
  rw [anti_orth, FramedDeformation.SplitSymmetricForm] at ho
  obtain ⟨h1, -, -, h2⟩ := Matrix.fromBlocks_inj.1 hsq
  obtain ⟨-, -, h3, -⟩ := Matrix.fromBlocks_inj.1 ho
  refine ⟨?_, h1, h2⟩
  calc Bᵀ = (B * B') * Bᵀ := by rw [h1, Matrix.one_mul]
    _ = B * (B' * Bᵀ) := Matrix.mul_assoc _ _ _
    _ = B := by rw [h3, Matrix.mul_one]

theorem antidiagonal_involution_preserves_splitForm {B B' : Matrix (Fin m) (Fin m) A} (hB : Bᵀ = B) (h1 : B * B' = 1) (h2 : B' * B = 1) :
    Matrix.fromBlocks 0 B B' 0 * Matrix.fromBlocks 0 B B' 0 = 1 ∧
    Matrix.fromBlocks 0 B B' 0 * FramedDeformation.SplitSymmetricForm m A * (Matrix.fromBlocks 0 B B' 0)ᵀ = FramedDeformation.SplitSymmetricForm m A := by
  have h3 : B * B'ᵀ = 1 := by
    have := congrArg Matrix.transpose h2
    rwa [Matrix.transpose_mul, hB, Matrix.transpose_one] at this
  have h4 : B' * Bᵀ = 1 := by rw [hB, h2]
  refine ⟨?_, ?_⟩
  · rw [anti_sq, h1, h2, Matrix.fromBlocks_one]
  · rw [anti_orth, h3, h4, FramedDeformation.SplitSymmetricForm]

theorem mul_mem_ideal {I : Ideal A} (M N P : Matrix (Fin m) (Fin m) A) (h : ∀ i j, N i j ∈ I)
    (i j : Fin m) : (M * N * P) i j ∈ I := by
  simp only [Matrix.mul_apply]
  exact I.sum_mem fun k _ => I.mul_mem_right _ (I.sum_mem fun t _ => I.mul_mem_left _ (h _ _))

theorem det_unit [IsLocalRing A] (Z N : Matrix (Fin m) (Fin m) A) (hZ : IsUnit Z.det)
    (hN : ∀ i j, N i j ∈ maximalIdeal A) : IsUnit (Z + N).det := by
  have e : (residue A).mapMatrix (Z + N) = (residue A).mapMatrix Z := by
    ext i j
    simp [(residue_eq_zero_iff _).2 (hN i j)]
  refine IsUnit.of_map (residue A) _ ?_
  rw [RingHom.map_det, e, ← RingHom.map_det]
  exact hZ.map _

end FramedDeformation.AntidiagonalInvolution
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.RealPlaceRepresentation
open FramedDeformation.RealPlaceDimensionSum FramedDeformation.RealPlaceConjugation FramedDeformation.AntidiagonalInvolution
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem seed (D : GlobalLiftingData l E m) (hD : D.Ok) (hp : D.pol) (v : InfinitePlace D.F) :
    D.R' (D.c v) = Matrix.fromBlocks 0 (D.R' (D.c v)).toBlocks₁₂ (D.R' (D.c v)).toBlocks₂₁ 0 ∧
    (D.R' (D.c v)).toBlocks₁₂ᵀ = (D.R' (D.c v)).toBlocks₁₂ ∧
    (D.R' (D.c v)).toBlocks₁₂ * (D.R' (D.c v)).toBlocks₂₁ = 1 ∧
    (D.R' (D.c v)).toBlocks₂₁ * (D.R' (D.c v)).toBlocks₁₂ = 1 := by
  have hc := (D.c v).2
  obtain ⟨h11, h22⟩ := hD.lift.gh.od _ hc (complexConj_not_mem_gal D hD v)
  have e : D.R' (D.c v) = Matrix.fromBlocks 0 (D.R' (D.c v)).toBlocks₁₂ (D.R' (D.c v)).toBlocks₂₁ 0 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (D.R' (D.c v))]
    rw [h11, h22]
  have hsq : D.R' (D.c v) * D.R' (D.c v) = 1 := by
    rw [← hD.lift.gh.hom _ hc _ hc, c_sq D hD v, hD.lift.gh.one]
  have ho := hD.lift.gh.orth hp _ hc
  rw [hD.sym hp v, one_smul] at ho
  rw [e] at hsq ho
  exact ⟨e, anti_facts hsq ho⟩

theorem rho (D : GlobalLiftingData l E m) (hD : D.Ok) (hp : D.pol) (v : InfinitePlace D.F) :
    D.ρ (Sum.inr v) (D.c v) = Matrix.fromBlocks 0 (D.ρ (Sum.inr v) (D.c v)).toBlocks₁₂
      (D.ρ (Sum.inr v) (D.c v)).toBlocks₂₁ 0 ∧
    (D.ρ (Sum.inr v) (D.c v)).toBlocks₁₂ᵀ = (D.ρ (Sum.inr v) (D.c v)).toBlocks₁₂ ∧
    (D.ρ (Sum.inr v) (D.c v)).toBlocks₁₂ * (D.ρ (Sum.inr v) (D.c v)).toBlocks₂₁ = 1 ∧
    (D.ρ (Sum.inr v) (D.c v)).toBlocks₂₁ * (D.ρ (Sum.inr v) (D.c v)).toBlocks₁₂ = 1 := by
  have hL := (hD.locR.1 (Sum.inr v)).gh
  have hc : (D.c v : G) ∈ dgp D.F D.T D.c (Sum.inr v) := Subgroup.mem_zpowers _
  obtain ⟨h11, h22⟩ := hL.od _ hc (complexConj_not_mem_gal D hD v)
  have e : D.ρ (Sum.inr v) (D.c v) = Matrix.fromBlocks 0 (D.ρ (Sum.inr v) (D.c v)).toBlocks₁₂
      (D.ρ (Sum.inr v) (D.c v)).toBlocks₂₁ 0 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (D.ρ (Sum.inr v) (D.c v))]
    rw [h11, h22]
  have hsq : D.ρ (Sum.inr v) (D.c v) * D.ρ (Sum.inr v) (D.c v) = 1 := by
    rw [← hL.hom _ hc _ hc, c_sq D hD v, hL.one]
  have ho := hL.orth hp _ hc
  rw [hD.sym hp v, map_one, one_smul] at ho
  rw [e] at hsq ho
  exact ⟨e, anti_facts hsq ho⟩

theorem a_one (D : GlobalLiftingData l E m) (hD : D.Ok) (hp : D.pol) : D.a 1 = 1 := by
  have h := hD.lift.gh.orth hp 1 (one_mem _)
  rw [hD.lift.gh.one] at h
  have h2 := congrFun (congrFun h (Sum.inl ⟨0, hD.pos⟩)) (Sum.inr ⟨0, hD.pos⟩)
  simpa [FramedDeformation.SplitSymmetricForm] using h2.symm

end FramedDeformation.RealPlaceRepresentation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.InvolutionOffDiagonalBlockUnit
open FramedDeformation.RealPlaceDimensionSum FramedDeformation.RealPlaceConjugation FramedDeformation.AntidiagonalInvolution FramedDeformation.RealPlaceRepresentation
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m g : ℕ}

def sx (D : GlobalLiftingData l E m) (ε : Fin g ≃ RealPlacePairIndex D.F m) (v : InfinitePlace D.F) {R : CompleteNoetherianLocalAlgebra E} (x : Fin g → R.R) :
    Matrix (Fin m) (Fin m) R.R := Matrix.of fun i j => x (ε.symm (v, s(i, j)))

def ConjugationOffDiagonalBlock (D : GlobalLiftingData l E m) (ε : Fin g ≃ RealPlacePairIndex D.F m) (v : InfinitePlace D.F) {R : CompleteNoetherianLocalAlgebra E} (x : Fin g → R.R) :
    Matrix (Fin m) (Fin m) R.R :=
  (D.R' (D.c v)).toBlocks₁₂.map (algebraMap (OE E) R.R) + sx D ε v x

theorem variableMatrix_transpose (D : GlobalLiftingData l E m) (ε : Fin g ≃ RealPlacePairIndex D.F m) (v : InfinitePlace D.F) {R : CompleteNoetherianLocalAlgebra E}
    (x : Fin g → R.R) : (sx D ε v x)ᵀ = sx D ε v x := by
  ext i j
  simp [sx, Sym2.eq_swap]

theorem Cm_symm (D : GlobalLiftingData l E m) (hD : D.Ok) (hp : D.pol) (ε : Fin g ≃ RealPlacePairIndex D.F m) (v : InfinitePlace D.F)
    {R : CompleteNoetherianLocalAlgebra E} (x : Fin g → R.R) : (ConjugationOffDiagonalBlock D ε v x)ᵀ = ConjugationOffDiagonalBlock D ε v x := by
  rw [ConjugationOffDiagonalBlock, Matrix.transpose_add, ← Matrix.transpose_map, (seed D hD hp v).2.1, variableMatrix_transpose]

theorem Cm_unit (D : GlobalLiftingData l E m) (hD : D.Ok) (hp : D.pol) (ε : Fin g ≃ RealPlacePairIndex D.F m) (v : InfinitePlace D.F)
    {R : CompleteNoetherianLocalAlgebra E} (x : Fin g → R.R) (hx : ∀ k, x k ∈ maximalIdeal R.R) : IsUnit (ConjugationOffDiagonalBlock D ε v x).det := by
  refine det_unit _ _ ?_ fun i j => hx _
  have h0 : IsUnit (D.R' (D.c v)).toBlocks₁₂.det :=
    Matrix.isUnit_det_of_right_inverse (seed D hD hp v).2.2.1
  have := h0.map (algebraMap (OE E) R.R)
  rwa [RingHom.map_det] at this

theorem Cm_inv_sub (D : GlobalLiftingData l E m) (hD : D.Ok) (hp : D.pol) (ε : Fin g ≃ RealPlacePairIndex D.F m) (v : InfinitePlace D.F)
    {R : CompleteNoetherianLocalAlgebra E} (x : Fin g → R.R) (hx : ∀ k, x k ∈ maximalIdeal R.R) (i j : Fin m) :
    (ConjugationOffDiagonalBlock D ε v x)⁻¹ i j - algebraMap (OE E) R.R ((D.R' (D.c v)).toBlocks₂₁ i j) ∈ maximalIdeal R.R := by
  set C := ConjugationOffDiagonalBlock D ε v x
  set W := (D.R' (D.c v)).toBlocks₂₁.map (algebraMap (OE E) R.R)
  have hZW : (D.R' (D.c v)).toBlocks₁₂.map (algebraMap (OE E) R.R) * W = 1 := by
    rw [← Matrix.map_mul, (seed D hD hp v).2.2.1, Matrix.map_one _ (map_zero _) (map_one _)]
  have hC : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul _ (Cm_unit D hD hp ε v x hx)
  have e : C⁻¹ - W = C⁻¹ * (-sx D ε v x) * W := by
    have : C⁻¹ * (D.R' (D.c v)).toBlocks₁₂.map (algebraMap (OE E) R.R) * W = C⁻¹ := by
      rw [Matrix.mul_assoc, hZW, Matrix.mul_one]
    have hC' : C⁻¹ * C * W = W := by rw [hC, Matrix.one_mul]
    calc C⁻¹ - W = C⁻¹ * (D.R' (D.c v)).toBlocks₁₂.map (algebraMap (OE E) R.R) * W - C⁻¹ * C * W := by
          rw [this, hC']
      _ = C⁻¹ * (-sx D ε v x) * W := by
          simp only [C, ConjugationOffDiagonalBlock, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul]; abel
  have := congrFun (congrFun e i) j
  rw [Matrix.sub_apply] at this
  change C⁻¹ i j - W i j ∈ _
  rw [this]
  exact mul_mem_ideal _ _ _ (fun a b => (maximalIdeal R.R).neg_mem (hx _)) i j

end FramedDeformation.InvolutionOffDiagonalBlockUnit
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.RealPlaceLift
open FramedDeformation.RealPlaceDimensionSum FramedDeformation.RealPlaceConjugation FramedDeformation.AntidiagonalInvolution FramedDeformation.RealPlaceRepresentation FramedDeformation.InvolutionOffDiagonalBlockUnit
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m g : ℕ}

theorem Cm_map (D : GlobalLiftingData l E m) (hD : D.Ok) (hp : D.pol) (ε : Fin g ≃ RealPlacePairIndex D.F m) (v : InfinitePlace D.F)
    {R : CompleteNoetherianLocalAlgebra E} (x : Fin g → R.R) (Φ : R.R →ₐ[OE E] D.R₀.R) (hΦ : ∀ k, Φ (x k) = vv D (ε k)) :
    (ConjugationOffDiagonalBlock D ε v x).map Φ = (D.ρ (Sum.inr v) (D.c v)).toBlocks₁₂ := by
  ext i j
  simp only [Matrix.map_apply, ConjugationOffDiagonalBlock, sx, Matrix.add_apply, Matrix.of_apply, map_add, AlgHom.commutes, hΦ,
    Equiv.apply_symm_apply, vv, Sym2.lift_mk]
  rcases le_total i j with h | h
  · simp [min_eq_left h, max_eq_right h, Matrix.toBlocks₁₂]
  · have hs := congrFun (congrFun (rho D hD hp v).2.1 i) j
    have hs' := congrFun (congrFun (seed D hD hp v).2.1 i) j
    simp only [Matrix.transpose_apply, Matrix.toBlocks₁₂, Matrix.of_apply] at hs hs' ⊢
    rw [min_eq_right h, max_eq_left h, hs, ← hs']
    ring

theorem inv_map (D : GlobalLiftingData l E m) (hD : D.Ok) (hp : D.pol) (ε : Fin g ≃ RealPlacePairIndex D.F m) (v : InfinitePlace D.F)
    {R : CompleteNoetherianLocalAlgebra E} (x : Fin g → R.R) (hx : ∀ k, x k ∈ maximalIdeal R.R) (Φ : R.R →ₐ[OE E] D.R₀.R)
    (hΦ : ∀ k, Φ (x k) = vv D (ε k)) :
    (ConjugationOffDiagonalBlock D ε v x)⁻¹.map Φ = (D.ρ (Sum.inr v) (D.c v)).toBlocks₂₁ := by
  have h2 : (ConjugationOffDiagonalBlock D ε v x)⁻¹ * ConjugationOffDiagonalBlock D ε v x = 1 := Matrix.nonsing_inv_mul _ (Cm_unit D hD hp ε v x hx)
  have hm : (ConjugationOffDiagonalBlock D ε v x)⁻¹.map Φ * (D.ρ (Sum.inr v) (D.c v)).toBlocks₁₂ = 1 := by
    rw [← Cm_map D hD hp ε v x Φ hΦ]
    have := Matrix.map_mul (L := (ConjugationOffDiagonalBlock D ε v x)⁻¹) (M := ConjugationOffDiagonalBlock D ε v x) (f := (Φ : R.R →+* D.R₀.R))
    rw [h2, Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact this.symm
  calc (ConjugationOffDiagonalBlock D ε v x)⁻¹.map Φ = (ConjugationOffDiagonalBlock D ε v x)⁻¹.map Φ * ((D.ρ (Sum.inr v) (D.c v)).toBlocks₁₂ *
        (D.ρ (Sum.inr v) (D.c v)).toBlocks₂₁) := by rw [(rho D hD hp v).2.2.1, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hm, Matrix.one_mul]

theorem realPlaceAntidiagonalLift : FramedDeformation.RealPlaceSurjectivity.T.RealPlaceAntidiagonalLift₂ := by
  intro l _ E m g D ε v R x Φ hD hp hx hΦ
  have hu := Cm_unit D hD hp ε v x hx
  have h1 : ConjugationOffDiagonalBlock D ε v x * (ConjugationOffDiagonalBlock D ε v x)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have h2 : (ConjugationOffDiagonalBlock D ε v x)⁻¹ * ConjugationOffDiagonalBlock D ε v x = 1 := Matrix.nonsing_inv_mul _ hu
  obtain ⟨hSS, hSJ⟩ := antidiagonal_involution_preserves_splitForm (Cm_symm D hD hp ε v x) h1 h2
  have hcn := complexConj_not_mem_gal D hD v
  have hcases : ∀ h ∈ dgp D.F D.T D.c (Sum.inr v), h = 1 ∨ h = (D.c v : G) :=
    fun h hh => eq_one_or_eq_of_mem_zpowers_involution (c_sq D hD v) hh
  have h1L : (1 : G) ∈ Gal D.L := one_mem _
  refine ⟨fun h => if h ∈ Gal D.L then 1 else Matrix.fromBlocks 0 (ConjugationOffDiagonalBlock D ε v x) (ConjugationOffDiagonalBlock D ε v x)⁻¹ 0,
    ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro a ha b hb
    rcases hcases a ha with rfl | rfl <;> rcases hcases b hb with rfl | rfl <;>
      simp only [mul_one, one_mul, c_sq D hD v, if_pos h1L, if_neg hcn, hSS]
  · simp only [if_pos h1L]
  · intro h _ hL
    simp only [if_pos hL, ← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₁,
      and_self]
  · intro h _ hL
    simp only [if_neg hL, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₂₂, and_self]
  · intro _ h hh
    rcases hcases h hh with rfl | rfl
    · simp only [if_pos h1L, a_one D hD hp, map_one, one_smul, Matrix.mul_one, Matrix.one_mul,
        Matrix.transpose_one]
    · simp only [if_neg hcn]
      rw [hD.sym hp v, map_one, one_smul]
      exact hSJ
  · intro K
    refine ⟨D.L, hD.cm.fd, fun h _ hL i j => ?_⟩
    simp only [if_pos hL, sub_self, Matrix.zero_apply]
    exact zero_mem _
  · intro h hh i j
    rcases hcases h hh with rfl | rfl
    · try dsimp only
      rw [if_pos h1L, hD.lift.gh.one]
      simp only [Matrix.one_apply]
      split_ifs <;> simp
    · try dsimp only
      rw [if_neg hcn, (seed D hD hp v).1]
      rcases i with i | i <;> rcases j with j | j
      · simp
      · simp only [Matrix.fromBlocks_apply₁₂, ConjugationOffDiagonalBlock, sx, Matrix.add_apply, Matrix.map_apply, Matrix.of_apply,
          add_sub_cancel_left]
        exact hx _
      · simp only [Matrix.fromBlocks_apply₂₁]
        exact Cm_inv_sub D hD hp ε v x hx i j
      · simp
  · intro h hh
    rcases hcases h hh with rfl | rfl
    · try dsimp only
      rw [if_pos h1L, (hD.locR.1 _).gh.one]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    · try dsimp only
      rw [if_neg hcn, Matrix.fromBlocks_map, Cm_map D hD hp ε v x Φ hΦ, inv_map D hD hp ε v x hx Φ hΦ,
        Matrix.map_zero _ (map_zero _)]
      exact ((rho D hD hp v).1).symm

end FramedDeformation.RealPlaceLift
end
end
section

theorem FramedDeformation.RealPlaceSurjectivity.realPlaceAntidiagonalLift_holds : FramedDeformation.RealPlaceSurjectivity.T.RealPlaceAntidiagonalLift₂ := FramedDeformation.RealPlaceLift.realPlaceAntidiagonalLift

theorem FramedDeformation.RealPlaceDimensionSum.surj_holds (hP : FramedDeformation.RealPlaceSurjectivity.T.LiftP) : FramedDeformation.RealPlaceDimensionSum.T.Surj :=
  FramedDeformation.RealPlaceSurjectivity.surj hP FramedDeformation.RealPlaceSurjectivity.realPlaceAntidiagonalLift_holds

end
section

theorem FramedDeformation.IwahoriSelfPatching.dimSum_holds : FramedDeformation.IwahoriSelfPatching.T.DimSum :=
  FramedDeformation.RealPlaceDimensionSum.dimSum FramedDeformation.UpperBlockHomomorphism.fac (FramedDeformation.RealPlaceSurjectivity.surj FramedDeformation.BlockRepresentationReduction.finitePlaceLift_holds FramedDeformation.RealPlaceSurjectivity.realPlaceAntidiagonalLift_holds)

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation.EndomorphismDenseSet FramedDeformation.HeckeGeneratorFamilies

noncomputable section
namespace FramedDeformation.IwahoriAutomorphicEnd

theorem autEndU_asm (hGZ : GaloisRepExtendedIndex) (hR : IwahoriGeneratorRelations) (hD : FramedDeformation.IwahoriSelfPatching.T.DefSysU) (hM : NormFunctor.C.MidA) (hG : NormFunctor.C.GalOf)
    (hL : FramedDeformation.DefiniteSystemTruncation.T.LG0) (hC : FramedDeformation.DefiniteSystemTruncation.T.TorsionConditionClosed) (hN : NormFunctor.C.FiniteDomainCompleteLocal) : FramedDeformation.IwahoriSelfPatching.T.AutEndU := by
  intro l _ m K _ ι wt π r B₀ U₀ w P₀ ϖ u φ C hes hrd hPU hov hun hiw hφl hrc haut hinv hlim
  obtain ⟨E₀, hE₀, hD'⟩ := hD l m K ι wt π r B₀ U₀ w P₀ ϖ u φ C hes hrd hPU hov hun hiw hφl hrc haut hinv
  refine ⟨E₀, hE₀, ?_⟩
  intro E D hE hF hLK q Q δ hOk polarization_condition hpa hR' hout hV hQ hδ hδb
  have hfd : FiniteDimensional ℚ_[l] E := hOk.fd
  obtain ⟨I, I₀, inj, φ₀, H₀, K₀, G', e, H, act, hExt, hH₀, hLev, hφ, hinj, hdense, hseed⟩ :=
    hD' E D hE hF hLK q Q hOk polarization_condition hR' hout hQ
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := by
    have := Filter.hyperfilter_le_cofinite (α := ℕ)
    rwa [Nat.cofinite_eq_atTop] at this
  obtain ⟨y₀, hAug₀, hOcc₀, hUj, hlimI, hlimS⟩ := hseed U hU
  have hJ : ∀ n, ∀ b ≤ n, ∀ f ∈ (Ideal.span {rename Sum.inl
      ((fun (_ : ℕ) (_ : ℕ) => (1 : MvPolynomial (I n ⊕ Fin (m + 1)) (OE E))) n b)} *
      ∏ i : Unit, (fun (_ : Unit) n b => JdU (act n) b) i n b) ^ 1,
      (fun n b f => ∀ v : (H n).M, ∃ v', act n f v = (l : OE E) ^ b • v') n b f := by
    intro n b _ f hf
    simp only [map_one, Ideal.span_singleton_one, pow_one, Finset.univ_unique, Finset.prod_singleton,
      Ideal.top_mul] at hf
    exact hf
  obtain ⟨b, 𝔓, hb, hbn, hfin, hNak, hdep, -, htor⟩ := hM l E m q 0 G' 1 (fun n => I n ⊕ Fin (m + 1)) H₀ K₀
    (fun n b f => ∀ v : (H n).M, ∃ v', act n f v = (l : OE E) ^ b • v') U Unit
    (fun _ _ => 1) (fun _ n b => JdU (act n) b) hfd hU hH₀ hLev hJ
  have hOcc : ∀ y j, NormFunctor.OccursAlongUltrafilter U K₀ y j → j = 0 := by
    intro y j hy
    by_contra hj
    have hj' : 0 < j := Nat.pos_of_ne_zero hj
    have h1 : y 1 = 0 := hy 1 fun r => by
      obtain ⟨b₀, hb₀⟩ := hLev (r + 1) (by omega)
      obtain ⟨n₀, hn₀⟩ := hb₀ b₀ le_rfl
      exact (show ∀ᶠ n in (U : Filter ℕ), n₀ ≤ n from hU (eventually_ge_atTop n₀)).mono fun n hn =>
        FramedDeformation.EndomorphismDenseSet.cohomologicalNakayama_holds l E m q G' (r + 1) (I n ⊕ Fin (m + 1)) H₀ (K₀ n) _ (hn₀ n hn) j hj'
          ((hH₀ j).2.2 hj') r (by omega)
    simp at h1
  obtain ⟨x, hxP, hxy, h𝔓x, hdim⟩ := hdep y₀ 0 0 hAug₀ ⟨0, hOcc₀⟩ fun j hj => by
    have := hOcc y₀ j hj
    omega
  have hfinx : RingHom.Finite (A := PS E (q * 1)) (B := (∀ n, NormFunctor.PPa E q m (I n ⊕ Fin (m + 1))) ⧸ x)
      ((Ideal.Quotient.mk x).comp (NormFunctor.constantPolyPiHom E q m fun n => I n ⊕ Fin (m + 1))) := by
    have e : (Ideal.Quotient.mk x).comp (NormFunctor.constantPolyPiHom E q m fun n => I n ⊕ Fin (m + 1)) =
        (Ideal.Quotient.factor h𝔓x).comp ((Ideal.Quotient.mk 𝔓).comp (NormFunctor.constantPolyPiHom E q m fun n => I n ⊕ Fin (m + 1))) := by
      ext a
      rfl
    rw [e]
    exact RingHom.Finite.comp (RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective h𝔓x)) hfin
  have hgenO : ∀ c, ∃ o : OE E, y₀ (heckeGeneratorFamily E q m I c) = o := by
    intro c
    rcases c with (i | s) | j
    · exact ⟨⟨_, (FramedDeformation.EndomorphismLimit.oClosed l E hfd).mem_of_tendsto (hlimI i)
        (Eventually.of_forall fun n => Subtype.property _)⟩, rfl⟩
    · exact ⟨⟨_, (FramedDeformation.EndomorphismLimit.oClosed l E hfd).mem_of_tendsto (hlimS s)
        (Eventually.of_forall fun n => Subtype.property _)⟩, rfl⟩
    · exact ⟨⟨u j, (hUj j).2⟩, (hUj j).1⟩
  have hdim' : ((q + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim ((∀ n, NormFunctor.PPa E q m (I n ⊕ Fin (m + 1))) ⧸ x) := by
    have e : q * 1 - 0 + 1 = q + 1 := by omega
    rw [e] at hdim
    exact hdim
  obtain ⟨B, σB, g, z₀, hdom, hkd, hz₀g, hz₀σ, hiso, hext⟩ := FramedDeformation.EndomorphismDenseSet.subalgebraCompleteLocalDomain_holds l E (q * 1) (q + 1) _
    (NormFunctor.constantPolyPiHom E q m fun n => I n ⊕ Fin (m + 1)) x y₀ _ (heckeGeneratorFamily E q m I) hfd hxP hfinx hxy hAug₀ hgenO hdim' hN
  have hext' : ∀ z : B.R →+* Ql l, ∃ w : (∀ n, NormFunctor.PPa E q m (I n ⊕ Fin (m + 1))) →+* Ql l,
      𝔓 ≤ RingHom.ker w ∧ (∀ a, w (NormFunctor.constantPolyPiHom E q m (fun n => I n ⊕ Fin (m + 1)) a) = z (σB a)) ∧
      ∀ c, w (heckeGeneratorFamily E q m I c) = z (g c) := by
    intro z
    obtain ⟨w, hxw, hwC, hwX⟩ := hext _ id (z.comp (MvPolynomial.eval₂Hom (σB : PS E (q * 1) →+* B.R) g))
      fun p hp => by simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom]; rw [show g = g ∘ id from rfl, hp, map_zero]
    exact ⟨w, h𝔓x.trans hxw, fun a => by simpa using hwC a, fun c => by simpa using hwX c⟩
  have htor' : ∀ z : (∀ n, NormFunctor.PPa E q m (I n ⊕ Fin (m + 1))) →+* Ql l,
      (∀ o : OE E, z (NormFunctor.constantPolyPiHom E q m (fun n => I n ⊕ Fin (m + 1)) (MvPowerSeries.C o)) = o) →
      𝔓 ≤ RingHom.ker z → NormFunctor.TorPtA U (fun n => JdU (act n) (b n)) z := by
    intro z hz h𝔓
    have e : (fun n => NormFunctor.upA E q m (I n ⊕ Fin (m + 1))
        ((fun (_ : ℕ) (_ : ℕ) => (1 : MvPolynomial (I n ⊕ Fin (m + 1)) (OE E))) n (b n))) = 1 := by
      funext n
      exact map_one _
    obtain ⟨_, h⟩ := htor z hz h𝔓 (by rw [e, map_one]; exact one_ne_zero)
    exact h
  have hlimI' : ∀ i : ∀ n, I n, Tendsto (fun n => (((D.R' (φ₀ (inj n (i n)))⁻¹).toBlocks₁₁.trace : OE E) : Ql l))
      (U : Filter ℕ) (nhds ((z₀ (g (Sum.inl (Sum.inl i))) : OE E) : Ql l)) := fun i => by
    rw [hz₀g]
    exact hlimI i
  have hlimS' : ∀ s : Fin q × Fin m, Tendsto (fun n => (((-1 : OE E) ^ (s.2.val + 1) *
      (D.R' ((Q n).φ s.1)⁻¹).toBlocks₁₁.charpoly.coeff (m - 1 - s.2.val) : OE E) : Ql l))
      (U : Filter ℕ) (nhds ((z₀ (g (Sum.inl (Sum.inr s))) : OE E) : Ql l)) := fun s => by
    rw [hz₀g]
    exact hlimS s
  have hunz : ∀ j, ((z₀ (g (Sum.inr j)) : OE E) : Ql l) ≠ 0 := by
    intro j
    rw [hz₀g]
    show y₀ (fun _ => X (Sum.inl (Sum.inr j))) ≠ 0
    rw [(hUj j).1]
    obtain ⟨_, _, _, hu⟩ := hiw
    exact (hu j (by omega)).1
  have hpa' : ∀ g ∈ Gal D.L, (D.a g : Ql l) * eps l g ^ (m - 1) = 1 := by rw [hLK]; exact hpa
  have hV' : ∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔
      ∀ P : D.T, (l : Zb) ∈ P.1 → C.up D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y := by rw [hLK]; exact hV
  obtain ⟨N, hNfd, huni, hesr⟩ := hR l m K ι wt π r B₀ U₀ (Ideal.absNorm w.asIdeal) e φ E D C q Q I I₀ inj φ₀ H act
    U b 𝔓 B σB g z₀ hfd hes hrd hOk polarization_condition hLK hR' hExt hφ hinj hU hb hbn htor' hdom hz₀σ hunz hlimI' hext'
  refine ⟨U, InverseElementsAtLevel inj φ₀, B, fun i b => σB (MvPowerSeries.X (finProdFinEquiv (i, b))), SequenceValue inj φ₀ (g ∘ Sum.inl), z₀,
    generatorOrOne (g ∘ Sum.inr), N, ⟨hU, fun n => ⟨?_, FramedDeformation.EndomorphismLimit.densityFromApproximation_holds _ _ fun g' hg' N hN => ?_⟩, hdom, hkd, fun i b => ?_,
      fun γ hγ => ?_, fun P' hP' hle hη _ => hiso P' hP' hle fun j => ?_, ⟨1, one_ne_zero, fun ε hε => ?_⟩⟩,
    fun j hj => ?_, hNfd, huni, hesr⟩
  · rintro _ ⟨i, rfl⟩
    exact (Gal D.L).inv_mem (hφ _)
  · obtain ⟨i, hi⟩ := hdense n g' hg' N hN
    exact ⟨_, ⟨i, rfl⟩, hi⟩
  · rw [hz₀σ]
    simp [DerivedPatching.cc]
  · simp only [SequenceValue, dif_pos hγ, Function.comp_apply]
    have e : (fun n => (((D.R' (γ n)).toBlocks₁₁.trace : OE E) : Ql l)) =
        fun n => (((D.R' (φ₀ (inj n (ich hγ n)))⁻¹).toBlocks₁₁.trace : OE E) : Ql l) := by
      funext n
      rw [show (φ₀ (inj n (ich hγ n)))⁻¹ = γ n from (hγ n).choose_spec]
    rw [e]
    exact hlimI' (ich hγ)
  · have := hη (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
    simp only [Prod.mk.eta, Equiv.apply_symm_apply] at this
    exact this
  · obtain ⟨ε', hε', h⟩ := hGZ l E m D C q Q δ I I₀ inj φ₀ H act U b 𝔓 B σB (g ∘ Sum.inl) z₀ hfd hOk polarization_condition hpa'
      hinv hlim hV' hQ hδ hδb hG hL hC hφ hinj (fun n => (hExt n).ext) hU hb hbn hfin htor' hz₀σ hlimI' hlimS'
      (fun z => by
        obtain ⟨w', h1, h2, h3⟩ := hext' z
        exact ⟨w', h1, h2, fun c => h3 (Sum.inl c)⟩) ε hε
    exact ⟨ε', hε', fun z hz _ => h z hz⟩
  · have hj' : j < m + 1 := by omega
    simp only [generatorOrOne, dif_pos hj', Function.comp_apply]
    rw [hz₀g]
    exact (hUj ⟨j, hj'⟩).1

end FramedDeformation.IwahoriAutomorphicEnd

end
end
