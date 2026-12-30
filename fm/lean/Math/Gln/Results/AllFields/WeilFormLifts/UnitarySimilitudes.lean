import Gln.Results.AllFields.Covers.DirectSums
import Gln.Results.Clauses.AutomorphicForms.Functoriality.CentralWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry

variable {m : ℕ} {U X : Matrix (Fin m) (Fin m) ℂ}

def IsSimilitude (U : Matrix (Fin m) (Fin m) ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ U * Uᴴ = c • 1 ∧ Uᴴ * U = c • 1

theorem similitude {l : ℂ} (o : l ≠ 0) (u : l • U ∈ unitaryGroup (Fin m) ℂ) : IsSimilitude U := by
  have z : l * star l ≠ 0 := mul_ne_zero o (star_ne_zero.2 o)
  have a := mem_unitaryGroup_iff.1 u
  have b := mem_unitaryGroup_iff'.1 u
  rw [star_smul, smul_mul_smul_comm, star_eq_conjTranspose] at a b
  rw [mul_comm] at b
  exact ⟨_, inv_ne_zero z, (eq_inv_smul_iff₀ z).2 a, (eq_inv_smul_iff₀ z).2 b⟩

theorem IsSimilitude.adjoint (u : IsSimilitude U) (e : X * U = U * X) : Xᴴ * U = U * Xᴴ := by
  obtain ⟨c, o, a, b⟩ := u
  have d : Uᴴ * Xᴴ = Xᴴ * Uᴴ := by simpa only [conjTranspose_mul] using congrArg (·ᴴ) e
  refine smul_right_injective _ o ?_
  calc c • (Xᴴ * U) = U * (Uᴴ * Xᴴ) * U := by rw [← mul_assoc, a, smul_one_mul, smul_mul_assoc]
    _ = c • (U * Xᴴ) := by rw [d, ← mul_assoc, mul_assoc _ _ U, b, mul_smul_comm, mul_one]

theorem IsSimilitude.normal (u : IsSimilitude U) (e : X * U = U * X) (h : Xᴴ * X = X * Xᴴ) : U * X * (U * X)ᴴ = (U * X)ᴴ * (U * X) := by
  have d := u.adjoint e
  obtain ⟨c, -, a, b⟩ := u
  calc U * X * (U * X)ᴴ = X * (U * Xᴴ) * Uᴴ := by rw [conjTranspose_mul, ← e]; simp only [mul_assoc]
    _ = c • (X * Xᴴ) := by rw [← d, ← mul_assoc, mul_assoc _ U, a, mul_smul_comm, mul_one]
    _ = _ := by rw [conjTranspose_mul, mul_assoc, ← mul_assoc _ U, b, smul_one_mul, mul_smul_comm, h]

theorem normal_basis {G : Type} [Group G] {r : G →* GL (Fin m) ℂ} {H : G → Prop} (ss : IsSemisimple r)
    (ex : ∀ d (τ : G →* GL (Fin d) ℂ) (p : Matrix (Fin d) (Fin m) ℂ) (s : Matrix (Fin m) (Fin d) ℂ), (∀ g, p * (r g).val * s = (τ g).val) → IsIrreducible τ →
      ∃ T : GL (Fin d) ℂ, ∀ g, H g → IsSimilitude (T⁻¹ * τ g * T).val)
    {γ : ℂ → G} (dγ : ∀ p q, Differentiable ℂ fun z => (r (γ z)).val p q) (hγ : ∀ t : ℝ, H (γ (t * I))) (cγ : ∀ z z', γ z * γ z' = γ z' * γ z) :
    ∃ T : GL (Fin m) ℂ, ∀ u z, H u → γ z * u = u * γ z → ∃ M, (r (u * γ z)).val * T.val = T.val * M ∧ M * Mᴴ = Mᴴ * M := by
  obtain ⟨s, d, S, τ, rep, irr⟩ := IsobaricReciprocityDirectSums.st_decompose _ ℂ m r ss
  have cut (i g) : S.p i * (r g).val * S.s i = (τ i g).val := (congrArg (· * S.s i) (rep g i).1).trans (by rw [Matrix.mul_assoc, S.one, Matrix.mul_one])
  choose T hT using fun i => ex _ (τ i) _ _ (cut i) (irr i)
  obtain ⟨M, hM⟩ : ∃ M : ∀ i, G → Matrix (Fin (d i)) (Fin (d i)) ℂ, ∀ i g, M i g = ((T i)⁻¹ * τ i g * T i).val := ⟨_, fun _ _ => rfl⟩
  simp only [← hM] at hT
  have mul (i a b) : M i (a * b) = M i a * M i b := by simp only [hM, map_mul, Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]
  have dM (i p q) : Differentiable ℂ fun z => M i (γ z) p q := by
    simp only [hM, Units.val_mul, ← cut]
    exact FunctorialOperations.Blocks.diff _ _ (FunctorialOperations.Blocks.diff _ _ dγ) p q
  obtain ⟨A, B, ab, ba, e⟩ := AllSums.iso_split (AllSums.rebase S fun i => (T i)⁻¹) (F := fun g => (r g).val) (M := M) fun g i => by
    show (r g).val * (S.s i * (T i).val) = S.s i * (T i).val * _
    rw [hM, Units.val_mul, Units.val_mul, ← Matrix.mul_assoc, (rep g i).2]
    simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left]
  let q : Fin m ≃ Σ i, Fin (d i) := (Fintype.equivFinOfCardEq (by simpa using (IsobaricReciprocityDirectSums.st_charpoly ℂ m s d S).1)).symm
  refine ⟨⟨A.submatrix id q, B.submatrix q id, by rw [submatrix_mul_equiv, ab, submatrix_id_id], (congrArg (submatrix · q q) ba).trans (submatrix_one_equiv q)⟩,
    fun u z h c => ⟨(blockDiagonal' fun i => M i (u * γ z)).submatrix q q, ?_, ?_⟩⟩
  · exact (congrArg (submatrix · id q) (e (u * γ z))).trans (submatrix_mul_equiv A _ id q q).symm
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
    refine congrArg (fun Z => (blockDiagonal' Z).submatrix q q) (funext fun i => ?_)
    rw [mul]
    exact (hT i u h).normal (by rw [← mul, c, mul]) (FunctorialOperations.Blocks.comm (h := fun z => M i (γ z)) (dM i) (fun t => (hT i _ (hγ t)).adjoint (by rw [← mul, cγ, mul])) z)

end SectionsAndComplements.Close.Gr
