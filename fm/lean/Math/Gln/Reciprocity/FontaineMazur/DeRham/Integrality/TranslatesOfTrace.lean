import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.Defs
import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.MovingFamily
import Gln.Reciprocity.FontaineMazur.DeRham.Purity.Constituent
import Gln.Reciprocity.FontaineMazur.Traces.Readings.Sample

noncomputable section

open Finset FontaineMazurTheory.Traces PadicInt

namespace FontaineMazurTheory.DeRham.Integral

variable (R : Rep)

theorem pow_κ_ne_zero : (R.ℓ : ℤ_[R.ℓ]) ^ R.order.κ ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 R.prime.out.ne_zero)

theorem coord_mul_mul (a g b : R.Γ) (i : R.Index) :
    R.order.coord (a * g * b) i = ∑ j, R.order.coord g j * R.order.coord (a * R.order.basis j * b) i := by
  apply mul_left_cancel₀ (pow_κ_ne_zero R)
  have this (x g) : R.tr (x * (a * g * b)) = R.tr (g * (b * (x * a))) := by
    simpa only [mul_assoc] using R.tr_mul_comm (x * a) (g * b)
  simp only [mul_sum, mul_left_comm ((R.ℓ : ℤ_[R.ℓ]) ^ R.order.κ), R.pow_mul_coord, this, R.order.tr_mul g]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..)

def regular : R.Γ →* Matrix R.Index R.Index ℤ_[R.ℓ] where
  toFun g := .of fun i j => R.order.coord (g * R.order.basis j) i
  map_one' := by
    refine Matrix.ext fun i j => mul_left_cancel₀ (pow_κ_ne_zero R) ?_
    simp [R.pow_mul_coord, R.order.sum_dual, Matrix.one_apply]
  map_mul' g h := Matrix.ext fun i j => by
    simpa [Matrix.mul_apply, mul_assoc, mul_comm] using coord_mul_mul R g (h * R.order.basis j) 1 i

theorem regular_apply (g i j) : regular R g i j = R.order.coord (g * R.order.basis j) i := rfl

theorem isEntry_regular (i j : R.Index) : IsEntry R (regular R · i j) := by
  refine ⟨R.order.κ, ∑ k, R.order.dual i k • R.ρ (R.order.basis j * R.order.basis k), fun g => ?_⟩
  simp only [regular_apply, R.pow_mul_coord, sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, ← map_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, R.tr_mul_comm, mul_assoc]
  rfl

theorem regular_eq_sum (n : ℕ) (g : R.Γ) : matrixMod (regular R) n g =
    ∑ i, toZModPow n (R.order.coord g i) • matrixMod (regular R) n (R.order.basis i) := by
  ext i j
  simpa [Matrix.sum_apply, regular_apply] using congrArg (toZModPow n) (coord_mul_mul R 1 g (R.order.basis j) i)

theorem exists_trace (n : ℕ) : ∃ t : Matrix R.Index R.Index (ZMod (R.ℓ ^ n)) →ₗ[ZMod (R.ℓ ^ n)] ZMod (R.ℓ ^ n),
    ∀ g, t (matrixMod (regular R) n g) = R.trMod n g := by
  refine ⟨∑ i, ∑ j, toZModPow n (R.order.coord 1 j * R.tr (R.order.basis i)) • Matrix.entryLinearMap _ _ i j, fun g => ?_⟩
  have h₁ := R.order.tr_mul g 1
  have h₂ := coord_mul_mul R g 1 1
  simp only [mul_one] at h₁ h₂
  simp [Rep.trMod, h₁, h₂, sum_mul, regular_apply, mul_right_comm]

variable {R}

theorem HasTrivial.sum_coord (h : HasTrivial R) (g : R.Γ) : ∑ i, R.order.coord g i = 1 := by
  obtain ⟨ι, _, _, τ, k, pos, eq⟩ := h
  obtain ⟨B, hB⟩ : ∃ B, B = τ g - ∑ i, R.order.coord g i • τ (R.order.basis i) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 1 - ∑ i, R.order.coord g i := ⟨_, rfl⟩
  let t (j : ℕ) (x) := (B ^ j * τ x).trace + k * s ^ j
  have step (j x) : t (j + 1) x = t j (g * x) - ∑ i, R.order.coord g i * t j (R.order.basis i * x) := by
    simp only [t, pow_succ]
    generalize B ^ j = A
    generalize s ^ j = a
    simp only [mul_add, sum_add_distrib, ← sum_mul]
    rw [hB, hs, mul_assoc, sub_mul, mul_sub A, sum_mul, mul_sum]
    simp
    ring
  have zero (j x) : t (j + 1) x = 0 := by
    induction j generalizing x with
    | zero => rw [step, sub_eq_zero]; simpa only [t, pow_zero, one_mul, mul_one, ← eq] using R.order.tr_mul g x
    | succ j ih => rw [step]; simp [ih]
  let f : ℤ_[R.ℓ] →+* PadicAlgCl R.ℓ := (algebraMap ℚ_[R.ℓ] _).comp Coe.ringHom
  have inj : Function.Injective f := (algebraMap ℚ_[R.ℓ] (PadicAlgCl R.ℓ)).injective.comp Subtype.val_injective
  obtain ⟨j, hj⟩ := Purity.isNilpotent_of_trace_pow
    (B := f.mapMatrix (Matrix.fromBlocks B 0 0 (.diagonal fun _ : Fin k => s))) fun j => by
      rw [← map_pow, Matrix.fromBlocks_diagonal_pow, Matrix.diagonal_pow]
      simpa [t, Matrix.trace] using congrArg f (zero j 1)
  rw [← map_pow, Matrix.fromBlocks_diagonal_pow, Matrix.diagonal_pow] at hj
  have := congrFun₂ hj (.inr ⟨0, pos⟩) (.inr ⟨0, pos⟩)
  simp [map_eq_zero_iff f inj] at this
  exact (sub_eq_zero.1 (hs ▸ this.1)).symm

theorem exists_hom {n : ℕ} {W : Type} [AddCommGroup W] [Module (ZMod (R.ℓ ^ n)) W] (φ : R.Γ → W)
    (h : ∀ g, φ g = ∑ i, toZModPow n (R.order.coord g i) • φ (R.order.basis i)) :
    ∃ T : R.Sample n →ₗ[ZMod (R.ℓ ^ n)] W, ∀ c g, T (R.vec n c g) = (R.ℓ : ZMod (R.ℓ ^ n)) ^ R.order.κ • φ g := by
  refine ⟨∑ i, (∑ k, toZModPow n (R.order.dual i k) • ∑ c, R.read n c (R.order.basis k)).smulRight
    (φ (R.order.basis i)), fun c g => ?_⟩
  rw [h g, smul_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.smulRight_apply, smul_smul]
  congr 1
  simpa [Rep.trMod, R.tr_mul_comm g] using (congrArg (toZModPow n) (R.pow_mul_coord g i)).symm

end FontaineMazurTheory.DeRham.Integral
