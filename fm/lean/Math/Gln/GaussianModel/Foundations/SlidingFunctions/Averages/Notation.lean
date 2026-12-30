import Gln.GaussianModel.Foundations.SlidingFunctions.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Bounded

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] {Z : Flow}

@[fun_prop] structure Marked (m : Z → L.SubspaceFlag) : Prop extends BddFlags m where
  support : ∃ ξ, ∀ ζ, m ζ ≠ 0 → |Z.pos ζ| ≤ ξ

@[fun_prop] structure Confined (f : Z → ℝ) : Prop extends BddReal f where
  support : ∃ ξ, ∀ ζ, f ζ ≠ 0 → |Z.pos ζ| ≤ ξ

attribute [fun_prop] Marked.toBddFlags Confined.toBddReal

structure IsFlatCone (C : Set L.SubspaceFlag) : Prop where
  neutral {y} : y ∈ C → y.In (Neutral ·)
  zero : 0 ∈ C
  add {y z} : y ∈ C → z ∈ C → y + z ∈ C
  smul {y} {c : ℝ} : 0 ≤ c → y ∈ C → c • y ∈ C
  pair_add {x y z} : x ∈ C → y ∈ C → z ∈ C → pair (y + z) x = pair y x + pair z x

structure IsOrthogonalStaircase {ι : Type*} (ϱ : L.SubspaceFlag) (y : ι → L.SubspaceFlag) : Prop where
  flat : ∃ C, IsFlatCone C ∧ ϱ ∈ C ∧ ∀ i, y i ∈ C
  norm_le (i) : ‖y i‖ ≤ 1
  pair_eq : Pairwise fun i j => pair (y i) (y j) = 0

theorem isFlatCone_chart {ℓ : ℕ} {I : Type} (R : Charts L ℓ I) (τ : Aut L) : IsFlatCone ((τ • R.q ·) '' Ici 0) := by
  have p (a b c) : pair (R.q (a + b)) (R.q c) = pair (R.q a) (R.q c) + pair (R.q b) (R.q c) := by
    simp only [R.pair_q]; exact Finsupp.sum_add_index' (by simp) (by simp [add_mul])
  have s (t : ℝ) (a c) : pair (R.q (t • a)) (R.q c) = t * pair (R.q a) (R.q c) := by
    simp only [R.pair_q, Finsupp.mul_sum, ← mul_assoc]; exact Finsupp.sum_smul_index (by simp)
  have a (a b) : R.q a + R.q b = R.q (a + b) := eq_of_le_pair <| by
    rw [Flag.norm_add_sq]; simp only [← pair_self]
    linarith [le_pair_add_left (R.q a) (R.q b) (R.q (a + b)), p a b (a + b), p a b a, p a b b, Flag.pair_comm (R.q a) (R.q b),
      Flag.pair_comm (R.q a) (R.q (a + b)), Flag.pair_comm (R.q b) (R.q (a + b))]
  refine ⟨?_, ⟨0, self_mem_Ici, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨c, -, rfl⟩; exact (in_neutral_aut τ).2 (R.neutral_q c)
  · simp [show R.q 0 = 0 by simpa using R.pair_q 0 0]
  · rintro _ _ ⟨b, h, rfl⟩ ⟨c, k, rfl⟩; exact ⟨b + c, add_nonneg (a := b) h k, by simp only [← a, aut_add]⟩
  · rintro _ t n ⟨c, h, rfl⟩
    refine ⟨t • c, smul_nonneg (b₁ := c) n h, (congrArg (τ • ·) (eq_of_le_pair ?_)).trans (aut_smul ..)⟩
    rw [Flag.norm_smul _ n, pair_smul_right _ _ n, ← pair_self, s, Flag.pair_comm, s, pair_self]; linarith
  · rintro _ _ _ ⟨_, -, rfl⟩ ⟨_, -, rfl⟩ ⟨_, -, rfl⟩; simp only [← aut_add, pair_aut, a, p]

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

structure Loaded (w : Nat.Primes →₀ ℝ) (s : ℝ) (m : PrimePlace L → L.SubspaceFlag) : Prop where
  nonneg (p) : 0 ≤ w p
  pos : 0 < s
  marks : BddFlags m

namespace Frobenius
variable (T : Frobenius D Z)

def total (f : Z → ℝ) (z : Z) : ℝ := ∫ ω, f (T.θ ω * z⁻¹) ∂weights D

def resp (m : Z → L.SubspaceFlag) (t : ℝ) (z : Z) (y : L.SubspaceFlag) : ℝ :=
  ∫ ω, response ω.2 (D.thick 1 (Z.pos z - t - log ω.1) ω) (m (T.θ ω * z⁻¹)) y ∂weights D

end GaussianFoundations.SlidingFunctions.Frobenius
