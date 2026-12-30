import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.WalshTests
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds
open GaussianFoundations Lin.Sub
open scoped symmDiff
variable {L : Lin} {ι : Type} [Finite ι] (S T : Set ι) (X Y : L.Sub ι)

open Classical in
def signs : Mat ι ι := .of (fun x i => if i ∈ S then -x i else x i) fun g x k => by split <;> simp

@[simp] theorem signs_app {V : Type} [AddCommGroup V] (x : ι → V) (i) [Decidable (i ∈ S)] : (signs S).app x i = if i ∈ S then -x i else x i := by
  simp [signs]

theorem signs_signs {V : Type} [AddCommGroup V] (x : ι → V) : (signs S).app ((signs T).app x) = (signs (S ∆ T)).app x := by
  classical
  ext i; by_cases a : i ∈ S <;> by_cases b : i ∈ T <;> simp [Set.mem_symmDiff, a, b]

@[simp] theorem signs_empty {V : Type} [AddCommGroup V] (x : ι → V) : (signs ∅).app x = x := by ext; simp

@[simp] theorem signs_self {V : Type} [AddCommGroup V] (x : ι → V) : (signs S).app ((signs S).app x) = x := by simp [signs_signs]

def width [Ranked L] : ℝ := exc X (X.map (signs S))
