import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.Defs
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators

noncomputable section

namespace SteinbergForms.Lifting
open GaussianFoundations RankTwoForms ValuedField Filter

variable {K : Lin} {α β : Type} [Fintype α] [Fintype β]

open Classical in
def blockMap {σ : α → Type} {τ : β → Type} [∀ i, Finite (σ i)] [∀ j, Finite (τ j)] (f : ∀ i j, K.Map (σ i) (τ j)) : K.Map (Σ i, σ i) (Σ j, τ j) :=
  ∑ i, ∑ j, ((Lin.Map.ofMat (.extend (Sigma.mk j))).comp (f i j)).comp (.ofMat (.pull (Sigma.mk i)))

@[simp] theorem blockMap_apply {σ : α → Type} {τ : β → Type} [∀ i, Finite (σ i)] [∀ j, Finite (τ j)] (f : ∀ i j, K.Map (σ i) (τ j)) (x j k) :
    blockMap f x ⟨j, k⟩ = ∑ i, f i j (fun l => x ⟨i, l⟩) k := by
  obtain ⟨e, h⟩ : ∃ e : K.Map (Σ i, σ i) (Σ j, τ j) →+ K.M, ∀ f, e f = f x ⟨j, k⟩ := ⟨.mk' (· x ⟨j, k⟩) fun _ _ => rfl, fun _ => rfl⟩
  rw [← h, blockMap]
  refine (map_sum e ..).trans (Finset.sum_congr rfl fun i _ => (map_sum e ..).trans ((Fintype.sum_eq_single j fun l n => ?_).trans ?_))
  · simp [h, n]
  · simp [h, sigma_mk_injective.extend_apply]

variable [Tensor K] [ValuedField K] {B J : Type} [Ring B] [Algebra ℚ B]

def Degrees.depthRanks (A : Degrees B J) {σ : J → Type} [∀ a, Finite (σ a)] (act : ∀ a b, B → K.Map (σ a) (σ b)) (X : ∀ a, K.Sub (σ a)) (θ : ℝ)
    (m : A.Block) : ℝ := len ((blockMap fun i j => act (m.src i) (m.tgt j) (m.entry i j)).act (lat (.sigma fun i => X (m.src i)))) (ball θ)

def Nets.Functional.number {ι κ : Type} [Fintype κ] [DecidableEq κ] {n W : ℕ} {A : Nets κ n} {S : ι → A.Parts} {ν} (F : Functional S ν W)
    (r : ℝ → A.degrees.Block → ℝ) : ℝ := limsup (fun θ => F (r θ) / θ) atTop

end SteinbergForms.Lifting
