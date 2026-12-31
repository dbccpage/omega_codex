import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Basic

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations Maass Heights.Complete Filter Topology
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Component.Surface K P} (𝓕 : Frames 𝓢) (a b : ℝ)

def tame : Filter (Frame K P) := ⨆ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (X : I → Frame K P) (_ : ∀ i, (X i).Valid)
  (_ : Tendsto X 𝒰 (𝓕.frames a b)) (_ : 𝓢.IsFrame 𝒰 (fun i => (X i).toSample₂) (fun i => (X i).κ) a b), map X 𝒰

def tamePairs : Filter (Frame K P × Frame K P) :=
  ((𝓝[>] 0).bind fun ζ => (tame 𝓕 a b).curry (𝓕.frames ζ ζ)) ⊓ 𝓟 {y | Disjoint y.1.sites y.2.sites}

variable {𝓕 a b}

theorem eventually_tame {p : Frame K P → Prop} : (∀ᶠ X in tame 𝓕 a b, p X) ↔ ∀ (I : Type) (𝒰 : Ultrafilter I), Unbounded (𝒰 : Filter I) → ∀ X : I → Frame K P,
    (∀ i, (X i).Valid) → Tendsto X 𝒰 (𝓕.frames a b) → 𝓢.IsFrame 𝒰 (fun i => (X i).toSample₂) (fun i => (X i).κ) a b → ∀ᶠ i in 𝒰, p (X i) := by
  simp only [tame, eventually_iSup, eventually_map]

theorem eventually_tamePairs {q : Frame K P × Frame K P → Prop} :
    (∀ᶠ y in tamePairs 𝓕 a b, q y) ↔ ∀ᶠ ζ in 𝓝[>] 0, ∀ᶠ X in tame 𝓕 a b, ∀ᶠ T in 𝓕.frames ζ ζ, Disjoint X.sites T.sites → q (X, T) := by
  simp only [tamePairs, eventually_inf_principal, eventually_bind, eventually_curry_iff, Set.mem_ofPred]

theorem tame_le : tame 𝓕 a b ≤ 𝓕.frames a b := fun _ h => eventually_tame.2 fun _ _ _ _ _ l _ => l h

theorem tamePairs_le : tamePairs 𝓕 a b ≤ 𝓕.pairs a b := fun _ h => eventually_tamePairs.2 (((𝓕.eventually_pairs).1 h).mono fun _ h => tame_le h)

theorem tendsto_tame : Tendsto Prod.fst (tamePairs 𝓕 a b) (tame 𝓕 a b) := fun _ h =>
  eventually_tamePairs.2 (.of_forall fun _ => Eventually.mono h fun _ m => .of_forall fun _ _ => m)

end RankTwoForms.Same.Twist
