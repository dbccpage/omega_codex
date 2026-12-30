import Gln.GaussianModel.MaassForms.Variety.SlowSequences

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

section
variable {Ω : Lin} [Sited Ω] {α : Type} (k : SubField Ω)

def Sys.fill (V : Sys Ω) : Sys Ω := sys ⊤ (V.source ⊓ V.kernel ⊔ Classical.epsilon fun Z => k Z ∧ IsCompl V.source Z)

structure Knife (V : Sys Ω) (J : α → Ω.Sub Unit) : Prop where
  copy (l) : sys ⊤ (J l) = V.fill k
  rk_eq (l) : rk (J l) = 1 - V.rank
  indep (l m) : l ≠ m → Indep (J l) (J m)

structure IsCut [Fintype α] (J : α → Ω.Sub Unit) (η : ℝ) (C N A : Ω.Sub Unit) : Prop where
  const : k C
  le : C ≤ N
  source (l) : Indep N (J l)
  kernel (l) : Indep A (J l)
  rel : ∃ K : α → Ω.Sub Unit, (∀ l, k (K l)) ∧ (∀ l, C ≤ K l) ∧ (∀ l m, l ≠ m → Indep (K l) (J m)) ∧ ∑ l, exc (K l) (A ⊔ J l) ≤ η

def Sys.IsCut (V : Sys Ω) (j : ℕ) (η : ℝ) (C X : Sys Ω) : Prop :=
  ∃ (J : Fin j → Ω.Sub Unit) (C' N A : _), Knife k V J ∧ Maass.IsCut k J (η * exc N A) C' N A ∧ sys C' A = C ∧ sys N A = X

def Cut.IsQuot (Q X : Sys Ω) : Prop := ∃ N A B : Ω.Sub Unit, N ⊓ A ≤ B ∧ sys N B = Q ∧ sys N A = X

end

namespace Varieties
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {ι : Type} [Fintype ι] (𝓕 : Varieties Ω ι) (V : ∀ n, Sys (Ω n)) (j : I → ℕ)

structure Timed (τ : ℝ) : Prop where
  «over» : 𝓕.Over V
  thin : Tendsto (fun n => (V n).rank) 𝓕.𝒰 (𝓝 0)
  time : Tendsto (fun n => j n * (V n).rank) 𝓕.𝒰 (𝓝 τ)

structure IsCut (σ : ℝ) (C X : ∀ n, Sys (Ω n)) : Prop where
  «over» : 𝓕.Over X
  cut : ∀ η > 0, ∀ᶠ n in 𝓕.𝒰, Sys.IsCut (𝓕.const n) (V n) (j n) η (C n) (X n)
  share : Tendsto (fun n => (C n).rank / (X n).rank) 𝓕.𝒰 (𝓝 σ)

def HasCut (σ : ℝ) (X : ∀ n, Sys (Ω n)) : Prop := ∃ σ' C, σ ≤ σ' ∧ 𝓕.IsCut V j σ' C X

def cutConst (d : ℕ) : ℝ := 200 * d ^ 2 * Real.exp d

theorem cutConst_nonneg (d) : 0 ≤ cutConst d := by unfold cutConst; positivity

end Varieties
end
end Maass
