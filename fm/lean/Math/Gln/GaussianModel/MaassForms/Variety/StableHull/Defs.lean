import Gln.GaussianModel.MaassForms.Variety.SlowSequences

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
variable (𝓕)

structure Pad where
  sys : ∀ n, Sys (Ω n)
  κ : I → ℝ
  width : ι → ℝ
  isPad : 𝓕.IsPad sys κ width
  isPad_mul {V b} : 𝓕.Box V b → 𝓕.Absorbed (sys * V) κ → 𝓕.IsPad (sys * V) κ (width + b)

structure Bounded (X : ∀ n, Sys (Ω n)) : Prop where
  «over» : 𝓕.Over X
  incl : ∃ E a, 𝓕.Even E a ∧ 𝓕.Incl X E

variable [DecidableEq ι] (s : Finset ι)

def late : Filter 𝓕.Pad := comap Pad.width (Filter.pi fun i => if i ∈ s then 𝓝 0 else atTop) ⊓
  ⨅ X : {X // 𝓕.Over X}, 𝓟 {T | 𝓕.Absorbed (T.sys * X.1) T.κ}

variable {𝓕} in
def Pad.unit (T : 𝓕.Pad) (s : Finset ι) (n : I) : ℝ := T.κ n * ∏ i ∈ sᶜ, T.width i

def hullOver (X : ∀ n, Sys (Ω n)) (Λ : ℝ) : ℝ := ⨅ T : 𝓕.Pad, 𝓕.hullIn (T.sys * X) (T.unit s) Λ

def dimOver (X : ∀ n, Sys (Ω n)) : ℝ := ⨆ Λ : ℕ, 𝓕.hullOver s X Λ

end
end Maass.Varieties
