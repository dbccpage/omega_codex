import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Charts
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.MaassForms.Variety.Systems

noncomputable section
namespace Maass.Anchored
open GaussianFoundations GaussianFoundations.Galois Lin.Sub

variable {Ω : Lin} [Tensor Ω] {V ι : Type} [Fintype V] [DecidableEq V] [Finite ι] {kind : V → Bool}

def trace : Form V →ₗ[ℝ] ℝ where
  toFun q := ∑ v, q (axis v)
  map_add' := by simp [Finset.sum_add_distrib]
  map_smul' := by simp [Finset.mul_sum]

theorem trace_apply (q : Form V) : trace q = ∑ v, q (axis v) := rfl

def Close (ε : ℝ) (q q' : Form V) : Prop := ∀ v w, |coeff q v w - coeff q' v w| ≤ ε

def MadeIn (P : Class Ω) (X : Sys Ω) : Prop := P X.source ∧ P X.kernel

namespace Geometry
variable (𝔊 : Geometry Ω kind)

structure IsSheaf (A : Set V) (X : Sys Ω) : Prop where
  dep : MadeIn (𝔊.Dep A).toClass X
  rational : MadeIn 𝔊.Rational X
  pos : 0 < X.rank

def slope (X : Sys Ω) : Form V := X.rank⁻¹ • (𝔊.form (X.source ⊓ X.kernel) - 𝔊.form X.source)

def HeightLe (H : ℝ) (X : Sys Ω) : Prop := ∀ v, 𝔊.form X.source (axis v) ≤ H ∧ 𝔊.form X.kernel (axis v) ≤ H

def Mult (A : Set V) (p : ℝ) (X Y : Sys Ω) : Prop := ∃ (Q Q' N B N' B' : Ω.Sub Unit) (Γ : Ω.Sub (Unit ⊕ Unit)),
  𝔊.Dep ∅ Q ∧ 𝔊.Dep ∅ Q' ∧ sys N B = X * sys Q ⊥ ∧ sys N' B' = Y * sys Q' ⊥ ∧ 0 < exc N B ∧ 𝔊.Dep A Γ ∧ 𝔊.Rational Γ ∧
    GraphIso Γ (N ⊓ B) N (N' ⊓ B') N' ∧ trace (𝔊.form Γ - 𝔊.form N - 𝔊.form (N' ⊓ B')) ≤ p * exc N B

structure Exact : Prop where
  swap {ι : Type} [Finite ι] (X : Ω.Sub ι) (g) : ∃ Θ, 𝔊.Dep ∅ Θ ∧ IsPacking Θ ∧ turn Θ X = perm g X
  small : ∃ k, k ≤ 𝔊.Dep ∅ ∧ k ≤ 𝔊.small ∧ k.HasPackings ∧ k.Swaps 𝔊.small

structure MultiplierData {α β : Type} (r : Request V α β) (H ε : ℝ) (L L' : α → Sys Ω) (M : β → Sys Ω) : Prop where
  sheaf (a) : 𝔊.IsSheaf (r.vars a) (L a)
  small (a) : Unmixed kind (r.Λ a) → MadeIn 𝔊.small.toClass (L a)
  rank (a) : H⁻¹ ≤ (L a).rank
  height (a) : 𝔊.HeightLe H (L a)
  slope (a) : Close ε (𝔊.slope (L a)) (r.Λ a)
  sheaf' (a) : 𝔊.IsSheaf .univ (L' a)
  slope' (a) : Close ε (𝔊.slope (L' a)) (-r.Λ a)
  inverse (a) : 𝔊.Mult .univ ε (L a * L' a) 1
  sheaf_M (b) : 𝔊.IsSheaf (r.joint b) (M b)
  slope_M (b) : Close ε (𝔊.slope (M b)) (r.Λ (r.src b) - r.P b)
  src (b) : 𝔊.Mult (r.joint b) ε (M b) (L (r.src b))
  dst (b) : 𝔊.Mult (r.joint b) ε (M b) (L (r.dst b))
  P_le (b v) : r.P b (axis v) ≤ H

end Geometry

inductive IsPower {Ω : Lin} [Sited Ω] (B : Ω.Sub Unit) : ℕ → Ω.Sub Unit → Prop
  | zero : IsPower B 0 ⊤
  | succ {j A} (g) : IsPower B j A → Indep A (perm g B) → IsPower B (j + 1) (A ⊓ perm g B)

end Maass.Anchored
