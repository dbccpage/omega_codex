import Gln.GaussianModel.MaassForms.Variety.Roof.Taylor

namespace Maass.Roofs
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Y Z : ∀ n, Sys (Ω n)} {ε δ v w : ℝ}

def HasResidualClass (𝓕 : Varieties Ω ι) (ε : ℝ) (Y X : ∀ n, Sys (Ω n)) (v : ℝ) : Prop :=
  ∃ᶠ k in 𝓕.slow, ∃ Z, (𝓕.scale k).Rational Z ∧ (𝓕.scale k).Roof ε (bundle k X * Z) (bundle k Y) ∧ v ≤ power ((𝓕.scale k).cls Z)

theorem roof_mul_of_cls_le_smul_rulings (y : 𝓕.Rational Y) (z : 𝓕.Rational Z) (l : 𝓕.cls Z ≤ δ • 𝓕.rulings) : 𝓕.Roof δ (Y * Z) Y :=
  (((Incl.refl (y.mul z).over).roof_zero_of_incl (y.mul z)).of_mul_right y z l).mono (by simp)

namespace HasResidualClass

theorem of_frequently (h : ∃ᶠ k in 𝓕.slow, HasResidualClass (𝓕.scale k) ε (bundle k Y) (bundle k X) v) : HasResidualClass 𝓕 ε Y X v :=
  frequently_scale (fun 𝓖 k => ∃ Z, 𝓖.Rational Z ∧ 𝓖.Roof ε (bundle k X * Z) (bundle k Y) ∧ v ≤ power (𝓖.cls Z)) (by simp only [bundle_mul]; exact h)

theorem mono (h : HasResidualClass 𝓕 ε Y X v) (e : ε ≤ δ) (l : w ≤ v) : HasResidualClass 𝓕 δ Y X w :=
  Frequently.mono h fun _ ⟨Z, z, r, p⟩ => ⟨Z, z, r.mono e, l.trans p⟩

theorem trans (h : HasResidualClass 𝓕 ε Y X v) (r : 𝓕.Roof δ Y Z) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (z : 𝓕.Rational Z) : HasResidualClass 𝓕 (ε + δ) Z X v := by
  refine h.mp ?_
  filter_upwards [r.slow y z, lifts x, lifts y, lifts z] with k r x y z ⟨S, s, h, p⟩
  exact ⟨S, s, h.trans r (x.rational.mul s) y.rational z.rational, p⟩

theorem reaches (h : HasResidualClass 𝓕 ε Y X v) (x : 𝓕.Over X) : Reaches 𝓕 ε X Y :=
  Frequently.mono h fun k ⟨_, z, r, _⟩ => r.of_mul_left (x.pows k) z.over

end HasResidualClass
end Maass.Roofs
