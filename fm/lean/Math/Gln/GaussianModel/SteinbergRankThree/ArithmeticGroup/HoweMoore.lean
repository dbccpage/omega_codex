import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.HoweMoore.UniformMixing

namespace SteinbergRankThree

open Filter Topology MeasureTheory
open scoped MatrixGroups

variable [Datum]

theorem Split.mixing {K : Type} [NontriviallyNormedField K] [ProperSpace K] (s : Split K) :
    Mixing ((cocompact _).comap fun a => s.slAt a.1) := Howe.mixing_split s

theorem mixing_snd : Mixing ((cocompact _).comap Prod.snd) := Howe.mixing_lam

theorem Mixing.uniform {l : Filter G} (h : Mixing (l.map (·, 1))) {f : AllPlacesGroup₂ → ℝ} (p : Γ.Periodic f) (m : Measurable f) (b : ∃ C, ∀ x, |f x| ≤ C)
    (k : ∀ᶠ s in 𝓝 1, ∀ x, f (x * (1, s)) = f x) {ψ : G → ℝ} (i : Integrable ψ) :
    TendstoUniformly (fun a x => ∫ g, f (x * (g * a, 1)) * ψ g) (fun _ => (∫ x, f x ∂Γ.prob) * ∫ g, ψ g) l :=
  b.elim fun _ b => Howe.uniform h p ⟨m, b⟩ k i

end SteinbergRankThree
