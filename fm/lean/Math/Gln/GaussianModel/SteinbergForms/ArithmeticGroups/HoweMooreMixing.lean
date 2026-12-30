import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Approximations
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HoweMoore.UniformMixing

namespace SteinbergForms

open NumberField GaussianFoundations.Ideles Filter Topology MeasureTheory
open IsLattice (Mixing Periodic prob)
open scoped MatrixGroups

set_option linter.unusedSectionVars false

variable {X K : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasureSpace X] [BorelSpace X] [T2Space X]
  [SecondCountableTopology X] [LocallyCompactSpace X] [(volume : Measure X).IsHaarMeasure] [(volume : Measure X).IsMulRightInvariant]
  [NontriviallyNormedField K] [ProperSpace K]

namespace IsLattice.Mixing
variable {Λ : Type*} [Group Λ] [Countable Λ] {d : Λ →* X} [IsLattice d] {l l' : Filter X} {f ψ : X → ℝ}

theorem mono (h : Mixing d l) (le : l' ≤ l) : Mixing d l' := fun f ψ p m b i => (h f ψ p m b i).mono_left le

theorem tendsto (h : Mixing d l) (p : Periodic d f) (meas : Measurable f) (b : ∃ C, ∀ x, |f x| ≤ C) (i : Integrable ψ (prob d)) :
    Tendsto (fun a => ∫ x, f (x * a) * ψ x ∂prob d) l (𝓝 ((∫ x, f x ∂prob d) * ∫ x, ψ x ∂prob d)) := by
  obtain ⟨χ, j, e⟩ := Howe.exists_test d i
  have o := e fun _ => 1
  simp only [one_mul] at o
  simpa only [e, o] using h f χ p meas b j

end IsLattice.Mixing

section
variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {p : ℕ} [Fact p.Prime]

theorem DirectFactor.mixing (P : DirectFactor X SL(n, K)) (d : Gamma B →* X) [IsArith d] : Mixing d ((cocompact _).comap P.proj) :=
  Howe.mixing P (P.denseRange d)

theorem SplitPrime.mixing (P : SplitPrime B p) (s : Split B P.Scal K) : Mixing P.diag ((Filter.cocompact _).comap fun a => s.slAt a.1) :=
  (DirectFactor.fst.trans s.directFactor).mixing _

theorem SplitPrime.mixing_snd (P : SplitPrime B p) : Mixing P.diag ((Filter.cocompact _).comap Prod.snd) := DirectFactor.snd.mixing _

end

variable [Datum]

theorem Split.mixing (s : Split D' Scal K) : Mixing Γ.diag ((cocompact _).comap fun a => s.slAt a.1) := (DirectFactor.fst.trans s.directFactor).mixing _

theorem mixing_lam (i) : Mixing Γ.diag ((cocompact _).comap fun a => a.2 i) := (lamFactor i).mixing _

theorem mixing_snd : Mixing Γ.diag ((cocompact _).comap Prod.snd) := fun f ψ p m b j => by
  rw [← coprodᵢ_cocompact, Filter.coprodᵢ, comap_iSup, tendsto_iSup]
  exact fun i => (mixing_lam i).mono comap_comap.le f ψ p m b j

end SteinbergForms
