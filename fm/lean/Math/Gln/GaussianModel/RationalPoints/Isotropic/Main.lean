import Gln.GaussianModel.RationalPoints.Isotropic.IndependentClasses
import Gln.GaussianModel.RationalPoints.Duality.Main
import Gln.GaussianModel.RationalPoints.Curves.ComplexScalars

namespace GaussianFoundations.Points.Isotropic

noncomputable scoped instance : Ground ℂ := ⟨.I, Complex.I_sq, two_ne_zero⟩

def ZerosAreIsotropic : Prop :=
  ∀ {L₀ L : Lin} [World L₀] [World L] [Sheaves L] [Places L] [Module ℂ L.M] [Scalars ℂ L] {Z : Flow} (c : Curve L Z) [c.Equipped ℂ] [c.Spectral]
    [c.spectrum.Growth] (φ : Ext L₀ L), (∀ {ι : Type} [Finite ι] {X : L₀.Sub ι}, Neutral X → c.C (φ X)) → c.C.ExactSwaps → Hard L₀ → Theorem12_4 ℂ c

theorem zerosArePoints_of (iso : ZerosAreIsotropic) : ZerosArePoints := by
  intro k _ _ _ L _ _ _ _ _ _ Θ Z N lie hard H _ _ h
  obtain ⟨C, _, _, _, _, orders, closed, swaps, i⟩ := exists_closed_complex_curve k N lie
  obtain ⟨L', _, ⟨Λ⟩⟩ := Limit.exists_power (L := C.L')
  let Γ : Flat C.c L' := ⟨Λ⟩
  obtain ⟨_, _, _⟩ := Γ.exists_scalars k
  obtain ⟨_, _, _⟩ := Γ.exists_scalars ℂ
  have : C.c.spectrum.Growth := C.c.solved.gives.growth lie
  refine h.theoremC C Γ lie orders fun χ t n => ?_
  have whole χ t : ∃ n : ℕ, C.c.spectrum.m χ t = n := by
    by_cases z : C.c.spectrum.m χ t = 0
    · exact ⟨0, by simpa⟩
    obtain ⟨π, rfl, rfl⟩ := Irrep.exists_of_mem (C.c.spectrum.irr z) t
    exact ((h.theoremB_and_D C Γ lie orders).1.order π).exists.imp fun n => (orders π n).1
  obtain ⟨σ, s, irr, eq, e, d, proj, ne, mem, le, p⟩ := iso C.c C.φ C.const swaps hard whole χ t n
  obtain ⟨v, k⟩ := p.exists_classes (k := k) Γ C.swaps closed (by unfold UnitaryFlowRepresentation.twist; fun_prop) i
  exact ⟨σ, s, irr, eq, e, d, v, proj, ne, mem, le, k⟩

end GaussianFoundations.Points.Isotropic
