import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Energy

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Curves
open Filter Topology MeasureTheory Set Rules Motives
open Zeros (Energy Spectrum)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {𝓔 : Energy Z} {S : Spectrum Z} {χ : Z → ℝ} {C : Motives.Curve D Z}

variable (C) in
def Spectral : Prop := ∃ (𝓔 : Energy Z) (S : Spectrum Z), S.Gives 𝓔 ∧ ∀ ψ, IsOpenProfile ψ → C.energy ψ = energy 𝓔 ψ

theorem isOpen_strip (c : Continuous χ) (n : 0 ≤ χ) (a b) : IsOpenProfile ((Z.pos ⁻¹' Ioo a b).indicator χ) := by
  obtain ⟨f, one, -, k, m⟩ := exists_continuous_one_zero_of_isCompact (Z.isCompact_setOf_pos_mem_Icc a b) isClosed_empty (disjoint_empty _)
  convert Trace.isOpenProfile_indicator (.of_continuous (.of_continuous (f.2.mul c) k.mul_right fun z => mul_nonneg (m z).1 (n z)) (f.2.mul c))
    ((isOpen_Ioo (a := a) (b := b)).preimage Z.continuous_pos) using 1
  exact indicator_congr fun z i => by simp [one ⟨i.1.le, i.2.le⟩]

theorem Spectral.exists_auxiliaryFunction (s : Spectral C) {A U : Set Z} (a : IsClosed A) (u : IsOpen U) (l : A ⊆ U) :
    ∃ χ, C.IsFiniteEnergyCutoff χ ∧ χ ≤ 1 ∧ ∀ z, (Z.phase z ∈ A → χ z = 1) ∧ (Z.phase z ∉ U → χ z = 0) := by
  obtain ⟨𝓔, S, G, e⟩ := s
  have band {h : ℝ} (p : 0 < h) : 𝓔.Fin (constIndicatorProfile h (Z.pos ⁻¹' Ioo 0 1)) :=
    energy_ne_top.1 ((e _ (isOpen_strip continuous_const (fun _ => p.le) 0 1)).symm.trans_ne (C.energy_band 0 1 p))
  obtain ⟨f, zero, one, m⟩ := exists_continuous_zero_one_of_isClosed u.isClosed_compl a (disjoint_compl_left_iff.2 l)
  obtain ⟨p, poly, near⟩ := Zeros.polys.dense (f := fun g : Z.ker => ((3 * f g + 1 : ℝ) : ℂ)) (by fun_prop) one_pos
  have c := Zeros.polys.continuous poly
  have real t z := Zeros.polys.real_mul poly t z
  replace near z : |3 * f (Z.phase z) + 1 - (p z).re| ≤ 1 := by
    simpa [Z.phase_apply, real] using (Complex.abs_re_le_norm _).trans (near ⟨_, Z.pos_phase z⟩)
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have test := (G.of_test (Zeros.flowTestFunctions.mem b.contDiff b.hasCompactSupport poly) fun z =>
    mul_nonneg b.nonneg (by linarith [(abs_le.1 (near z)).2, (m (Z.phase z)).1])).1
  let χ z := min (max (p z).re 2) 3 - 2
  have cχ : Continuous χ := by fun_prop
  have n : 0 ≤ χ := fun z => by norm_num [χ]
  refine ⟨χ, ⟨cχ, n, fun z t => by simp only [χ, ← Z.real_comm, real], ?_⟩, fun z => by simp only [χ, Pi.one_apply]; grind, fun z => ⟨fun i => ?_, fun i => ?_⟩⟩
  · rw [e _ (isOpen_strip cχ n 0 1), energy_ne_top]
    refine fin_of_add G (isOpen_strip cχ n 0 1) (band two_pos) ?_
    convert (𝓔.lattice (𝓔.lattice test (band two_pos)).1 (band three_pos)).2.1 using 1; ext z
    by_cases i : z ∈ Z.pos ⁻¹' Ioo 0 1
    · simp [constIndicatorProfile, indicator_of_mem i, χ, b.one_of_mem_closedBall (x := Z.pos z) (by simpa [abs_of_pos i.1] using i.2.le)]
    · simp [constIndicatorProfile, indicator_of_notMem i]
  · have := near z; rw [one i, Pi.one_apply] at this; grind
  · have := near z; rw [zero i, Pi.zero_apply] at this; grind

end GaussianFoundations.SlidingFunctions.Curves
