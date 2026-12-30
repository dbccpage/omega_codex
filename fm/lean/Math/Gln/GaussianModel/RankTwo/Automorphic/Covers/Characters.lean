import Gln.GaussianModel.RankTwo.Automorphic.Covers.Defs

noncomputable section
namespace Automorphic
open Matrix ComplexConjugate
open scoped Kronecker
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {d e : ℕ} {f f' χ : G → ℂ}

theorem isChar_trace {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι ℂ) (c : Continuous ρ) (u : ∀ g, ρ g ∈ unitaryGroup ι ℂ) :
    IsChar (Fintype.card ι) fun g => (ρ g).trace := by
  let e := Fintype.equivFin ι
  refine ⟨(reindexAlgEquiv ℂ ℂ e).toMonoidHom.comp ρ, c.matrix_reindex e e, fun g => ?_, fun g => e.symm.sum_comp fun i => ρ g i i⟩
  simp [mem_unitaryGroup_iff, star_eq_conjTranspose, show ρ g * (ρ g)ᴴ = 1 from (u g).2]

theorem IsChar.of_eq (h : IsChar d f) (a : d = e) (b : ∀ g, f g = f' g) : IsChar e f' := a ▸ funext b ▸ h

theorem isChar_one_iff : IsChar 1 χ ↔ Continuous χ ∧ (∀ g, ‖χ g‖ = 1) ∧ ∀ g h, χ (g * h) = χ g * χ h := by
  constructor
  · rintro ⟨ρ, c, u, t⟩
    obtain rfl := funext t
    refine ⟨c.matrix_trace, fun g => ?_, by simp [trace, Matrix.mul_apply]⟩
    have := det_of_mem_unitary (u g)
    rw [(det_fin_one (ρ g)).trans (trace_fin_one (ρ g)).symm] at this
    exact CStarRing.norm_of_mem_unitary this
  · rintro ⟨c, u, m⟩
    have one : χ 1 = 1 := mul_left_cancel₀ (norm_ne_zero_iff.1 (by simp [u 1]) : χ 1 ≠ 0) (by rw [← m]; simp)
    refine ⟨(scalar (Fin 1)).toMonoidHom.comp ⟨⟨χ, one⟩, m⟩, (continuous_pi fun _ => c).matrix_diagonal, fun g => ?_, by simp⟩
    simp [mem_unitaryGroup_iff, star_eq_conjTranspose, Complex.mul_conj', u]

theorem isChar_one : IsChar 1 (1 : G → ℂ) := isChar_one_iff.2 ⟨continuous_const, by simp, by simp⟩

theorem isChar_const (d : ℕ) : IsChar d fun _ : G => (d : ℂ) := ⟨1, continuous_const, by simp, by simp⟩

namespace IsChar
variable (h : IsChar d f)
include h

theorem continuous : Continuous f := let ⟨_, c, _, t⟩ := h; c.matrix_trace.congr t

theorem map_one : f 1 = d := let ⟨_, _, _, t⟩ := h; by simp [← t]

theorem norm_le (g) : ‖f g‖ ≤ d := by
  obtain ⟨ρ, -, u, t⟩ := h
  simpa [← t, trace] using norm_sum_le_of_le .univ fun i _ => entry_norm_bound_of_unitary (u g) i i

theorem comm (g k) : f (g * k) = f (k * g) := let ⟨_, _, _, t⟩ := h; by simp only [← t, map_mul]; exact trace_mul_comm ..

theorem map_conj (g k) : f (k * g * k⁻¹) = f g := by simp [h.comm _ k⁻¹]

theorem eq_of_isConj {g k} (c : IsConj g k) : f g = f k := let ⟨_, e⟩ := isConj_iff.1 c; e ▸ (h.map_conj ..).symm

theorem map_inv (g) : f g⁻¹ = conj (f g) := by
  obtain ⟨ρ, -, u, t⟩ := h
  rw [← t, ← t, ← left_inv_eq_right_inv (u g).1 (c := ρ g⁻¹) (by simp [← map_mul])]; exact trace_conjTranspose _

theorem comp (q : H →* G) (k : Continuous q) : IsChar d (f ∘ q) := let ⟨ρ, c, u, t⟩ := h; ⟨ρ.comp q, c.comp k, fun _ => u _, fun _ => t _⟩

protected theorem star : IsChar d (star f) := by
  obtain ⟨ρ, c, u, t⟩ := h
  refine ⟨(starRingEnd ℂ).mapMatrix.toMonoidHom.comp ρ, c.matrix_map continuous_star, fun g => ?_, by simp [← t, trace]⟩
  exact map_star_mem_unitaryGroup_iff.2 (u g)

theorem mul (k : IsChar e f') : IsChar (d * e) (f * f') := by
  obtain ⟨ρ, c, u, t⟩ := h
  obtain ⟨σ, c', u', t'⟩ := k
  exact (isChar_trace ⟨⟨fun g => ρ g ⊗ₖ σ g, by simp⟩, by simp [mul_kronecker_mul]⟩
    (continuous_matrix fun i j => (c.matrix_elem _ _).mul (c'.matrix_elem _ _)) fun g => kronecker_mem_unitary (u g) (u' g)).of_eq (by simp)
      fun g => (trace_kronecker (ρ g) (σ g)).trans (by simp [t, t'])

theorem add (k : IsChar e f') : IsChar (d + e) (f + f') := by
  obtain ⟨ρ, c, u, t⟩ := h
  obtain ⟨σ, c', u', t'⟩ := k
  refine (isChar_trace ⟨⟨fun g => fromBlocks (ρ g) 0 0 (σ g), by simp⟩, by simp [fromBlocks_multiply]⟩
    (c.matrix_fromBlocks continuous_const continuous_const c') fun g => by
      simp [mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply,
        show ρ g * (ρ g)ᴴ = 1 from (u g).2, show σ g * (σ g)ᴴ = 1 from (u' g).2]).of_eq (by simp) fun g => ?_
  show (fromBlocks (ρ g) 0 0 (σ g)).trace = _
  simp [← t, ← t', trace]

end IsChar
namespace IsChar
variable (h : IsChar 1 χ)
include h

theorem norm_eq (g) : ‖χ g‖ = 1 := (isChar_one_iff.1 h).2.1 g

theorem map_mul (g k) : χ (g * k) = χ g * χ k := (isChar_one_iff.1 h).2.2 g k

theorem map_pow (g) (n : ℕ) : χ (g ^ n) = χ g ^ n := by induction n <;> simp [pow_succ, h.map_one, h.map_mul, *]

omit h

theorem exists_roots (h : IsChar 2 f) (g : G) : ∃ α β : ℂ, ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ ∀ k : ℕ, f (g ^ k) = α ^ k + β ^ k := by
  obtain ⟨ρ, -, u, t⟩ := h
  obtain ⟨r, e⟩ := IsAlgClosed.exists_eq_mul_self ((ρ g).trace ^ 2 - 4 * (ρ g).det)
  obtain ⟨α, β, s, p⟩ : ∃ α β, (ρ g).trace = α + β ∧ (ρ g).det = α * β :=
    ⟨((ρ g).trace + r) / 2, ((ρ g).trace - r) / 2, by ring, by linear_combination (-1 / 4) * e⟩
  have unit {z} (k : (z - α) * (z - β) = 0) : ‖z‖ = 1 := by
    open scoped Matrix.Norms.L2Operator in
    refine spectrum.norm_eq_one_of_unitary (u g) (mem_spectrum_iff_isRoot_charpoly.2 ?_)
    simp [charpoly_fin_two, s, p]; linear_combination k
  have sq : ρ g ^ 2 = (α + β) • ρ g - (α * β) • 1 := by
    rw [← s, ← p]; ext i j; fin_cases i <;> fin_cases j <;> simp [sq, mul_apply, trace_fin_two, det_fin_two] <;> ring
  refine ⟨α, β, unit (by simp), unit (by simp), fun k => ?_⟩
  rw [← t, _root_.map_pow]
  induction k using Nat.twoStepInduction with
  | zero => norm_num
  | one => simpa
  | more k a b => rw [pow_add, sq, mul_sub, Matrix.mul_smul, ← pow_succ]; simp [a, b]; ring

end IsChar
end Automorphic
