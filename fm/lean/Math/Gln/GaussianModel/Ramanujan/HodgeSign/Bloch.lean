import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

namespace RamanujanBound.Sign

open Filter Topology Function ComplexConjugate

def Bloch (b : ℕ) (θ : ℂ) (v : ℤ → ℂ) : Prop := ∀ j, v (j + b) = θ * v j

def jacobi (w d : ℤ → ℝ) (v : ℤ → ℂ) (j : ℤ) : ℂ := w (j - 1) * v (j - 1) + d j * v j + w j * v (j + 1)

variable {b : ℕ} {θ : ℂ} {v : ℤ → ℂ} {w d : ℤ → ℝ}

theorem Bloch.add_mul (h : Bloch b θ v) (hθ : θ ≠ 0) (j k : ℤ) : v (j + b * k) = θ ^ k * v j := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k e => rw [mul_add, mul_one, ← add_assoc, h, e, zpow_add_one₀ hθ]; ring
  | pred k e =>
    have := h (j + b * (-k - 1))
    rw [show j + b * (-(k : ℤ) - 1) + b = j + b * -k by ring, e] at this
    rw [zpow_sub_one₀ hθ]; field_simp; linear_combination -this

theorem Bloch.eq_mod (h : Bloch b θ v) (hθ : θ ≠ 0) (j : ℤ) : v j = θ ^ (j / b) * v (j % b) := by
  rw [← h.add_mul hθ, Int.emod_add_mul_ediv]

theorem Bloch.eq_zero (h : Bloch b θ v) (hθ : θ ≠ 0) (hb : 0 < b) (z : ∀ n < b, v (n : ℕ) = 0) : v = 0 := by
  ext j
  have h0 : 0 ≤ j % b := Int.emod_nonneg _ (by omega)
  have h1 : j % b < b := Int.emod_lt_of_pos _ (by omega)
  rw [h.eq_mod hθ, ← Int.toNat_of_nonneg h0, z _ (by omega)]; simp

theorem Bloch.jacobi (h : Bloch b θ v) (pw : Periodic w b) (pd : Periodic d b) : Bloch b θ (jacobi w d v) := fun j => by
  simp only [Sign.jacobi, show j + b - 1 = j - 1 + b by ring, show j + b + 1 = j + 1 + b by ring, pw _, pd _, h _]; ring

theorem exists_bloch_eq (hθ : θ ≠ 0) (hb : 0 < b) (u : ℕ → ℂ) : ∃ v, Bloch b θ v ∧ ∀ n < b, v (n : ℕ) = u n := by
  refine ⟨fun j => θ ^ (j / b) * u (j % b).toNat, fun j => ?_, fun n h => ?_⟩
  · have : (j + b) / b = j / b + 1 := by simpa using Int.add_mul_ediv_right j 1 (c := b) (by omega)
    simp only [this, zpow_add_one₀ hθ, Int.add_emod_right]; ring
  · simp only [Int.ediv_eq_zero_of_lt (a := n) (b := b) (by omega) (by omega), Int.emod_eq_of_lt (a := n) (b := b) (by omega) (by omega)]; simp

theorem exists_real_eigen (hb : 0 < b) (pw : Periodic w b) (pd : Periodic d b) :
    ∃ (μ : ℝ) (v : ℤ → ℂ), v ≠ 0 ∧ Bloch b .I v ∧ ∀ j, jacobi w d v j = μ * v j := by
  let V : Submodule ℂ (ℤ → ℂ) := ⟨⟨⟨{v | Bloch b .I v}, fun h h' j => by simp [h j, h' j, mul_add]⟩, fun j => by simp⟩,
    fun c v h j => by simp [h j, mul_left_comm]⟩
  have : FiniteDimensional ℂ V := .of_injective ((LinearMap.funLeft ℂ ℂ fun n : Fin b => (n : ℤ)).comp V.subtype) <|
    (injective_iff_map_eq_zero _).2 fun v h => Subtype.ext (Bloch.eq_zero v.2 Complex.I_ne_zero hb fun n l => congrFun h ⟨n, l⟩)
  have : Nontrivial V := by
    obtain ⟨v, h, e⟩ := exists_bloch_eq Complex.I_ne_zero hb 1
    exact ⟨⟨v, h⟩, 0, fun z => by simpa [show v = 0 from congrArg Subtype.val z] using e 0 hb⟩
  let T : Module.End ℂ V := ⟨⟨fun v => ⟨jacobi w d v, Bloch.jacobi v.2 pw pd⟩, fun u v => by ext; simp [jacobi]; ring⟩,
    fun c v => by ext; simp [jacobi]; ring⟩
  obtain ⟨μ, h⟩ := T.exists_eigenvalue
  obtain ⟨⟨v, (hv : Bloch b .I v)⟩, h⟩ := h.exists_hasEigenvector
  have e j : jacobi w d v j = μ * v j := congrFun (congrArg Subtype.val h.apply_eq_smul) j
  have ne : v ≠ 0 := fun z => h.2 (Subtype.ext z)
  let F (j : ℤ) : ℂ := w (j - 1) * (v j * conj (v (j - 1)) - v (j - 1) * conj (v j))
  have step (n : ℕ) : F (n + 1 : ℕ) - F n = (μ - conj μ) * Complex.normSq (v n) := by
    have e' := congrArg conj (e n)
    have e := e n
    simp only [jacobi, map_add, map_mul, Complex.conj_ofReal] at e e'
    simp only [F, Nat.cast_succ, add_sub_cancel_right, ← Complex.mul_conj]
    linear_combination conj (v n) * e - v n * e'
  have per : F b = F 0 := by
    have h0 := hv 0
    rw [zero_add] at h0
    simp only [F, show (b : ℤ) - 1 = 0 - 1 + b by ring, pw _, hv _, h0, map_mul, Complex.conj_I]
    ring_nf; simp [sub_eq_add_neg]
  have sum := Finset.sum_range_sub (fun n : ℕ => F n) b
  simp only [step, per, Nat.cast_zero, sub_self, ← Finset.mul_sum, mul_eq_zero, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at sum
  obtain r | z := sum
  · exact ⟨μ.re, v, ne, hv, by rwa [Complex.conj_eq_iff_re.1 (sub_eq_zero.1 r).symm]⟩
  · rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _] at z
    exact (ne (hv.eq_zero Complex.I_ne_zero hb fun n l => by simpa using z n (by simpa))).elim

noncomputable def wave (w d : ℤ → ℝ) (x y μ : ℝ) : ℕ → ℝ
  | 0 => x
  | 1 => y
  | n + 2 => ((μ - d (n + 1)) * wave w d x y μ (n + 1) - w n * wave w d x y μ n) / w (n + 1)

theorem continuous_wave (x y : ℝ) (n : ℕ) : Continuous fun μ => wave w d x y μ n := by
  induction n using Nat.twoStepInduction <;> simp only [wave] <;> fun_prop

def Solves (w d : ℤ → ℝ) (μ : ℝ) (u : ℕ → ℂ) : Prop := ∀ n : ℕ, w n * u n + d (n + 1) * u (n + 1) + w (n + 1) * u (n + 2) = μ * u (n + 1)

variable (hw : ∀ j, w j ≠ 0) {μ : ℝ}
include hw

theorem hodge_solves_wave (x y : ℂ) : Solves w d μ fun n => x * wave w d 1 0 μ n + y * wave w d 0 1 μ n := fun n => by
  have : (w (n + 1) : ℂ) ≠ 0 := by simpa using hw _
  simp only [wave]; push_cast; field_simp; ring

theorem Solves.ext {u u' : ℕ → ℂ} (h : Solves w d μ u) (h' : Solves w d μ u') (e0 : u 0 = u' 0) (e1 : u 1 = u' 1) (n) : u n = u' n := by
  induction n using Nat.twoStepInduction with
  | zero => exact e0
  | one => exact e1
  | more n a a' =>
    have := h n
    rw [a, a', ← h' n] at this
    simpa [hw] using this

theorem wronskian (n : ℕ) : w n * (wave w d 1 0 μ n * wave w d 0 1 μ (n + 1) - wave w d 1 0 μ (n + 1) * wave w d 0 1 μ n) = w 0 := by
  induction n with
  | zero => simp [wave]
  | succ n e => have := hw (n + 1); rw [← e]; simp only [wave]; push_cast; field_simp; ring

omit hw in
theorem exists_unit_root {t : ℝ} (h : |t| < 2) : ∃ θ : ℂ, ‖θ‖ = 1 ∧ θ.im ≠ 0 ∧ θ ^ 2 - t * θ + 1 = 0 := by
  have p : 0 < 1 - (t / 2) ^ 2 := by nlinarith [abs_lt.1 h]
  have s := Real.mul_self_sqrt p.le
  refine ⟨⟨t / 2, √(1 - (t / 2) ^ 2)⟩, ?_, (Real.sqrt_pos.2 p).ne', ?_⟩
  · rw [Complex.norm_def, Complex.normSq_mk, s, Real.sqrt_eq_one]; ring
  · generalize √(1 - (t / 2) ^ 2) = r at s
    apply Complex.ext <;> simp [sq] <;> nlinarith

theorem exists_band (hb : 0 < b) (pw : Periodic w b) (pd : Periodic d b) : ∃ μ₀ : ℝ, ∀ᶠ μ : ℝ in 𝓝 μ₀,
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ θ ≠ 1 ∧ ∃ v : ℤ → ℂ, v ≠ 0 ∧ Bloch b θ v ∧ ∀ j, jacobi w d v j = μ * v j := by
  have det μ : (wave w d 1 0 μ b * wave w d 0 1 μ (b + 1) - wave w d 1 0 μ (b + 1) * wave w d 0 1 μ b : ℂ) = 1 := by
    have := wronskian (d := d) (μ := μ) hw b
    rw [pw.eq, mul_eq_left₀ (hw 0)] at this
    exact_mod_cast this
  obtain ⟨μ₀, v, ne, hv, e⟩ := exists_real_eigen hb pw pd
  have tr : wave w d 1 0 μ₀ b + wave w d 0 1 μ₀ (b + 1) = 0 := by
    have s : Solves w d μ₀ fun n => v n := fun n => by simpa [jacobi, add_assoc] using e (n + 1)
    have s := s.ext hw (hodge_solves_wave hw (v 0) (v 1)) (by simp [wave]) (by simp [wave])
    have h0 := hv 0
    have h1 := hv 1
    rw [zero_add, s] at h0
    rw [add_comm, ← Nat.cast_succ, s] at h1
    by_contra t
    have t : (wave w d 1 0 μ₀ b + wave w d 0 1 μ₀ (b + 1) : ℂ) * .I ≠ 0 := mul_ne_zero (by exact_mod_cast t) Complex.I_ne_zero
    have z0 : v 0 = 0 := mul_left_cancel₀ t <| by
      linear_combination (wave w d 0 1 μ₀ (b + 1) - Complex.I) * -h0 + wave w d 0 1 μ₀ b * h1 + v 0 * det μ₀ + v 0 * Complex.I_sq
    have z1 : v 1 = 0 := mul_left_cancel₀ t <| by
      linear_combination (wave w d 1 0 μ₀ b - Complex.I) * -h1 + wave w d 1 0 μ₀ (b + 1) * h0 + v 1 * det μ₀ + v 1 * Complex.I_sq
    exact ne (hv.eq_zero Complex.I_ne_zero hb fun n _ => by rw [s]; simp [z0, z1])
  refine ⟨μ₀, ?_⟩
  filter_upwards [(((continuous_wave (w := w) (d := d) 1 0 b).add (continuous_wave (w := w) (d := d) 0 1 (b + 1))).abs.tendsto μ₀).eventually
    (gt_mem_nhds (a := 2) (by simp [tr]))] with μ h
  obtain ⟨θ, n, im, root⟩ := exists_unit_root h
  have hθ : θ ≠ 0 := by rintro rfl; simp at n
  simp only [Pi.add_apply, Complex.ofReal_add] at root
  have s := hodge_solves_wave (d := d) (μ := μ) hw (wave w d 0 1 μ b) (θ - wave w d 1 0 μ b)
  set u : ℕ → ℂ := fun n => wave w d 0 1 μ b * wave w d 1 0 μ n + (θ - wave w d 1 0 μ b) * wave w d 0 1 μ n
  have per : ∀ n, u (n + b) = θ * u n := by
    refine Solves.ext (d := d) (μ := μ) hw (fun n => ?_) (fun n => by linear_combination θ * s n) (by simp [u, wave]; ring) ?_
    · have := s (n + b)
      simpa only [Nat.cast_add, add_right_comm _ (b : ℤ), pw _, pd _, add_right_comm _ b] using this
    · simp only [add_comm 1 b, u, wave]; push_cast; linear_combination -root - det μ
  obtain ⟨v, hv, e⟩ := exists_bloch_eq hθ hb u
  have e (n : ℕ) : v n = u n := by
    induction n using Nat.strong_induction_on with | _ n ih
    obtain l | l := lt_or_ge n b
    · exact e n l
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' l
      rw [per, Nat.cast_add, hv, ih _ (by omega)]
  refine ⟨θ, n, by rintro rfl; simp at im, v, ?_, hv, fun j => ?_⟩
  · rintro rfl; exact im (by simpa [u, wave] using (congrArg Complex.im (e 1)).symm)
  · have B : Bloch b θ fun j => jacobi w d v (j + 1) - μ * v (j + 1) := fun j => by
      simp only [add_right_comm _ (b : ℤ), hv.jacobi pw pd _, hv _]; ring
    have := B.eq_zero hθ hb fun n _ => sub_eq_zero.2 (by simpa [jacobi, ← e, add_assoc] using s n)
    simpa [sub_eq_zero] using congrFun this (j - 1)

end RamanujanBound.Sign
