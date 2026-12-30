import Gln.GaussianModel.Foundations.Zeros.HarmonicAnalysis.Convolution

noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Filter Topology Set Metric Function
variable {Z : Flow} {𝓔 : Energy Z} {A B C F : Z → ℝ}

theorem tsupport_subset_of_le (h : 0 ≤ A) (l : A ≤ B) : tsupport A ⊆ tsupport B :=
  closure_mono fun z hz e => hz (le_antisymm (e ▸ l z) (h z))

namespace Energy.Tame

theorem nonneg (h : 𝓔.Tame A) : 0 ≤ A := (𝓔.profile h.fin).nonneg
theorem compact (h : 𝓔.Tame A) : HasCompactSupport A := (𝓔.profile h.fin).compact
theorem integrable (h : 𝓔.Tame A) : Integrable A := h.continuous.integrable_of_hasCompactSupport h.compact
theorem integrable_exp (h : 𝓔.Tame A) : Integrable fun σ => Z.exp σ * A σ :=
  (Z.continuous_exp.mul h.continuous).integrable_of_hasCompactSupport h.compact.mul_left
theorem add (h : 𝓔.Tame A) (h' : 𝓔.Tame B) : 𝓔.Tame (A + B) := ⟨(𝓔.add h.1 h'.1).1, h.2.add h'.2⟩
theorem smul (h : 𝓔.Tame A) {t : ℝ} (p : 0 ≤ t) : 𝓔.Tame (t • A) := ⟨(𝓔.smul h.1 p).1, h.2.const_smul t⟩
theorem sup (h : 𝓔.Tame A) (h' : 𝓔.Tame B) : 𝓔.Tame (A ⊔ B) := ⟨(𝓔.lattice h.1 h'.1).1, h.2.sup h'.2⟩
theorem inf (h : 𝓔.Tame A) (h' : 𝓔.Tame B) : 𝓔.Tame (A ⊓ B) := ⟨(𝓔.lattice h.1 h'.1).2.1, h.2.inf h'.2⟩
theorem shift (h : 𝓔.Tame A) (z) : 𝓔.Tame (Zeros.shift z A) := ⟨(𝓔.shift z h.1).1, h.2.comp (continuous_mul_const _)⟩
theorem transpose (h : 𝓔.Tame A) : 𝓔.Tame (Zeros.transpose A) :=
  ⟨(𝓔.transpose h.1).1, (Z.continuous_exp.inv₀ fun z => (Z.exp_pos z).ne').mul (h.2.comp continuous_inv)⟩

theorem zero : 𝓔.Tame 0 := by
  obtain ⟨A, h, c, -⟩ := 𝓔.bump univ_mem
  simpa using Tame.smul ⟨h, c⟩ le_rfl

theorem leftShift₂_energy (h : 𝓔.Tame A) (z) : 𝓔.Tame (leftShift₂ z A) ∧ 𝓔.E (leftShift₂ z A) = Z.exp z * 𝓔.E A := by
  have e : leftShift₂ z A = Z.exp z • Zeros.transpose (Zeros.shift z⁻¹ (Zeros.transpose A)) := by
    ext σ; have := Z.exp_pos z; have := Z.exp_pos σ
    simp [leftShift₂, Zeros.transpose, Zeros.shift]; field_simp
  have t := h.transpose.shift z⁻¹
  rw [e, (𝓔.smul t.transpose.1 (Z.exp_pos z).le).2, (𝓔.transpose t.1).2, (𝓔.shift _ h.transpose.1).2, (𝓔.transpose h.1).2]
  exact ⟨t.transpose.smul (Z.exp_pos z).le, by have := Z.exp_pos z; rw [Z.exp_inv]; field_simp⟩

theorem tame_leftShift (h : 𝓔.Tame A) (z) : 𝓔.Tame (leftShift₂ z A) := (h.leftShift₂_energy z).1

end Energy.Tame

namespace Energy
variable (𝓔)

@[simp] theorem energy_zero : 𝓔.E 0 = 0 := by simpa using (𝓔.smul (Tame.zero (𝓔 := 𝓔)).1 le_rfl).2

theorem exists_peak (x : Z) {δ : ℝ} (p : 0 < δ) : ∃ A, 𝓔.Tame A ∧ A x = 1 ∧ A ≤ 1 ∧ ∀ z, A z ≠ 0 → dist z x < δ := by
  obtain ⟨A, f, c, pos, s⟩ := 𝓔.bump (ball_mem_nhds 1 (half_pos p))
  have t : 𝓔.Tame A := ⟨f, c⟩
  obtain ⟨y, hy⟩ := c.exists_forall_ge_of_hasCompactSupport t.compact
  have py := pos.trans_le (hy 1)
  refine ⟨_, (t.shift (y⁻¹ * x)).smul (inv_pos.2 py).le, by simp [Zeros.shift, py.ne'],
    fun z => inv_mul_le_one_of_le₀ (hy _) py.le, fun z h => ?_⟩
  have h1 := mem_ball.1 (s (subset_tsupport A (right_ne_zero_of_mul h)))
  have h2 := mem_ball.1 (s (subset_tsupport A py.ne'))
  rw [← dist_mul_right z x (y⁻¹ * x)⁻¹, show x * (y⁻¹ * x)⁻¹ = y by group]
  linarith [dist_triangle_right (z * (y⁻¹ * x)⁻¹) y 1]

theorem exists_tame_le (c : Continuous F) (k : HasCompactSupport F) (n : 0 ≤ F) {η : ℝ} (p : 0 < η) :
    ∃ A, 𝓔.Tame A ∧ A ≤ F ∧ ∀ z, F z ≤ A z + η := by
  suffices ∃ A, 𝓔.Tame A ∧ A ≤ F ∧ ∀ z ∈ tsupport F, F z ≤ A z + η by
    obtain ⟨A, t, l, h⟩ := this
    refine ⟨A, t, l, fun z => by_cases (h z) fun m => ?_⟩
    rw [image_eq_zero_of_notMem_tsupport m]; exact add_nonneg (t.nonneg z) p.le
  refine IsCompact.induction_on (p := fun s => ∃ A, 𝓔.Tame A ∧ A ≤ F ∧ ∀ z ∈ s, F z ≤ A z + η) k ⟨0, .zero, n, by simp⟩
    (fun s t st ⟨A, a, l, h⟩ => ⟨A, a, l, fun z m => h z (st m)⟩) ?_ fun x _ => ?_
  · rintro s t ⟨A, a, l, h⟩ ⟨B, b, l', h'⟩
    exact ⟨_, a.sup b, sup_le l l', fun z m => m.elim (fun m => (h z m).trans (by simp)) fun m => (h' z m).trans (by simp)⟩
  suffices ∃ A, 𝓔.Tame A ∧ A ≤ F ∧ F x < A x + η by
    obtain ⟨A, t, l, h⟩ := this
    exact ⟨_, mem_nhdsWithin_of_mem_nhds ((isOpen_lt c (t.2.add continuous_const)).mem_nhds h), A, t, l, fun z m => le_of_lt m⟩
  rcases lt_or_ge (F x) η with h | h
  · exact ⟨0, .zero, n, by simpa⟩
  obtain ⟨δ, pδ, hδ⟩ := Metric.eventually_nhds_iff.1 ((c.tendsto x).eventually (lt_mem_nhds (show F x - η / 2 < F x by linarith)))
  obtain ⟨A, t, one, le, s⟩ := 𝓔.exists_peak x pδ
  have q : 0 ≤ F x - η / 2 := by linarith
  refine ⟨_, t.smul q, fun z => ?_, by simp [one]; linarith⟩
  by_cases e : A z = 0
  · simpa [e] using n z
  · exact (mul_le_of_le_one_right q (le z)).trans (hδ (s z e)).le

theorem exists_one_le {K U : Set Z} (k : IsCompact K) (o : IsOpen U) (s : K ⊆ U) :
    ∃ A, 𝓔.Tame A ∧ tsupport A ⊆ U ∧ ∀ z ∈ K, 1 ≤ A z := by
  obtain ⟨F, one, c, s, r⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen k o s
  obtain ⟨A, t, l, h⟩ := 𝓔.exists_tame_le F.continuous c (fun z => (r z).1) one_half_pos
  refine ⟨_, t.smul zero_le_two, (tsupport_smul_subset_right (fun _ => (2 : ℝ)) A).trans ((tsupport_subset_of_le t.nonneg l).trans s), fun z m => ?_⟩
  have := h z; rw [one m] at this; simp at this ⊢; linarith

theorem exists_mass_one {U} (h : U ∈ 𝓝 (1 : Z)) : ∃ A, 𝓔.Tame A ∧ tsupport A ⊆ U ∧ mass A = 1 := by
  obtain ⟨A, f, c, pos, s⟩ := 𝓔.bump h
  have t : 𝓔.Tame A := ⟨f, c⟩
  have p := c.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) t.compact t.nonneg pos.ne'
  exact ⟨_, t.smul (inv_pos.2 p).le, (tsupport_smul_subset_right (fun _ => (_ : ℝ)) A).trans s, by simp [mass, integral_const_mul, p.ne']⟩

end GaussianFoundations.Zeros.Energy
