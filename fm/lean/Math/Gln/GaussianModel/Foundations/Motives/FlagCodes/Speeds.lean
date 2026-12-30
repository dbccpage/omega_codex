import Mathlib

noncomputable section
namespace GaussianFoundations.Motives.Arms
open Filter Topology Set
open scoped RealInnerProductSpace
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {ν : AddGroupSeminorm E}

theorem exists_speed {a : E} {B : ℝ} (lip : ∀ κ ≥ (0 : ℝ), ν (κ • a) ≤ B * κ) :
    ∃ s, Tendsto (fun κ : ℝ => ν (κ • a) / κ) (𝓝[>] 0) (𝓝 s) ∧ ν a ≤ s := by
  have b : 0 ≤ B := (apply_nonneg ν a).trans (by simpa using lip 1)
  obtain ⟨s, lub⟩ := Real.exists_isLUB (nonempty_Ioi.image fun κ : ℝ => ν (κ • a) / κ)
    ⟨B, forall_mem_image.2 fun κ (p : κ ∈ Ioi 0) => (div_le_iff₀ p).2 (lip κ (le_of_lt p))⟩
  refine ⟨s, tendsto_order.2 ⟨fun u l => ?_, fun u l => eventually_nhdsWithin_of_forall fun κ p => (lub.1 ⟨κ, p, rfl⟩).trans_lt l⟩,
    lub.1 ⟨1, by simp⟩⟩
  obtain ⟨_, ⟨t, (p : 0 < t), rfl⟩, l, -⟩ := lub.exists_between l
  rw [lt_div_iff₀ p] at l
  have c : Continuous fun κ => u * t + B * κ := by fun_prop
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((c.tendsto' 0 _ (by simp)).eventually_lt_const l)] with κ (k : 0 < κ) (e : _ < _)
  have lo := (le_div_iff₀ k).1 (Nat.floor_le (div_pos p k).le)
  have hi := (div_lt_iff₀ k).1 (Nat.lt_floor_add_one (t / κ))
  generalize ⌊t / κ⌋₊ = n at lo hi
  have h₁ : ν (n • κ • a) ≤ n * ν (κ • a) := letI := ν.toSeminormedAddCommGroup; norm_nsmul_le (a := κ • a)
  have h₂ := map_add_le_add ν (n • κ • a) ((t - n * κ) • a)
  rw [show n • κ • a + (t - n * κ) • a = t • a by module] at h₂
  have h₃ : u * t < n * ν (κ • a) := by nlinarith [lip (t - n * κ) (by linarith)]
  rw [lt_div_iff₀ k]
  exact lt_of_mul_lt_mul_right (by nlinarith [apply_nonneg ν (κ • a)]) p.le

theorem exists_form (s : Seminorm ℝ E) (h : ∀ a b, s (a + b) ^ 2 + s (a - b) ^ 2 ≤ 2 * s a ^ 2 + 2 * s b ^ 2) :
    ∃ Q : LinearMap.BilinForm ℝ E, (∀ a b, Q a b = Q b a) ∧ ∀ a, Q a a = s a ^ 2 := by
  have two a : s (a + a) = 2 * s a := by simp [← two_smul ℝ, map_smul_eq_mul]
  have par a b : s (a + b) ^ 2 + s (a - b) ^ 2 = 2 * s a ^ 2 + 2 * s b ^ 2 := by
    have := h (a + b) (a - b)
    rw [add_add_sub_cancel, add_sub_sub_cancel, two, two] at this
    linarith [h a b]
  let Q a b := (s (a + b) ^ 2 - s a ^ 2 - s b ^ 2) / 2
  have symm a b : Q a b = Q b a := by simp only [Q, add_comm a]; ring
  have add a b c : Q (a + b) c = Q a c + Q b c := by
    have h₁ := par (a + c) b; have h₂ := par (b + c) a; have h₃ := par c (a - b); have h₄ := par a b
    rw [show a + c + b = a + b + c by abel, show a + c - b = c + (a - b) by abel] at h₁
    rw [show b + c + a = a + b + c by abel, show b + c - a = c - (a - b) by abel] at h₂
    simp only [Q]; linarith
  have smul (t : ℝ) a b : Q (t • a) b = t • Q a b := by
    let _ := s.toSeminormedAddCommGroup
    let _ : NormedSpace ℝ E := ⟨fun t a => (map_smul_eq_mul s t a).le⟩
    have := map_real_smul (AddMonoidHom.mk' (fun t : ℝ => Q (t • a) b) fun _ _ => by rw [add_smul, add])
      (show Continuous fun t : ℝ => (‖t • a + b‖ ^ 2 - ‖t • a‖ ^ 2 - ‖b‖ ^ 2) / 2 by fun_prop) t 1
    simp only [AddMonoidHom.mk'_apply] at this
    rwa [smul_assoc, one_smul] at this
  exact ⟨.mk₂ ℝ Q add smul (fun a b c => by simp only [symm a, add]) fun t a b => by simp only [symm a, smul], symm,
    fun a => by simp only [LinearMap.mk₂_apply, Q, two]; ring⟩

theorem exists_speed_form (lip : ∀ a, ∃ B, ∀ κ ≥ (0 : ℝ), ν (κ • a) ≤ B * κ) (h : ∀ a b, ν (a + b) ^ 2 + ν (a - b) ^ 2 ≤ 2 * ν a ^ 2 + 2 * ν b ^ 2) :
    ∃ Q : LinearMap.BilinForm ℝ E, (∀ a b, Q a b = Q b a) ∧ (∀ a, Tendsto (fun κ : ℝ => (ν (κ • a) / κ) ^ 2) (𝓝[>] 0) (𝓝 (Q a a))) ∧
      ∀ a, ν a ^ 2 ≤ Q a a := by
  choose s t le using fun a => exists_speed (lip a).choose_spec
  have pos a (c : ℝ) (p : 0 ≤ c) : s (c • a) = c * s a := by
    obtain rfl | p := p.eq_or_lt
    · exact tendsto_nhds_unique (t _) (by simp)
    refine tendsto_nhds_unique (t _) ((((t a).comp (f := (· * c)) (by simpa using TendstoNhdsWithinIoi.mul_const p (tendsto_id (x := 𝓝[>] (0 : ℝ))))).const_mul c).congr fun κ => ?_)
    simp only [Function.comp, mul_smul]; field_simp
  let S : Seminorm ℝ E := .of s (fun a b => le_of_tendsto_of_tendsto (t _) ((t a).add (t b)) (eventually_nhdsWithin_of_forall fun κ (p : 0 < κ) => by
      simp only [← add_div, smul_add]; grw [map_add_le_add])) fun c a => by
    obtain p | p := le_total 0 c
    · simp [pos a c p, abs_of_nonneg p]
    · rw [Real.norm_of_nonpos p, ← pos a _ (by simpa)]; exact tendsto_nhds_unique (t _) (by simpa using t (-c • a))
  obtain ⟨Q, symm, e⟩ := exists_form S fun a b => le_of_tendsto_of_tendsto' (((t _).pow 2).add ((t _).pow 2))
    ((((t _).pow 2).const_mul 2).add (((t _).pow 2).const_mul 2)) fun κ => by
      simp only [div_pow, ← mul_div_assoc, ← add_div, smul_add, smul_sub]; grw [h]
  exact ⟨Q, symm, fun a => e a ▸ (t a).pow 2, fun a => e a ▸ pow_le_pow_left₀ (apply_nonneg ..) (le a) 2⟩

theorem exists_hilbert {G : Type} {K : G → G → ℝ} (symm : ∀ z z', K z z' = K z' z) (pos : ∀ (s : Finset G) (c : G → ℝ), 0 ≤ ∑ z ∈ s, ∑ z' ∈ s, c z * c z' * K z z') :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H) (v : G → H), ∀ z z', ⟪v z, v z'⟫ = K z z' := by
  let Q : (G →₀ ℝ) →ₗ[ℝ] (G →₀ ℝ) →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun z => Finsupp.linearCombination ℝ (K z)
  have e (a b) : Q a b = ∑ z ∈ a.support, ∑ z' ∈ b.support, a z * b z' * K z z' := by
    simp [Q, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, mul_assoc]
  let core : PreInnerProductSpace.Core ℝ (G →₀ ℝ) :=
    { inner a b := Q a b
      conj_inner_symm a b := by rw [e, e, Finset.sum_comm]; simp [symm, mul_comm]
      re_inner_nonneg a := by rw [e]; exact pos ..
      add_left := by simp
      smul_left := by simp }
  let _ := InnerProductSpace.Core.toSeminormedAddCommGroup (c := core)
  let _ := InnerProductSpace.ofCore core
  exact ⟨UniformSpace.Completion (G →₀ ℝ), inferInstance, inferInstance, inferInstance, fun z => (Finsupp.single z 1 : G →₀ ℝ), fun z z' =>
    (UniformSpace.Completion.inner_coe ..).trans (show Q _ _ = _ by simp [Q])⟩

end GaussianFoundations.Motives.Arms
