import Mathlib

noncomputable section
namespace Automorphic.Family
open Finset MeasureTheory Filter Topology
open Complex (I)
open scoped ContDiff FourierTransform SchwartzMap
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {K U : Set E}

def Expands (K : Set E) (W : E → ℂ) (C : ℝ) : Prop := ∀ ⦃ι : Type⦄ (s : Finset ι) (p : ι → E) (β : ι → ℂ) (M : ℝ), (∀ i ∈ s, p i ∈ K) →
  (∀ θ : AddChar E Circle, ‖∑ i ∈ s, β i * θ (p i)‖ ≤ M) → ‖∑ i ∈ s, β i * W (p i)‖ ≤ C * M

theorem exists_cutoff [FiniteDimensional ℝ E] (k : IsCompact K) (o : IsOpen U) (sub : K ⊆ U) {f : E → V} (h : ∀ u ∈ U, ContDiffAt ℝ ∞ f u) :
    ∃ W : E → V, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧ tsupport W ⊆ U ∧ ∀ u ∈ K, W u = f u := by
  obtain ⟨L, l, a, b⟩ := exists_compact_between k o sub
  obtain ⟨ρ, c, -, s, e⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior k.isClosed a
  have t : tsupport (fun u => ρ u • f u) ⊆ L := (tsupport_smul_subset_left ..).trans (closure_minimal (s ▸ interior_subset) l.isClosed)
  refine ⟨_, contDiff_iff_contDiffAt.2 fun u => ?_, l.of_isClosed_subset (isClosed_tsupport _) t, t.trans b, fun u m => by simp [(e u).1 m]⟩
  by_cases m : u ∈ U
  exacts [c.contDiffAt.smul (h u m), contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 fun h => m (b (t h)))]

theorem eventually_deriv_le {f : E → V} (c : ContDiff ℝ ∞ f) (k : HasCompactSupport f) (N : ℕ) :
    ∀ᶠ C in atTop, ∀ i ≤ N, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ C := by
  obtain ⟨C, -, h⟩ := k.exists_bound_iteratedFDeriv c N
  exact (eventually_ge_atTop C).mono fun D l i m u => (h i m u).trans l

theorem deriv_mul_le {f g : E → ℂ} (c : ContDiff ℝ ∞ f) (d : ContDiff ℝ ∞ g) {N : ℕ} {u : E} {A C : ℝ} (a : ∀ i ≤ N, ‖iteratedFDeriv ℝ i f u‖ ≤ A)
    (b : ∀ i ≤ N, ‖iteratedFDeriv ℝ i g u‖ ≤ C) (i) (h : i ≤ N) : ‖iteratedFDeriv ℝ i (fun u => f u * g u) u‖ ≤ 2 ^ N * A * C := by
  have := (norm_nonneg _).trans (a i h)
  have := (norm_nonneg _).trans (b i h)
  calc _ ≤ ∑ j ∈ range (i + 1), i.choose j * A * C := (norm_iteratedFDeriv_mul_le c d u (mod_cast le_top)).trans
        (sum_le_sum fun j m => by grw [a j (by grind), b _ (by omega)])
    _ ≤ _ := by rw [← sum_mul, ← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; gcongr; simp

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

theorem expands_schwartz (K : Set H) (W : 𝓢(H, ℂ)) {C : ℝ} (le : ∫ ξ, ‖𝓕 W ξ‖ ≤ C) : Expands K W C := fun _ s p β M _ h => by
  let θ (ξ : H) : AddChar H Circle := Real.fourierChar.compAddMonoidHom (innerₗ H ξ).toAddMonoidHom
  have e (u) : W u = ∫ ξ, θ ξ u * 𝓕 W ξ := by
    conv_lhs => rw [← FourierTransform.fourierInv_fourier_eq (F := 𝓢(H, ℂ)) W, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    rfl
  have i (u) : Integrable fun ξ => θ ξ u * 𝓕 W ξ :=
    (𝓕 W).integrable.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (f := fun ξ => (𝐞 (inner ℝ ξ u) : ℂ)) (by fun_prop)) (by simp)
  have := (norm_nonneg _).trans (h 1)
  simp only [e, ← integral_const_mul]
  grw [← integral_finsetSum _ fun j _ => (i _).const_mul _, ← le, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((𝓕 W).integrable.norm.mul_const M) (.of_forall fun ξ => ?_)
  simp only [← mul_assoc, ← sum_mul, norm_mul]
  grw [h, mul_comm]

variable (H) in
theorem expands_euclidean : ∃ N, ∀ K : Set H, IsCompact K → ∃ C ≥ 0, ∀ (W : H → ℂ) A, ContDiff ℝ ∞ W → tsupport W ⊆ K →
    (∀ u, ∀ i ≤ N, ‖iteratedFDeriv ℝ i W u‖ ≤ A) → Expands .univ W (C * A) := by
  let L := (SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure H)).comp (SchwartzMap.fourierTransformCLM ℂ)
  obtain ⟨s, C, -, h⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ H ℂ) ((normSeminorm ℂ _).comp L.toLinearMap) L.continuous.norm
  refine ⟨s.sup (·.2), fun K k => ?_⟩
  obtain ⟨R, p, r⟩ := k.isBounded.exists_pos_norm_le
  refine ⟨C * (R + 1) ^ s.sup (·.1), by positivity, fun W A c t a => ?_⟩
  have := (norm_nonneg _).trans (a 0 0 zero_le)
  let S := HasCompactSupport.toSchwartzMap (k.of_isClosed_subset (isClosed_tsupport _) t) c
  refine expands_schwartz _ S ((SchwartzMap.norm_toLp_one (f := 𝓕 S) (μ := volume)).ge.trans ((h S).trans ?_))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le (by positivity) fun j m =>
    SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity) fun u => ?_) C.2
  change _ * ‖iteratedFDeriv ℝ j.2 W u‖ ≤ _
  by_cases z : iteratedFDeriv ℝ j.2 W u = 0
  · rw [z, norm_zero, mul_zero]; positivity
  grw [a u _ (le_sup (f := (·.2)) m), r u (t (support_iteratedFDeriv_subset _ z))]
  gcongr; exact pow_le_pow_left₀ p.le (by simp) _ |>.trans (pow_le_pow_right₀ (by linarith) (le_sup (f := (·.1)) m))

end

variable (E) [FiniteDimensional ℝ E]

theorem expands_comp : ∃ N, ∀ {K U : Set E} {Φ : E → ℂ} {f : E → ℝ}, IsCompact K → IsOpen U → K ⊆ U → (∀ u ∈ U, ContDiffAt ℝ ∞ Φ u) →
    (∀ u ∈ U, ContDiffAt ℝ ∞ f u) → ∃ C ≥ 0, ∀ (g : ℝ → ℂ) A, ContDiff ℝ ∞ g → (∀ u, ∀ i ≤ N, ‖iteratedFDeriv ℝ i g u‖ ≤ A) →
      Expands K (fun u => Φ u * g (f u)) (C * A) := by
  obtain ⟨N, h⟩ := expands_euclidean (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
  refine ⟨N, fun {K U _ _} k o sub a b => ?_⟩
  obtain ⟨Φ, cΦ, kΦ, -, a⟩ := exists_cutoff k o sub a
  obtain ⟨f, cf, kf, -, b⟩ := exists_cutoff k o sub b
  let e := (toEuclidean (E := E)).symm
  replace cΦ := cΦ.comp e.contDiff
  replace cf := cf.comp e.contDiff
  replace kΦ : HasCompactSupport (Φ ∘ e) := kΦ.comp_homeomorph e.toHomeomorph
  obtain ⟨C, p, h⟩ := h _ kΦ
  obtain ⟨D, one, dΦ, df⟩ := ((eventually_ge_atTop 1).and ((eventually_deriv_le cΦ kΦ N).and
    (eventually_deriv_le cf (kf.comp_homeomorph e.toHomeomorph) N))).exists
  refine ⟨C * (2 ^ N * D * (N.factorial * D ^ N)), by positivity, fun g A cg dg ι s p β M m le => ?_⟩
  have := (norm_nonneg _).trans (dg 0 0 zero_le)
  have d (u) (i) (l : i ≤ N) : ‖iteratedFDeriv ℝ i (g ∘ f ∘ e) u‖ ≤ N.factorial * A * D ^ N :=
    (norm_iteratedFDeriv_comp_le cg cf (mod_cast le_top) u (fun j k => dg _ j (k.trans l))
      fun j a k => (df j (k.trans l) u).trans (le_self_pow₀ one (by omega))).trans (by gcongr)
  have := h _ _ (cΦ.mul (cg.comp cf)) tsupport_mul_subset_left (fun u => deriv_mul_le cΦ (cg.comp cf) (dΦ · · u) (d u))
    s (e.symm ∘ p) β M (by simp) fun θ => le (θ.compAddMonoidHom e.symm.toAddMonoidHom)
  convert this using 1
  · exact congrArg _ (sum_congr rfl fun i k => by simp [a _ (m i k), b _ (m i k)])
  · ring

theorem iteratedDeriv_exp_mul_I (T : ℝ) (i : ℕ) : iteratedDeriv i (fun s : ℝ => Complex.exp (T * I * s)) = fun s : ℝ => (T * I) ^ i * Complex.exp (T * I * s) := by
  induction i with
  | zero => simp
  | succ i h =>
    ext s
    rw [iteratedDeriv_succ, h, ((((hasDerivAt_id' s).ofReal_comp.const_mul (T * I)).cexp).const_mul _).deriv]; push_cast; ring

def profile (ρ : ℝ → ℂ) (B T s : ℝ) : ℂ := Complex.exp (T * I * s) * ρ (B * s)

theorem expands_profile : ∃ N : ℕ, ∀ {K U : Set E} {Φ : E → ℂ} {f : E → ℝ} {ρ : ℝ → ℂ}, IsCompact K → IsOpen U → K ⊆ U →
    (∀ u ∈ U, ContDiffAt ℝ ∞ Φ u) → (∀ u ∈ U, ContDiffAt ℝ ∞ f u) → ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
      ∃ C ≥ 0, ∀ B ≥ 1, ∀ T ≥ B, Expands K (fun u => Φ u * profile ρ B T (f u)) (C * T ^ N) := by
  obtain ⟨N, h⟩ := expands_comp E
  refine ⟨2 * N, fun {K U Φ f ρ} k o sub a b c t => ?_⟩
  obtain ⟨C, p, h⟩ := h k o sub a b
  obtain ⟨D, q, d⟩ := t.exists_bound_iteratedFDeriv c N
  refine ⟨C * 2 ^ N * D, by positivity, fun B one T le => ?_⟩
  have one' : 1 ≤ T := one.le.trans le
  have c₁ : ContDiff ℝ ∞ fun s : ℝ => Complex.exp (T * I * s) := (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have c₂ : ContDiff ℝ ∞ fun s => ρ (B * s) := by fun_prop
  rw [show C * 2 ^ N * D * T ^ (2 * N) = C * (2 ^ N * T ^ N * (T ^ N * D)) by ring]
  refine h (profile ρ B T) _ (c₁.mul c₂) fun u => deriv_mul_le c₁ c₂ (fun i l => ?_) fun i l => ?_
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_mul_I]
    simpa [Complex.norm_exp, abs_of_pos (one_pos.trans_le one')] using pow_le_pow_right₀ one' l
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_const_smul (c.of_le (mod_cast le_top)), norm_smul,
      ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_of_nonneg (by positivity)]
    grw [d i l, le.le, pow_le_pow_right₀ one' l]

end Automorphic.Family
