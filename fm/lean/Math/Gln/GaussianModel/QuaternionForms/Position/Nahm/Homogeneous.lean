import Gln.GaussianModel.QuaternionForms.Position.Nahm.SeparatedPotentials

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Module
open scoped ContDiff

variable {D C : Type} [TopologicalSpace C] [MeasurableSpace C] [Layered C] [Calculus C] {f g φ ψ : El C} {α χ : ℝ → ℝ} {K : Set ℝ} {a b : C}
  {τ κ ε : ℝ} {s : Fin 3}

open Classical in
variable (C) in
def rad (α : ℝ → ℝ) : El C := if h : ContDiff ℝ ∞ α then (Calculus.rad h).choose else 0

theorem rad_apply (h : ContDiff ℝ ∞ α) : rad C α a = α (level a) := by rw [rad, dite_eq_left h]; exact (Calculus.rad h).choose_spec.1 a
theorem R_rad (h : ContDiff ℝ ∞ α) : R (rad C α) a = deriv α (level a) := by rw [rad, dite_eq_left h]; exact (Calculus.rad h).choose_spec.2.1 a

@[simp] theorem J_rad : J s (rad C α) = 0 := by
  rw [rad]; split_ifs with h; exacts [(Calculus.rad h).choose_spec.2.2 s, map_zero _]

@[simp] theorem J_rad_mul : J s (rad C α * f) = rad C α * J s f := by simp [J_mul]
@[simp] theorem casimir_rad_mul : casimir J (rad C α * f) = rad C α * casimir J f := map_casimir (.mulLeft ℝ (rad C α)) (by simp) f

theorem local_of_mul {X : End ℝ (El C)} (m : ∀ f g, X (f * g) = X f * g + f * X g) (h : ∀ᶠ x in 𝓝 (level a), ∀ b, level b = x → f b = g b) :
    X f a = X g a := by
  obtain ⟨χ, c, s, -, p, -⟩ := exists_cutoff h
  have : rad C χ * f = rad C χ * g := El.ext fun b => by
    by_cases z : χ (level b) = 0
    · simp [rad_apply c.smooth, z]
    · simp [s (subset_closure z) b rfl]
  simpa [m, h.self_of_nhds a rfl, rad_apply c.smooth, p.ne'] using congr(X $this a)

theorem Supp.of_mul {X : End ℝ (El C)} (m : ∀ f g, X (f * g) = X f * g + f * X g) (h : Supp K f) (k : IsCompact K) : Supp K (X f) := fun a n => by
  simpa using local_of_mul (f := f) (g := 0) m (mem_of_superset (k.isClosed.compl_mem_nhds n) fun x n b e => by simpa using h b (e ▸ n))

protected theorem Supp.R (h : Supp K f) (k : IsCompact K) : Supp K (R f) := h.of_mul R_mul k
protected theorem Supp.J (h : Supp K f) (k : IsCompact K) (s) : Supp K (J s f) := h.of_mul (J_mul s) k

variable (C) in
def meanLinearMap (τ : ℝ) : El C →ₗ[ℝ] ℝ where
  toFun f := mean f τ
  map_add' f g := (mean_congr (by simp)).trans (mean_add (El.continuous f) (El.continuous g))
  map_smul' c f := (mean_congr (by simp)).trans (mean_const_mul c)

theorem meanLinearMap_apply : meanLinearMap C τ f = mean (fun a => f a) τ := rfl

@[simp] theorem meanLinearMap_J : meanLinearMap C τ (J s f) = 0 := by
  refine eq_zero_of_cutoffs isOpen_univ (continuous_mean (El.continuous _)).continuousOn (fun χ c _ => ?_) (mem_univ τ)
  have : ∫ a, J s (rad C χ * f) a ∂vol C = 0 := Calculus.integral_J s <|
    Supp.compact (φ := (rad C χ * f : El C)) (fun a n => by simpa [rad_apply c.smooth] using supp_level_mul χ f a n) c.compact
  simpa [rad_apply c.smooth, integral_level_mul (El.continuous _) c] using this

theorem hasDerivAt_meanLinearMap (f : El C) (τ) : HasDerivAt (meanLinearMap C · f) (meanLinearMap C τ (R f)) τ := by
  refine hasDerivAt_of_cutoffs (continuous_mean (El.continuous _)) (continuous_mean (El.continuous _)) (fun χ c => ?_) τ
  have s : Supp (tsupport χ) (rad C χ * f : El C) := fun a n => by simpa [rad_apply c.smooth] using supp_level_mul χ f a n
  have : ∫ a, R (rad C χ * f) a ∂vol C = 0 := Calculus.integral_R (s.compact c.compact)
  rw [← this, integral_vol (El.continuous _) ((s.R c.compact).compact c.compact)]
  congr with τ
  change _ = meanLinearMap C τ _
  rw [R_mul, map_add]; simp [meanLinearMap_apply, rad_apply c.smooth, R_rad c.smooth, mean_level_mul]

variable [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Cylinder D C] {P : Profile D}

theorem exists_linear (k : IsCompact K) (o : ∀ x ∈ K, Off P (x - level b)) : ∃ Λ : El C →ₗ[ℝ] ℝ, ∀ φ : El C, Supp K φ → U P φ b = Λ φ := by
  have i (φ : El C) := ((continuousOn_ker o).mul (El.continuous φ).continuousOn).integrableOn_compact (μ := vol C) (isCompact_level k)
  refine ⟨⟨⟨fun φ => ∫ a in level ⁻¹' K, ker P a b * φ a ∂vol C, fun φ ψ => ?_⟩, fun c φ => ?_⟩, fun φ s => s.U_eq⟩
  · simpa [mul_add] using integral_add (i φ) (i ψ)
  · simp [mul_left_comm _ c, integral_const_mul]

variable (C) in
def silent (ε : ℝ) (P : Profile D) (k : IsCompact K) : Submodule ℝ (El C) where
  carrier := {φ | Supp K φ ∧ ∀ b : C, level b ∈ far ε P K → U P φ b = 0}
  zero_mem' := by simp [Supp, U]
  add_mem' {φ ψ} h j := by
    have s : Supp K (φ + ψ : El C) := fun a n => by simp [h.1 a n, j.1 a n]
    refine ⟨s, fun b m => ?_⟩
    obtain ⟨Λ, e⟩ := exists_linear k fun _ => far_off m
    rw [e _ s, map_add, ← e _ h.1, ← e _ j.1, h.2 b m, j.2 b m, add_zero]
  smul_mem' c φ h := ⟨fun a n => by simp [h.1 a n], fun b m => by simpa [U, mul_left_comm _ c, integral_const_mul] using .inr (h.2 b m)⟩

variable [Solves D C]

theorem exists_potential₂_near (k : IsCompact K) (s : Supp K φ) (m : τ ∈ far ε P K) : ∃ g : El C, ∀ᶠ x in 𝓝 τ, ∀ b, level b = x →
    g b = U P φ b ∧ R g b = U P (R φ) b ∧ ∀ s, J s g b = U P (J s φ) b := by
  obtain ⟨χ, c, t, e⟩ := exists_cutoff_eq (contDiff_const (c := 1)) ((isOpen_far k).mem_nhds m)
  obtain ⟨g, h⟩ := Solves.exists_potential₂ c.smooth k s fun _ x _ y => far_off (t y) x
  refine ⟨g, ?_⟩
  filter_upwards [e, e.deriv] with x e d b l
  simpa [l, e, d] using h b

theorem J_silent {k : IsCompact K} (h : φ ∈ silent C ε P k) (s) : J s φ ∈ silent C ε P k := by
  refine ⟨h.1.J k s, fun b m => ?_⟩
  obtain ⟨g, e⟩ := exists_potential₂_near k h.1 m
  rw [← (e.self_of_nhds b rfl).2.2, local_of_mul (g := 0) (J_mul s)]
  · simp
  filter_upwards [e, (isOpen_far k).mem_nhds m] with x e m b l
  simp [(e b l).1, h.2 b (l ▸ m)]

theorem hasDerivAt_mean_U (k : IsCompact K) (s : Supp K φ) (m : τ ∈ far ε P K) :
    HasDerivAt (mean fun b => U P φ b * U P φ b) (2 * mean (fun b => U P (R φ) b * U P φ b) τ) τ := by
  obtain ⟨g, e⟩ := exists_potential₂_near k s m
  refine ((hasDerivAt_meanLinearMap (g * g) τ).congr_of_eventuallyEq (e.mono fun x e => mean_congr fun b l => by simp [e b l])).congr_deriv ?_
  rw [← mean_const_mul]
  exact mean_congr fun b l => by simp [R_mul, e.self_of_nhds b l]; ring

theorem homogeneous (e : ε * ε = 1) (k : IsCompact K) (s : Supp K φ) (p : 0 < κ) (c : casimir J φ = κ ^ 2 • φ) (m : level b ∈ far ε P K) :
    U P (R φ) b = ε * κ * U P φ b := by
  have lin {φ ψ : El C} (s : Supp K φ) (t : Supp K ψ) (c : ℝ) {b} (m : level b ∈ far ε P K) : U P (φ - c • ψ : El C) b = U P φ b - c * U P ψ b := by
    obtain ⟨Λ, e⟩ := exists_linear k fun _ => far_off m
    rw [e _ s, e _ t, e _ fun a n => by simp [s a n, t a n]]; simp
  have two {b} (m : level b ∈ far ε P K) : U P (R (R φ)) b = κ ^ 2 * U P φ b := by
    have := Solves.green (s.compact k) k (fun a n => by simp [c, s a n, (s.R k).R k a n]) fun _ => far_off m
    rw [c, lin ((s.R k).R k) s _ m, integral_eq_zero_of_ae (.of_forall fun σ => ?_)] at this
    · linarith
    by_cases z : P σ = 0
    · simp [z]
    · simp [s (σ • b) fun h => far_off m h σ (subset_closure z) (by simp)]
  let M (l : ℝ) := mean fun b : C => U P (R φ - l • φ : El C) b * U P (R φ - l • φ : El C) b
  have grow {l : ℝ} (q : l ^ 2 = κ ^ 2) {x} (n : 0 ≤ x) : M l (level b - ε * x) * Real.exp (-(2 * (l * ε) * x)) = M l (level b) := by
    have d (x) (n : 0 ≤ x) : HasDerivAt (fun x => M l (level b - ε * x) * Real.exp (-(2 * (l * ε) * x))) 0 x := by
      have h := hasDerivAt_mean_U (φ := R φ - l • φ) k (fun a n => by simp [s a n, s.R k a n]) (sub_mem_far m n)
      rw [mean_congr (g := fun b => -l * (U P (R φ - l • φ : El C) b * U P (R φ - l • φ : El C) b)), mean_const_mul] at h
      · refine ((h.comp x (((hasDerivAt_id' x).const_mul ε).const_sub (level b))).mul ((hasDerivAt_id' x).const_mul (2 * (l * ε))).fun_neg.exp).congr_deriv ?_
        simp only [comp]; ring
      intro a z
      have m : level a ∈ far ε P K := z ▸ sub_mem_far m n
      rw [← mul_assoc]; congr 1
      rw [map_sub, map_smul, lin ((s.R k).R k) (s.R k) _ m, lin (s.R k) s _ m, two m, ← q]; ring
    simpa using constant_of_has_deriv_right_zero (a := 0) (b := x) (fun x m => (d x m.1).continuousAt.continuousWithinAt)
      (fun x m => (d x m.1).hasDerivWithinAt) x ⟨n, le_rfl⟩
  have val {τ} (m : τ ∈ far ε P K) : ∃ g : El C, (∀ b, level b = τ → g b = U P φ b ∧ R g b = U P (R φ) b) ∧
      ∀ l, M l τ = mean (fun b => (R g b - l * g b) * (R g b - l * g b)) τ := by
    obtain ⟨g, e⟩ := exists_potential₂_near k s m
    exact ⟨g, fun b z => by simp [e.self_of_nhds b z], fun l => mean_congr fun b z => by simp only [lin (s.R k) s _ (z ▸ m), e.self_of_nhds b z]⟩
  suffices M (ε * κ) (level b) ≤ 0 by
    obtain ⟨g, h, j⟩ := val m
    rw [j] at this
    simpa [h b rfl, sub_eq_zero] using eq_zero_of_mean (f := fun b => R g b - ε * κ * g b) (by fun_prop) this
  obtain ⟨B, bd⟩ := U_bound e (El.continuous φ) k s P (level b)
  have t : Tendsto (fun x => Real.exp (-(2 * κ * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
  refine ge_of_tendsto (by simpa using t.const_mul (2 * M (-(ε * κ)) (level b) + 8 * κ ^ 2 * B ^ 2)) ?_
  filter_upwards [bd, eventually_ge_atTop 0] with x bd n
  have q : (ε * κ) ^ 2 = κ ^ 2 := by linear_combination κ ^ 2 * e
  have r : ε * κ * ε = κ := by linear_combination κ * e
  rw [← grow q n, ← grow ((neg_sq _).trans q) n, neg_mul, r]
  gcongr
  obtain ⟨g, h, j⟩ := val (sub_mem_far m n)
  calc _ ≤ 2 * M (-(ε * κ)) (level b - ε * x) + 8 * κ ^ 2 * B ^ 2 := by
        rw [j, j, ← mean_const_mul, ← mean_const (C := C) (τ := level b - ε * x) (8 * κ ^ 2 * B ^ 2), ← mean_add (by fun_prop) (by fun_prop)]
        refine mean_mono (by fun_prop) (by fun_prop) fun a z => ?_
        have : g a ^ 2 ≤ B ^ 2 := sq_le_sq.2 (((h a z).1 ▸ bd a z).trans (le_abs_self B))
        rw [← q]
        nlinarith [sq_nonneg (R g a + 3 * (ε * κ) * g a), mul_le_mul_of_nonneg_left this (sq_nonneg (ε * κ))]
    _ ≤ _ := by
      gcongr
      exact le_mul_of_one_le_right (integral_nonneg fun _ => mul_self_nonneg _) (Real.one_le_exp (by nlinarith))

end QuaternionForms.Position
