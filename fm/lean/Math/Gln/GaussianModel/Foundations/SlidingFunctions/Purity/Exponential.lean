import Gln.GaussianModel.Foundations.Flow.HaarVolume

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Rankin
open MeasureTheory Set

theorem exists_eq_exp {f : ℝ → ℂ} (c : Continuous f) (one : f 0 = 1) (mul : ∀ s t, f (s + t) = f s * f t) :
    ∃ α : ℂ, ∀ t : ℝ, f t = Complex.exp (α * t) := by
  set F := fun t => ∫ s in 0..t, f s with hF
  have d (t) : HasDerivAt F (f t) t := (c.integral_hasStrictDerivAt 0 t).hasDerivAt
  obtain ⟨a, n⟩ : ∃ a, F a ≠ 0 := by
    by_contra! h
    exact one_ne_zero (one.symm.trans ((d 0).unique (funext h ▸ hasDerivAt_const _ 0)))
  have e (t) : f t = (F (t + a) - F t) / F a := by
    rw [eq_div_iff n, hF, intervalIntegral.integral_interval_sub_left (c.intervalIntegrable ..) (c.intervalIntegrable ..)]
    simp only [← intervalIntegral.integral_const_mul, ← mul, intervalIntegral.integral_comp_add_left, add_zero]
  set α := (f a - 1) / F a with hα
  have d' (t : ℝ) : HasDerivAt (fun t : ℝ => f t * Complex.exp (-α * t)) 0 t := by
    have := ((((d (t + a)).comp_add_const t a).fun_sub (d t)).div_const (F a)).fun_mul
      (((hasDerivAt_id' (t : ℂ)).const_mul (-α)).cexp.comp_ofReal)
    simp only [← e] at this
    exact this.congr_deriv (by rw [mul, hα]; ring)
  refine ⟨α, fun t => ?_⟩
  have := is_const_of_deriv_eq_zero (fun t => (d' t).differentiableAt) (fun t => (d' t).deriv) t 0
  simpa [one, Complex.exp_neg, mul_inv_eq_one₀] using this

theorem exists_eigenvector {E I : Type*} [AddCommGroup E] [Module ℂ E] (A : I → Module.End ℂ E) (comm : ∀ i j x, A i (A j x) = A j (A i x))
    (V : Submodule ℂ E) [FiniteDimensional ℂ V] (ne : V ≠ ⊥) (st : ∀ i, ∀ x ∈ V, A i x ∈ V) :
    ∃ x ∈ V, x ≠ 0 ∧ ∀ i, ∃ a : ℂ, A i x = a • x := by
  induction h : Module.finrank ℂ V using Nat.strong_induction_on generalizing V with | _ n ih
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.2 ne
  choose a ha using fun i => Module.End.exists_eigenvalue ((A i).restrict (st i))
  by_cases! all : ∀ i, V ≤ (A i).eigenspace (a i)
  · obtain ⟨x, m, z⟩ := V.ne_bot_iff.1 ne
    exact ⟨x, m, z, fun i => ⟨a i, Module.End.mem_eigenspace_iff.1 (all i m)⟩⟩
  obtain ⟨i, k⟩ := all
  obtain ⟨y, hy⟩ := (ha i).exists_hasEigenvector
  obtain ⟨x, m, r⟩ := ih _ (h ▸ Submodule.finrank_lt_finrank_of_lt (inf_lt_left.2 k)) (V ⊓ (A i).eigenspace (a i))
    ((Submodule.ne_bot_iff _).2 ⟨y, ⟨y.2, Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val hy.apply_eq_smul)⟩, by simpa using hy.2⟩)
    (fun j x m => ⟨st j x m.1, Module.End.mem_eigenspace_iff.2 (by rw [comm, Module.End.mem_eigenspace_iff.1 m.2, map_smul])⟩) rfl
  exact ⟨x, m.1, r⟩

theorem integral_mem {X Y : Type*} [MeasurableSpace Y] {μ : Measure Y} (V : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ V] {F : Y → X → ℂ}
    (m : ∀ y, F y ∈ V) (int : ∀ x, Integrable (F · x) μ) : (fun x => ∫ y, F y x ∂μ) ∈ V := by
  set Φ := fun x => ∫ y, F y x ∂μ
  let W := V ⊔ ℂ ∙ Φ
  let ev (x : X) : Module.Dual ℂ W := .proj x ∘ₗ W.subtype
  have top : Submodule.span ℂ (range ev) = ⊤ := Submodule.span_eq_top_of_ne_zero fun w n => by
    obtain ⟨x, h⟩ := Function.ne_iff.1 (show w.1 ≠ 0 by simpa using n)
    exact ⟨_, ⟨x, rfl⟩, h⟩
  let F' (y) : W := ⟨F y, Submodule.mem_sup_left (m y)⟩
  let Φ' : W := ⟨Φ, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩
  have key (l : Module.Dual ℂ W) (h : l ∈ Submodule.span ℂ (range ev)) : Integrable (fun y => l (F' y)) μ ∧ l Φ' = ∫ y, l (F' y) ∂μ := by
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨x, rfl⟩ := h; exact ⟨int x, rfl⟩
    | zero => simp
    | add _ _ _ _ a b => exact ⟨a.1.add b.1, by simp [integral_add a.1 b.1, a.2, b.2]⟩
    | smul c _ _ a => exact ⟨a.1.const_mul c, by simp [integral_const_mul, a.2]⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V Φ).1 fun l h => ?_
  have z (y) : l (F y) = 0 := (Submodule.mem_dualAnnihilator l).1 h _ (m y)
  simpa [F', z] using (key (l ∘ₗ W.subtype) (top ▸ trivial)).2

variable {Z : Flow} (V : Submodule ℂ (Z → ℂ)) [FiniteDimensional ℂ V] (cont : ∀ φ ∈ V, Continuous φ)
  (st : ∀ z, ∀ φ ∈ V, (fun ζ => φ (ζ * z)) ∈ V)
include cont st

theorem exists_exp_of_position {f : ℝ → ℂ} (ne : f ≠ 0) (m : f ∘ Z.pos ∈ V) : ∃ α : ℂ, (fun ζ => Complex.exp (α * Z.pos ζ)) ∈ V := by
  let P := LinearMap.funLeft ℂ ℂ Z.pos
  have inj : Function.Injective P := LinearMap.funLeft_injective_of_surjective _ _ _ fun t => ⟨_, Z.pos_real t⟩
  have : FiniteDimensional ℂ (V.comap P) := .of_injective (P.restrict (q := V) fun _ h => h) fun x y h => Subtype.ext (inj (congrArg Subtype.val h))
  obtain ⟨g, m, ne, h⟩ := exists_eigenvector (fun t : ℝ => LinearMap.funLeft ℂ ℂ (· + t))
    (fun s t x => funext fun u => congrArg x (add_right_comm ..)) (V.comap P) ((Submodule.ne_bot_iff _).2 ⟨f, m, ne⟩) fun t g m => by
      refine Submodule.mem_comap.2 (cast (congrArg (· ∈ V) (funext fun ζ => ?_)) (st (Z.real t) _ m))
      simp [P]
  choose a h using h
  replace h (t u) : g (u + t) = a t * g u := congrFun (h t) u
  obtain ⟨u, n⟩ : ∃ u, g u ≠ 0 := Function.ne_iff.1 ne
  have n : g 0 ≠ 0 := fun z => n (by simpa [z] using h u 0)
  have c : Continuous g := by simpa [P, Function.comp_def] using (cont _ m).comp Z.continuous_real
  obtain ⟨α, e⟩ := exists_eq_exp (f := fun t => (g 0)⁻¹ * g t) (by fun_prop) (inv_mul_cancel₀ n) fun s t => by
    rw [h, show g t = a t * g 0 by simpa using h t 0]; field_simp
  exact ⟨α, by simp only [← e]; exact V.smul_mem (g 0)⁻¹ m⟩

theorem exists_exp {φ : Z → ℂ} (m : φ ∈ V) {g : ℝ → ℝ} (c : Continuous g) {a b : ℝ} (ne : ∫ ζ, φ ζ * (Ico a b).indicator g (Z.pos ζ) ≠ 0) :
    ∃ α : ℂ, (fun ζ => Complex.exp (α * Z.pos ζ)) ∈ V := by
  refine exists_exp_of_position V cont st (f := fun t => ∫ ζ, φ ζ * (Ico a b).indicator g (Z.pos ζ - t))
    (Function.ne_iff.2 ⟨0, by simpa using ne⟩) ?_
  have := cont _ m
  convert integral_mem (μ := volume) V (F := fun ζ => (((Ico a b).indicator g (Z.pos ζ) : ℝ) : ℂ) • fun z => φ (z * ζ))
    (fun ζ => V.smul_mem _ (st ζ _ m)) fun z => ?_ using 1
  · funext z
    rw [Function.comp_apply, ← integral_mul_left_eq_self _ z]
    simp [mul_comm]
  · have i : IntegrableOn (fun ζ => (g (Z.pos ζ) : ℂ) * φ (z * ζ)) (Z.pos ⁻¹' Ico a b) :=
      (ContinuousOn.integrableOn_compact (Z.isCompact_preimage_pos isCompact_Icc) (by fun_prop)).mono_set (preimage_mono Ico_subset_Icc_self)
    refine (i.integrable_indicator (Z.measurable_pos measurableSet_Ico)).congr (.of_forall fun ζ => ?_)
    by_cases h : Z.pos ζ ∈ Ico a b <;> simp [h, -mem_Ico]

end GaussianFoundations.SlidingFunctions.Rankin
