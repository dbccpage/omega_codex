import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false

noncomputable section

open MeasureTheory Function

namespace MainClauses.ArithmeticGeometry.Name

namespace Fill

theorem factor {A B C : Type} [Group A] [TopologicalSpace A] [CompactSpace A] [Group B] [TopologicalSpace B] [T2Space B] [Group C] [TopologicalSpace C]
    (p : A →ₜ* B) (q : A →ₜ* C) (h : Bijective p) : ∃ π : B →ₜ* C, ∀ a, π (p a) = q a :=
  let e := MulEquiv.ofBijective p.toMonoidHom h
  ⟨⟨q.toMonoidHom.comp e.symm.toMonoidHom, q.continuous.comp (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) p.continuous).symm.continuous⟩,
    fun a => congrArg q (e.symm_apply_apply a)⟩

variable {C K : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C] [MeasurableSpace C] [BorelSpace C]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  (ν : Measure C) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

omit [T2Space K] [SecondCountableTopology K] in
theorem right : μ.IsMulRightInvariant := ⟨fun g =>
  have : IsProbabilityMeasure (μ.map (· * g)) := ⟨by rw [Measure.map_apply (measurable_mul_const g) .univ, Set.preimage_univ, measure_univ]⟩
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

theorem cont {X Y : Type} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X] [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] {f : X → Y → ℝ} (h : Continuous f.uncurry) : Continuous fun x => ∫ y, f x y ∂μ := by
  simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous (μ := μ) h isCompact_univ

omit [IsProbabilityMeasure μ] in
theorem square (f : C →ₜ* K) {w : K → ℝ} (h : Continuous w) : ∫ c, ∫ y, w (f c * y) * w y ∂μ ∂ν = ∫ y, (∫ c, w (f c * y) ∂ν) ^ 2 ∂μ := by
  have := right ν
  have hf := f.continuous
  have a : Continuous fun p : C × K => w (f p.1 * p.2) := h.comp ((hf.comp continuous_fst).mul continuous_snd)
  obtain ⟨P, e⟩ : ∃ P : K → ℝ, ∀ y, P y = ∫ c, w (f c * y) ∂ν := ⟨_, fun _ => rfl⟩
  have hP : Continuous P := (funext e).symm ▸ cont ν (f := fun y c => w (f c * y)) (a.comp continuous_swap)
  have inv (c y) : P (f c * y) = P y := by
    rw [e, e, ← integral_mul_right_eq_self (fun c' => w (f c' * y)) c]
    simp only [map_mul, mul_assoc]
  have swap {u : K → ℝ} (hu : Continuous u) : ∫ c, ∫ y, w (f c * y) * u y ∂μ ∂ν = ∫ y, P y * u y ∂μ := by
    rw [integral_integral_swap_of_hasCompactSupport (f := fun c y => w (f c * y) * u y) (a.mul (hu.comp continuous_snd)) (.of_compactSpace _)]
    simp only [integral_mul_const, e]
  have left (c) : ∫ y, w (f c * y) * P y ∂μ = ∫ y, P y * w y ∂μ := by
    rw [← integral_mul_left_eq_self (fun y => P y * w y) (f c)]
    simp only [inv, mul_comm]
  simp only [← e, sq]
  rw [swap h, ← swap hP]
  simp only [left, integral_const, probReal_univ, one_smul]

theorem onto (f : C →ₜ* K) (h : ∀ q : K → ℝ, Continuous q → (∀ a k, q (a * k * a⁻¹) = q k) → ∫ c, q (f c) ∂ν = ∫ k, q k ∂μ) : Surjective f := by
  have := right μ
  have hf := f.continuous
  have key {w : K → ℝ} (hw : Continuous w) (zero : ∫ k, w k ∂μ = 0) (y₀ : K) : ∫ c, w (f c * y₀) ∂ν = 0 := by
    have c₁ : Continuous fun p : K × K => ∫ y, w (p.2 * (p.1 * y)) * w (p.2 * y) ∂μ :=
      cont μ (f := fun (p : K × K) y => w (p.2 * (p.1 * y)) * w (p.2 * y)) ((hw.comp (by fun_prop)).mul (hw.comp (by fun_prop)))
    have e := h (fun k => ∫ g, ∫ y, w (g * (k * y)) * w (g * y) ∂μ ∂μ) (cont μ (f := fun k g => ∫ y, w (g * (k * y)) * w (g * y) ∂μ) c₁) fun a k => by
      rw [← integral_mul_right_eq_self (fun g => ∫ y, w (g * (k * y)) * w (g * y) ∂μ) a]
      refine congrArg (integral μ) (funext fun g => ?_)
      rw [← integral_mul_left_eq_self (fun y => w (g * a * (k * y)) * w (g * a * y)) a⁻¹]
      simp only [mul_assoc, mul_inv_cancel_left]
    rw [integral_integral_swap_of_hasCompactSupport (f := fun c g => ∫ y, w (g * (f c * y)) * w (g * y) ∂μ) (c₁.comp (hf.prodMap continuous_id)) (.of_compactSpace _),
      integral_integral_swap_of_hasCompactSupport (f := fun k g => ∫ y, w (g * (k * y)) * w (g * y) ∂μ) c₁ (.of_compactSpace _)] at e
    have s (g : K) := square ν μ f (w := fun y => w (g * y)) (hw.comp (by fun_prop))
    have s' (g : K) : ∫ k, ∫ y, w (g * (k * y)) * w (g * y) ∂μ ∂μ = 0 := by
      refine (square μ μ (.id K) (w := fun y => w (g * y)) (hw.comp (by fun_prop))).trans ?_
      have z (y : K) : ∫ k, w (g * (ContinuousMonoidHom.id K k * y)) ∂μ = 0 :=
        (integral_mul_right_eq_self (fun k => w (g * k)) y).trans ((integral_mul_left_eq_self w g).trans zero)
      simp only [z, sq, mul_zero, integral_zero]
    simp only [s, s', integral_zero] at e
    have c₂ : Continuous fun p : K × K => (∫ c, w (p.1 * (f c * p.2)) ∂ν) ^ 2 :=
      (cont ν (f := fun (p : K × K) c => w (p.1 * (f c * p.2))) (hw.comp (continuous_fst.fst.mul ((hf.comp continuous_snd).mul continuous_fst.snd)))).pow 2
    by_contra ne
    have p₁ : 0 < ∫ y, (∫ c, w (1 * (f c * y)) ∂ν) ^ 2 ∂μ := (c₂.comp (Continuous.prodMk_right 1)).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := y₀) (.of_compactSpace _)
      (fun _ => sq_nonneg _) (pow_ne_zero 2 (by simpa only [one_mul] using ne))
    exact ((cont μ (f := fun g y => (∫ c, w (g * (f c * y)) ∂ν) ^ 2) c₂).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (x := 1) (.of_compactSpace _)
      (fun _ => integral_nonneg fun _ => sq_nonneg _) p₁.ne').ne' e
  intro y
  by_contra no
  obtain ⟨φ, zero, one, -⟩ := exists_continuous_zero_one_of_isClosed (isCompact_range hf).isClosed (isCompact_range (hf.mul (continuous_const (y := y)))).isClosed
    (Set.disjoint_left.2 fun _ ⟨a, e⟩ ⟨b, e'⟩ => no ⟨b⁻¹ * a, by
      rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul]
      exact e.trans e'.symm⟩)
  have k := key (w := fun x => φ x - ∫ k, φ k ∂μ) (φ.continuous.sub continuous_const) (by
    rw [integral_sub (φ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _), integral_const, probReal_univ, one_smul, sub_self])
  have z (c) : φ (f c * 1) = 0 := zero ⟨c, (mul_one _).symm⟩
  have o (c) : φ (f c * y) = 1 := one ⟨c, rfl⟩
  have k₀ := k 1
  have k₁ := k y
  simp only [z, o, integral_const, probReal_univ, one_smul] at k₀ k₁
  linarith

theorem onto' (f : C →ₜ* K) (h : ∀ q : K → ℂ, Continuous q → Continuous (fun c => q (f c)) → (∀ a k, q (a * k * a⁻¹) = q k) → ∫ c, q (f c) ∂ν = ∫ k, q k ∂μ) : Surjective f :=
  onto ν μ f fun q c cl => by
    have := h (fun k => q k) (Complex.continuous_ofReal.comp c) (Complex.continuous_ofReal.comp (c.comp f.continuous)) fun a k => congrArg _ (cl a k)
    rwa [integral_complex_ofReal, integral_complex_ofReal, Complex.ofReal_inj] at this

end Fill

end MainClauses.ArithmeticGeometry.Name
