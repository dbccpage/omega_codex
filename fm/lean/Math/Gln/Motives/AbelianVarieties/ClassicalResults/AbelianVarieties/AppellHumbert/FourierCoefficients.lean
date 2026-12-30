import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.AnalyticStatements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open Complex MeasureTheory
open scoped Real

namespace Fourier

def e (x : ℂ) : ℂ := exp (2 * π * I * x)

lemma e_add (x y : ℂ) : e (x + y) = e x * e y := by simp [e, mul_add, exp_add]

lemma e_ne (x : ℂ) : e x ≠ 0 := exp_ne_zero _

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_int (n : ℤ) : e n = 1 := by
  rw [e, mul_comm]; exact exp_int_mul_two_pi_mul_I n

@[fun_prop] lemma e_diff : Differentiable ℂ e := by
  show Differentiable ℂ fun x : ℂ => exp (2 * π * I * x)
  fun_prop

@[fun_prop] lemma e_cont : Continuous e := e_diff.continuous

lemma period_integral (φ : ℂ → ℂ) (hφ : Differentiable ℂ φ) (hp : ∀ u, φ (u + 1) = φ u) (w : ℂ) :
    ∫ t in (0 : ℝ)..1, φ (w + t) = ∫ t in (0 : ℝ)..1, φ (0 + t) := by
  obtain ⟨F, hF⟩ := hφ.isExactOn_univ
  have hF : ∀ z, HasDerivAt F (φ z) z := fun z => hF z trivial
  have hc := hφ.continuous
  have h1 : ∀ w : ℂ, ∫ t in (0 : ℝ)..1, φ (w + t) = F (w + 1) - F w := by
    intro w
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (f := fun t : ℝ => F (w + t))
      (f' := fun t : ℝ => φ (w + t)) (fun t _ => ((hF (w + t)).comp_const_add w t).comp_ofReal)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    simpa using this
  have h2 : ∀ z, HasDerivAt (fun z => F (z + 1) - F z) 0 z := by
    intro z
    have := ((hF (z + 1)).comp_add_const z 1).fun_sub (hF z)
    rwa [hp, sub_self] at this
  rw [h1, h1]
  exact is_const_of_deriv_eq_zero (fun z => (h2 z).differentiableAt) (fun z => (h2 z).deriv) w 0

lemma unique_one (φ : ℝ → ℂ) (hφ : Continuous φ) (h : ∀ n : ℤ, ∫ t in (0 : ℝ)..1, φ t * e (-(n * t)) = 0) :
    φ 0 = 0 := by
  have hL : MemLp φ 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [memLp_two_iff_integrable_sq_norm hφ.aestronglyMeasurable]
    exact (Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous fun t => ‖φ t‖ ^ 2) 0 1).1
  have h1 := tsum_sq_fourierCoeffOn (zero_lt_one' ℝ) hL
  have h2 : ∀ n, fourierCoeffOn (zero_lt_one' ℝ) φ n = 0 := by
    intro n
    rw [fourierCoeffOn_eq_integral]
    have : (fun x : ℝ => _root_.fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) • φ x) = fun t : ℝ => φ t * e (-(n * t)) := by
      funext x
      rw [fourier_coe_apply, smul_eq_mul, mul_comm, e]
      congr 2
      push_cast
      ring
    rw [this, h, smul_zero]
  by_contra h0
  have h3 := intervalIntegral.integral_pos (f := fun t => ‖φ t‖ ^ 2) (zero_lt_one' ℝ) (by fun_prop)
    (fun _ _ => by positivity) ⟨0, by simp, by positivity⟩
  simp [h2] at h1
  exact h3.ne h1

variable {g : ℕ}

@[fun_prop] lemma cont_cons {X : Type} [TopologicalSpace X] {a : X → ℂ} {b : X → Fin g → ℂ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x => Matrix.vecCons (a x) (b x) := ha.matrixVecCons hb

@[fun_prop] lemma cont_single {X : Type} [TopologicalSpace X] {a : X → ℂ} (k : Fin g) (ha : Continuous a) :
    Continuous fun x => (Pi.single k (a x) : Fin g → ℂ) := (continuous_single (A := fun _ => ℂ) k).comp ha

def slice (n : ℤ) : C(Fin (g + 1) → ℂ, ℂ) →ₗ[ℂ] C(Fin g → ℂ, ℂ) where
  toFun f := ⟨fun y => ∫ t in (0 : ℝ)..1, f (Matrix.vecCons (t : ℂ) y) * e (-(n * t)),
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by
      show Continuous fun p : (Fin g → ℂ) × ℝ => f (Matrix.vecCons (p.2 : ℂ) p.1) * e (-(n * p.2))
      fun_prop) _ _⟩
  map_add' f h := by
    ext y
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, add_mul]
    exact intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  map_smul' a f := by
    ext y
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
    exact intervalIntegral.integral_const_mul _ _

lemma slice_apply (n : ℤ) (f : C(Fin (g + 1) → ℂ, ℂ)) (y : Fin g → ℂ) :
    slice n f y = ∫ t in (0 : ℝ)..1, f (Matrix.vecCons (t : ℂ) y) * e (-(n * t)) := rfl

def coef : (g : ℕ) → (Fin g → ℤ) → C(Fin g → ℂ, ℂ) →ₗ[ℂ] ℂ
  | 0, _ => { toFun f := f 0, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  | g + 1, n => coef g (fun i => n i.succ) ∘ₗ slice (n 0)

def Shifts (f : (Fin g → ℂ) → ℂ) : Prop := ∀ (k : Fin g) (n : ℤ) (z : Fin g → ℂ) (w : ℂ),
  ∫ t in (0 : ℝ)..1, f (z + Pi.single k (w + t)) * e (-(n * t)) =
    e (n * w) * ∫ t in (0 : ℝ)..1, f (z + Pi.single k ((0 : ℂ) + t)) * e (-(n * t))

lemma shifts_of_diff (f : (Fin g → ℂ) → ℂ) (hf : Differentiable ℂ f) (hp : ∀ j z, f (z + Pi.single j 1) = f z) :
    Shifts f := by
  intro k n z w
  have hs : Differentiable ℂ fun u : ℂ => (Pi.single k u : Fin g → ℂ) :=
    (ContinuousLinearMap.single ℂ (fun _ : Fin g => ℂ) k).differentiable
  have := period_integral (fun u => f (z + Pi.single k u) * e (-(n * u)))
    ((hf.comp (hs.const_add z)).mul (by fun_prop)) (fun u => by
      have : -((n : ℂ) * (u + 1)) = -(n * u) + ((-n : ℤ) : ℂ) := by push_cast; ring
      simp only [this, e_add, e_int, mul_one, Pi.single_add, ← add_assoc, hp]) w
  simp only [zero_add] at this ⊢
  rw [← this, ← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  have : -((n : ℂ) * t) = n * w + -(n * (w + t)) := by ring
  rw [this, e_add]
  ring

lemma cons_single_succ (s u : ℂ) (z : Fin g → ℂ) (k : Fin g) :
    Matrix.vecCons s (z + Pi.single k u) = Matrix.vecCons s z + Pi.single k.succ u := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [(Fin.succ_ne_zero k).symm]
  · simp [Pi.single_apply]

lemma cons_single_zero (u : ℂ) (z : Fin g → ℂ) :
    Matrix.vecCons 0 z + Pi.single 0 u = Matrix.vecCons u z := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

lemma swap_cont (F : ℝ × ℝ → ℂ) (hF : Continuous F) :
    ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, F (t, s) = ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, F (t, s) :=
  intervalIntegral_intervalIntegral_swap (F := fun t s => F (t, s))
    (IntegrableOn.mono_set (f := F) (t := Set.uIcc (0 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) 1)
      (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

lemma shifts_slice (f : C(Fin (g + 1) → ℂ, ℂ)) (hf : Shifts f) (m : ℤ) : Shifts (slice m f) := by
  intro k n z w
  have key : ∀ w : ℂ, ∫ t in (0 : ℝ)..1, slice m f (z + Pi.single k (w + t)) * e (-(n * t)) =
      ∫ s in (0 : ℝ)..1, (∫ t in (0 : ℝ)..1, f (Matrix.vecCons (s : ℂ) z + Pi.single k.succ (w + t)) * e (-(n * t))) *
        e (-(m * s)) := by
    intro w
    have hc : Continuous fun p : ℝ × ℝ =>
        f (Matrix.vecCons (p.2 : ℂ) (z + Pi.single k (w + p.1))) * e (-(m * p.2)) * e (-(n * p.1)) := by fun_prop
    refine Eq.trans ?_ ((swap_cont _ hc).trans ?_)
    · congr 1
      funext t
      rw [slice_apply, ← intervalIntegral.integral_mul_const]
    · congr 1
      funext s
      rw [← intervalIntegral.integral_mul_const]
      congr 1
      funext t
      rw [← cons_single_succ]
      exact mul_right_comm _ _ _
  rw [key, key, ← intervalIntegral.integral_const_mul]
  congr 1
  funext s
  rw [hf k.succ n _ w, mul_assoc]

lemma shift_zero (f : C(Fin (g + 1) → ℂ, ℂ)) (hf : Shifts f) (n : ℤ) (w : ℂ) (y : Fin g → ℂ) :
    ∫ t in (0 : ℝ)..1, f (Matrix.vecCons (w + t) y) * e (-(n * t)) = e (n * w) * slice n f y := by
  have := hf 0 n (Matrix.vecCons 0 y) w
  simpa only [cons_single_zero, zero_add, slice_apply] using this

lemma coef_shift : ∀ (g : ℕ) (n : Fin g → ℤ) (f h : C(Fin g → ℂ, ℂ)) (y : Fin g → ℂ) (a : ℂ), Shifts f →
    (∀ z, h z = a * f (z + y)) → coef g n h = a * e (∑ i, n i * y i) * coef g n f
  | 0, n, f, h, y, a, _, H => by
    show h 0 = _ * f 0
    rw [H, Subsingleton.elim (0 + y) 0]
    simp [e_zero]
  | g + 1, n, f, h, y, a, hf, H => by
    show coef g _ (slice (n 0) h) = _ * coef g _ (slice (n 0) f)
    rw [coef_shift g _ (slice (n 0) f) (slice (n 0) h) (fun i => y i.succ) (a * e (n 0 * y 0)) (shifts_slice f hf _),
      Fin.sum_univ_succ, e_add, mul_assoc a]
    intro z
    rw [mul_assoc, ← shift_zero f hf, slice_apply, ← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    rw [H, mul_assoc]
    congr 3
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [add_comm]

lemma coef_mul : ∀ (g : ℕ) (n k : Fin g → ℤ) (f h : C(Fin g → ℂ, ℂ)) (a : ℂ),
    (∀ z, h z = a * e (-∑ i, k i * z i) * f z) → coef g n h = a * coef g (n + k) f
  | 0, n, k, f, h, a, H => by
    show h 0 = _ * f 0
    rw [H]
    simp [e_zero]
  | g + 1, n, k, f, h, a, H => by
    refine coef_mul g (fun i => n i.succ) (fun i => k i.succ) (slice (n 0 + k 0) f) (slice (n 0) h) a fun z => ?_
    rw [slice_apply, slice_apply, ← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    rw [H, Fin.sum_univ_succ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Int.cast_add, add_mul, neg_add, e_add]
    ring

lemma coef_unique : ∀ (g : ℕ) (f : C(Fin g → ℂ, ℂ)), Shifts f → (∀ n, coef g n f = 0) → f = 0
  | 0, f, _, H => by
    ext z
    rw [Subsingleton.elim z 0]
    exact H 0
  | g + 1, f, hf, H => by
    have h1 : ∀ n, slice n f = 0 := fun n =>
      coef_unique g _ (shifts_slice f hf n) fun m => H (Matrix.vecCons n m)
    ext z
    have := unique_one (fun t => f (Matrix.vecCons (z 0 + t) (Matrix.vecTail z))) (by fun_prop) fun n => by
      rw [shift_zero f hf, h1]; simp
    simp only [ofReal_zero, add_zero] at this
    rw [← Matrix.cons_head_tail z]
    exact this

lemma residues (d : ℕ) (hd : 0 < d) (P : (Fin g → ℤ) → Prop) (hP : ∀ j n, P n ↔ P (n + Pi.single j (d : ℤ)))
    (h0 : ∀ r : Fin g → Fin d, P fun i => (r i : ℕ)) (n : Fin g → ℤ) : P n := by
  let S : AddSubgroup (Fin g → ℤ) :=
    { carrier := {q | ∀ n, P n ↔ P (n + q)}
      zero_mem' := fun n => by simp
      add_mem' := fun {a b} ha hb n => by rw [← add_assoc]; exact (ha n).trans (hb _)
      neg_mem' := fun {a} ha n => by have := ha (n + -a); rw [neg_add_cancel_right] at this; exact this.symm }
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have hq : ∑ j, (n j / d) • (Pi.single j (d : ℤ) : Fin g → ℤ) ∈ S :=
    S.sum_mem fun j _ => S.zsmul_mem (hP j) _
  have h1 := fun i => Int.emod_nonneg (n i) hd'.ne'
  have h2 := fun i => Int.emod_lt_of_pos (n i) hd'
  have := (hq _).1 (h0 fun i => ⟨(n i % d).toNat, by have := h1 i; have := h2 i; omega⟩)
  convert this
  funext i
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Int.toNat_of_nonneg (h1 i)]
  exact (Int.emod_add_ediv_mul _ _).symm

lemma theta_zero (d : ℕ) (hd : 0 < d) (τ : Fin g → Fin g → ℂ) (c : Fin g → ℂ) (hc : ∀ j, c j ≠ 0) (f : C(Fin g → ℂ, ℂ))
    (hf : Differentiable ℂ f) (hp : ∀ j z, f (z + Pi.single j 1) = f z)
    (hτ : ∀ j z, f (z + τ j) = c j * exp (-(2 * π * I * d * z j)) * f z)
    (h0 : ∀ r : Fin g → Fin d, coef g (fun i => (r i : ℕ)) f = 0) : f = 0 := by
  have hs := shifts_of_diff f hf hp
  refine coef_unique g f hs (residues d hd (fun n => coef g n f = 0) (fun j n => ?_) h0)
  let h : C(Fin g → ℂ, ℂ) := ⟨fun z => f (z + τ j), by fun_prop⟩
  have h1 := coef_shift g n f h (τ j) 1 hs fun z => (one_mul _).symm
  have h2 := coef_mul g n (Pi.single j d) f h (c j) fun z => by
    refine (hτ j z).trans ?_
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp), e]
    congr 3
    simp only [Pi.single_eq_same, Int.cast_natCast]
    ring
  rw [h1, one_mul] at h2
  constructor
  · intro H
    rw [H, mul_zero] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (hc j)
  · intro H
    rw [H, mul_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left (e_ne _)

end Fourier

theorem fourier : StFourier := by
  intro g d m τ c f hd hc hf hp hτ hli
  let F : Fin m → C(Fin g → ℂ, ℂ) := fun i => ⟨f i, (hf i).continuous⟩
  have : LinearIndependent ℂ fun (i : Fin m) (r : Fin g → Fin d) => Fourier.coef g (fun i => (r i : ℕ)) (F i) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro a ha
    have hG : ⇑(∑ i, a i • F i) = fun z => ∑ i, a i * f i z := by
      funext z
      simp [F]
    have h0 := Fourier.theta_zero d hd τ c hc (∑ i, a i • F i)
      (by rw [hG]; exact Differentiable.fun_sum fun i _ => (hf i).const_mul _)
      (fun j z => by simp only [hG, hp])
      (fun j z => by
        simp only [hG, hτ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring)
      (fun r => by simpa [Finset.sum_apply] using congrFun ha r)
    refine hli a ?_
    rw [h0] at hG
    funext z
    simpa [Finset.sum_apply] using (congrFun hG z).symm
  simpa using this.fintype_card_le_finrank

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
