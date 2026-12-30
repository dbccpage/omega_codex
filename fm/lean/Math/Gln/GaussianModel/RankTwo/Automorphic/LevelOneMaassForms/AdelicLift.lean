import Gln.GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.ClassNumberOne
import Gln.GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.HaarMeasure

noncomputable section
namespace Automorphic.Example
open NumberField Matrix.GeneralLinearGroup RankTwoForms.Statement
open MeasureTheory hiding integral
open GaussianFoundations.Ideles hiding real level continuous_real
open scoped AdeleRing MatrixGroups UpperHalfPlane
variable {f : ℍ → ℂ} {g u : GL (Fin 2) 𝔸[ℚ]} {x : 𝔸[ℚ]}

def point (u : GL (Fin 2) 𝔸[ℚ]) : ℍ := map real u • .I

def lift (f : ℍ → ℂ) (g : GL (Fin 2) 𝔸[ℚ]) : ℂ := f (point (exists_reduced g).choose_spec.choose)

theorem point_mul (g u) : point (g * u) = map real g • point u := by rw [point, map_mul, mul_smul]; rfl

theorem point_upper (x u) : point (upperRightHom x * u) = real x +ᵥ point u := by
  rw [point_mul, map_upper]; ext
  rw [UpperHalfPlane.coe_smul_of_det_pos (by simp)]; simp [UpperHalfPlane.num, UpperHalfPlane.denom, add_comm]

theorem upper_reduced (h : x ∈ integral ℚ) : upperRightHom x ∈ reduced := reduced_of_det (by simp [mem_whole, h]) (by simp) (by simp)

def atInfinity (t : ℝ) : 𝔸[ℚ] := withArch (algebraMap ℝ _ t) 0

@[simp] theorem real_withArch (t : ℝ) (x) : real (withArch (algebraMap ℝ _ t) x) = t := by simp only [real, RingHom.comp_apply, arch_withArch]; rfl

theorem atInfinity_mem (t) : atInfinity t ∈ integral ℚ := fun v => by rw [atInfinity, ev_withArch]; simp

theorem exists_point (z : ℍ) : ∃ u ∈ reduced, point u = z := by
  obtain ⟨y, a, b⟩ : ∃ y : 𝔸[ℚ]ˣ, real y = z.im ∧ ∀ v, ev v y.1 = 1 :=
    ⟨archIdele (Units.map (algebraMap ℝ _).toMonoidHom (.mk0 _ z.im_ne_zero)), real_withArch .., by simp⟩
  refine ⟨upperRightHom (atInfinity z.re) * diagonalGL y 1, mul_mem (upper_reduced (atInfinity_mem _)) ?_, ?_⟩
  · apply reduced_of_det <;> simp [diagonalGL, mem_whole, mem_integral, a, b, z.im_pos]
  · rw [point_upper, atInfinity, real_withArch, point]; ext
    rw [UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_smul_of_det_pos] <;>
      simp [UpperHalfPlane.num, UpperHalfPlane.denom, Matrix.det_fin_two, diagonalGL, a, z.im_pos, z.re_add_im]

theorem integral_of_inCompletion {𝔫} (h : InCompletion 𝔫 x) : x ∈ integral ℚ := fun v =>
  (h.2 v).elim fun a k => mem_integers.1 (k.2.trans (v.intValuation_le_one a))

variable (modular : ∀ (s : SL(2, ℤ)) z, f (s • z) = f z)
include modular

theorem lift_eq (γ) (h : u ∈ reduced) : lift f (map rat γ * u) = f (point u) := by
  have {δ w} (k : w ∈ reduced ∧ map rat γ * u = map rat δ * w) : f (point w) = f (point u) := by
    obtain rfl : w = map rat (δ⁻¹ * γ) * u := by rw [map_mul, mul_assoc, k.2, map_inv, inv_mul_cancel_left]
    obtain ⟨s, e⟩ := exists_modular ((mul_mem_cancel_right h).1 k.1)
    rw [← e, point_mul, ← modular s (point u), ModularGroup.sl_moeb]
    congr 2; ext; simp
  exact this (exists_reduced _).choose_spec.choose_spec

theorem lift_reduced (h : u ∈ reduced) : lift f u = f (point u) := by simpa using lift_eq modular 1 h

theorem lift_left (γ g) : lift f (map rat γ * g) = lift f g := by
  obtain ⟨δ, u, h, rfl⟩ := exists_reduced g
  rw [← mul_assoc, ← map_mul, lift_eq modular _ h, lift_eq modular _ h]

theorem lift_right (g) (h : u ∈ reduced) (e : point u = .I) : lift f (g * u) = lift f g := by
  obtain ⟨δ, w, k, rfl⟩ := exists_reduced g
  rw [mul_assoc, lift_eq modular _ (mul_mem k h), lift_eq modular _ k, point_mul, e, point]

theorem lift_level (g k : GL (Fin 2) 𝔸[ℚ]) (h : ∀ i j, InCompletion ⊤ ((k.1 - 1) i j) ∧ InCompletion ⊤ ((k⁻¹.1 - 1) i j)) : lift f (g * k) = lift f g := by
  have w {A : Matrix _ _ 𝔸[ℚ]} (h : ∀ i j, InCompletion ⊤ ((A - 1) i j)) : A ∈ whole :=
    sub_add_cancel A 1 ▸ add_mem (mem_whole.2 fun i j => integral_of_inCompletion (h i j)) (one_mem _)
  have e : map real k = map real 1 := ext fun i j => real_congr (sub_eq_zero.1 (h i j).1.1)
  exact lift_right modular g (mem_reduced.2 ⟨w (h · · |>.1), w (h · · |>.2), by rw [← det_map, e]; simp⟩) (by simp [point, e])

theorem continuous_lift (c : Continuous f) : Continuous (lift f) := continuous_iff_continuousAt.2 fun g => by
  obtain ⟨γ, u, h, rfl⟩ := exists_reduced g
  have m := continuous_const_mul (map rat γ)⁻¹
  have p : Continuous point := (continuous_real.generalLinearGroup_map).smul continuous_const
  refine (c.comp (p.comp m)).continuousAt.congr (Filter.eventually_of_mem ((isOpen_reduced.preimage m).mem_nhds (by simpa)) fun g k => ?_)
  simpa using (lift_eq modular γ k).symm

theorem lift_central (z g) : lift f (diagonalGL z z * g) = lift f g := by
  rw [show diagonalGL z z = scalar _ z by ext i j; fin_cases i <;> fin_cases j <;> rfl]
  obtain ⟨w, rfl⟩ := det_surjective (n := Fin 2) z
  obtain ⟨γ, u, h, rfl⟩ := exists_reduced w
  obtain ⟨a, -, p⟩ := mem_reduced.1 h
  rw [map_mul, map_mul, Matrix.GeneralLinearGroup.map_det, ← map_scalar, mul_assoc, lift_left modular, scalar_commute]
  refine lift_right modular g (reduced_of_det ?_ ?_ ?_) (by rw [point, map_scalar, UpperHalfPlane.glScalar_smul]) <;>
    simp [mem_whole, det_mem a, norm_det h, p]

theorem lift_horocycle (c : ∀ z, ∫ t in (0 : ℝ)..1, f (t +ᵥ z) = 0) (g) :
    ∃ r, ∀ x, ∫ t in (0 : ℝ)..1, lift f (upperRightHom (r * atInfinity t + x) * g) = 0 := by
  obtain ⟨γ, z, u, h, rfl⟩ := exists_upper g
  obtain ⟨a, d⟩ : γ 0 0 ≠ 0 ∧ γ 1 1 ≠ 0 := by simpa [Matrix.det_fin_two, z] using γ.det_ne_zero
  have swap (x) : upperRightHom x * map rat γ = map rat γ * upperRightHom (rat (γ 1 1 / γ 0 0) * x) := by
    have : rat (γ 0 0) * rat (γ 1 1 / γ 0 0) = rat (γ 1 1) := by rw [← map_mul, mul_div_cancel₀ _ a]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, z, ← mul_assoc, this, add_comm, mul_comm x, -Matrix.cons_mul]
  refine ⟨rat (γ 0 0 / γ 1 1), fun x => ?_⟩
  obtain ⟨b, m⟩ := exists_add_integral (rat (γ 1 1 / γ 0 0) * x)
  refine (intervalIntegral.integral_congr fun t _ => ?_).trans (c (point (upperRightHom (rat (γ 1 1 / γ 0 0) * x + rat b) * u)))
  have := lift_eq modular (γ * upperRightHom (-b)) (mul_mem (upper_reduced (atInfinity_mem t)) (mul_mem (upper_reduced (x := _ + rat b) m) h))
  rw [point_upper, show real (atInfinity t) = t from real_withArch ..] at this
  refine .trans (congrArg _ ?_) this
  rw [← mul_assoc, swap, mul_add, ← mul_assoc (rat _), ← map_mul, div_mul_div_cancel₀ a, div_self d, map_one, one_mul, map_mul, map_upper]
  simp only [mul_assoc, ← mul_assoc (upperRightHom _), ← AddChar.map_add_eq_mul]
  congr 3; rw [map_neg]; abel

theorem lift_cuspidal (k : Continuous f) (c : ∀ z, ∫ t in (0 : ℝ)..1, f (t +ᵥ z) = 0) [MeasurableSpace (Solenoid ℚ)] [BorelSpace (Solenoid ℚ)]
    (μ : Measure (Solenoid ℚ)) [μ.IsAddHaarMeasure] (g) : ∫ x, lift f (upperRightHom x.out * g) ∂μ = 0 := by
  obtain ⟨r, z⟩ := lift_horocycle modular c g
  have k := continuous_out (lift_left modular) (continuous_lift modular k) g
  set Φ := fun x : Solenoid ℚ => lift f (upperRightHom x.out * g)
  let s (t : ℝ) : Solenoid ℚ := ↑(r * atInfinity t)
  have : Continuous s := QuotientAddGroup.continuous_mk.comp (continuous_const.mul (continuous_withArch (continuous_algebraMap ..) continuous_const))
  have := integral_integral_swap (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) (ν := μ.restrict .univ) (f := fun t x => Φ (s t + x)) (by
    rw [Measure.prod_restrict]; exact (k.comp (this.fst'.add continuous_snd)).continuousOn.integrableOn_compact' (isCompact_Icc.prod isCompact_univ) (measurableSet_Icc.prod .univ))
  have z (x) : ∫ t in Set.Icc (0 : ℝ) 1, Φ (s t + x) = 0 := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [← z x, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    exact congrArg _ (funext fun t => apply_out (lift_left modular) (r * atInfinity t + x) g)
  simpa [z, integral_add_left_eq_self] using this

end Automorphic.Example
