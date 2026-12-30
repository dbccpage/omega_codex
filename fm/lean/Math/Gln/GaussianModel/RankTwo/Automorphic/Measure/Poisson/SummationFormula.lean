import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.RapidDecay

noncomputable section
namespace Automorphic.Tate
open NumberField GaussianFoundations.Ideles ComplexConjugate Matrix
open MeasureTheory hiding integral
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι]

section
variable {Φ Ψ : (ι → Adele F) → ℂ}

theorem continuous_transform (i : Integrable Φ) : Continuous (transform Φ) :=
  continuous_of_dominated (fun _ => i.1.mul (Continuous.aestronglyMeasurable (by fun_prop))) (by simp) i.norm (.of_forall fun _ => by fun_prop)

theorem transform_zero (Φ : (ι → Adele F) → ℂ) : transform Φ 0 = ∫ y, Φ y := by simp [transform]

theorem transform_translate (Φ : (ι → Adele F) → ℂ) (z ξ) : transform (fun y => Φ (y + z)) ξ = transform Φ ξ * psi (z ⬝ᵥ ξ) := by
  rw [transform, ← integral_sub_right_eq_self _ z, transform, ← integral_mul_const]
  simp [mul_assoc, ← coe_psi_add, dotProduct_comm z, neg_add_eq_sub]

theorem transform_modulate (Φ : (ι → Adele F) → ℂ) (η ξ) : transform (fun y => Φ y * psi (η ⬝ᵥ y)) ξ = transform Φ (ξ + -η) := by
  simp [transform, mul_assoc, ← coe_psi_add]

theorem transform_const_mul (Φ : (ι → Adele F) → ℂ) (c ξ) : transform (fun y => c * Φ y) ξ = c * transform Φ ξ := by
  simp only [transform, mul_assoc, integral_const_mul]

theorem transform_conj (Φ : (ι → Adele F) → ℂ) (ξ) : transform (fun y => conj (Φ y)) ξ = conj (transform Φ (-ξ)) := by
  simp [transform, ← integral_conj, conj_psi]

theorem Rapid.rapid_mul_additive_character (r : Rapid Φ) (ξ) : Rapid fun y => Φ y * psi (-(ξ ⬝ᵥ y)) := by simpa using r.modulate (-ξ)

theorem Rapid.transform_add (r : Rapid Φ) (s : Rapid Ψ) (ξ) : transform (fun y => Φ y + Ψ y) ξ = transform Φ ξ + transform Ψ ξ := by
  simp only [transform, add_mul, integral_add (r.rapid_mul_additive_character ξ).integrable (s.rapid_mul_additive_character ξ).integrable]

namespace Bruhat

theorem of_eq (r : Rapid Φ) (s : Rapid Ψ) (e : ∀ ξ, transform Φ ξ = Ψ ξ) : Bruhat Φ := ⟨r, funext e ▸ s⟩

theorem zero : Bruhat (0 : (ι → Adele F) → ℂ) := of_eq .zero .zero (by simp [transform])
theorem add (b : Bruhat Φ) (c : Bruhat Ψ) : Bruhat fun y => Φ y + Ψ y := of_eq (b.1.add c.1) (b.2.add c.2) (b.1.transform_add c.1)
theorem const_mul (b : Bruhat Φ) (c : ℂ) : Bruhat fun y => c * Φ y := of_eq (b.1.const_mul c) (b.2.const_mul c) (transform_const_mul Φ c)
theorem conjugate (b : Bruhat Φ) : Bruhat fun y => conj (Φ y) := of_eq b.1.conjugate b.2.reflect.conjugate (transform_conj Φ)
theorem translate (b : Bruhat Φ) (z) : Bruhat fun y => Φ (y + z) := of_eq (b.1.translate z) (b.2.modulate z) (transform_translate Φ z)
theorem modulate (b : Bruhat Φ) (ξ) : Bruhat fun y => Φ y * psi (ξ ⬝ᵥ y) := of_eq (b.1.modulate ξ) (b.2.translate (-ξ)) (transform_modulate Φ ξ)

theorem sum_rat (b : Bruhat Φ) : ∑' v, Φ (rat v) = ∑' v, transform Φ (rat v) := by
  have : modes (fun z => ∑' v, Φ (rat v + z)) = fun w => transform Φ (rat w) := funext fun w => by
    rw [transform, ← (b.1.rapid_mul_additive_character _).integral_sum]
    simp [modes, AddChar.map_neg_eq_inv, coe_psi_add, tsum_mul_right]
  simpa [this] using (b.1.onTorus.hasSum (this ▸ b.2.summable) 0).tsum_eq.symm

theorem poisson (b : Bruhat Φ) : ∑' v : ι → F, Φ (algebraMap F _ ∘ v) = ∑' v : ι → F, transform Φ (algebraMap F _ ∘ v) := b.sum_rat

theorem integral_transform (b : Bruhat Φ) : ∫ ξ, transform Φ ξ = Φ 0 := by
  have := countable F
  have e (z) := (b.modulate (-z)).sum_rat
  have o := integral_cell_psi (0 : ι → F)
  simp only [transform_modulate, neg_neg] at e
  simp only [map_zero, zero_dotProduct, AddChar.map_zero_eq_one, Circle.coe_one, one_mul, eq_comm (a := (0 : ι → F))] at o
  simp only [← b.2.integral_sum, ← e, neg_dotProduct]
  rw [← integral_tsum_of_summable_integral_norm (fun _ => integrable_cell (by fun_prop)) (by simpa using b.1.summable.norm)]
  simp [integral_const_mul, dotProduct_comm _ (rat _), o]

theorem inversion (b : Bruhat Φ) (y) : transform (transform Φ) y = Φ (-y) := by
  rw [transform]; simpa [transform_translate] using (b.translate (-y)).integral_transform

theorem fourier (b : Bruhat Φ) : Bruhat (transform Φ) := of_eq b.2 b.1.reflect b.inversion

end Bruhat
end

variable {Φ Ψ : Adele F → ℂ}

theorem transform_prod (Φ : ι → Adele F → ℂ) (ξ) : transform (fun y => ∏ i, Φ i (y i)) ξ = ∏ i, transform₁ (Φ i) (ξ i) := by
  simp only [transform, ← neg_dotProduct, coe_psi_dot, ← Finset.prod_mul_distrib, Pi.neg_apply, neg_mul]
  exact integral_fintype_prod_volume_eq_prod fun i x => Φ i x * psi (-(ξ i * x))

theorem transform_unit (Φ : Adele F → ℂ) : transform (fun y => Φ (y ())) = fun ξ => transform₁ Φ (ξ ()) :=
  funext fun ξ => by simpa using transform_prod (fun _ => Φ) ξ

theorem transform₁_translate (Φ : Adele F → ℂ) (z ξ) : transform₁ (fun x => Φ (x + z)) ξ = transform₁ Φ ξ * psi (z * ξ) := by
  simpa [transform_unit, transform_unit fun x => Φ (x + z), dotProduct] using transform_translate (fun y => Φ (y ())) (fun _ => z) fun _ => ξ

theorem transform₁_modulate (Φ : Adele F → ℂ) (η ξ) : transform₁ (fun x => Φ x * psi (η * x)) ξ = transform₁ Φ (ξ - η) := by
  simp only [transform₁, mul_assoc, ← coe_psi_add, sub_mul, neg_sub, ← sub_eq_add_neg]

theorem transform₁_dilate (Φ : Adele F → ℂ) (t : Idele F) (ξ) :
    transform₁ (fun x => Φ (t.1 * x)) ξ = (inorm t : ℂ)⁻¹ * transform₁ Φ (t⁻¹.1 * ξ) := by
  rw [← Complex.ofReal_inv, ← Complex.real_smul, transform₁, transform₁, ← integral_idele_mul]
  congr 1 with x; rw [mul_mul_mul_comm, t.inv_mul, one_mul]

theorem Rapid.prod {Φ : ι → Adele F → ℂ} (r : ∀ i, Rapid fun y => Φ i (y ())) : Rapid fun y => ∏ i, Φ i (y i) := by
  choose N n h using fun i => (r i).majorant
  refine .of_envelope (N := ∏ i, N i) (continuous_finsetProd _ fun i _ => (r i).1.comp (f := fun (y : ι → Adele F) _ => y i) (continuous_pi fun _ => continuous_apply i))
    (Finset.prod_ne_zero_iff.2 fun i _ => n i) fun k => ?_
  choose C p l using (h · k)
  refine ⟨∏ i, C i, Finset.prod_nonneg fun i _ => p i, fun y => ?_⟩
  rw [norm_prod, ← Finset.prod_mul_distrib]
  gcongr with i
  refine (l i fun _ => y i).trans (mul_le_mul_of_nonneg_left ?_ (p i))
  rw [Fintype.prod_unique, envelope]; split_ifs with m
  exacts [(ite_eq_left (integral_of_dvd m (Finset.dvd_prod_of_mem N (Finset.mem_univ i)))).ge, envelope_nonneg]

namespace Bruhat₁

theorem continuous (b : Bruhat₁ Φ) : Continuous Φ := b.1.1.comp (continuous_pi fun _ => continuous_id)
theorem integrable (b : Bruhat₁ Φ) : Integrable Φ :=
  ((volume_preserving_funUnique Unit _).integrable_comp b.continuous.aestronglyMeasurable).1 b.1.integrable
theorem summable (b : Bruhat₁ Φ) : Summable fun a : F => Φ (algebraMap F _ a) := (Equiv.funUnique Unit F).summable_iff.1 b.1.summable
theorem add (b : Bruhat₁ Φ) (c : Bruhat₁ Ψ) : Bruhat₁ fun x => Φ x + Ψ x := Bruhat.add b c
theorem const_mul (b : Bruhat₁ Φ) (c : ℂ) : Bruhat₁ fun x => c * Φ x := Bruhat.const_mul b c
theorem conjugate (b : Bruhat₁ Φ) : Bruhat₁ fun x => conj (Φ x) := Bruhat.conjugate b
theorem translate (b : Bruhat₁ Φ) (z) : Bruhat₁ fun x => Φ (x + z) := Bruhat.translate b fun _ => z
theorem modulate (b : Bruhat₁ Φ) (ξ) : Bruhat₁ fun x => Φ x * psi (ξ * x) := by simpa [dotProduct, Bruhat₁] using Bruhat.modulate b fun _ => ξ
theorem fourier (b : Bruhat₁ Φ) : Bruhat₁ (transform₁ Φ) := by simpa only [transform_unit, Bruhat₁] using Bruhat.fourier b

theorem dilate (b : Bruhat₁ Φ) (t : Idele F) : Bruhat₁ fun x => Φ (t.1 * x) :=
  .of_eq (b.1.dilate t) ((b.fourier.1.dilate t⁻¹).const_mul (inorm t)⁻¹) fun ξ => (congrFun (transform_unit _) ξ).trans (transform₁_dilate Φ t _)

theorem inversion (b : Bruhat₁ Φ) (x) : transform₁ (transform₁ Φ) x = Φ (-x) := by simpa [transform_unit] using Bruhat.inversion b fun _ => x

theorem poisson (b : Bruhat₁ Φ) : ∑' a : F, Φ (algebraMap F _ a) = ∑' a : F, transform₁ Φ (algebraMap F _ a) := by
  simpa [transform_unit, ← (Equiv.funUnique Unit F).tsum_eq] using Bruhat.sum_rat b

theorem theta_le (b : Bruhat₁ Φ) {A : ℝ} (l : 1 ≤ A) :
    ∃ C, ∀ t : Idele F, ∑' a : {a : F // a ≠ 0}, ‖Φ (t.1 * algebraMap F _ a)‖ ≤ C * inorm t ^ (-A) := by
  obtain ⟨N, n, h⟩ := b.1.majorant
  obtain ⟨k, D, -, s⟩ := (sum_envelope_decay F n l).exists
  obtain ⟨C, p, h⟩ := h k
  refine ⟨C * D, fun t => ((b.dilate t).summable.norm.subtype (· ≠ 0)).tsum_le_of_sum_le fun S => ?_⟩
  grw [mul_assoc, ← s t (S.map (.subtype _)) (by simp), Finset.sum_map, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => by simpa using h fun _ => t.1 * algebraMap F _ a

end Bruhat₁

theorem Bruhat.prod {Φ : ι → Adele F → ℂ} (b : ∀ i, Bruhat₁ (Φ i)) : Bruhat fun y => ∏ i, Φ i (y i) :=
  of_eq (.prod fun i => (b i).1) (.prod fun i => (b i).fourier.1) (transform_prod Φ)

end Automorphic.Tate
