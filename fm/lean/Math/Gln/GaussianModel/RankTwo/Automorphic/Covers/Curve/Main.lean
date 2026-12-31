import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.Disintegration
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.VerticalShifts

noncomputable section
namespace Automorphic
open GaussianFoundations GaussianFoundations.Zeros MeasureTheory Automorphic.Curve ComplexConjugate
open Complex (I exp)

theorem exists_lGroup [Riemann] {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {S : Spectrum Z} (h : 𝓔.Crosses κ) (G : S.Gives 𝓔) (int : S.Integral)
    (H : Subgroup Z) (o : IsOpen (H : Set Z)) : ∃ W : LGroup H H.index, (∀ z, W.pos z = Z.pos z) ∧ ∀ {d f}, IsChar d f → ∀ {p j : ℕ}, p.Prime → 0 < j →
      Real.log p * W.terms f (Real.log (p ^ j : ℕ)) = ∫ z, ind f z ∂Motives.Conductors.slice κ p j := by
  have := finite_cosets o
  have := Fintype.ofFinite (Z ⧸ H)
  obtain ⟨K, _, D⟩ := exists_kernel (IsFull.out h G)
  choose μ mass terms using fun ξ => exists_measure o (K ξ) (q := fun z => Z.real ξ * Z.phase z) (by fun_prop)
  have fin ξ : IsFiniteMeasure (μ ξ) := ⟨(mass ξ).trans_lt (by simp)⟩
  let Good (d : ℕ) (f : H → ℂ) := ∃ c P ν, Counted (fun ξ => ∫ g, f g ∂μ ξ) (H.index * d) c P ν ∧ (indMap f, ν) ∈ zeros S ∧
      ∀ τ ∈ P, ∃ e, d = e + 1 ∧ IsChar e fun g => f g - exp (τ * Z.pos g * I)
  have key d f (k : IsChar d f) : Good d f := by
    refine char_induction (P := Good) k ⟨0, 0, 0, by simpa using! Counted.zero, by rw [map_zero]; exact zero_mem _, by simp⟩ ?_ fun {d} ρ c u irr => ?_
    · rintro d e f g k k' ⟨c, P, ν, count, z, pole⟩ ⟨c', P', ν', count', z', pole'⟩
      have i {d f} (k : IsChar d f) ξ : Integrable f (μ ξ) := .of_bound k.continuous.aestronglyMeasurable _ (.of_forall k.norm_le)
      refine ⟨c + c', P + P', ν + ν', by simpa [integral_add (i k _) (i k' _), mul_add] using! count.add count',
        by rw [map_add, ← Prod.mk_add_mk]; exact (zeros S).add_mem z z', fun τ m => ?_⟩
      obtain m | m := Multiset.mem_add.1 m
      · obtain ⟨n, rfl, p⟩ := pole τ m
        exact ⟨n + e, by ring, by simpa only [Pi.add_def, sub_add_eq_add_sub] using p.add k'⟩
      · obtain ⟨n, rfl, p⟩ := pole' τ m
        exact ⟨d + n, rfl, by simpa only [Pi.add_def, add_sub] using k.add p⟩
    obtain ⟨σ, τ, dim, char, pole⟩ := exists_untwisted o ρ c u irr
    obtain ⟨n, formula, z⟩ := D.formula h G int σ τ
    obtain ⟨r, e⟩ : ∃ r : ℕ, _ = (r : ℂ) := ⟨_, σ.integral_char⟩
    rw [e] at formula pole
    obtain ⟨B, count⟩ := exists_shift formula (by simpa [e] using norm_integral_le_of_norm_le_const (μ := haar Z) (.of_forall fun g => σ.norm_char_le g)) τ
    refine ⟨B, .replicate r τ, _, ?_, funext char ▸ z, fun t m => ?_⟩
    · simpa [terms _ _ _ ⟨ρ, c, fun g => by simp [Matrix.mem_unitaryGroup_iff, ← u, ← map_mul], fun _ => rfl⟩, char, dim, integral_mul_const] using count
    obtain ⟨p, rfl⟩ := Multiset.mem_replicate.1 m
    refine ⟨d, rfl, ?_⟩
    simpa [pole (mod_cast p), add_mul, Pi.mul_def] using (isChar_const (G := H) d).mul (f' := fun g : H => exp (t * Z.pos g * I))
      (isChar_one_iff.2 ⟨by fun_prop, by simp [Complex.norm_exp], by simp [mul_add, add_mul, Complex.exp_add]⟩)
  unfold Good at key
  choose! c P ν count zero pole using key
  have dim {d} {f : H → ℂ} (k : IsChar d f) : ⌊(f 1).re⌋₊ = d := by simp [k.map_one]
  refine ⟨⟨fun g => Z.pos g, by simp, by fun_prop, μ, mass, fun f => c ⌊(f 1).re⌋₊ f, fun f => P ⌊(f 1).re⌋₊ f,
    fun k => by rw [dim k]; exact (count _ _ k).completed, fun k m => ?_, 17 * H.index, fun ι _ d f r k null y l => ?_⟩, fun _ => rfl, fun k p j hp pos => ?_⟩
  · obtain ⟨e, ⟨⟩, p⟩ := pole _ _ k _ (dim k ▸ m); exact p
  swap
  · rw [LGroup.terms, terms _ _ _ k, D.slice ?_ (norm_ind_le k.norm_le) hp pos, Nat.cast_pow, Real.log_pow]
    have := measurable_extend o k.continuous
    rw [funext ind_eq]; fun_prop
  have k₂ i j := (k i).mul (k j).star
  choose x small sum using fun i j => (count _ _ (k₂ i j)).count l
  have m := sum_mem (t := .univ) fun i _ => sum_mem (t := .univ) fun j _ => (zeros S).smul_mem (r i * r j) (zero _ _ (k₂ i j))
  have square : ∑ i, ∑ j, (r i * r j) • (f i * star (f j)) = fun g => ((‖∑ i, r i * f i g‖ ^ 2 : ℝ) : ℂ) := by
    ext g; simp [← Complex.mul_conj', Finset.sum_mul_sum, mul_mul_mul_comm]
  simp only [Prod.smul_mk, ← prod_mk_sum, ← map_smul, ← map_sum, square] at m
  have le := maximum G m (M := H.index * (∑ i, |r i| * d i) ^ 2) (y := y - 1 / 2) (fun z => ⟨?_, (Complex.re_le_norm _).trans (norm_ind_le (fun g => ?_) z)⟩) ?_ (by linarith)
  rotate_left
  · change 0 ≤ (ind _ z).re
    simp only [ind_eq, Complex.re_sum, Curve.extend]
    exact Finset.sum_nonneg fun c _ => by split_ifs; exacts [sq_nonneg _, le_rfl]
  · rw [Complex.norm_of_nonneg (sq_nonneg _)]
    gcongr; exact norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (by simp) ((k i).norm_le g)
  · have : ∑ i, r i * f i 1 = 0 := by simp only [(k _).map_one]; exact_mod_cast null
    simp [indMap, ind_eq, Curve.extend, this, show (⟨1, H.one_mem⟩ : H) = 1 from rfl]
  rw [poisson, ((hasSum_sum (s := .univ) fun i _ => hasSum_sum (s := .univ) fun j _ => (sum i j).mul_left (r i * r j)).congr_fun
    fun t => by simp [Finset.sum_mul, mul_assoc]).tsum_eq] at le
  have err : |∑ i, ∑ j, r i * r j * x i j| ≤ 9 * (H.index * (∑ i, |r i| * d i) ^ 2 / y) := by
    simp only [sq, Finset.sum_mul_sum, Finset.mul_sum _ _ (H.index : ℝ), Finset.sum_div, Finset.mul_sum _ _ (9 : ℝ)]
    refine norm_sum_le_of_le (E := ℝ) _ fun i _ => norm_sum_le_of_le _ fun j _ => (norm_mul_le_of_le le_rfl (small i j)).trans_eq (by simp; ring)
  simp only [mul_left_comm _ (2 : ℝ), ← Finset.mul_sum _ _ (2 : ℝ), mul_add _ _ (x _ _), mul_add (r _ * r _) (2 * _), Finset.sum_add_distrib] at le
  simp only [dim (k₂ _ _)]
  replace le := le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith : y / 2 ≤ _))
  linear_combination le / 2 + (abs_le.1 err).1

end Automorphic
