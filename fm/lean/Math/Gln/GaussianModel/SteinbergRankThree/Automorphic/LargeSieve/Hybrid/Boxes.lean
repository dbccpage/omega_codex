import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Hybrid.BoundedGenerators

noncomputable section

namespace SteinbergRankThree.Analysis.Sieve.Hybrid

open NumberField Finset MeasureTheory Automorphic.Fourth.Large
open GaussianFoundations.Statement.Hecke (arch_add arch_neg)
open Units.dirichletUnitTheorem (w₀)
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

variable (F) in
def Counted : Prop := ∃ C : ℝ, ∀ (𝔮 : Ideal (𝓞 F)) (s : Finset (Hecke F)), (∀ ψ ∈ s, Normal ψ ∧ ψ.𝔪 = 𝔮) → ∑ ψ ∈ s, (archSize ψ 0 ^ 2)⁻¹ ≤ C * totient 𝔮

theorem exists_coeff (Z) (c : Ideal (𝓞 F) → ℂ) (t : ℝ) : ∃ b : Ideal (𝓞 F) → ℂ, ∑ 𝔫 ∈ ideals F Z, ‖b 𝔫‖ ^ 2 = mass Z c ∧
    ∀ ψ τ, ‖∑ 𝔫 ∈ ideals F Z, b 𝔫 * row ψ τ 𝔫‖ ^ 2 = ψ.𝔪.absNorm / totient ψ.𝔪 * ‖poly Z c ψ (t + τ)‖ ^ 2 := by
  refine ⟨fun 𝔫 => c 𝔫 / √𝔫.absNorm * cis (-(t * Real.log 𝔫.absNorm)), by simp [mass, div_pow], fun ψ τ => ?_⟩
  trans ‖√(ψ.𝔪.absNorm / totient ψ.𝔪) * poly Z c ψ (t + τ)‖ ^ 2
  · rw [poly_eq, mul_sum]
    congr! 3
    simp only [row, twistedChar_eq, ← cis.eq_1, add_mul, neg_add, cis_add]; ring
  · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)]

theorem integral_le_of_samples {f : ℝ → ℝ} {H B : ℝ} (i : Integrable f) (p : 0 < H)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ J : Finset ℤ, ∑ j ∈ J, f ((t + j) / H) ≤ H * B) : ∫ t, f t ≤ B := by
  replace i := i.comp_div p.ne'
  have := hasSum_le_of_sum_le (c := H * B) i.hasSum_intervalIntegral_comp_add_int fun J => by
    rw [← intervalIntegral.integral_finsetSum fun j _ => (i.comp_add_right _).intervalIntegrable]
    simpa using intervalIntegral.integral_mono_on zero_le_one (integrable_finsetSum J fun j _ => i.comp_add_right (j : ℝ)).intervalIntegrable
      intervalIntegrable_const fun t m => h t m J
  simpa [Measure.integral_comp_div, abs_of_pos p, p] using this

theorem isCompact_box (ψ : Hecke F) (T : InfinitePlace F → ℝ) : IsCompact {t | ∀ w, |t - ψ.t w| ≤ T w} :=
  (isCompact_closedBall (ψ.t w₀) (T w₀)).of_isClosed_subset (by rw [Set.ofPred_forall]; exact isClosed_iInter fun w => isClosed_le (by fun_prop) (by fun_prop))
    fun _ h => h w₀

variable [IsTotallyReal F] (count : Counted F)
include count

theorem sum_fibre_le : ∃ D ≥ 0, ∀ s : Finset (Hecke F), ∀ φ ∈ s, (∀ ψ ∈ s, label ψ = label φ ∧ ψ.n = φ.n ∧ ψ.t w₀ = 0) →
    ∑ ψ ∈ s, ((∏ w, (2 + |ψ.t w - φ.t w|)) ^ 2)⁻¹ ≤ D := by
  obtain ⟨C, count⟩ := count
  refine ⟨_, count ⊤ ∅ (by simp), fun s φ m h => ?_⟩
  have mod (ψ) (m : ψ ∈ s) : ψ.𝔪 = φ.𝔪 := congrArg Sigma.fst (h ψ m).1
  choose! θ top t n χ using fun ψ m => (ψ * φ⁻¹).exists_extension le_top fun a z c _ => by
    have e : ψ.fin = φ.fin := congrArg (fun i : Label F => i.2) (h ψ m).1
    have := Complex.mul_conj' (φ.fin a)
    rw [φ.norm_fin (GaussianFoundations.Statement.Hecke.coprime_inf.1 c).2] at this
    have z' : (a : F) ≠ 0 := by simpa
    rw [ψ.mul_χ, φ.inv_χ]
    simp [← GaussianFoundations.Statement.Hecke.fin_mul_arch _ z, e, arch_add z', arch_neg z', mul_mul_mul_comm (φ.fin a), this]
  refine le_trans (le_of_eq ?_) (count ⊤ (s.image θ) (forall_mem_image.2 fun ψ k =>
    ⟨⟨by simp [t ψ k, (h ψ k).2, (h φ m).2.2], by simp [n ψ k, (h ψ k).2]⟩, top ψ k⟩))
  rw [sum_image fun ψ a ψ' b e => hecke_ext ((mod ψ a).trans (mod ψ' b).symm) (by simpa [t ψ a, t ψ' b] using congrArg (·.t) e)
    ((h ψ a).2.1.trans (h ψ' b).2.1.symm) fun 𝔫 z c => ?_]
  · exact sum_congr rfl fun ψ k => by simp only [archSize_eq, t ψ k, zero_sub, abs_neg]; rfl
  rw [mod ψ a] at c
  simpa [χ ψ a 𝔫 (by simpa [mod ψ a]), χ ψ' b 𝔫 (by simpa [mod ψ' b]), φ.ne_zero_iff.2 ⟨z, c⟩] using congrArg (·.χ 𝔫) e

theorem pointwise : ∃ (C : ℝ) (N : ℕ), ∀ Q ≥ (1 : ℝ), ∀ s : Finset (Hecke F), (∀ ψ ∈ s, ψ.Primitive ∧ Normal ψ ∧ ψ.𝔪.absNorm ≤ Q) → ∀ c t,
    ∑ ψ ∈ s, ψ.𝔪.absNorm / totient ψ.𝔪 * (‖poly (Q ^ 2) c ψ t‖ ^ 2 / archSize ψ 0 ^ N) ≤ C * Q ^ 2 * mass (Q ^ 2) c := by
  obtain ⟨K, k, N, charts⟩ := exists_charts F
  obtain ⟨D, d, fibre⟩ := sum_fibre_le count
  let n := Fintype.card (InfinitePlace F)
  let C := (4 * (1 + 2 * K) ^ 2) ^ n * D * K * 2
  refine ⟨N * C, (n + 2) * 2, fun Q q s good c τ => ?_⟩
  obtain ⟨b, mass, eq⟩ := exists_coeff (Q ^ 2) c τ
  have := charts (Q ^ 2) (by positivity) s id (M := fun ψ 𝔫 => row ψ 0 𝔫 / archSize ψ 0 ^ (n + 2)) (C := C * Q ^ 2) (fun ψ m => (good ψ m).2.1) ?_ b
  · simpa [← mul_div_assoc, ← sum_div, div_pow, eq, mass, ← pow_mul, abs_of_pos (archSize_pos ..), mul_assoc] using this
  intro e t X u sub par
  have h := pull (s' := u) (X.whole Q q) d label (fun ψ => (archSize ψ 0 ^ 2)⁻¹) (fun ψ m => label_mem (good ψ (sub m)).1 (good ψ (sub m)).2.2)
    fun v le i m same => by
      obtain ⟨φ, m, min⟩ := v.exists_min_image (archSize · 0) ⟨i, m⟩
      refine (sum_le_sum fun ψ a => ?_).trans (fibre v φ m fun ψ a =>
        ⟨(same ψ a).trans (same φ m).symm, (par ψ (le a)).trans (par φ (le m)).symm, (good ψ (sub (le a))).2.1.first⟩)
      simp only [norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow]
      gcongr (?_ ^ 2)⁻¹
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left (min ψ a) (archSize_pos ψ 0).le).trans (sq _).ge)
      simp only [archSize_eq, ← prod_mul_distrib, zero_sub, abs_neg]
      gcongr with w
      nlinarith [abs_sub (ψ.t w) (φ.t w), abs_nonneg (ψ.t w), abs_nonneg (φ.t w)]
  replace h := h.waves (P := K) (by positivity) (by positivity) (T := (archSize · 0)) (u := fun w ψ => ψ.t w) (p := fun w 𝔫 => if w = w₀ then 0 else X.x 𝔫 w)
    (fun ψ _ => one_le_archSize ψ 0) (fun w ψ _ => by simpa [frequency] using (frequency_le ψ).2 (.inl w))
    (fun w 𝔫 m => by split_ifs with h; simpa using zero_le_one.trans k; exact X.small 𝔫 m w h) univ
  refine (h.rows (D := 1) fun ψ m => (X.eq ψ 0 (par ψ m)).imp fun z h => ⟨h.1, fun 𝔫 a => ?_⟩).mono (le_of_eq (by rw [card_univ]; ring))
  have this (w) : ψ.t w * (if w = w₀ then 0 else X.x 𝔫 w) = ψ.t w * X.x 𝔫 w := by have := (good ψ (sub m)).2.1.first; split_ifs with h <;> simp [*]
  simp only [h.2 𝔫 a, this, sub_zero, card_univ]; ring

theorem discrete : ∃ H ≥ (1 : ℝ), ∃ C : ℝ, ∀ Q ≥ (1 : ℝ), ∀ Z ≥ (1 : ℝ), ∀ T : InfinitePlace F → ℝ, (∀ w, 1 ≤ T w) → ∀ s : Finset (Hecke F × ℤ),
    (∀ i ∈ s, i.1.Primitive ∧ Normal i.1 ∧ i.1.𝔪.absNorm ≤ Q) → (∀ i ∈ s, ∀ w, |i.1.t w - i.2 / (H * Z)| ≤ T w) →
      Bessel s (ideals F Z) (fun i => row i.1 (i.2 / (H * Z))) (H * Z * (C * (Z + Q ^ 2 * ∏ w, T w))) := by
  obtain ⟨K, k, N, charts⟩ := exists_charts F
  obtain ⟨D, d, fibre⟩ := sum_fibre_le count
  obtain ⟨G, -, gal⟩ := gallagher (InfinitePlace F)
  let E := D * (∏ _ : InfinitePlace F, (2 + 1)) ^ 2
  let C := G * E * K ^ Fintype.card (InfinitePlace F)
  refine ⟨K, k, N * C, fun Q q Z z T o s good box => (charts Z (by positivity) s Prod.fst (C := K * Z * (C * (Z + Q ^ 2 * ∏ w, T w)))
    (fun i m => (good i m).2.1) fun e t X u sub par => ?_).mono (le_of_eq (by ring))⟩
  have := prod_pos (s := univ) fun w _ => one_pos.trans_le (o w)
  refine ((gal (s' := u) (D := E) (fun w => K * if w = w₀ then Z else 1) T X.x (label ·.1) (fun i w => i.1.t w - i.2 / (K * Z)) (by positivity) (by positivity)
    (fun w => by split <;> nlinarith) o (fun 𝔫 m w => ?_) (fun i m => label_mem (good i (sub m)).1 (good i (sub m)).2.2) (fun i m => box i (sub m))
    (X.cell Q q T o) fun v le i m near => ?_).rows (D := 1) fun i m => X.eq _ _ (par i m)).mono (le_of_eq ?_)
  · split_ifs with h
    exacts [h ▸ X.first 𝔫 m, by simpa using X.small 𝔫 m w h]
  · have first (j) (m : j ∈ v) := (good j (sub (le m))).2.1.first
    have same (j) (a : j ∈ v) : j.2 = i.2 := by
      have := (near j a).2 w₀
      have p : 0 < K * Z := by positivity
      rw [ite_eq_left rfl, first j a, first i m, sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos p, mul_div_cancel₀ _ p.ne'] at this
      exact (sub_eq_zero.1 (Int.abs_lt_one_iff.1 (mod_cast this))).symm
    have := fibre (v.image Prod.fst) i.1 (mem_image_of_mem _ m) (forall_mem_image.2 fun j a => ⟨(near j a).1, (par j (le a)).trans (par i (le m)).symm, first j a⟩)
    rw [sum_image fun j a l b e => Prod.ext e ((same j a).trans (same l b).symm)] at this
    rw [← mul_inv_le_iff₀ (by positivity), ← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ fun j a => ?_).trans this
    gcongr with w
    have := (near j a).2 w
    rw [same j a, sub_sub_sub_cancel_right] at this
    exact (le_mul_of_one_le_left (abs_nonneg _) (by split <;> nlinarith only [k, z])).trans this.le
  · simp only [prod_mul_distrib, prod_const, card_univ, prod_ite_eq', mem_univ, ite_true, C]
    field_simp

theorem boxes : ∃ C : ℝ, ∀ Q ≥ (1 : ℝ), ∀ s : Finset (Hecke F), (∀ ψ ∈ s, ψ.Primitive ∧ Normal ψ ∧ ψ.𝔪.absNorm ≤ Q) →
    ∀ T : InfinitePlace F → ℝ, (∀ w, 1 ≤ T w) → ∀ Z ≥ (0 : ℝ), ∀ c,
      ∑ ψ ∈ s, ψ.𝔪.absNorm / totient ψ.𝔪 * ∫ t in {t | ∀ w, |t - ψ.t w| ≤ T w}, ‖poly Z c ψ t‖ ^ 2 ≤ C * (Z + Q ^ 2 * ∏ w, T w) * mass Z c := by
  obtain ⟨H, one, C, h⟩ := discrete count
  refine ⟨|C| * 2 ^ Fintype.card (InfinitePlace F), fun Q q s good T o Z _ c => ?_⟩
  obtain z | z := lt_or_ge Z 1
  · simp [poly, mass, Automorphic.ideals_eq_empty z]
  let E (ψ : Hecke F) := {t | ∀ w, |t - ψ.t w| ≤ T w}
  have closed (ψ) : IsClosed (E ψ) := (isCompact_box ψ T).isClosed
  have int (ψ : Hecke F) (_ : ψ ∈ s) : Integrable ((E ψ).indicator fun t => ψ.𝔪.absNorm / totient ψ.𝔪 * ‖poly Z c ψ t‖ ^ 2) :=
    (ContinuousOn.integrableOn_compact (isCompact_box ψ T) (by fun_prop)).integrable_indicator (closed ψ).measurableSet
  rw [sum_congr rfl fun ψ _ => by rw [← integral_const_mul, ← integral_indicator (closed ψ).measurableSet], ← integral_finsetSum _ int]
  have big := one_le_mul_of_one_le_of_one_le one z
  refine integral_le_of_samples (H := H * Z) (integrable_finsetSum _ int) (by positivity) fun t m J => ?_
  obtain ⟨b, total, eq⟩ := exists_coeff Z c (t / (H * Z))
  refine le_trans (le_of_eq ?_) ((h Q q Z z (fun w => 2 * T w) (fun w => by linarith [o w]) {i ∈ s ×ˢ J | (t + i.2) / (H * Z) ∈ E i.1}
    (fun i m => good _ (mem_product.1 (mem_filter.1 m).1).1) (fun i k w => ?_) b).trans ?_)
  · simp only [sum_filter, sum_product_right, eq, Set.indicator, add_div]
  · have a := (mem_filter.1 k).2 w
    rw [add_div] at a
    rw [abs_le] at a ⊢
    constructor <;> linarith [o w, div_nonneg m.1 (zero_le_one.trans big), div_le_one_of_le₀ (m.2.trans big) (zero_le_one.trans big)]
  · have := prod_pos (s := univ) fun w _ => one_pos.trans_le (o w)
    rw [← total, mul_assoc (H * Z), mul_assoc |C|, prod_mul_distrib, prod_const, card_univ]
    gcongr _ * (?_ * ?_ * _)
    · exact le_abs_self C
    · linarith [le_mul_of_one_le_left (zero_le_one.trans z) (one_le_pow₀ (n := Fintype.card (InfinitePlace F)) one_le_two)]

end SteinbergRankThree.Analysis.Sieve.Hybrid
