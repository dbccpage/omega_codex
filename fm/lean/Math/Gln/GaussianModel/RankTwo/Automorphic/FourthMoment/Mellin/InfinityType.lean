import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Defs

noncomputable section
namespace Automorphic.Fourth.Mellin
open NumberField Finset Module Filter Topology GaussianFoundations.Statement.Hecke
open Complex (I)
variable {F : Type} [Field F] [NumberField F] {ψ : Hecke F} {𝔪 : Ideal (𝓞 F)} {ν : 𝓞 F}

theorem tendsto_arch (t n) {x : ℕ → F} {a : F} (z : a ≠ 0) (h : ∀ v : InfinitePlace F, Tendsto (v.embedding ∘ x) atTop (𝓝 (v.embedding a))) :
    Tendsto (fun k => arch t n (x k)) atTop (𝓝 (arch t n a)) := tendsto_finsetProd _ fun v _ =>
  have d := (h v).norm.ofReal
  (d.cpow tendsto_const_nhds (by simpa)).mul (((h v).div d (by simpa)).zpow₀ _ (by simp [z]))

theorem arch_unique {t t' n n'} (m : 𝔪 ≠ ⊥) (h : ∀ a : 𝓞 F, a ≠ 0 → a - 1 ∈ 𝔪 → arch t n (a : F) = arch t' n' (a : F)) (z : ν ≠ 0) :
    arch t n (ν : F) = arch t' n' (ν : F) := by
  let x (k : ℕ) : F := (1 + 𝔪.absNorm * (k * ν) : 𝓞 F) / (1 + 𝔪.absNorm * k : 𝓞 F)
  have lim (v : InfinitePlace F) : Tendsto (v.embedding ∘ x) atTop (𝓝 (v.embedding ν)) := by
    have p : (𝔪.absNorm : ℂ) ≠ 0 := mod_cast mt Ideal.absNorm_eq_zero_iff.1 m
    convert tendsto_add_mul_div_add_mul_atTop_nhds 1 1 (𝔪.absNorm * v.embedding ν) p using 2
    · simp [x]; ring
    · simp [p]
  have z' : (ν : F) ≠ 0 := by simpa
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_arch t n z' lim) (tendsto_arch t' n' z' lim) ?_
  filter_upwards [(lim Units.dirichletUnitTheorem.w₀).eventually_ne (b₂ := 0) (by simpa)] with k e
  obtain ⟨a, b⟩ := div_ne_zero_iff.1 ((map_ne_zero _).1 e)
  simp only [x, map_div₀ (MonoidWithZeroHom.mk ⟨id, rfl⟩ rfl fun _ _ => rfl : F →*₀ F)]
  have d (t n) := eq_div_of_mul_eq (arch_ne_zero (t := t) (n := n) b) ((map_mul (arch t n) (x k) _).symm.trans (congrArg _ (div_mul_cancel₀ _ b)))
  refine (d t n).trans (.trans ?_ (d t' n').symm)
  rw [h _ (mod_cast a), h _ (fun e => b (congrArg _ e))] <;> simpa using 𝔪.mul_mem_right _ 𝔪.absNorm_mem

theorem isPrimitive (h : ψ.Primitive) : Known.IsPrimitive ψ := fun φ d e =>
  have le := Ideal.le_of_dvd d
  le.antisymm' <| h _ le fun a z c m => by
    rw [← e _ c, φ.eq_arch z m]
    exact arch_unique ψ.ne_bot (fun b z m => by rw [← φ.eq_arch z (le m), ← ψ.eq_arch z m, e _ (coprime_of_sub m)]) z

theorem fin_cube {τ : ℝ} (h : ∀ 𝔫, ψ.χ 𝔫 ≠ 0 → ψ.χ 𝔫 ^ 2 = (𝔫.absNorm : ℂ) ^ (τ * I)) : ψ.fin ^ 3 = ψ.fin := by
  have key (a : 𝓞 F) (z : a ≠ 0) (n : ψ.fin a ≠ 0) : ψ.fin a ^ 2 * arch (ψ.t + ψ.t) (ψ.n + ψ.n) (a : F) = arch (fun v => τ * v.mult) 0 (a : F) := by
    have z' : (a : F) ≠ 0 := by simpa
    rw [arch_add z', ← sq, ← mul_pow, ψ.fin_mul_arch z, h _ (ψ.fin_mul_arch z ▸ mul_ne_zero n (arch_ne_zero z')), arch_norm τ z', ← absNorm_span]
    norm_cast
  have cube (a) (z : a ≠ 0) : ψ.fin a ^ 3 = ψ.fin a := by
    by_cases n : ψ.fin a = 0
    · simp [n]
    have := arch_unique (t := ψ.t + ψ.t) (n := ψ.n + ψ.n) (t' := fun v => τ * v.mult) (n' := 0) ψ.ne_bot
      (fun b z m => by simpa [ψ.fin_congr m] using key b z) z
    rw [pow_succ, (mul_eq_right₀ (arch_ne_zero (by simpa))).1 ((key a z n).trans this.symm), one_mul]
  ext a
  obtain rfl | z := eq_or_ne a 0
  · simpa [ψ.fin_congr (a := ψ.𝔪.absNorm) (b := 0) (by simpa using ψ.𝔪.absNorm_mem)] using cube ψ.𝔪.absNorm (mod_cast ψ.absNorm_pos.ne')
  · exact cube a z

variable (ψ) (τ : ℝ)

theorem one_le_archSize : 1 ≤ archSize ψ τ := one_le_prod₀ fun v _ => one_le_pow₀ <|
  le_add_of_le_of_nonneg (le_add_of_le_of_nonneg one_le_two (abs_nonneg _)) (by positivity)

theorem one_le_cond : 1 ≤ cond ψ := one_le_mul_of_one_le_of_one_le (one_le_absNorm ψ.ne_bot) (one_le_archSize ψ 0)

theorem archSize_le : archSize ψ τ ≤ archSize ψ 0 * (1 + |τ|) ^ finrank ℚ F := by
  classical
  rw [archSize, archSize, ← InfinitePlace.sum_mult_eq, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  simp only [← mul_pow, zero_sub, abs_neg]
  gcongr 2 with v
  have := abs_sub τ (ψ.t v / v.mult)
  split_ifs <;> nlinarith [abs_nonneg τ, abs_nonneg (ψ.t v / v.mult), abs_nonneg (ψ.n v : ℝ)]

def raise : Hecke F := ψ * power (-τ) ⊤ top_ne_bot

@[simp] theorem raise_𝔪 : (raise ψ τ).𝔪 = ψ.𝔪 := by simp [raise]

theorem drift_raise : drift (raise ψ τ) = drift ψ - τ := by
  simp [drift, raise, sum_add_distrib, ← mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, add_div, neg_div, finrank_pos.ne', sub_eq_add_neg]

theorem archSize_raise : archSize (raise ψ τ) 0 = archSize ψ τ := by
  simp [archSize, raise, add_div, neg_div, sub_eq_add_neg]

theorem raise_term (z : ℂ) (𝔫) (s : ℂ) : z * (raise ψ τ).χ 𝔫 / (𝔫.absNorm : ℂ) ^ s = z * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ (s + τ * I) := by
  obtain rfl | n := eq_or_ne 𝔫 ⊥
  · simp
  rw [raise, mul_χ, power_χ, ite_eq_left ⟨n, coprime_top _⟩, Complex.cpow_add _ _ (mod_cast mt Ideal.absNorm_eq_zero_iff.1 n)]
  simp [Complex.cpow_neg]; ring

variable {ψ} in
theorem primitive_raise (h : ψ.Primitive) : (raise ψ τ).Primitive := by
  simp only [Primitive, raise_𝔪]
  refine fun 𝔫 le k => h 𝔫 le fun a z c m => ?_
  have z' : (a : F) ≠ 0 := by simpa
  have := k a z c m
  rw [raise, mul_χ, mul_t, mul_n, arch_add z', (power (-τ) ⊤ top_ne_bot).eq_arch z trivial] at this
  exact mul_right_cancel₀ (arch_ne_zero z') this

end Automorphic.Fourth.Mellin
