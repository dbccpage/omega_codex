import Gln.GaussianModel.RankTwo.Automorphic.AdjointSquare.DirichletSeries
import Gln.GaussianModel.Foundations.Hecke.LFunctions.Continuation

noncomputable section
namespace Automorphic.Shimura
open NumberField Filter Adjoint
open Complex (I)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {ψ ψ₂ : Hecke F} {S T : Finset (Place F)} {s : ℂ} {v : Place F}

theorem eq_drift (h : ψ.IsPower s) : s = drift ψ * I := by
  by_contra ne
  have pos : (0 : ℝ) < ψ.𝔪.absNorm := mod_cast ψ.absNorm_pos
  have d := (((hasDerivAt_id' ((0 : ℝ) : ℂ)).const_mul (Module.finrank ℚ F * (s - drift ψ * I))).cexp.comp_ofReal).eventually_ne (c := 1)
    (by simp [Module.finrank_pos.ne', sub_eq_zero, ne])
  have t := (Real.tendsto_log_comp_add_sub_log ψ.𝔪.absNorm).comp (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.atTop_mul_const pos))
  obtain ⟨n, e⟩ := ((tendsto_nhdsWithin_iff.2 ⟨t, .of_forall fun n =>
    sub_ne_zero.2 (Real.log_lt_log (by positivity) (lt_add_of_pos_right _ pos)).ne'⟩).eventually d).exists
  have a {m : ℕ} (p : 0 < m) : GaussianFoundations.Statement.Hecke.arch ψ.t ψ.n (m : F) = Complex.exp (Module.finrank ℚ F * (drift ψ * I) * Real.log m) := by
    simp [GaussianFoundations.Statement.Hecke.arch_apply, GaussianFoundations.Statement.Hecke.unitaryComplexCharacter_eq, p.ne', ← Complex.exp_sum, ← Finset.sum_mul, drift]
    have : (Module.finrank ℚ F : ℂ) ≠ 0 := mod_cast Module.finrank_pos.ne'
    field_simp
  have v (n : ℕ) := (h.value n).symm.trans ((ψ.eq_arch (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
    (by simpa using ψ.𝔪.mul_mem_left n ψ.𝔪.absNorm_mem)).trans (a (m := n * ψ.𝔪.absNorm + 1) (by omega)))
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at v
  have w := v (n + 1)
  rw [Nat.cast_succ, add_one_mul, add_right_comm] at w
  simp only [Function.comp, Complex.ofReal_sub, mul_sub, sub_mul, Complex.exp_sub, v, w] at e
  simp at e

theorem exists_square (t : ∀ v ∉ T, ¬v.asIdeal ∣ ψ.𝔪) : ∃ ψ₂ : Hecke F, drift ψ₂ = 2 * drift ψ ∧
    (∀ v : Place F, ψ₂.χ v.asIdeal = if v ∈ T then 0 else ψ.χ v.asIdeal ^ 2) ∧ ∀ s, ψ₂.IsPower s ↔ ∀ v ∉ T, ψ.χ v.asIdeal ^ 2 = (pnorm v : ℂ) ^ s := by
  let ψ₂ := ψ * ψ * .power 0 (∏ v ∈ T, v.asIdeal) (Finset.prod_ne_zero_iff.2 fun v _ => v.ne_bot)
  have c (v : Place F) : IsCoprime v.asIdeal (∏ v ∈ T, v.asIdeal) ↔ v ∉ T := by simp [isCoprime_place, v.prime.dvd_finsetProd_iff]
  have m (v : Place F) : IsCoprime v.asIdeal ψ₂.𝔪 ↔ v ∉ T := by
    simpa [ψ₂, GaussianFoundations.Statement.Hecke.coprime_inf, c] using fun n => isCoprime_place.2 (t v n)
  have e (v : Place F) : ψ₂.χ v.asIdeal = if v ∈ T then 0 else ψ.χ v.asIdeal ^ 2 := by simp [ψ₂, GaussianFoundations.Statement.Hecke.power_χ, c, v.ne_bot, sq]
  refine ⟨ψ₂, by simp [ψ₂, drift, Finset.sum_add_distrib]; ring, e, fun s =>
    ⟨fun h v n => by simpa [e, n] using h _ v.ne_bot ((m v).2 n), fun h => ψ₂.isPower_iff.2 fun 𝔞 n p => ?_⟩⟩
  rw [← prod_primeFactors n, map_prod]
  refine Finset.prod_eq_one fun v i => ?_
  have o := (m v).1 (p.of_isCoprime_of_dvd_left ((mem_primeFactors n).1 i))
  rw [map_pow, ψ₂.term_apply, e, ite_eq_right o, h v o, div_self (by simp [(one_lt_pnorm v).ne_zero]), one_pow]

theorem sym_even (α β : ℂ) (k : ℕ) : sym α β (2 * (k + 1)) = sym (α ^ 2) (β ^ 2) (k + 1) + α * β * sym (α ^ 2) (β ^ 2) k := by
  induction k with
  | zero => simp [sym_two]; ring
  | succ k h => rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 1 + 1 by ring, sym_succ, sym_succ, h, sym_succ (k + 1), sym_succ k]; ring

def squareCoeff (f : Eigenform F) (ψ : Hecke F) (v : Place F) (k : ℕ) : ℂ := sym (f.α v) (f.β v) (2 * k) / (f.α v * f.β v) ^ k * ψ.χ v.asIdeal ^ k

theorem hasSum_square (l : ¬v.asIdeal ∣ f.level) {z a : ℂ} (h : HasSum (fun k => localCoeff f v k * z ^ k) a) :
    HasSum (fun k => sym (f.α v) (f.β v) (2 * k) / (f.α v * f.β v) ^ k * z ^ k) (a * (1 - z ^ 2)) := by
  obtain ⟨p, q⟩ := mul_ne_zero_iff.1 (norm_ne_zero_iff.1 ((norm_det f l).trans_ne one_ne_zero))
  have r (k) : sym (f.α v ^ 2) (f.β v ^ 2) k = sym (f.α v / f.β v) (f.β v / f.α v) k * (f.α v * f.β v) ^ k := by rw [← sym_mul]; field_simp
  rw [← hasSum_nat_add_iff' 2]
  convert ((hasSum_nat_add_iff' 2).2 h).sub (h.mul_right (z ^ 2)) using 1
  · ext k; simp only [sym_even, r, localCoeff, Finset.sum_range_succ _ (_ + 1)]; field_simp; ring
  · simp [Finset.sum_range_succ, localCoeff, sym_two]; field_simp; ring

theorem hasProd_square [HasSaving] (h : ∀ v ∉ S, ¬v.asIdeal ∣ f.level) (t : ∀ v, v ∈ T ↔ v ∈ S ∨ v.asIdeal ∣ ψ.𝔪)
    (e : ∀ v : Place F, ψ₂.χ v.asIdeal = if v ∈ T then 0 else ψ.χ v.asIdeal ^ 2) (l : 1 < s.re) :
    HasProd (fun v => ∑' k, without T (squareCoeff f ψ) v k * ((pnorm v : ℂ) ^ (-s)) ^ k) (twisted (adjoint f S) ψ s / ψ₂.series (2 * s)) := by
  have two : 1 < (2 * s).re := by simp; linarith
  refine ((hasProd_twist local_zero (moment_adjoint h) ψ l).div₀ (ψ₂.hasProd two) (ψ₂.series_ne_zero two)).congr_fun fun v => ?_
  rw [ψ₂.term_apply, e]
  split_ifs with m
  · obtain i | i := (t v).1 m
    · simp [m, i, zero_pow_eq]
    · simp [m, sym_zero_zero, ψ.eq_zero _ (isCoprime_place.not_left.2 i), zero_pow_eq, local_zero]
  have n : v ∉ S := fun i => m ((t v).2 (.inl i))
  have : Summable fun k => localCoeff f v k * (ψ.χ v.asIdeal * (pnorm v : ℂ) ^ (-s)) ^ k := by
    refine (((moment_iff.1 (moment_adjoint h) _ l).of_norm_bounded (term_le _ ψ le_rfl)).comp_injective
      (pow_injective_of_not_isUnit v.prime.not_isUnit v.ne_bot)).congr fun k => ?_
    rw [Function.comp, mul_div_assoc, ← ψ.term_apply, map_pow, adjoint_eq, euler_pow local_zero, without_of_notMem n, Complex.cpow_neg]; rfl
  rw [without_of_notMem m, without_of_notMem n, div_inv_eq_mul]
  convert (hasSum_square (h v n) this.hasSum).tsum_eq using 3
  · rw [squareCoeff]; ring
  · rw [Complex.cpow_neg, Complex.cpow_ofNat_mul]; ring

end Automorphic.Shimura
