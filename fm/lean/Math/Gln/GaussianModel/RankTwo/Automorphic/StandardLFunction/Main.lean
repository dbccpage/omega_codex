import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.FunctionalEquation
import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.RamifiedCharacter
import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.FiniteEquations
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.IdelicCharacters

noncomputable section
namespace Automorphic.Standard
open NumberField GaussianFoundations.Ideles Rankin
open GaussianFoundations.HeckeCharacters₂ (pull pull_diag)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {ψ : Hecke F} {𝔮 : Place F} {B : ℝ}

theorem exists_type (χ : Class F →ₜ* Circle) : ∃ μ, HasType χ μ := by
  choose t n e using fun w => GaussianFoundations.HeckeCharacters₂.exists_archimedeanCharacter₂ ((pull χ).comp ⟨atInf w, continuous_atInf w⟩)
  exact (exists_hasType_of_atInf_eq fun w u => congr($(e w) u)).imp fun _ => And.left

namespace Twist
variable (X : Twist f)

theorem moment [HasSaving] : Moment (euler X.roots) 2 := (HasSaving.second f X.out).mono fun 𝔫 n => by simp [← X.coeff_euler n, coeff]

theorem sums [HasSaving] : Twists.Sums (euler X.roots) X.L := fun s l => (X.moment.summable one_le_two l).hasSum_iff.2 <| by
  obtain ⟨σ, a, b⟩ := exists_between l
  exact eqOn_of_far (Complex.differentiableOn_tsum_of_summable_norm (X.moment.summable one_le_two (s := σ) a).norm
    (fun 𝔫 => by simpa only [Complex.cpow_neg, div_eq_mul_inv] using (differentiableOn_neg {s : ℂ | σ < s.re} |>.const_cpow (c := 𝔫.absNorm)
      (.inr fun s m => neg_ne_zero.2 (Complex.ne_zero_of_one_lt_re (a.trans m)))).const_mul (euler X.roots 𝔫))
    (isOpen_lt continuous_const Complex.continuous_re) fun _ _ m => norm_div_le _ _ (one_pos.trans a) (le_of_lt m)) X.entire.differentiableOn (le_max_left σ _)
    (fun _ l => (X.hasSum_roots (max_lt_iff.1 l).2).tsum_eq) b

theorem Deep.exists_hecke {X : Twist f} (d : X.Deep) : ∃ ψ : Hecke F, ∀ v : Place F, ψ.χ v.asIdeal = X.value v := by
  obtain ⟨ψ, e, un⟩ := GaussianFoundations.HeckeCharacters₂.exists_hecke (pull X.χ) (pull_diag _)
  refine ⟨ψ, fun v => ?_⟩
  have unit (u : (v.adicCompletion F)ˣ) : Valued.v u.1 = 1 ↔ ‖u.1‖ = 1 :=
    ⟨norm_eq_zpow (n := 0), fun e => by simp [GaussianFoundations.HeckeCharacters₂.valued_eq, GaussianFoundations.HeckeCharacters₂.ord_eq_zero e]⟩
  replace un := un v
  simp only [unit, value] at un ⊢
  split_ifs with m
  · obtain ⟨-, u, e, -, n⟩ := d v m
    exact ψ.eq_zero _ fun c => n (un.2 c u e)
  exact (e v (.mk0 _ _) (un.1 fun u e => X.kills (near_atFin e ((norm_sub_le_max ..).trans (by simp [e, X.one m]))))
    (((valued_algebraMap v _).trans (v.valuation_of_algebraMap _)).trans (intValuation_uniformiser v))).symm

def mul (ψ : Hecke F) : Twist f :=
  have e (v) := absAt_mul (v := v) X.ne ψ.ne_bot
  have l (v) := (e v).trans_le (mul_le_of_le_one_right (absAt_pos ..).le (absAt_le_one ..))
  ⟨X.𝔠 * ψ.𝔪, mul_ne_zero X.ne ψ.ne_bot, fun v => (l v).trans (X.le v), X.χ * idelic ψ, fun {u} h => by
    simp [X.kills ⟨h.1, fun v => (h.2 v).imp_right (l v).trans'⟩, arch_eq_one_iff.1 h.1, idelic_of_congr ψ (fun v => (h.2 v).1)
      fun v => (h.2 v).2.trans ((e v).trans_le (mul_le_of_le_one_left (absAt_pos ..).le (absAt_le_one ..)))]⟩

theorem mul_apply (c) : (X.mul ψ).χ c = X.χ c * idelic ψ c := rfl
theorem mem_mul {v} : v ∈ (X.mul ψ).S ↔ v ∈ X.S ∨ v.asIdeal ∣ ψ.𝔪 := by rw [mem_S, mem_S]; exact v.prime.dvd_mul

theorem value_mul (v) : (X.mul ψ).value v = X.value v * ψ.χ v.asIdeal := by
  by_cases d : v.asIdeal ∣ ψ.𝔪
  · simp [value, mem_mul, d, ψ.eq_zero _ (isCoprime_place.not_left.2 d)]
  · simp [value, mem_mul, d, mul_apply, ← idelic_prime ψ d, primeClass]

theorem Deep.mul {X : Twist f} (d : X.Deep) (a : Admissible 𝔮 B ψ) (n : 𝔮 ∉ X.S) : (X.mul ψ).Deep := fun v m => by
  simp only [mul_apply, show absAt v (X.mul ψ).𝔠 = _ from absAt_mul X.ne ψ.ne_bot]
  obtain m | m := X.mem_mul.1 m
  · have o : ¬v.asIdeal ∣ ψ.𝔪 := by simpa [a.modulus] using ne_of_mem_of_not_mem m n
    rw [absAt_eq_one o, mul_one]
    exact (d v m).imp_right <| .imp fun u ⟨e, l, n⟩ => ⟨e, l, by rwa [idelic_unit ψ o e, mul_one]⟩
  obtain ⟨u, e, ne⟩ := not_forall₂.1 ((idelic_unramified_iff (Twists.isPrimitive a)).not_left.2 m)
  obtain rfl := place_dvd_iff.1 (a.modulus ▸ m)
  have l : ‖u.1 - 1‖ ≤ 1 := (norm_sub_le_max ..).trans (by simp [e])
  rw [X.one n, one_mul, a.modulus, absAt_self, mul_inv_cancel₀ (pnorm_pos v).ne', absAt_eq_one (X.out v n)]
  exact ⟨by simp, u, e, l, by rwa [X.kills (near_atFin e (X.one n ▸ l)), one_mul]⟩

end Twist

instance hasStandard [HasUnitarity] [HasSaving] : HasStandard where
  entire {F} _ _ f := by
    let X : Twist f := ⟨_, f.level_ne_bot, fun _ => le_rfl, 1, fun _ => rfl⟩
    have e (v) : X.value v = if v.asIdeal ∣ f.level then 0 else 1 := if_congr X.mem_S rfl rfl
    refine ⟨X.L, X.entire, fun s l => (X.sums s l).tsum_eq ▸ ?_⟩
    exact ((hasProd_subtype_iff_of_mulSupport_subset (s := {v : Place F | ¬v.asIdeal ∣ f.level}) fun v n d => n (by simp [eulerFactor_one, e, d])).2
      (hasProd_sym (Complex.ne_zero_of_one_lt_re l) (X.sums s l).summable)).congr_fun fun v => by simp [e, v.2.out]
  pure {F} _ _ f := by
    obtain ⟨X, d⟩ := exists_deep f
    obtain ⟨ψ, e⟩ := d.exists_hecke
    obtain ⟨c, ne, ρ, shifts⟩ := exists_shifts f
    obtain ⟨μ, type⟩ := exists_type X.dual.χ
    use ψ; simp only [e]
    refine ⟨fun v h => ite_eq_left (not_imp_not.1 (X.out v) h), smoothTwists (ι := (F →+* ℂ) × Fin 2 × Fin 2) X.moment (euler_top fun _ => sym_zero) (C := ‖ρ‖ + ‖μ‖ + 1)
      (mul_pos (norm_pos_iff.2 ne) (pow_pos (absNorm_pos X.ne) 4)) (X.S.eventually_cofinite_notMem.mono fun 𝔮 n B ψ a => ?_)⟩
    obtain ⟨ν, type', le⟩ := exists_hasType_of_atInf_eq (χ := (idelic ψ)⁻¹) fun w u => inv_eq_iff_eq_inv.2 (idelic_atInf ψ w u)
    refine ⟨_, _, _, fun s l => ((X.mul ψ).sums s l).congr_fun fun 𝔫 => ?_, shifts _ (μ + ν) (d.mul a n) ?_, by simp [Twist.mul, a.modulus, mul_pow, mul_assoc], fun i => ?_⟩
    · obtain rfl | n := eq_or_ne 𝔫 ⊥
      · simp [Complex.ne_zero_of_one_lt_re l]
      unfold Twist.roots; simp only [Twist.value_mul, ← mul_assoc, euler_sym_twist _ _ ψ n]
    · convert type.mul type' using 1; exact (congrArg Inv.inv (mul_right_comm X.χ (idelic ψ) (central f))).trans (mul_inv ..)
    have : |(ψ.n (.mk i.1) : ℝ)| ≤ 1 := (em (.mk i.1 = Units.dirichletUnitTheorem.w₀)).elim (by simp +contextual [a.odd]) fun h => by simp [a.even _ h]
    grw [Pi.add_apply, norm_add_le, norm_add_le, le, norm_le_pi_norm ρ, norm_le_pi_norm μ, a.le]; linarith

end Automorphic.Standard
