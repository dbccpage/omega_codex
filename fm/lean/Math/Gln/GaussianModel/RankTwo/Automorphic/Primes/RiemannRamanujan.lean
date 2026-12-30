import Gln.GaussianModel.RankTwo.Automorphic.AnalyticStatements.Defs
import Gln.GaussianModel.Foundations.Hecke.LFunctions.PrimePowers
import Gln.GaussianModel.Foundations.Ideles.FiniteCompletions

noncomputable section
namespace Automorphic
open NumberField Filter Topology Finset RankTwoForms.Statement GaussianFoundations.Ideles
open Complex (I)
variable {F : Type} [Field F] [NumberField F] {f : Eigenform F}

def Agrees (A : Tempered F) (f : Eigenform F) : Prop := ∀ᶠ v in cofinite, A.α v + A.β v = f.α v + f.β v ∧ A.α v * A.β v = f.α v * f.β v

namespace Primes
variable {m : ℕ} {v : Place F} {α β s : ℂ}

def poly (m : ℕ) (v : Place F) (α β s : ℂ) : ℂ := ∏ i ∈ range (m + 1), (1 - α ^ i * β ^ (m - i) * (pnorm v : ℂ) ^ (-s))

theorem factor_eq : eulerFactor m v α β s = (poly m v α β s)⁻¹ := prod_inv_distrib _

theorem pnorm_ne (v : Place F) : (pnorm v : ℂ) ≠ 0 := mod_cast (one_lt_pnorm v).ne_bot

theorem differentiable_poly (m) (S : Finset (Place F)) (α β : Place F → ℂ) : Differentiable ℂ fun s => ∏ v ∈ S, poly m v (α v) (β v) s :=
  .fun_finsetProd fun v _ => .fun_finsetProd fun _ _ => by fun_prop (disch := exact .inl (pnorm_ne v))

theorem poly_ne (h : ∀ i ≤ m, ‖α‖ ^ i * ‖β‖ ^ (m - i) < (pnorm v : ℝ) ^ s.re) : poly m v α β s ≠ 0 := prod_ne_zero_iff.2 fun i l e => by
  rw [sub_eq_zero, Complex.cpow_neg, eq_comm, mul_inv_eq_one₀ (Complex.cpow_ne_zero_iff.2 (.inl (pnorm_ne v)))] at e
  exact (h i (mem_range_succ_iff.1 l)).ne (by simpa [Complex.norm_natCast_cpow_of_pos (one_lt_pnorm v).pos] using congr(‖$e‖))

theorem poly_unit (u : ‖α‖ = 1 ∧ ‖β‖ = 1) (l : 0 < s.re) : poly m v α β s ≠ 0 :=
  poly_ne fun _ _ => by simpa [u] using Real.one_lt_rpow (one_lt_pnorm' v) l

theorem generic [HasSaving] (n : ¬v.asIdeal ∣ f.level) : ‖f.α v‖ < √(pnorm v : ℝ) ∧ ‖f.β v‖ < √(pnorm v : ℝ) :=
  have ⟨_, l, h⟩ := HasSaving.generic f
  have l := (Real.rpow_lt_rpow_of_exponent_lt (one_lt_pnorm' v) l).trans_eq (Real.sqrt_eq_rpow _).symm
  (h v n).imp l.trans_le' l.trans_le'

theorem poly_generic [HasSaving] (n : ¬v.asIdeal ∣ f.level) (l : 1 ≤ s.re) : poly 1 v (f.α v) (f.β v) s ≠ 0 := poly_ne fun i o =>
  lt_trans (by interval_cases i <;> simp [generic n]) ((Real.sqrt_eq_rpow _).trans_lt (Real.rpow_lt_rpow_of_exponent_lt (one_lt_pnorm' v) (by linarith)))

theorem poly_congr {γ δ} (e : α + β = γ + δ ∧ α * β = γ * δ) : poly m v α β s = poly m v γ δ s := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : α = γ ∧ β = δ ∨ α = δ ∧ β = γ := by grind
  · rfl
  rw [poly, ← prod_flip]
  exact prod_congr rfl fun i l => by rw [Nat.sub_sub_self (mem_range_succ_iff.1 l), mul_comm (α ^ _)]

theorem hasProd_change {ι} {p q : ι → Prop} [DecidablePred p] [DecidablePred q] (P Q : ι → ℂ) {z} {S : Finset ι}
    (h : HasProd (fun v : Subtype p => (P v)⁻¹) z) (e : ∀ v ∉ S, p v ∧ q v ∧ P v = Q v) (n : ∀ v, p v → P v ≠ 0) :
    HasProd (fun v : Subtype q => (Q v)⁻¹) (z * (∏ v ∈ S with p v, P v) / ∏ v ∈ S with q v, Q v) := by
  refine (hasProd_subtype_iff_mulIndicator (f := Q⁻¹) (s := {v | q v})).2 ?_
  convert ((hasProd_subtype_iff_mulIndicator (f := P⁻¹) (s := {v | p v})).1 h).congr_cofinite₀ (s := S) (g := {v | q v}.mulIndicator Q⁻¹)
    (fun v _ => by by_cases o : p v <;> simp [o, n]) fun v o => by simp [e v o] using 1
  simp only [Set.mulIndicator_apply, Set.mem_ofPred_eq, ← prod_filter, Pi.inv_apply, prod_inv_distrib, inv_div_inv, mul_div_assoc]

theorem hasProd_of_eq {ι} {g : ι → ℂ} {y z} (h : HasProd g y) (e : y = z) : HasProd g z := e ▸ h

theorem eventually_level (f : Eigenform F) : ∀ᶠ v : Place F in cofinite, ¬v.asIdeal ∣ f.level :=
  (Ideal.finite_factors f.level_ne_bot).compl_mem_cofinite

theorem exists_finset {ι} {p : ι → Prop} (h : ∀ᶠ v in cofinite, p v) : ∃ S : Finset ι, ∀ v, v ∉ S ↔ p v := ⟨(eventually_cofinite.1 h).toFinset, by simp⟩

variable [HasStandard] (f)

open Classical in
def partialL (S : Finset (Place F)) (s : ℂ) : ℂ := (HasStandard.entire f).choose s * ∏ v ∈ S with ¬v.asIdeal ∣ f.level, poly 1 v (f.α v) (f.β v) s

theorem differentiable_partialL (S) : Differentiable ℂ (partialL f S) := (HasStandard.entire f).choose_spec.1.mul (differentiable_poly _ _ _ _)

theorem hasProd_partialL [HasSaving] {S : Finset (Place F)} (o : ∀ v ∉ S, ¬v.asIdeal ∣ f.level) (l : 1 < s.re) :
    HasProd (fun v : {v // v ∉ S} => (poly 1 v.1 (f.α v) (f.β v) s)⁻¹) (partialL f S s) := by
  classical
  refine hasProd_of_eq (hasProd_change (p := fun v : Place F => ¬v.asIdeal ∣ f.level) (q := (· ∉ S)) (S := S) (fun v => poly 1 v (f.α v) (f.β v) s)
    (fun v => poly 1 v (f.α v) (f.β v) s) (((HasStandard.entire f).choose_spec.2 s l).congr_fun fun _ => factor_eq.symm)
    (fun v n => ⟨o v n, n, rfl⟩) fun _ n => poly_generic n l.le) ?_
  simp [partialL, filter_not]

end Primes

namespace Agrees
open Primes
variable [HasStandard] [HasSaving] {A : Tempered F} (h : Agrees A f)
include h

theorem zeros (R : Finset (Place F)) {s : ℂ} (l : 0 < s.re) (e : partialL f R s = 0) : s.re = 1 / 2 := by
  classical
  obtain ⟨U, M, poles, D, P, z⟩ := A.powers 1
  obtain ⟨S, o⟩ := exists_finset (U.eventually_cofinite_notMem.and (R.eventually_cofinite_notMem.and ((eventually_level f).and h)))
  have c : Differentiable ℂ (fun s => (poles.map fun τ : ℝ => s - (1 + τ * I)).prod) := by
    clear P; induction poles using Multiset.induction <;> simp only [Multiset.map_zero, Multiset.map_cons, Multiset.prod_cons] <;> fun_prop
  have := ((D.mul (differentiable_poly 1 {v ∈ S | v ∉ U} A.α A.β).differentiableOn).analyticOnNhd (GaussianFoundations.HeckeCharacters₂.isOpen_re 0)).eqOn_of_preconnected_of_eventuallyEq
    (fun s _ => ((differentiable_partialL f S).mul c).analyticAt s) (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by simp)
    (eventually_of_mem ((GaussianFoundations.HeckeCharacters₂.isOpen_re 1).mem_nhds (by simp)) fun s (l : 1 < s.re) => ?_) l
  · have e : partialL f S s = 0 := eq_zero_of_zero_dvd (e ▸ mul_dvd_mul_left _
      (prod_dvd_prod_of_subset _ _ _ (filter_subset_filter _ fun v => not_imp_not.1 fun n => ((o v).1 n).2.1)))
    exact z s l (by simpa only [Pi.mul_apply, e, zero_mul, mul_eq_zero, prod_ne_zero_iff.2 fun v _ => poly_unit (v := v) (A.unit v) l, or_false] using this)
  have := (hasProd_partialL f (fun v n => ((o v).1 n).2.2.1) l).unique (hasProd_change (q := (· ∉ S)) (S := S) (fun v => poly 1 v (A.α v) (A.β v) s)
    (fun v => poly 1 v (f.α v) (f.β v) s) ((P s l).congr_fun fun _ => factor_eq.symm) (fun v n => have ⟨a, _, _, c⟩ := (o v).1 n; ⟨a, n, poly_congr c⟩)
    fun v _ => poly_unit (A.unit v) (one_pos.trans l))
  have n : (poles.map fun τ : ℝ => s - (1 + τ * I)).prod ≠ 0 := Multiset.prod_ne_zero (by simp [Complex.ext_iff, sub_eq_zero, l.ne'])
  simp [this, filter_not, div_mul_eq_mul_div, n, -Multiset.prod_eq_zero_iff]

theorem riemann : f.Riemann :=
  have ⟨d, k⟩ := (HasStandard.entire f).choose_spec
  ⟨_, d, k, fun _ l e => h.zeros ∅ l (mul_eq_zero_of_left e _)⟩

theorem ramanujan : f.Ramanujan := fun v n => by
  have o := one_lt_pnorm' v
  have k (α : ℂ) (e : α = f.α v ∨ α = f.β v) : ‖α‖ ≤ 1 := le_of_not_gt fun l => by
    have z := one_pos.trans l
    have A := norm_pos_iff.1 z
    obtain ⟨s, u, x⟩ : ∃ s : ℂ, s.re = Real.logb (pnorm v) ‖α‖ ∧ (pnorm v : ℂ) ^ s = α := ⟨Complex.log α / Real.log (pnorm v),
      by rw [Complex.div_ofReal_re, Complex.log_re]; rfl, by
      rw [Complex.cpow_def_of_ne_zero (pnorm_ne v), ← Complex.natCast_log, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (Real.log_pos o).ne'), Complex.exp_log A]⟩
    have w := h.zeros {v} (s := s) (u ▸ Real.logb_pos o l) (by rcases e with rfl | rfl <;> simp [partialL, filter_singleton, n, poly, prod_range_succ, Complex.cpow_neg, x, A])
    rw [u, Real.logb_eq_iff_rpow_eq (one_pos.trans o) o.ne' z, ← Real.sqrt_eq_rpow] at w
    have := generic n
    rcases e with rfl | rfl <;> linarith
  have u : ‖f.α v‖ * ‖f.β v‖ = 1 := by
    obtain ⟨ϖ, e⟩ := v.valuedAdicCompletion_surjective F (WithZero.exp (-1))
    rw [← norm_mul, f.det v (.mk0 ϖ (by rintro rfl; exact WithZero.exp_ne_zero (e.symm.trans (map_zero _)))) n e, Circle.norm_coe]
  have a := k _ (.inl rfl)
  have b := k _ (.inr rfl)
  constructor <;> nlinarith [norm_nonneg (f.α v), norm_nonneg (f.β v)]

end Automorphic.Agrees
