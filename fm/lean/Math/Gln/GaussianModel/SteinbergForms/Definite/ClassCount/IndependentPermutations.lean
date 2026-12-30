import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Perm

noncomputable section
namespace SteinbergForms.Definite.Count
open Finset Module Equiv Filter Function
open scoped RealInnerProductSpace Nat

variable {r : ℕ} {A Y : Type} [Fintype A] [Fintype Y] [DecidableEq Y] [Nonempty Y]

theorem trace_sq_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : A → E) :
    (∑ a, ⟪v a, v a⟫) ^ 2 ≤ finrank ℝ E * ∑ a, ∑ b, ⟪v a, v b⟫ ^ 2 := by
  have B := stdOrthonormalBasis ℝ E
  obtain ⟨x, e⟩ : ∃ x : A → Fin (finrank ℝ E) → ℝ, ∀ a b, ⟪v a, v b⟫ = ∑ i, x a i * x b i :=
    ⟨fun a i => ⟪B i, v a⟫, fun a b => by rw [← B.sum_inner_mul_inner]; simp only [real_inner_comm (v a)]⟩
  simp only [e]
  grw [sum_comm, sq_sum_le_card_mul_sum_sq, card_univ, Fintype.card_fin]
  gcongr _ * ?_
  calc _ ≤ ∑ i, ∑ j, (∑ a, x a i * x a j) ^ 2 := sum_le_sum fun i m => single_le_sum (f := fun j => (∑ a, x a i * x a j) ^ 2) (fun _ _ => sq_nonneg _) m
    _ = ∑ i : _ × _, ∑ a : A × A, x a.1 i.1 * x a.1 i.2 * (x a.2 i.1 * x a.2 i.2) := by simp only [Fintype.sum_prod_type, sq, sum_mul_sum]
    _ = _ := by rw [sum_comm]; simp only [Fintype.sum_prod_type, sq, sum_mul_sum]; congr! 4; ring

theorem sum_fixed_le (σ : Perm (Fin r)) : ∑ π : Perm (Fin r), ∑ f : Fin r → Y, (if f ∘ σ = f ∘ π then 1 else 0 : ℝ) ≤ (r + 1) ^ Fintype.card Y * r ! := by
  let t (f : Fin r → Y) (y) : Fin (r + 1) := ⟨Fintype.card {i // f i = y}, Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans (by simp))⟩
  choose ρ e using fun f => show ∃ ρ : Perm (Fin r), f ∘ ρ = invFun t (t f) from
    ⟨.ofFiberEquiv (f := invFun t (t f)) (g := f) fun y => Fintype.equivOfCardEq congr(($(invFun_eq (f := t) ⟨f, rfl⟩) y).1), funext (ofFiberEquiv_map _)⟩
  rw [← Fintype.sum_prod_type', sum_boole]; norm_cast
  refine (card_le_card_of_injOn (t := univ) (fun x => (t x.2, x.1 * σ⁻¹ * ρ x.2)) (by simp) ?_).trans (by simp [Fintype.card_perm])
  have k {f} {π : Perm _} (h : f ∘ σ = f ∘ π) : f ∘ ⇑(π * σ⁻¹ * ρ f) = invFun t (t f) := by
    rw [← e]; exact funext fun i => (congrFun h _).symm.trans (by simp)
  rintro ⟨π, f⟩ a ⟨π', g⟩ b same
  obtain ⟨p, q⟩ := Prod.mk.inj same
  obtain rfl : f = g := (π * σ⁻¹ * ρ f).surjective.injective_comp_right
    ((k (mem_filter.1 a).2).trans ((congrArg _ p).trans ((k (mem_filter.1 b).2).symm.trans congr(g ∘ $q.symm))))
  simpa using q

variable (Y) in
def permVec (π : Perm (Fin r)) : EuclideanSpace ℝ ((Fin r → Y) × (Fin r → Y)) := .toLp 2 fun x => if x.2 = x.1 ∘ π then 1 else 0

theorem le_finrank {W : Submodule ℝ _} (h : ∀ π : Perm (Fin r), permVec Y π ∈ W) :
    (Fintype.card Y : ℝ) ^ (r * 2) ≤ finrank ℝ W * (r + 1) ^ Fintype.card (Y × Y) := by
  have e (σ π : Perm (Fin r)) : ⟪permVec Y σ, permVec Y π⟫ = ∑ f : Fin r → Y, if f ∘ σ = f ∘ π then 1 else 0 := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    exact sum_congr rfl fun f _ => (Fintype.sum_eq_single (f ∘ σ) (by simp +contextual [permVec])).trans (by simp [permVec])
  have le (σ : Perm (Fin r)) : ∑ π, ⟪permVec Y σ, permVec Y π⟫ ^ 2 ≤ _ := le_of_eq_of_le (sum_congr rfl fun π _ => by
    rw [e, sq, sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (arrowProdEquivProdArrow ..).symm _ _ fun f => ?_
    rw [ite_zero_mul_ite_zero]; simp [funext_iff, forall_and]) (sum_fixed_le (Y := Y × Y) σ)
  have k := trace_sq_le fun π => (⟨_, h π⟩ : W)
  simp only [Submodule.coe_inner] at k
  grw [sum_le_sum fun σ _ => le σ] at k
  simp only [e, ite_true, sum_const, card_univ, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at k
  exact le_of_mul_le_mul_left (a := (r ! : ℝ) ^ 2) (by linear_combination k) (by positivity)

theorem eventually_relation (R : ℕ) : ∀ᶠ r in atTop, ∀ (A : Type) [Fintype A] (x : Perm (Fin r) → A → ℝ), Fintype.card A ≤ 2 * R ^ (r * 2) →
    ∃ c : _ → ℝ, ∑ π, c π • x π = 0 ∧ ∃ a b : Fin r → Fin (R + 1), ∑ π, c π * (if a = b ∘ π then 1 else 0) ≠ 0 := by
  let k := Fintype.card (Fin (R + 1) × Fin (R + 1))
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one k (r := (R / (R + 1)) ^ 2) (by positivity)
    (pow_lt_one₀ (by positivity) ((div_lt_one (by positivity)).2 (by simp)) two_ne_zero)).const_mul (2 * 2 ^ k)
  filter_upwards [lim.eventually_lt_const (u := 1) (by simp), eventually_ge_atTop 1] with r small pos A _ x few
  by_contra! h
  let L := Fintype.linearCombination ℝ x
  let P := Fintype.linearCombination ℝ (permVec (r := r) (Fin (R + 1)))
  have ker : L.ker ≤ P.ker := fun c z => LinearMap.mem_ker.2 (by ext y; simpa [P, Fintype.linearCombination_apply, permVec] using h c z y.2 y.1)
  have rank : finrank ℝ P.range ≤ 2 * R ^ (r * 2) := by
    have := Submodule.finrank_mono ker
    have := L.finrank_range_add_finrank_ker.trans P.finrank_range_add_finrank_ker.symm
    have := L.range.finrank_le.trans_eq (finrank_fintype_fun_eq_card ℝ)
    omega
  refine (le_finrank (W := P.range) fun π => ⟨Pi.single π 1, by simp [P]⟩).not_gt ?_
  grw [rank, show (r + 1 : ℝ) ≤ 2 * r by norm_cast; omega, Fintype.card_fin]
  rw [← pow_mul, div_pow, ← mul_assoc, ← mul_div_assoc, div_lt_one (by positivity)] at small
  push_cast; rw [mul_pow]; simp only [k] at small; linear_combination small

end SteinbergForms.Definite.Count
