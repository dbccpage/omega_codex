import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.LovaszExtension.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.LovaszExtension.KhintchineInequality
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.OrderGrading
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds
open MeasureTheory ProbabilityTheory Finset
open Maass.HardSubspace₂.Permutations (gauss key key_lt key_injective integral_dot_sq memLp_dot)
open scoped BigOperators symmDiff
variable {A : Type} [Fintype A] {b : ℕ} {m : Set A → ℝ}

theorem share_eq_expect (S : Set A) [DecidablePred (· ∈ S)] : share S = 𝔼 a, if a ∈ S then 1 else 0 := by
  rw [Fintype.expect_eq_sum_div_card, sum_boole, share, ← Set.ncard_coe_finset]; simp

namespace Questions
def between (u v t : ℝ) : ℝ := (Set.Ioc v u).indicator 1 t - (Set.Ioc u v).indicator 1 t

theorem between_eq (u v t : ℝ) : between u v t = (if t ≤ u then 1 else 0) - if t ≤ v then 1 else 0 := by
  simp only [between, Set.indicator_apply, Pi.one_apply]; grind

theorem integrable_Ioc (u v : ℝ) : Integrable ((Set.Ioc u v).indicator (1 : ℝ → ℝ)) :=
  (integrable_indicator_iff measurableSet_Ioc).2 continuous_const.integrableOn_Ioc

theorem integrable_between (u v : ℝ) : Integrable (between u v) := (integrable_Ioc v u).sub (integrable_Ioc u v)

theorem integral_between (u v : ℝ) : ∫ t, between u v t = u - v := by
  simp only [between]; rw [integral_sub (integrable_Ioc ..) (integrable_Ioc ..)]; simp; grind

theorem integral_abs_between (u v : ℝ) : ∫ t, |between u v t| = |u - v| := by
  rw [← max_sub_min_eq_abs', ← integral_between]; congr! 2; simp only [between_eq]; grind

def gain (m : Set A → ℝ) (c : A → ℝ) (a : A) : ℝ := m (insert a {b | key c a < key c b}) - m {b | key c a < key c b}

@[fun_prop] theorem measurable_gain (m : Set A → ℝ) (a) : Measurable fun c => gain m c a := by
  have : Measurable fun (c : A → ℝ) b => key c a < key c b := by simp only [key_lt]; fun_prop
  exact (measurable_of_finite fun p : A → Prop => m (insert a {b | p b}) - m {b | p b}).comp this

theorem abs_gain_le (m : Set A → ℝ) (c a) : |gain m c a| ≤ ‖m‖ + ‖m‖ := norm_sub_le_of_le (norm_le_pi_norm m _) (norm_le_pi_norm m _)

@[fun_prop] theorem modest_gain (m : Set A → ℝ) (a) : Modest fun c => gain m c a :=
  (Modest.const (‖m‖ + ‖m‖)).of_le (measurable_gain m a) fun c => (abs_gain_le m c a).trans (le_abs_self _)

theorem sum_gain_upper (e : m ∅ = 0) (c : A → ℝ) (s : Finset A) (h : ∀ a ∈ s, ∀ b, key c a < key c b → b ∈ s) : ∑ a ∈ s, gain m c a = m s := by
  classical
  induction s using Finset.induction_on_min_value (key c) with
  | empty => simp [e]
  | insert a s n l ih =>
    have : {b | key c a < key c b} = s := Set.ext fun b =>
      ⟨fun k => (mem_insert.1 (h a (by simp) b k)).resolve_left (by rintro rfl; exact lt_irrefl _ k.out),
        fun k => (l b k).lt_of_ne' ((key_injective c).ne (ne_of_mem_of_not_mem k n))⟩
    rw [sum_insert n, ih fun b k d p => this.le ((l b k).trans_lt p), gain, this]; simp

theorem sum_gain (e : m ∅ = 0) (u : m .univ = 0) (c : A → ℝ) : ∑ a, gain m c a = 0 := by rw [sum_gain_upper e] <;> simp [u]

theorem sum_between (e : m ∅ = 0) (u : m .univ = 0) (c c' : A → ℝ) (t) : ∑ a, between (c a) 0 t * gain m c' a = ∑ a with t ≤ c a, gain m c' a := by
  simp [between_eq, sub_mul, sum_filter, sum_gain e u]

theorem level_eq (e : m ∅ = 0) (u : m .univ = 0) (c : A → ℝ) (t) : m {a | t ≤ c a} = ∑ a, between (c a) 0 t * gain m c a := by
  rw [sum_between e u, sum_gain_upper e]; simp; simp only [key_lt]; grind

theorem integrable_sum_between (c g : A → ℝ) : Integrable fun t => ∑ a, between (c a) 0 t * g a :=
  integrable_finsetSum _ fun _ _ => (integrable_between ..).mul_const _

theorem integral_sum_between (c g : A → ℝ) : ∫ t, ∑ a, between (c a) 0 t * g a = ∑ a, c a * g a := by
  rw [integral_finsetSum _ fun _ _ => (integrable_between ..).mul_const _]; simp [integral_mul_const, integral_between]
end Questions
open Questions

theorem integrable_level (e : m ∅ = 0) (u : m .univ = 0) (c : A → ℝ) : Integrable fun t => m {a | t ≤ c a} := by
  simp only [level_eq e u]; exact integrable_sum_between ..

theorem lovasz_eq (e : m ∅ = 0) (u : m .univ = 0) (c : A → ℝ) : lovasz m c = ∑ a, c a * gain m c a := by
  simp only [lovasz, level_eq e u, integral_sum_between]

theorem modest_lovasz (e : m ∅ = 0) (u : m .univ = 0) : Modest (lovasz m) := by rw [funext (lovasz_eq e u)]; fun_prop

theorem lovasz_le_add (e : m ∅ = 0) (u : m .univ = 0) (h : ∀ S T, m S ≤ m T + share (S ∆ T)) (c c' : A → ℝ) :
    lovasz m c ≤ lovasz m c' + 𝔼 a, |c a - c' a| := by
  have i a (_ : a ∈ univ) := (integrable_between (c a) (c' a)).abs
  have j := (integrable_finsetSum _ i).div_const (Fintype.card A)
  simp only [← integral_abs_between, Fintype.expect_eq_sum_div_card, lovasz]
  rw [← integral_finsetSum _ i, ← integral_div, ← integral_add (integrable_level e u c') j]
  refine integral_mono (integrable_level e u c) ((integrable_level e u c').add j) fun t => (h _ {a | t ≤ c' a}).trans_eq ?_
  classical
  rw [share_eq_expect, Fintype.expect_eq_sum_div_card]; beta_reduce; congr! 3; simp only [between_eq]; grind

omit [Fintype A] in
@[fun_prop] theorem modest_charge (ω : A → Matrix (Fin b) (Fin b) ℤ) (a) : Modest fun s => charge ω s a := by unfold charge; fun_prop

@[fun_prop] theorem modest_charges (ω : A → Matrix (Fin b) (Fin b) ℤ) : Modest fun s => charge ω s := .pi (modest_charge ω)

theorem integrable_lovasz_charge (e : m ∅ = 0) (u : m .univ = 0) (ω : A → Matrix (Fin b) (Fin b) ℤ) :
    Integrable (fun s => lovasz m (charge ω s)) (gauss (Fin b ⊕ Fin b)) := ((modest_lovasz e u).comp (modest_charges ω)).integrable

theorem exists_weights [Fintype (Set A)] (ω : A → Matrix (Fin b) (Fin b) ℤ) :
    ∃ p : Set A → ℝ, ∀ m : Set A → ℝ, m ∅ = 0 → m .univ = 0 → ∫ s, lovasz m (charge ω s) ∂gauss _ = ∑ S, p S * m S := by
  classical
  refine ⟨fun S => ∫ s, ∑ a, charge ω s a * gain (Pi.single S 1) (charge ω s) a ∂gauss _, fun m e u => ?_⟩
  simp only [← integral_mul_const]; rw [← integral_finsetSum _ fun _ _ => by modest]; congr with s
  simp only [lovasz_eq e u, sum_mul]; rw [sum_comm]; simp [mul_assoc, ← mul_sum, gain, sub_mul, Pi.single_apply]

omit [Fintype A] in
theorem integral_charge_sq (ω : A → Matrix (Fin b) (Fin b) ℤ) (a) :
    ∫ s, charge ω s a ^ 2 ∂gauss (Fin b ⊕ Fin b) = (∑ i, ∑ j, (ω a i j : ℝ) ^ 2) / b ^ 2 := by
  have p := measurePreserving_sumPiEquivProdPi_symm fun _ : Fin b ⊕ Fin b => gaussianReal 0 1
  have e (x y : Fin b → ℝ) : charge ω ((MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm (x, y)) a = (fun i => (fun j => (ω a i j : ℝ)) ⬝ᵥ y) ⬝ᵥ x / b := by
    simp only [charge, dotProduct, sum_mul]; congr! 3 with i - j; exact mul_rotate (x i) _ (y j)
  rw [← p.integral_comp', integral_prod_symm _ (by exact p.integrable_comp_of_integrable ((modest_charge ω a).pow 2).integrable)]
  simp only [e, div_pow, integral_div, integral_dot_sq]
  rw [integral_finsetSum _ fun _ _ => (memLp_dot _).integrable_sq]; simp only [integral_dot_sq]

omit [Fintype A] in
theorem IsCode.integral_charge_sq {ω : A → Matrix (Fin b) (Fin b) ℤ} (h : IsCode ω) (p : 0 < b) (a) : ∫ s, charge ω s a ^ 2 ∂gauss (Fin b ⊕ Fin b) = 1 := by
  simp only [GaussianMixingBounds.integral_charge_sq, ← Int.cast_pow, h.sq]; simp [_root_.sq, p.ne']
