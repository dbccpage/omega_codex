import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.SelbergKernel
import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.ProjectionLimit
import Gln.GaussianModel.MaassForms.Adelic.Arithmetic.Level

noncomputable section
namespace Maass.Automorphic.Lift
open Adelic Finset
open scoped MatrixGroups RealInnerProductSpace
variable {ℓ : ℕ} [Fact ℓ.Prime] {M q : ℕ} (n : ¬ℓ ∣ M) {k : ℝ → ℝ} {ι : Type} {s : Finset ι} {t : ι → G ℓ}

def Stable (M : ℕ) (s : Finset ι) (t : ι → G ℓ) : Prop := ∀ h ∈ (order ℓ 1 M).units, ∀ F : G ℓ → ℝ, (∀ u ∈ level ℓ 1 M, ∀ g, F (g * u) = F g) →
  ∑ i ∈ s, F (conj (finiteAdelicGL h) (t i)) = ∑ i ∈ s, F (t i)

theorem selberg_mem (c : Test k) : selberg n k ∈ smoothOps ℓ M := ⟨_, smooth_kern n c, ofLevel_kern n k, rfl⟩

theorem Stable.mem (a : Stable M s t) (c : Test k) : (∑ i ∈ s, rep (t i)) * selberg n k ∈ smoothOps ℓ M := by
  have m i := (smooth_kern n c).translate (t i)⁻¹ 1
  have l := ofLevel_kern n k
  refine ⟨_, .sum (s := s) fun i _ => m i, ⟨fun u m g => by simp only [mul_one, ← mul_assoc, l.1 u m], fun h m g => ?_⟩, ?_⟩
  · simp only [mul_one]
    rw [← a h (diagonalModLevelUnits_le m) (fun x => kern n k (x⁻¹ * conj (finiteAdelicGL h) g)) fun u m x => by
      rw [mul_inv_rev, mul_assoc, mul_kern n k (level_le (inv_mem m)) (level_smul (inv_mem m) _)]]
    simp only [← map_inv, ← map_mul, l.2 h m]
  · rw [op_sum fun i _ => (m i).integrable, sum_mul]
    congr! 1 with i
    rw [op_translate (smooth_kern n c).integrable]; simp [selberg]

theorem heckeOp_mem (c : Test k) {p} (h : p.Prime) (d : ¬p ∣ M * ℓ) : heckeOp ℓ M p * selberg n k ∈ smoothOps ℓ M := by
  have s := (smooth_kern n c).inv
  have m : _ ∈ smoothOps ℓ M := ⟨_, .sum fun i _ => by simpa using s.translate 1 (hecke ℓ M p i), (ofLevel_kern n k).inv.hecke h d, op_hecke s.integrable M p⟩
  simpa only [op_inv (smooth_kern n c).integrable, ← ContinuousLinearMap.star_eq_adjoint, star_mul, star_star, selberg] using star_mem m

theorem Stable.fixed (a : Stable M s t) {v} (h : Fixed M v) : Fixed M ((∑ i ∈ s, rep (t i)) v) := by
  rintro _ ⟨u, m, rfl⟩
  have e g : conj (finiteAdelicGL u.toGL) g = fin u * g * (fin u)⁻¹ := .trans (congrArg (conj · g) (by exact Units.ext rfl)) (conj_coe (slToAdelicGL (pairSL (1, u))) g)
  refine ext_inner_left ℝ fun w => ?_
  simpa [e, inner_sum, h _ (inv_mem ⟨u, m, rfl⟩)] using a _ m (⟪w, rep · v⟫) fun u m g => by simp [h u m]

theorem stable_mirror : Stable M {()} fun _ => rat (mirror ℓ) := fun h m F i => by
  let j : GL (Fin 2) (Af ℓ) := ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  have a : j ∈ (order ℓ 1 M).units := by constructor <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [j]
  obtain ⟨r, e⟩ : ∃ r, rationalAdelicGL (mirror ℓ).1 = pairGL (r, j) := ⟨UpperHalfPlane.J, Units.ext (Matrix.ext (by simp [mirror, j, Prod.ext_iff]))⟩
  let u : SL(2, Af ℓ) := ⟨(j⁻¹ * (h * j * h⁻¹)).1, congrArg Units.val (by simp : (j⁻¹ * (h * j * h⁻¹)).det = 1)⟩
  have q : u.toGL = j⁻¹ * (h * j * h⁻¹) := Units.ext rfl
  rw [sum_singleton, sum_singleton, ← i (fin u) ⟨u, Subgroup.mem_comap.2 (q ▸ mul_mem (inv_mem a) (mul_mem (mul_mem m a) (inv_mem m))), rfl⟩ (rat _)]
  refine congrArg (F <| cls ·) (Subtype.ext ?_)
  change pairGL (1, h) * rationalAdelicGL (mirror ℓ).1 * (pairGL (1, h))⁻¹ = rationalAdelicGL (mirror ℓ).1 * (slToAdelicGL (pairSL (1, u))).1
  rw [show (slToAdelicGL (pairSL (1, u))).1 = pairGL (1, u.toGL) from Units.ext rfl, e, q]
  simp only [← map_inv, ← map_mul]
  exact congrArg _ (by simp)

omit [Fact ℓ.Prime] in
theorem mem_box_nat (z : q ≠ 0) {x} : x ∈ box ℓ q ↔ ∃ y : Zhat ℓ, x = q * y := by
  refine ⟨fun h => ⟨⟨_, (mem_box_iff (mod_cast z)).1 h⟩, by ext; simp [z]⟩, ?_⟩
  rintro ⟨y, rfl⟩
  exact mul_Zhat (fun p => by simp) y.2

theorem exists_int_near (z : q ≠ 0) {x} (h : x ∈ Zhat ℓ) : ∃ (m : ℤ) (y : Zhat ℓ), m - x = q * y := by
  obtain ⟨r, a, b⟩ := exists_rat_sub_mem_box (M := q) (mod_cast z) x
  obtain ⟨m, rfl⟩ := exists_int (a.trans (by simpa using Padic.norm_int_le_one q)) (by simpa using add_mem (box_le_Zhat b) h)
  exact ⟨m, (mem_box_nat z).1 (by simpa using b)⟩

include n in
theorem stable_shift (d : q ^ 2 ∣ M) : Stable M (range q) fun b => fin (upper (algebraMap ℚ (Af ℓ) (-(b / q)))) := fun h ⟨⟨a, b, c, e⟩, a', b', c', e'⟩ F i => by
  have l : ¬ℓ ∣ q := fun k => n ((k.pow two_ne_zero).trans d)
  have z := ne_zero l
  obtain ⟨γ, c⟩ := (mem_box_nat (ne_zero n)).1 c
  obtain ⟨γ', c'⟩ := (mem_box_nat (ne_zero n)).1 c'
  obtain ⟨m, y, k⟩ := exists_int_near z (mul_mem a e')
  obtain ⟨m', y', k'⟩ := exists_int_near z (mul_mem e a')
  have o := Matrix.ext_iff.2 h.mul_inv
  simp only [Units.coeHom_apply] at a b c e a' b' c' e' k k'
  obtain ⟨K, d⟩ := d
  generalize g : h⁻¹ = h' at *
  simp [Matrix.mul_apply, c, c', d] at o
  have p : IsCoprime m q := by
    obtain ⟨r, s⟩ := (intCast_mem_box l (n := m * m' - 1)).1 ((mem_box_nat z).2
      ⟨y * m' + y' * ⟨_, mul_mem a e'⟩ - q * K * (⟨_, box_le_Zhat b⟩ * γ' * ⟨_, mul_mem e e'⟩ + γ * ⟨_, box_le_Zhat b'⟩), by
        push_cast; linear_combination m' * k + h 0 0 * h' 1 1 * k' + h 1 1 * h' 1 1 * o.1.1 + o.2.2⟩)
    exact ⟨m', -r, by linarith⟩
  have s := sum_periodic (p := q) (F := fun b => F (fin (upper (algebraMap ℚ (Af ℓ) (-(b / q)))))) (fun b => by
    refine .trans ?_ (i _ (mem_level.2 ⟨upper (-1), ⟨by simp, by simp [mem_box], by simp, by simp⟩, rfl⟩) _)
    rw [← map_mul, ← upper_add]; simp [add_div, z, add_comm]) p
  simp only [Int.cast_natCast] at s
  refine .trans (sum_congr rfl fun j _ => ?_) s
  rw [show algebraMap ℚ (Af ℓ) (-((m * j : ℤ) / q)) = m * algebraMap ℚ _ (-(j / q)) by ext; simp [mul_div_assoc]]
  have w : q * algebraMap ℚ (Af ℓ) (-(j / q)) = (-j : Zhat ℓ) := by ext; simp [mul_div_cancel₀, z]
  beta_reduce
  generalize algebraMap ℚ (Af ℓ) (-(j / q)) = x, (-j : Zhat ℓ) = r at w
  obtain ⟨u, v, f⟩ := exists_conj_fin h (upper x)
  replace v : u.1 = h.1 * (upper x).1 * h'.1 := g ▸ congrArg Units.val v
  rw [f, ← i _ (mem_level.2 ⟨upper (-(m * x)) * u, ?_, rfl⟩) (fin (upper _)), ← map_mul, ← mul_assoc, ← upper_add, add_neg_cancel, upper_zero, one_mul]
  have t {x : Af ℓ} (y : Zhat ℓ) (e : x = y) : x ∈ Zhat ℓ := e ▸ y.2
  refine ⟨t (1 + r * q * K * ⟨_, a⟩ * γ' - m * (r * q * K) ^ 2 * γ * γ') ?_, (mem_box_nat one_ne_zero).2 ⟨-r * y - m * r ^ 2 * K * γ * ⟨_, e'⟩, ?_⟩,
    (mem_box_nat (ne_zero n)).2 ⟨r * q * K * γ * γ', ?_⟩, t (1 + r * q * K * γ * ⟨_, e'⟩) ?_⟩ <;>
    simp only [Matrix.SpecialLinearGroup.coe_mul, v, Matrix.mul_apply, Fin.sum_univ_two] <;> simp [c, c', d, ← w]
  · linear_combination o.1.1 - m * x * o.2.1
  · linear_combination o.1.2 - m * x * o.2.2 - x * k
  · linear_combination o.2.1
  · linear_combination o.2.2

end Maass.Automorphic.Lift
