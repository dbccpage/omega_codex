import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.Spectral
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] {n p₀ p₁ : ℕ} {ψ : AddChar (Adele k) Circle}
  {q q' : ℕ} {a b g u κ : G k n}

theorem mem_principalCongruenceAdelic_one : g ∈ PrincipalCongruenceAdelic k n 1 ↔ infPart g = 1 ∧ ∀ v, HasOrder g v 0 := by
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun i j => isMul_one_iff.2 ?_⟩⟩
  exact ((forall_hasOrder_iff.1 h.2).1 i j).sub (isInt_of_mem_maximalCompact (Kmax k n).one_mem i j)

theorem isInt_sub_one (h : g ∈ PrincipalCongruenceAdelic k n 1) (i j) : IsInt ((g.1 - 1) i j) := (h.2.2 i j).isInt

theorem mul_sub_one_apply (a b : G k n) (i j) :
    ((a * b).1 - 1) i j = (a.1 - 1) i j + (b.1 - 1) i j + ∑ l, (a.1 - 1) i l * (b.1 - 1) l j := by
  rw [← Matrix.mul_apply, ← Matrix.add_apply, ← Matrix.add_apply]
  refine Matrix.ext_iff.2 ?_ i j
  rw [Units.val_mul]
  noncomm_ring

variable (k n) in
def Iwahori (p₀ q : ℕ) : Subgroup (G k n) where
  carrier := iwahori k n p₀ q
  one_mem' := ⟨Subgroup.one_mem _, by simp, by simp⟩
  mul_mem' {a b} ha hb := by
    refine ⟨Subgroup.mul_mem _ ha.1 hb.1, fun i j h => ?_, fun i j h => ?_⟩ <;> rw [mul_sub_one_apply]
    · refine ((ha.2.1 i j h).add (hb.2.1 i j h)).add (.sum fun l _ => ?_)
      rcases le_total l i with hl | hl
      · exact (ha.2.1 i l hl).mul_right (isInt_sub_one hb.1 _ _)
      · exact (hb.2.1 l j (h.trans hl)).mul_left (isInt_sub_one ha.1 _ _)
    · exact ((ha.2.2 i j h).add (hb.2.2 i j h)).add (.sum fun l _ => (ha.2.2 i l h).mul_right (isInt_sub_one hb.1 _ _))
  inv_mem' {a} ha := by
    have hb := Subgroup.inv_mem _ ha.1
    have e (i j) : (a⁻¹.1 - 1) i j = -((a.1 - 1) i j + ∑ l, (a.1 - 1) i l * (a⁻¹.1 - 1) l j) := by
      have := mul_sub_one_apply a a⁻¹ i j
      rw [mul_inv_cancel, Units.val_one, sub_self, Matrix.zero_apply] at this
      linear_combination -this
    refine ⟨hb, fun i => ?_, fun i j h => ?_⟩
    · induction i using WellFoundedGT.induction with | _ i ih => ?_
      intro j h
      rw [e]
      refine ((ha.2.1 i j h).add (.sum fun l _ => ?_)).neg
      rcases le_or_gt l i with hl | hl
      · exact (ha.2.1 i l hl).mul_right (isInt_sub_one hb _ _)
      · exact (ih l hl j (h.trans hl.le)).mul_left (isInt_sub_one ha.1 _ _)
    · rw [e]
      exact ((ha.2.2 i j h).add (.sum fun l _ => (ha.2.2 i l h).mul_right (isInt_sub_one hb _ _))).neg

theorem Iwahori_le_one : Iwahori k n p₀ q ≤ Iwahori k n p₀ 1 := fun _ h => ⟨h.1, h.2.1, fun i j _ => h.1.2.2 i j⟩

theorem principalCongruenceAdelic_le_Iwahori (h : p₀ ∣ q') (h' : q ∣ q') : PrincipalCongruenceAdelic k n q' ≤ Iwahori k n p₀ q := fun _ hg =>
  ⟨principalCongruenceAdelic_mono (one_dvd _) hg, fun i j _ => (hg.2.2 i j).of_dvd h, fun i j _ => (hg.2.2 i j).of_dvd h'⟩

theorem mem_Iwahori_of_mem_Uni (hu : u ∈ Uni k n) (h : u ∈ PrincipalCongruenceAdelic k n 1) : u ∈ Iwahori k n p₀ q := by
  have e (i j) (h : j ≤ i) : (u.1 - 1) i j = 0 := sub_eq_zero.2 (hu i j h)
  refine ⟨h, fun i j h => ?_, fun i j h => ?_⟩ <;> rw [e i j (by omega)] <;> exact isMul_zero _

theorem fst_sub_one_apply (h : infPart g = 1) (i j) : ((g.1 - 1) i j).1 = 0 :=
  sub_eq_zero.2 ((agree_none_iff (a := g) (b := 1)).2 (by simpa using h) i j)

def affineForm (p₀ : ℕ) (A : Matrix (Fin n) (Fin n) (Adele k)) : Adele k :=
  ∑ i : Fin n, ∑ j : Fin n with i.1 + 1 = j.1, A i j +
    principal k (p₀ : k)⁻¹ * ∑ i : Fin n with i.1 + 1 = n, ∑ j : Fin n with j.1 = 0, A i j

theorem affineForm_add (A B : Matrix (Fin n) (Fin n) (Adele k)) :
    affineForm p₀ (A + B) = affineForm p₀ A + affineForm p₀ B := by
  simp only [affineForm, Matrix.add_apply, Finset.sum_add_distrib]
  ring

theorem affine_eq_affineForm (hn : 3 ≤ n) (g : G k n) : affine ψ p₀ g = ψ (affineForm p₀ (g.1 - 1)) := by
  have : affineForm p₀ (1 : Matrix (Fin n) (Fin n) (Adele k)) = 0 := by
    rw [affineForm, Finset.sum_eq_zero, Finset.sum_eq_zero, mul_zero, add_zero] <;>
    · refine fun i hi => Finset.sum_eq_zero fun j hj => Matrix.one_apply_ne ?_
      simp only [Finset.mem_filter] at hi hj
      omega
  rw [← add_zero (affineForm _ _), ← this, ← affineForm_add, sub_add_cancel, affineForm, AddChar.map_add_eq_mul]
  rfl

theorem char_affineForm (hψ : IsChar p₀ ψ) {A : Matrix (Fin n) (Fin n) (Adele k)} (h0 : ∀ i j, (A i j).1 = 0)
    (h1 : ∀ i j : Fin n, i.1 + 1 = j.1 → IsMul p₀ (A i j))
    (h2 : ∀ i j : Fin n, i.1 + 1 = n → j.1 = 0 → IsMul (p₀ * p₀) (A i j)) : ψ (affineForm p₀ A) = 1 := by
  have hp := hψ.prime.ne_zero
  refine hψ.eq_one (.add (.sum fun i _ => .sum fun j hj => h1 i j (by simpa using hj)) ?_) (by simp [affineForm, Prod.fst_sum, h0])
  have : IsMul (p₀ * p₀) (∑ i : Fin n with i.1 + 1 = n, ∑ j : Fin n with j.1 = 0, A i j) :=
    .sum fun i hi => .sum fun j hj => h2 i j (by simpa using hi) (by simpa using hj)
  obtain ⟨y, hy, e⟩ := (isMul_iff_exists (mul_ne_zero hp hp)).1 this
  have inv : principal k (p₀ : k)⁻¹ * p₀ = 1 := by
    rw [← map_natCast (principal k), ← map_mul, inv_mul_cancel₀ (by exact_mod_cast hp), map_one]
  rw [e, Nat.cast_mul, ← mul_assoc, ← mul_assoc, inv, one_mul]
  exact (isMul_self p₀).mul_right hy

theorem affine_mul_Iwahori (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) (ha : a ∈ Iwahori k n p₀ q) (hb : b ∈ Iwahori k n p₀ q) :
    affine ψ p₀ (a * b) = affine ψ p₀ a * affine ψ p₀ b := by
  have e : (a * b).1 - 1 = (a.1 - 1) + (b.1 - 1) + (a.1 - 1) * (b.1 - 1) := Matrix.ext (mul_sub_one_apply a b)
  have : ψ (affineForm p₀ ((a.1 - 1) * (b.1 - 1))) = 1 := by
    refine char_affineForm hψ (fun i j => ?_) (fun i j h => ?_) fun i j hi hj => ?_ <;> rw [Matrix.mul_apply]
    · simp only [Prod.fst_sum, Prod.fst_mul, fst_sub_one_apply ha.1.1, zero_mul, Finset.sum_const_zero]
    · refine .sum fun l _ => ?_
      rcases le_or_gt l i with hl | hl
      · exact (ha.2.1 i l hl).mul_right (isInt_sub_one hb.1 _ _)
      · exact (hb.2.1 l j (by omega)).mul_left (isInt_sub_one ha.1 _ _)
    · exact .sum fun l _ => (ha.2.1 i l (by omega)).mul (hb.2.1 l j (by omega))
  simp only [affine_eq_affineForm hn, e, affineForm_add, AddChar.map_add_eq_mul, this, mul_one, Circle.coe_mul]

theorem affine_of_mem_principalCongruenceAdelic (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) (ha : a ∈ PrincipalCongruenceAdelic k n (p₀ ^ 2)) : affine ψ p₀ a = 1 := by
  rw [affine_eq_affineForm hn, char_affineForm hψ (fst_sub_one_apply ha.1)
    (fun i j _ => (ha.2.2 i j).of_dvd (dvd_pow_self _ two_ne_zero)) fun i j _ _ => sq p₀ ▸ ha.2.2 i j, Circle.coe_one]

theorem affine_of_mem_Uni (hn : 3 ≤ n) (hu : u ∈ Uni k n) : affine ψ p₀ u = generic ψ u := by
  rw [affine, Finset.sum_eq_zero, mul_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one]
  refine fun i hi => Finset.sum_eq_zero fun j hj => ?_
  simp only [Finset.mem_filter] at hi hj
  exact (hu i j (by omega)).trans (Matrix.one_apply_ne (by omega))

theorem affine_of_mem_real [IsImaginaryQuadratic k] (hψ : IsChar p₀ ψ) (h : g ∈ real k n) : affine ψ p₀ g = 1 := by
  rw [affine, generic_of_real hψ h, hψ.real, Circle.coe_one, mul_one]
  exact mul_mem (by simpa using ratCast_mem_realAdeles (k := k) (p₀ : ℚ)⁻¹)
    (sum_mem fun i _ => sum_mem fun j _ => mem_real_iff.1 h i j)

theorem norm_affine_eq_one (g : G k n) : ‖affine ψ p₀ g‖ = 1 := by simp [affine]

theorem simple_eq (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) (c : GL (Fin n) ℂ) (hu : u ∈ Uni k n) (hu' : infPart u = 1)
    (hκ : κ ∈ Iwahori k n p₀ q) : simple ψ p₀ q (atInfinity c * (u * κ)) = generic ψ u * affine ψ p₀ κ := by
  have e : infPart (atInfinity c * (u * κ)) = c := by simp [hu', hκ.1.1]
  have h : ∃ x : G k n × G k n, x.1 ∈ Uni k n ∧ x.2 ∈ iwahori k n p₀ q ∧
      atInfinity c * (u * κ) = atInfinity (infPart (atInfinity c * (u * κ))) * (x.1 * x.2) := ⟨(u, κ), hu, hκ, by rw [e]⟩
  rw [simple, dite_eq_left h]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  generalize h.choose = x at *
  rw [e, mul_right_inj] at h3
  obtain ⟨w, rfl⟩ : ∃ w, u = x.1 * w := ⟨x.1⁻¹ * u, by simp⟩
  rw [mul_assoc, mul_right_inj] at h3
  have hw := (Subgroup.mul_mem_cancel_left _ h1).1 hu
  have hw' := (Subgroup.mul_mem_cancel_right _ hκ).1 (h3 ▸ h2 : w * κ ∈ Iwahori k n p₀ q)
  rw [← h3, affine_mul_Iwahori hψ hn hw' hκ, affine_of_mem_Uni hn hw, generic_mul h1 hw, mul_assoc]

theorem exists_of_simple_ne_zero (h : simple ψ p₀ q g ≠ 0) :
    ∃ c u κ, u ∈ Uni k n ∧ infPart u = 1 ∧ κ ∈ Iwahori k n p₀ q ∧ g = atInfinity c * (u * κ) := by
  classical
  obtain ⟨⟨⟨u, κ⟩, hu, hκ, e⟩, -⟩ := dite_ne_right_iff.1 h
  refine ⟨_, u, κ, hu, ?_, hκ, e⟩
  simpa [hκ.1.1] using congrArg infPart e

theorem simple_ne_zero (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) (c : GL (Fin n) ℂ) (hu : u ∈ Uni k n) (hu' : infPart u = 1)
    (hκ : κ ∈ Iwahori k n p₀ q) : simple ψ p₀ q (atInfinity c * (u * κ)) ≠ 0 := by
  rw [simple_eq hψ hn c hu hu' hκ, ← norm_ne_zero_iff, norm_mul, norm_affine_eq_one]
  simp

theorem simple_translate (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) (c : GL (Fin n) ℂ) (hu : u ∈ Uni k n) (hu' : infPart u = 1)
    (hκ : κ ∈ Iwahori k n p₀ q) (g : G k n) :
    simple ψ p₀ q (atInfinity c * (u * g * κ)) = generic ψ u * affine ψ p₀ κ * simple ψ p₀ q g := by
  have key (c c' : GL (Fin n) ℂ) (u u' κ κ' : G k n) (h : infPart u = 1) :
      atInfinity c * (u * (atInfinity c' * (u' * κ')) * κ) = atInfinity (c * c') * (u * u' * (κ' * κ)) := by
    simp only [map_mul, mul_assoc, (commute_atInfinity c' h).left_comm]
  by_cases h : simple ψ p₀ q g = 0
  · rw [h, mul_zero]
    by_contra ne
    obtain ⟨c', u', κ', h1, h2, h3, e⟩ := exists_of_simple_ne_zero ne
    refine simple_ne_zero hψ hn (c⁻¹ * c') (mul_mem (inv_mem hu) h1) (by simp [hu', h2]) (mul_mem h3 (inv_mem hκ)) ?_
    rw [← key _ _ _ _ _ _ (by simp [hu']), ← e, ← h]
    simp [mul_assoc, (commute_atInfinity c hu').left_comm]
  · obtain ⟨c', u', κ', h1, h2, h3, rfl⟩ := exists_of_simple_ne_zero h
    rw [key _ _ _ _ _ _ hu', simple_eq hψ hn _ (mul_mem hu h1) (by simp [hu', h2]) (mul_mem h3 hκ), simple_eq hψ hn _ h1 h2 h3,
      generic_mul hu h1, affine_mul_Iwahori hψ hn h3 hκ]
    ring

theorem affine_one_eq (hn : 3 ≤ n) : affine ψ p₀ (1 : G k n) = 1 := by rw [affine_of_mem_Uni hn (one_mem _), generic_one]

theorem simple_atInfinity_mul (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) (c : GL (Fin n) ℂ) (g : G k n) :
    simple ψ p₀ q (atInfinity c * g) = simple ψ p₀ q g := by
  simpa [affine_one_eq hn] using simple_translate (q := q) hψ hn c (one_mem _) (map_one _) (one_mem _) g

theorem simple_mul_atInfinity (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) (g : G k n) (c : GL (Fin n) ℂ) :
    simple ψ p₀ q (g * atInfinity c) = simple ψ p₀ q g := by
  rw [← part_mul_part_compl {none} g, part_none, mul_assoc,
    ← (commute_atInfinity c (mem_At_finite_iff.1 (part_mem_At _ g))).eq]
  simp only [simple_atInfinity_mul hψ hn]

theorem simple_Uni_mul (hψ : IsChar p₀ ψ) (hn : 3 ≤ n) (hu : u ∈ Uni k n) (hu' : infPart u = 1) (g : G k n) :
    simple ψ p₀ q (u * g) = generic ψ u * simple ψ p₀ q g := by
  simpa [affine_one_eq hn] using simple_translate (q := q) hψ hn 1 hu hu' (one_mem _) g

end AutomorphicGLn.Family.Spectral
