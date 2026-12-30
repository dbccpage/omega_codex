import Gln.GaussianModel.TensorProducts.Cycles.Defs
import Gln.GaussianModel.TensorProducts.LocalCalculus.Rules

noncomputable section
open Grand.Limit GaussianTensorProducts.Cycle
namespace GaussianTensorProducts

section
variable {A B F P : Type} [CommRing A] [CommRing B] [FunLike F A B] [RingHomClass F A B] {X Y : Loc P}

@[simp] theorem Cycle.map_theta (f : F) (x y j) : f (theta x y j) = theta (f x) (f y) j := by induction j <;> simp_all [theta]

@[simp] theorem Cycle.map_rest (f : F) (x y j) : f (rest x y j) = rest (f x) (f y) j := by induction j <;> simp_all [rest]

protected theorem Step.theta (a : Step X) (b : Step Y) : ∀ j, Step (theta X Y j) | 0 => .zero | j + 1 => (a.mul (a.theta b j)).add (b.pow j)

protected theorem Step.rest (a : Step X) (b : Step Y) : ∀ j, Step (rest X Y j) | 0 => .zero | j + 1 => (a.mul (a.rest b j)).add (a.theta b j)

protected theorem Homog.theta (a : Homog 1 X) (b : Homog 1 Y) : ∀ j, Homog j (theta X Y (j + 1))
  | 0 => by simpa [theta] using Homog.one
  | j + 1 => ((a.mul (a.theta b j)).cast (add_comm ..)).add (b.pow _)

protected theorem Homog.rest (a : Homog 1 X) (b : Homog 1 Y) : ∀ j, Homog j (rest X Y (j + 2))
  | 0 => by simpa [rest, theta] using Homog.one
  | j + 1 => ((a.mul (a.rest b j)).cast (add_comm ..)).add (a.theta b _)

variable (j : ℕ) (w w' : P → ℂ) (x E : P → ℝ)

protected theorem Step.test : Step (test j w x E) := .add (.mul (by tame) (.theta (by tame) (by tame) _)) (.mul (by tame) (.rest (by tame) (by tame) _))

@[simp] theorem test_rank_zero : test 0 w x E = 0 := by simp [test, theta, rest]

theorem test_rank_one : test 1 w x E = cut E * lab w := by simp [test, theta, rest]

theorem homog_test : Homog (j - 1) (test j w x E) := by
  have a := (Homog.cut E).mul (.lab w)
  have b := (Homog.dv x).sub (.dv E)
  obtain _ | _ | j := j
  · exact test_rank_zero w x E ▸ .zero
  · exact test_rank_one w x E ▸ a
  exact ((a.mul (.theta (.dv x) b _)).cast (by omega)).add (((Homog.divisorCondition _).mul (.rest (.dv x) b _)).cast (by omega))

@[simp] theorem conj_test : Loc.conj (test j w x E) = test j (fun p => starRingEnd ℂ (w p)) x E := by simp [test]

@[simp] theorem pull_test (f : P → P) (j : ℕ) (w : P → ℂ) (x E : P → ℝ) :
    Loc.pull f (test j w x E) = test j (fun p => w (f p)) (fun p => x (f p)) fun p => E (f p) := by simp [test]

@[simp] theorem test_zero : test j (fun _ => 0) x E = 0 := by simp [test]

theorem test_add : test j (fun p => w p + w' p) x E = test j w x E + test j w' x E := by simp only [test, add_mul, complexDivisor_add, label_add₂]; ring

theorem test_sub : test j (fun p => w p - w' p) x E = test j w x E - test j w' x E := by simp only [test, sub_mul, complexDivisor_sub, label_sub₂]; ring

theorem test_const_mul (c : ℂ) : test j (fun p => c * w p) x E = c • test j w x E := by simp [test, mul_assoc, complexDivisor_mul, label_const_mul]

theorem test_sum {J : Type*} (s : Finset J) (w : J → P → ℂ) : test j (fun p => ∑ a ∈ s, w a p) x E = ∑ a ∈ s, test j (w a) x E := by
  induction s using Finset.cons_induction <;> simp_all [test_add]

end

namespace Theory
variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R Q δ : ι → ℝ} {𝒯 : Theory R P} {x x' E E' U V ϑ : ι → P → ℝ} {w w' θ u : ι → P → ℂ}
  {S : ι → Set P} {C X Y X' Y' : ι → Loc P}

protected theorem Tame.theta (a : 𝒯.Tame X) (b : 𝒯.Tame Y) : ∀ j, 𝒯.Tame fun i => theta (X i) (Y i) j
  | 0 => .zero | j + 1 => (a.mul (a.theta b j)).add (b.pow j)

protected theorem Tame.rest (a : 𝒯.Tame X) (b : 𝒯.Tame Y) : ∀ j, 𝒯.Tame fun i => rest (X i) (Y i) j
  | 0 => .zero | j + 1 => (a.mul (a.rest b j)).add (a.theta b j)

protected theorem Cong.theta (a : 𝒯.Cong C X X') (b : 𝒯.Cong C Y Y') : ∀ j, 𝒯.Cong C (fun i => theta (X i) (Y i) j) fun i => theta (X' i) (Y' i) j
  | 0 => .refl .zero | j + 1 => (a.mul (a.theta b j)).add (b.pow j)

protected theorem Cong.rest (a : 𝒯.Cong C X X') (b : 𝒯.Cong C Y Y') : ∀ j, 𝒯.Cong C (fun i => rest (X i) (Y i) j) fun i => rest (X' i) (Y' i) j
  | 0 => .refl .zero | j + 1 => (a.mul (a.rest b j)).add (a.theta b j)

protected theorem IsTest.theta (a : 𝒯.IsTest ϑ X) (b : 𝒯.IsTest ϑ Y) : ∀ j, 𝒯.IsTest ϑ fun i => theta (X i) (Y i) j
  | 0 => .zero a.slim | j + 1 => (a.mul (a.theta b j)).add (b.pow j)

protected theorem IsTest.rest (a : 𝒯.IsTest ϑ X) (b : 𝒯.IsTest ϑ Y) : ∀ j, 𝒯.IsTest ϑ fun i => rest (X i) (Y i) j
  | 0 => .zero a.slim | j + 1 => (a.mul (a.rest b j)).add (a.theta b j)

macro_rules | `(tactic| tame) => `(tactic| (intros; first
  | with_reducible assumption | tame_by Step.theta | tame_by Step.rest | tame_by Step.test | tame_by Theory.Tame.theta | tame_by Theory.Tame.rest
  | tame_by IsTest.theta | tame_by IsTest.rest))

theorem Null.times (a : 𝒯.Null X) (Y : ι → Loc P) (b : 𝒯.Tame Y := by tame) : 𝒯.Null fun i => X i * Y i := a.mul b

theorem Null.null_dvc_sub_dvc (e : ∀ i, ∀ p ∈ 𝒯.good i, w i p = w' i p) : 𝒯.Null fun i => divisorCondition (w i) - divisorCondition (w' i) :=
  (Null.divisorCondition (w := fun i p => w i p - w' i p) (.of_eq_zero fun i p m => sub_eq_zero.2 (e i p m))).congr fun _ => complexDivisor_sub ..

theorem Lives.above (s : 𝒯.Slim V) (e : 𝒯.Slim E) : 𝒯.Lives (fun i => {p | E i p < V i p}) fun i => cut (V i) * (1 - cut (E i)) :=
  .of_tame (by tame) fun i p _ h s => by
    by_cases k : s < V i p
    · simp [cut, k.trans_le (not_lt.1 h)]
    simp [cut, k]

theorem Slim.null_test (s : 𝒯.Slim E) (g : 𝒯.Good x) (d : Negligible R δ) (le : ∀ i, ∀ p ∈ 𝒯.good i, 0 < E i p → ‖w i p‖ ≤ δ i) (j) :
    𝒯.Null fun i => test j (w i) (x i) (E i) := by
  classical
  have a : 𝒯.Null fun i => cut (E i) * lab (w i) := ((Null.faint (w := fun i p => if 0 < E i p then w i p else 0) ⟨_, d.abs, fun i p m => by
    dsimp only; split_ifs with h; exacts [(le i p m h).trans (le_abs_self _), by simp]⟩).mul_left (.cut s)).congr_good (by tame) fun i p _ t => by
      by_cases h : t < E i p
      · simp [show 0 < E i p from t.2.trans_lt h]
      simp [cut, h]
  have b : 𝒯.Null fun i => divisorCondition fun p => w i p * E i p := ((a.integ s).sub (.null_dvc_sub_dvc (w := fun i p => w i p * max (E i p) 0) (w' := fun i p => w i p * E i p)
    fun i p m => by simp [s.nonneg i p m])).congr fun _ => by rw [integral_cut_mul_label, sub_sub_cancel]
  exact (a.mul (by tame)).add (b.mul (by tame))

namespace Label
variable (l : 𝒯.Label E w)
include l

theorem lives : 𝒯.Lives (fun i => {p | w i p ≠ 0 ∧ 0 < E i p}) fun i => cut (E i) * lab (w i) := .of_tame l.isTest.tame fun i p _ h s => by
  by_cases z : w i p = 0
  · simp [z]
  simp [cut, show ¬s < E i p from fun k => h ⟨z, s.2.trans_lt k⟩]

theorem goodComplex_label_mul : 𝒯.GoodComplex fun i p => w i p * E i p :=
  l.good l.isTest.slim.good (.const (1 : ℝ)) fun i p m => by simp [abs_of_nonneg (l.isTest.slim.nonneg i p m)]

theorem exists_le : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i, ∀ p ∈ 𝒯.good i, ‖w i p * E i p‖ ≤ Q i * E i p := l.bounded.imp fun Q => .imp_right fun h i p m => by
  obtain e | z := (l.isTest.slim.nonneg i p m).eq_or_lt
  · simp [← e]
  simpa [abs_of_pos z, z] using h i p m z

theorem vertical : 𝒯.Vertical fun i p => ‖w i p * E i p‖ :=
  let ⟨_, b, h⟩ := l.exists_le; (Below.of_le_mul b fun i p m => (abs_norm _).trans_le (h i p m)).trans l.isTest.slim.vertical

theorem lives_complexDivisor : 𝒯.Lives (fun i => {p | w i p ≠ 0 ∧ 0 < E i p}) fun i => divisorCondition fun p => w i p * E i p :=
  (Lives.divisorCondition l.goodComplex_label_mul l.vertical).mono fun i p m h => ⟨left_ne_zero_of_mul h, (l.isTest.slim.nonneg i p m).lt_of_ne' (by simpa using right_ne_zero_of_mul h)⟩

theorem lives_sub (l' : 𝒯.Label E' w') :
    𝒯.Lives (fun i => {p | w i p * E i p ≠ w' i p * E' i p}) fun i => divisorCondition (fun p => w i p * E i p) - divisorCondition fun p => w' i p * E' i p :=
  ((Lives.divisorCondition (l.goodComplex_label_mul.sub l'.goodComplex_label_mul) ((l.vertical.add l'.vertical).of_le fun _ _ _ => (abs_norm _).trans_le (norm_sub_le ..))).mono
    fun _ _ _ => sub_ne_zero.1).congr fun _ => complexDivisor_sub ..

theorem of_le (s : 𝒯.Slim V) (le : ∀ i, ∀ p ∈ 𝒯.good i, V i p ≤ E i p) : 𝒯.Label V w := l.mono s (.const (1 : ℝ)) (by simpa)

theorem exchange_self : 𝒯.Null fun i => cut (E i) * (lab (w i) * dv (E i) - divisorCondition fun p => w i p * E i p) :=
  l.exchange l.isTest.slim.good (.const (1 : ℝ)) fun i p m => by simp [abs_of_nonneg (l.isTest.slim.nonneg i p m)]

theorem null_cut_mul_lab_mul_dvc_sub (g : 𝒯.GoodComplex u) (b : Bounded R Q) (le : ∀ i, ∀ p ∈ 𝒯.good i, ‖u i p‖ ≤ Q i * E i p) :
    𝒯.Null fun i => cut (E i) * (lab (w i) * divisorCondition (u i) - divisorCondition fun p => w i p * u i p) := by
  refine ((l.exchange g.re b fun i p m => (Complex.abs_re_le_norm _).trans (le i p m)).add
    ((l.exchange g.im b fun i p m => (Complex.abs_im_le_norm _).trans (le i p m)).smul (.const Complex.I))).congr fun i => ?_
  have (p : P) : w i p * u i p = w i p * (u i p).re + .I * (w i p * (u i p).im) := by linear_combination -w i p * Complex.re_add_im (u i p)
  rw [dvc_eq_dv_re_add_I_smul_dv_im (u i), funext this, complexDivisor_add, complexDivisor_mul]; simp only [Algebra.smul_def]; ring

theorem mul_null (a : 𝒯.Null X) (h : ∀ i, ∀ p ∈ 𝒯.good i, ∀ s : NNReal, E i p ≤ s → X i p s = 0) : 𝒯.Null fun i => lab (w i) * X i :=
  (a.mul_left l.isTest.tame).congr_good (fun i => .mul (.lab _) (a.tame.step i)) fun i p m s => by
    by_cases k : s < E i p
    · simp [cut, k]
    simp [h i p m s (not_lt.1 k)]

theorem lives_test (g : 𝒯.Good x) (j) : 𝒯.Lives (fun i => {p | w i p ≠ 0 ∧ 0 < E i p}) fun i => test j (w i) (x i) (E i) :=
  have := l.isTest.slim; (l.lives.mul_right (by tame)).add (l.lives_complexDivisor.mul_right (by tame))

theorem test_shift (g : 𝒯.Good x) (g' : 𝒯.Good x') (e : 𝒯.Null fun i => dv (x i) - dv (x' i)) (j) :
    𝒯.Null fun i => test j (w i) (x i) (E i) - test j (w i) (x' i) (E i) := by
  have a {C} (t : 𝒯.Tame C) : 𝒯.Cong C (fun i => dv (x i)) fun i => dv (x' i) := ⟨.dv g, .dv g', e.mul_left t⟩
  have b {C} (t : 𝒯.Tame C) := (a t).sub (.refl (.dv l.isTest.slim.good))
  exact (((a l.lives.tame).theta (b l.lives.tame) j).null.add ((a l.lives_complexDivisor.tame).rest (b l.lives_complexDivisor.tame) j).null).congr fun i => by unfold test; ring

theorem test_congr (l' : 𝒯.Label E' w') (g : 𝒯.Good x) (g' : 𝒯.Good x') (v : 𝒯.Vertical fun i p => x i p - x' i p) (k : 𝒯.Lives S X)
    (e : ∀ i, ∀ p ∈ 𝒯.good i, p ∈ S i → w i p * E i p = 0 ∧ w' i p * E' i p = 0 ∨ w i p = w' i p ∧ x i p = x' i p ∧ E i p = E' i p) (j) :
    𝒯.Null fun i => X i * (test j (w i) (x i) (E i) - test j (w' i) (x' i) (E' i)) := by
  have s := l.isTest.slim
  have s' := l'.isTest.slim
  have key {C} (t : 𝒯.Lives (fun i => {p | w' i p ≠ 0 ∧ 0 < E' i p}) C) : 𝒯.Cong (fun i => X i * C i) (fun i => dv (x i)) (fun i => dv (x' i)) ∧
      𝒯.Cong (fun i => X i * C i) (fun i => dv (E i)) fun i => dv (E' i) := by
    have h (i p m) (z : p ∈ S i ∩ {p | w' i p ≠ 0 ∧ 0 < E' i p}) :=
      (e i p m z.1).resolve_left fun h => mul_ne_zero z.2.1 (Complex.ofReal_ne_zero.2 z.2.2.ne') h.2
    exact ⟨⟨.dv g, .dv g', (((k.mul t).mul (.vertical (g.sub g') v)).null fun i p m z => z.2 (sub_eq_zero.2 (h i p m z.1).2.1)).congr fun _ => by rw [divisor_sub₂]⟩,
      .dv s.good, .dv s'.good, (((k.mul t).mul (.vertical (s.good.sub s'.good) (s.vertical.sub s'.vertical))).null fun i p m z =>
        z.2 (sub_eq_zero.2 (h i p m z.1).2.2)).congr fun _ => by rw [divisor_sub₂]⟩
  obtain ⟨a, b⟩ := key l'.lives
  obtain ⟨a', b'⟩ := key l'.lives_complexDivisor
  have zero {w : P → ℂ} {E : P → ℝ} {p} (h : w p * E p = 0) (s) : (cut E * lab w) p s = 0 := by
    obtain h | h := mul_eq_zero.1 h
    · simp [h]
    simp [cut, Complex.ofReal_eq_zero.1 h]
  have c := (k.mul (.of_tame (S := fun i => (S i)ᶜ) (l.lives.tame.sub l'.lives.tame) fun i p m z s => by
    obtain h | h := e i p m (not_not.1 z)
    · simp only [Pi.sub_apply, zero h.1, zero h.2, sub_self]
    simp [cut, h.1, h.2.2])).null fun _ _ _ z => z.2 z.1
  have d := (k.mul (l.lives_sub l')).null fun i p m z => z.2 (by obtain ⟨x, y⟩ | ⟨x, -, y⟩ := e i p m z.1 <;> rw [x, y])
  exact ((((a.theta (a.sub b) j).null.add (a'.rest (a'.sub b') j).null).add (c.times fun i => theta (dv (x i)) (dv (x i) - dv (E i)) j)).add
    (d.times fun i => rest (dv (x i)) (dv (x i) - dv (E i)) j)).congr fun i => by unfold test; ring

theorem test_near (l' : 𝒯.Label E' w') (g : 𝒯.Good x) (g' : 𝒯.Good x') (v : 𝒯.Vertical fun i p => x i p - x' i p) (k : 𝒯.Lives S X) (d : Negligible R δ)
    (e : ∀ i, ∀ p ∈ 𝒯.good i, p ∈ S i → (0 < E i p → ‖w i p‖ ≤ δ i) ∧ (0 < E' i p → ‖w' i p‖ ≤ δ i) ∨ ‖w i p - w' i p‖ ≤ δ i ∧ x i p = x' i p ∧ E i p = E' i p)
    (j) : 𝒯.Null fun i => X i * (test j (w i) (x i) (E i) - test j (w' i) (x' i) (E' i)) := by
  have (i : ι) (p : P) : ∃ a b : ℂ, p ∈ 𝒯.good i → (0 < E i p → ‖w i p - a‖ ≤ |δ i|) ∧ (0 < E' i p → ‖w' i p - b‖ ≤ |δ i|) ∧
      (p ∈ S i → a * E i p = 0 ∧ b * E' i p = 0 ∨ a = b ∧ x i p = x' i p ∧ E i p = E' i p) := by
    by_cases m : p ∈ 𝒯.good i ∧ p ∈ S i
    · obtain h | h := e i p m.1 m.2
      · exact ⟨0, 0, fun _ => by simpa using ⟨fun z => (h.1 z).trans (le_abs_self _), fun z => (h.2 z).trans (le_abs_self _)⟩⟩
      exact ⟨w' i p, w' i p, fun _ => ⟨fun _ => h.1.trans (le_abs_self _), by simp, fun _ => .inr ⟨rfl, h.2⟩⟩⟩
    exact ⟨w i p, w' i p, fun z => ⟨by simp, by simp, fun y => (m ⟨z, y⟩).elim⟩⟩
  choose a b h h' e using this
  exact (((l.near d.abs h).test_congr (l'.near d.abs h') g g' v k e j).add
    (((l.isTest.slim.null_test g d.abs h j).sub (l'.isTest.slim.null_test g' d.abs h' j)).mul k.tame)).congr fun i => by simp only [test_sub]; ring

theorem cut_test (g : 𝒯.Good x) (j : ℕ) : 𝒯.Null fun i => cut (E i) * (test (j + 1) (w i) (x i) (E i) - lab (w i) * ((j + 1) * dv (x i) ^ j)) := by
  have s := l.isTest.slim
  refine (l.exchange_self.times fun i => -rest (dv (x i)) (dv (x i) - dv (E i)) (j + 1)).congr fun i => ?_
  rw [← theta_add_rest (dv (x i)) (dv (x i) - dv (E i)), test]
  linear_combination -lab (w i) * theta (dv (x i)) (dv (x i) - dv (E i)) (j + 1) * cut_mul_self (E i)

theorem test_trunc (l' : 𝒯.Label E' w) (g : 𝒯.Good x) (s : 𝒯.Slim V) (e : ∀ i, ∀ p ∈ 𝒯.good i, min (V i p) (E i p) = min (V i p) (E' i p)) (j) :
    𝒯.Null fun i => cut (V i) * (test j (w i) (x i) (E i) - test j (w i) (x i) (E' i)) := by
  obtain _ | j := j
  · simpa using Null.zero
  have a := l.isTest.slim
  have b := l'.isTest.slim
  have h := l.test_congr l' g g (by simpa using Below.zero) (.above s (a.min b)) (fun i p m (z : min (E i p) (E' i p) < V i p) => .inr ⟨rfl, rfl, by have := e i p m; grind⟩) (j + 1)
  exact (h.add (((l.cut_test g j).times fun i => cut (V i) * cut (E' i)).sub ((l'.cut_test g j).times fun i => cut (V i) * cut (E i)))).congr
    fun i => by rw [cut_min]; ring

theorem isTest_test (g : 𝒯.Good x) (s : 𝒯.Slim ϑ) {j} (wall : 𝒯.Null fun i =>
      cut (E i) * lab (w i) * cut (fun p => min (E i p) (max (2 * ϑ i p - E i p) 0)) * theta (dv (x i)) (dv (x i) - dv (E i)) j) :
    𝒯.IsTest ϑ fun i => test j (w i) (x i) (E i) := by
  have e := l.isTest.slim
  have m := e.min s
  have a := (l.of_le m (by simp)).isTest.mul (Y := fun i => theta (dv (x i)) (dv (x i) - dv (E i)) j) (by tame)
  refine ((IsTest.jump s e a (wall.congr fun i => ?_)).add ((IsTest.divisorCondition s l.goodComplex_label_mul).mul (Y := fun i => rest (dv (x i)) (dv (x i) - dv (E i)) j) (by tame))).congr
    fun i => by rw [test, mul_assoc]
  rw [mul_right_comm (cut (E i)), mul_comm (cut (E i)), cut_mul_of_le fun _ => min_le_left .., mul_assoc]

omit l in
theorem label_mul_test (k : 𝒯.Label U θ) (l : 𝒯.Label E w) (l' : 𝒯.Label E w') (g : 𝒯.Good x)
    (e : ∀ i, ∀ p ∈ 𝒯.good i, 0 < U i p → 0 < E i p → w' i p = θ i p * w i p) (j) :
    𝒯.Null fun i => cut (U i) * (lab (θ i) * test j (w i) (x i) (E i) - test j (w' i) (x i) (E i)) := by
  have s := l.isTest.slim
  have u := k.isTest.slim
  have low {w} (l : 𝒯.Label E w) := l.of_le (u.min s) (by simp)
  have a : 𝒯.Null fun i => cut (U i) * cut (E i) * (lab (θ i) * lab (w i) - lab (w' i)) := .of_zero (by tame) fun i p m t => by
    simp only [Pi.mul_apply, cut]
    split_ifs with x y <;> simp
    simp [e i p m (t.2.trans_lt x) (t.2.trans_lt y)]
  have b {w} (l : 𝒯.Label E w) := (l.exchange_self.mul (.cut u)).sub
    (((Lives.above u s).mul (l.lives_sub (low l))).null fun i p _ z => z.2 (by rw [min_eq_right (le_of_lt z.1)]))
  obtain ⟨Q, q, le⟩ := (low l).exists_le
  have c := (k.null_cut_mul_lab_mul_dvc_sub (low l).goodComplex_label_mul q.abs fun i p m => (le i p m).trans
    (mul_le_mul (le_abs_self _) (min_le_left ..) ((u.min s).nonneg i p m) (abs_nonneg _))).add
    ((Null.null_dvc_sub_dvc (𝒯 := 𝒯) (w := fun i p => θ i p * (w i p * min (U i p) (E i p))) (w' := fun i p => w' i p * min (U i p) (E i p)) fun i p m => by
      obtain z | z := ((u.min s).nonneg i p m).eq_or_lt
      · simp [← z]
      rw [e i p m (lt_min_iff.1 z).1 (lt_min_iff.1 z).2, mul_assoc]).mul (.cut u))
  have d := k.mul_null (b l) fun i p _ t h => by simp [cut_apply (U := U i), h.not_gt]
  exact ((a.times fun i => theta (dv (x i)) (dv (x i) - dv (E i)) j).add (((((a.times fun i => dv (E i)).sub d).add (b l')).add
    (c.times fun i => 1 - cut (E i))).times fun i => rest (dv (x i)) (dv (x i) - dv (E i)) j)).congr fun i => by unfold test; ring

end Label
end GaussianTensorProducts.Theory
