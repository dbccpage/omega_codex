import Gln.GaussianModel.TensorProducts.LocalCalculus.Global
import Gln.GaussianModel.TensorProducts.Base.GoodBands

noncomputable section
namespace GaussianTensorProducts.Number
open Grand Grand.Limit Real Theory

variable {I P ι κ : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R : ι → ℝ} {𝒯 : Theory R P} {S S' : ι → Set P}
  {ϑ ϑ' W W' V V' B B' u u' f : ι → P → ℝ} {X X' : ι → Loc P} {y y' : ι → Cls P}

structure IsSupportedTest (𝒯 : Theory R P) (S : ι → Set P) (ϑ : ι → P → ℝ) (X : ι → Loc P) : Prop where
  test : 𝒯.full.IsTest ϑ X
  lives : 𝒯.full.Lives S X

structure Fits (𝒯 : Theory R P) (S : ι → Set P) (ϑ W : ι → P → ℝ) : Prop where
  good : 𝒯.full.Good W
  le : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i, ∀ p ∈ 𝒯.good i, p ∈ S i → |W i p| ≤ Q i * ϑ i p

theorem slim_abs_of_good (g : 𝒯.full.Good W) : 𝒯.full.Slim fun i p => |W i p| := .abs g g.size

theorem good_min (a : 𝒯.full.Good u) (b : 𝒯.full.Good u') : 𝒯.full.Good fun i p => min (u i p) (u' i p) := a.min b (a.size.min b.size)

theorem good_max (a : 𝒯.full.Good u) (b : 𝒯.full.Good u') : 𝒯.full.Good fun i p => max (u i p) (u' i p) := a.max b (a.size.max b.size)

theorem Fits.of_le (h : Fits 𝒯 S ϑ W) (g : 𝒯.full.Good W') {c : ι → ℝ} (b : Bounded R c) (l : ∀ i, ∀ p ∈ 𝒯.good i, |W' i p| ≤ c i * W i p) : Fits 𝒯 S ϑ W' :=
  let ⟨Q, q, k⟩ := h.le
  ⟨g, fun i => |c i| * Q i, by bounded, fun i p m s => by grw [l i p m, le_abs_self (c i * _), abs_mul, k i p m s, mul_assoc]⟩

theorem Fits.of_add (h : Fits 𝒯 S ϑ W) (k : Fits 𝒯 S ϑ W') (g : 𝒯.full.Good V) (e : ∀ i, ∀ p ∈ S i, V i p = W i p + W' i p) : Fits 𝒯 S ϑ V :=
  let ⟨_, q, l⟩ := h.le; let ⟨_, q', l'⟩ := k.le
  ⟨g, _, q.add q', fun i p m s => by grw [e i p s, abs_add_le, l i p m s, l' i p m s, add_mul]⟩

namespace IsSupportedTest

theorem tame (x : IsSupportedTest 𝒯 S ϑ X) : 𝒯.full.Tame X := x.lives.tame

theorem conj (x : IsSupportedTest 𝒯 S ϑ X) : IsSupportedTest 𝒯 S ϑ fun i => Loc.conj (X i) := ⟨x.test.conj, x.lives.conj⟩

theorem comp (x : IsSupportedTest 𝒯 S ϑ X) (e : κ → ι) : IsSupportedTest (𝒯.comp e) (fun k => S (e k)) (fun k => ϑ (e k)) fun k => X (e k) := ⟨x.test.comp e, x.lives.comp e⟩

theorem mul (x : IsSupportedTest 𝒯 S ϑ X) (x' : IsSupportedTest 𝒯 S' ϑ' X') : IsSupportedTest 𝒯 (fun i => S i ∩ S' i) (fun i p => min (ϑ i p) (ϑ' i p)) fun i => X i * X' i :=
  have s := x.test.slim.min x'.test.slim
  ⟨(x.test.of_lives s x.lives fun _ _ _ _ => min_le_left ..).mul (x'.test.of_lives s x'.lives fun _ _ _ _ => min_le_right ..), x.lives.mul x'.lives⟩

theorem fits (x : IsSupportedTest 𝒯 S ϑ X) : Fits 𝒯 S ϑ ϑ := ⟨x.test.slim.good, _, .const 1, fun i p m _ => by simp [abs_of_nonneg (x.test.slim.nonneg i p m)]⟩

variable (x : IsSupportedTest 𝒯 S ϑ X) (a : Fits 𝒯 S ϑ W) (b : Fits 𝒯 S ϑ W')
include x a b

theorem exists_domain : ∃ U, 𝒯.full.IsTest U X ∧ 𝒯.full.Below W U ∧ 𝒯.full.Below W' U := by
  obtain ⟨Q, q, k⟩ := a.le
  obtain ⟨Q', q', k'⟩ := b.le
  have z (i) := big_pos (Q i + Q' i)
  have s := ((slim_abs_of_good a.good).add (slim_abs_of_good b.good)).div_const (c := fun i => big (Q i + Q' i)) (.inv_of_le one_pos fun _ => one_le_big _) fun i => (z i).le
  refine ⟨_, x.test.of_lives s x.lives fun i p m h => ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (z i)]; nlinarith [k i p m h, k' i p m h, le_big (Q i + Q' i), x.test.slim.nonneg i p m]
  all_goals exact .of_le_mul (q.add q').big fun i p _ => by simp [mul_div_cancel₀ _ (z i).ne']

theorem evals_mul (h : Evals R 𝒯.good B X W y) (k : Evals R 𝒯.good B' X' W' y') : Evals R 𝒯.good B' (fun i => dv (W i) * (X i * X' i)) W' fun i => y i * y' i :=
  let ⟨_, t, l, l'⟩ := x.exists_domain a b
  (Evals.mul t l l' h k).congr (fun _ => mul_assoc ..) (fun _ _ _ => rfl) fun _ => rfl

theorem evals_add (h : Evals R 𝒯.good B X W y) (k : Evals R 𝒯.good B X W' y') : Evals R 𝒯.good B X (fun i p => W i p + W' i p) fun i => y i + y' i :=
  let ⟨_, t, l, l'⟩ := x.exists_domain a b
  Evals.add_right (𝒯 := 𝒯.full) t l l' h k

theorem swap (h : Evals R 𝒯.good B (fun i => dv (W' i) * X i) W y) (c : Normed R V) (e : 𝒯.Near W V) (u : Under R V B) (c' : Normed R V') (e' : 𝒯.Near W' V')
    (u' : Under R V' B) : Evals R 𝒯.good B (fun i => dv (W i) * X i) W' y :=
  let ⟨_, t, l, l'⟩ := x.exists_domain a b
  Evals.swap (𝒯 := 𝒯.full) t l l' h c e u c' e' u'

theorem right (h : Evals R 𝒯.good B (fun i => dv (u i) * X i) W y) (g : 𝒯.full.Good u) (e : ∀ i, ∀ p ∈ 𝒯.good i, p ∈ S i → u i p ≠ 0 → W i p = W' i p) :
    Evals R 𝒯.good B (fun i => dv (u i) * X i) W' y := by
  obtain ⟨U, t, l, l'⟩ := x.exists_domain a b
  have t' := (IsTest.dv t.slim g).mul t
  have := t'.evals_lives (B := B) (l.sub l') (a.good.sub b.good) (((Lives.vertical g g.size).mul x.lives).mul_left (.cut t.slim))
    (.of_eq_zero fun i p m => sub_eq_zero.2 (e i p m.1 m.2.2 m.2.1))
  exact (Evals.sub_right t' l (l.sub l') h this).congr (fun _ => rfl) (fun _ _ _ => sub_sub_cancel ..) fun _ => sub_zero _

theorem congr_right (h : Evals R 𝒯.good B X W y) (e : ∀ i, ∀ p ∈ 𝒯.good i, p ∈ S i → W i p = W' i p) : Evals R 𝒯.good B X W' y := by
  obtain ⟨U, t, l, l'⟩ := x.exists_domain a b
  have := t.evals_lives (B := B) (l.sub l') (a.good.sub b.good) (x.lives.mul_left (.cut t.slim)) (.of_eq_zero fun i p m => sub_eq_zero.2 (e i p m.1 m.2))
  exact (Evals.sub_right t l (l.sub l') h this).congr (fun _ => rfl) (fun _ _ _ => sub_sub_cancel ..) fun _ => sub_zero _

theorem evals_sub (h : Evals R 𝒯.good B X W y) (k : Evals R 𝒯.good B X W' y') : Evals R 𝒯.good B X (fun i p => W i p - W' i p) fun i => y i - y' i :=
  let ⟨_, t, l, l'⟩ := x.exists_domain a b
  Evals.sub_right (𝒯 := 𝒯.full) t l l' h k

omit b in
theorem exists_evals (c : Normed R V) (e : 𝒯.Near W V) (u : Under R V B) : ∃ y, Evals R 𝒯.good B X W y :=
  let ⟨_, t, l, _⟩ := x.exists_domain a a
  (t.exists_evals l c e u).imp fun _ => And.left

theorem kills (z : 𝒯.full.Null fun i => dv (W i) * X i) (t : 𝒯.full.Tame X') (h : Evals R 𝒯.good B X W y) (k : Evals R 𝒯.good B' X' W' y')
    (o : Over R 𝒯.good B') : IsNegligibleClass R fun i => y i * y' i := by
  have s := slim_abs_of_good b.good
  have e := Evals.null (𝒯 := 𝒯.full) (X' := fun _ => 0) (x.evals_mul a b h k) s (((z.mul t).mul_left (.cut s)).congr fun _ => by ring)
    (.of_le_mul (.const 1) (by simp))
  exact ((e.unique (y' := fun _ => 0) ((e.sub e).congr (by simp) (by simp) (by simp))).negligible_of_error_of_over o).congr (by simp)

end IsSupportedTest

theorem left (h : Evals R 𝒯.good B (fun i => dv (u i) * X i) W y) (t : 𝒯.full.Tame X) (w : 𝒯.full.Good W) (z : 𝒯.full.Null fun i => dv (f i) * X i)
    (g : 𝒯.full.Good fun i p => u i p - u' i p - f i p) (e : ∀ i, ∀ p ∈ 𝒯.good i, W i p ≠ 0 → u i p = u' i p + f i p) :
    Evals R 𝒯.good B (fun i => dv (u' i) * X i) W y := by
  have s := slim_abs_of_good w
  have a := ((Lives.cut s).mul (.vertical g g.size)).null fun i p m k => k.2 (by simp [e i p m (abs_pos.1 k.1)])
  refine Evals.null (𝒯 := 𝒯.full) h s (((a.mul t).add (z.mul_left (.cut s))).congr fun i => ?_) (.of_le_mul (.const 1) (by simp)) fun i => (Step.dv _).mul (t.step i)
  rw [divisor_sub₂, divisor_sub₂]; ring

end GaussianTensorProducts.Number
