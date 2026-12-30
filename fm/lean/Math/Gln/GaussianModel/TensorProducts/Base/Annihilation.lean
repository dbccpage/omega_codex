import Gln.GaussianModel.TensorProducts.Base.GoodBands
import Gln.GaussianModel.TensorProducts.LocalCalculus.Global

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.Limit Real Theory

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R L α Q : ι → ℝ} {𝒯 : Theory R P} {ρ : ℝ} {q : ι → ℕ}
  {u v ϑ B B' V V' W H K : ι → P → ℝ} {X : ι → Loc P} {y y' : ι → Cls P} {T : ι → Set P}

theorem Base.below_min (l : 𝒯.Below W ϑ) (z : ∀ i, ∀ p ∈ 𝒯.good i, 0 ≤ ϑ i p) : 𝒯.Below W fun i p => min |W i p| (ϑ i p) := by
  obtain ⟨Q, δ, b, d, l⟩ := l
  refine ⟨_, _, b.max (.const 1), d.abs, fun i p g => ?_⟩
  have z := z i p g; have := majorant_pos p
  rw [abs_of_nonneg (le_min (abs_nonneg _) z)]
  obtain e | e := min_choice |W i p| (ϑ i p) <;> rw [e]
  · grw [← le_max_right, ← abs_nonneg (δ i)]; simp
  · grw [l i p g, ← le_max_left, ← le_abs_self (δ i), abs_of_nonneg z]

theorem Base.evals_cut (h : Evals R 𝒯.good B X W y) (x : 𝒯.IsTest ϑ X) (l : 𝒯.Below W ϑ) : Evals R 𝒯.good B (fun i => cut (ϑ i) * X i) W y :=
  h.null x.slim (Null.zero.congr fun i => by rw [mul_sub, ← mul_assoc, cut_mul_self, sub_self]) l x.tame.step

namespace Evals
variable (h : Evals R 𝒯.good B X W y) (x : 𝒯.IsTest ϑ X) (l : 𝒯.Below W ϑ) (g : 𝒯.Good W) (o : Over R 𝒯.good B)
include h x l g o

theorem negligible_of_null_mul (gu : 𝒯.Good u) (k : 𝒯.Null fun i => cut (fun p => |W i p|) * dv (u i) * (cut (ϑ i) * X i)) (b : Normed R v) (e : 𝒯.Near u v) :
    IsNegligibleClass R fun i => cl (v i) * y i :=
  ((h.divisor_mul₃ b e).unique (((IsTest.dv x.slim gu).mul x).evals_zero l g ((Slim.abs g (l.trans x.slim.vertical)).min x.slim)
    (k.congr fun i => by rw [cut_min]; ring) (Base.below_min l x.slim.nonneg))).negligible_of_error_of_over o |>.congr fun _ => sub_zero _

theorem negligible_of_null₂ (gu : 𝒯.Good u) (k : 𝒯.Null fun i => cut (fun p => |W i p|) * dv (u i)) (b : Normed R v) (e : 𝒯.Near u v) :
    IsNegligibleClass R fun i => cl (v i) * y i := h.negligible_of_null_mul x l g o gu (k.mul x.tame) b e

variable (r : 𝒯.HasVerticalGraphs L)
include r

theorem negligible_primeFibre_mul (b : Bounded R fun i => (q i : ℝ)) (k : ∀ i, q i ≠ 0) : IsNegligibleClass R fun i => cl (zp (q i)) * y i :=
  h.negligible_of_null₂ x l g o (r.actual_fibreAt b k).good ((r.null_dv_zp b k).mul_left (.cut (.abs g (l.trans x.slim.vertical)))) (r.actual_fibreAt b k).normed .refl

variable (fin : ∀ i, ∀ p ∈ 𝒯.good i, W i p ≠ 0 → z' p = 0)
include fin

theorem negligible_second_primeFibre_mul (b : Bounded R fun i => (q i : ℝ)) (k : ∀ i, q i ≠ 0) : IsNegligibleClass R fun i => cl (zp' (q i)) * y i :=
  h.negligible_of_null₂ x l g o (r.actual_zp' b k).good (r.null_zp' b k (.abs g (l.trans x.slim.vertical)) fun i p m z => fin i p m (abs_ne_zero.1 z))
    (r.actual_zp' b k).normed .refl

theorem negligible_of_near_strip (pos : 0 < ρ) (le : ∀ i, |α i| + 2 * ρ ≤ L i) (b : Normed R v) (e : 𝒯.Near (fun i => strip ρ (α i)) v) : IsNegligibleClass R fun i => cl (v i) * y i :=
  h.negligible_of_null₂ x l g o (r.slim_strip_of_le pos le).good (r.null_strip pos le (.abs g (l.trans x.slim.vertical)) fun i p m z => fin i p m (abs_ne_zero.1 z)) b e

end Evals

namespace Base

variable (𝒯) in
structure Carried (ϑ : ι → P → ℝ) (T : ι → Set P) (X : ι → Loc P) : Prop where
  test : 𝒯.full.IsTest (fun i p => ϑ i p / 2) X
  lives : 𝒯.full.Lives T X

variable (𝒯) in
structure Fit (ϑ : ι → P → ℝ) (T : ι → Set P) (V : ι → P → ℝ) : Prop where
  good : 𝒯.full.Good V
  le : ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i, ∀ p ∈ 𝒯.good i, p ∈ T i → |V i p| ≤ Q i * ϑ i p

namespace Fit

protected theorem add : Fit 𝒯 ϑ T V → Fit 𝒯 ϑ T V' → Fit 𝒯 ϑ T fun i p => V i p + V' i p
  | ⟨g, _, b, l⟩, ⟨g', _, b', l'⟩ => ⟨g.add g', _, b.add b', fun i p m t => by grw [abs_add_le, l i p m t, l' i p m t, add_mul]⟩

protected theorem sub : Fit 𝒯 ϑ T V → Fit 𝒯 ϑ T V' → Fit 𝒯 ϑ T fun i p => V i p - V' i p
  | ⟨g, _, b, l⟩, ⟨g', _, b', l'⟩ => ⟨g.sub g', _, b.add b', fun i p m t => by grw [abs_sub, l i p m t, l' i p m t, add_mul]⟩

theorem const_mul (c : Bounded R Q) : Fit 𝒯 ϑ T V → Fit 𝒯 ϑ T fun i p => Q i * V i p
  | ⟨g, _, b, l⟩ => ⟨g.const_mul c, _, c.abs.mul b, fun i p m t => by grw [abs_mul, l i p m t, mul_assoc]⟩

theorem exists_bounded_truncation (s : 𝒯.full.Slim ϑ) : Fit 𝒯 ϑ T V → ∃ (W : ι → P → ℝ) (Q : ι → ℝ), 𝒯.full.Good W ∧ Bounded R Q ∧
    ∀ i, ∀ p ∈ 𝒯.good i, |W i p| ≤ Q i * ϑ i p ∧ |W i p| ≤ |V i p| ∧ (p ∈ T i → V i p = W i p)
  | ⟨g, Q, b, l⟩ => by
    have k := s.good.const_mul b.abs
    have m := k.min g (k.size.min g.size)
    refine ⟨_, _, k.neg.max m (k.neg.size.max m.size), b.abs, fun i p h => ?_⟩
    have z := mul_nonneg (abs_nonneg (Q i)) (s.nonneg i p h)
    have le := mul_le_mul_of_nonneg_right (le_abs_self (Q i)) (s.nonneg i p h)
    have := l i p h
    generalize |Q i| * ϑ i p = d at z le; generalize Q i * ϑ i p = d' at le this
    exact ⟨by grind, by grind, by grind⟩

end Fit

theorem slim_abs_of_good (g : 𝒯.full.Good V) : 𝒯.full.Slim fun i p => |V i p| := .abs g g.size

namespace Carried

theorem of_cut (x : 𝒯.full.IsTest (fun i p => ϑ i p / 2) X) (l : 𝒯.full.Lives T fun i => cut (fun p => ϑ i p / 2) * X i) :
    Carried 𝒯 ϑ T fun i => cut (fun p => ϑ i p / 2) * X i :=
  ⟨x.congr_null (Null.zero.congr fun i => by rw [mul_sub, ← mul_assoc, cut_mul_self, sub_self]), l⟩

variable (x : Carried 𝒯 ϑ T X)
include x

theorem full_isCuttingDivisor : 𝒯.full.Slim ϑ := (x.test.slim.add x.test.slim).congr fun _ _ _ => add_halves _

theorem label {w} (l : 𝒯.full.Label ϑ w) (e : ∀ i, cut (fun p => ϑ i p / 2) * X i = X i) : Carried 𝒯 ϑ T fun i => lab (w i) * X i :=
  have k := (l.mono x.test.slim (.const 2⁻¹) fun _ _ _ => (div_eq_inv_mul ..).le).isTest
  ⟨k.mul x.test, (x.lives.mul_left k.tame).congr fun i => by rw [mul_assoc, mul_left_comm, e]⟩

theorem domain (f : Fit 𝒯 ϑ T V) (f' : Fit 𝒯 ϑ T V') : ∃ U, 𝒯.full.IsTest U X ∧ 𝒯.full.Below V U ∧ 𝒯.full.Below V' U ∧ 𝒯.full.Below ϑ U := by
  obtain ⟨Q, b, l⟩ := f.le; obtain ⟨Q', b', l'⟩ := f'.le
  have c := ((b.abs.add b'.abs).add (.const 1)).mul (.const 2)
  have one (i) : 1 ≤ (|Q i| + |Q' i| + 1) * 2 := by linarith [abs_nonneg (Q i), abs_nonneg (Q' i)]
  refine ⟨_, x.test.of_lives ((((slim_abs_of_good f.good).add (slim_abs_of_good f'.good)).add x.full_isCuttingDivisor).div_const (.inv_of_le one_pos one) fun _ => by positivity) x.lives
    fun i p g t => ?_, .of_le_mul c fun i p g => ?_, .of_le_mul c fun i p g => ?_, .of_le_mul c fun i p g => ?_⟩ <;> have z := x.full_isCuttingDivisor.nonneg i p g
  · rw [div_le_iff₀' (by positivity)]; grw [l i p g t, l' i p g t, ← le_abs_self, ← le_abs_self]; linarith
  all_goals rw [mul_div_cancel₀ _ (by positivity)]; linarith [abs_nonneg (V i p), abs_nonneg (V' i p), abs_of_nonneg z]

theorem exists_evals (f : Fit 𝒯 ϑ T V) (b : Normed R V) (u : Under R V B) : ∃ y, Evals R 𝒯.good B X V y :=
  let ⟨_, t, l, _⟩ := x.domain f f; (t.exists_evals l b .refl u).imp fun _ => And.left

theorem sub (f : Fit 𝒯 ϑ T V) (f' : Fit 𝒯 ϑ T V') (h : Evals R 𝒯.good B X V y) (k : Evals R 𝒯.good B X V' y') :
    Evals R 𝒯.good B X (fun i p => V i p - V' i p) fun i => y i - y' i := let ⟨_, t, l, l', _⟩ := x.domain f f'; Evals.sub_right (𝒯 := 𝒯.full) t l l' h k

theorem congr (f : Fit 𝒯 ϑ T V) (g : 𝒯.full.Good W) (h : Evals R 𝒯.good B X W y) (e : ∀ i, ∀ p ∈ 𝒯.good i, p ∈ T i → W i p = V i p) :
    Evals R 𝒯.good B X V y := by
  obtain ⟨U, t, l, l', -⟩ := x.domain f ⟨g, f.le.imp fun _ => .imp_right fun l i p m t => e i p m t ▸ l i p m t⟩
  exact (Evals.add_right t l' (l.sub l') h (t.evals_lives (l.sub l') (f.good.sub g) (x.lives.mul_left (.cut t.slim))
    (.of_eq_zero fun i p m => by rw [e i p m.1 m.2, sub_self]))).congr (fun _ => rfl) (fun _ _ _ => add_sub_cancel ..) fun _ => add_zero _

theorem symm (f : Fit 𝒯 ϑ T V) (f' : Fit 𝒯 ϑ T V') (h : Evals R 𝒯.good B X V y) (k : Evals R 𝒯.good B' X V' y') (b : Normed R V) (b' : Normed R V')
    (u : Under R V B) (u' : Under R V' B') (o : Over R 𝒯.good B) : IsNegligibleClass R fun i => cl (V' i) * y i - cl (V i) * y' i :=
  let ⟨_, t, l, l', _⟩ := x.domain f f'
  (Evals.symm t l l' h k b .refl u b' .refl u').negligible_of_error_of_over (NegligibleOn.of_le o fun _ _ _ => (abs_of_nonneg (by positivity)).trans_le (min_le_left ..))

theorem kill (f : Fit 𝒯 ϑ T V) (h : Evals R 𝒯.good B X V y) (o : Over R 𝒯.good B) (b : Normed R u)
    (k : 𝒯.full.Null fun i => cut (fun p => min |V i p| (ϑ i p / 2)) * (dv (u i) * X i)) : IsNegligibleClass R fun i => cl (u i) * y i := by
  obtain ⟨W, Q, g, c, l⟩ := f.exists_bounded_truncation x.full_isCuttingDivisor
  have gu := (b.actual 𝒯).good
  refine Evals.negligible_of_null_mul (𝒯 := 𝒯.full) (x.congr ⟨g, Q, c, fun i p m _ => (l i p m).1⟩ f.good h fun i p m => (l i p m).2.2) x.test
    (.of_le_mul (c.add c) fun i p m => (l i p m).1.trans_eq (by ring)) g o gu ?_ b .refl
  exact (k.lower ((slim_abs_of_good g).min x.test.slim) ((Tame.dv gu).mul x.lives.tame).step fun i p m => min_le_min_right _ (l i p m).2.1).congr
    fun _ => by rw [cut_min]; ring

theorem kill_zero (f : Fit 𝒯 ϑ T V) (h : Evals R 𝒯.good B X V y) (o : Over R 𝒯.good B) (b : Normed R u)
    (e : ∀ i, ∀ p ∈ 𝒯.good i, p ∈ T i → V i p ≠ 0 → u i p = 0) : IsNegligibleClass R fun i => cl (u i) * y i :=
  have g := (b.actual 𝒯).good
  x.kill f h o b <| ((Lives.cut ((slim_abs_of_good f.good).min x.test.slim)).mul ((Lives.vertical g g.size).mul x.lives)).null
    fun i p m k => k.2.1 (e i p m k.2.2 (abs_pos.1 (lt_min_iff.1 k.1.out).1))

theorem null_of_concave {U} (s : 𝒯.full.Slim U) (g : 𝒯.full.Good u) (c : ∀ i, IsConvex (H i)) (c' : ∀ i, IsConvex (K i)) (b : BoundedSize R H)
    (b' : BoundedSize R K) (e : ∀ i, ∀ p ∈ 𝒯.good i, U i p ≠ 0 → H i p + K i p = 0 ∧ (p ∈ T i → u i p = H i p)) :
    𝒯.full.Null fun i => cut (U i) * (dv (u i) * X i) :=
  have a := ((Normed.of_convex c b).actual 𝒯).good
  (((s.null_of_concave a a.size c c' b b' a.size fun i p m z => ⟨rfl, (e i p m z).1⟩).mul x.lives.tame).add
    (((Lives.cut s).mul ((Lives.vertical (g.sub a) (g.sub a).size).mul x.lives)).null fun i p m k => k.2.1 (sub_eq_zero.2 ((e i p m k.1.ne').2 k.2.2)))).congr
    fun _ => by rw [divisor_sub₂]; ring

theorem comp {κ : Type} (e : κ → ι) : Carried (𝒯.comp e) (fun k => ϑ (e k)) (fun k => T (e k)) fun k => X (e k) := ⟨x.test.comp e, x.lives.comp e⟩

end Carried
end Base
end GaussianTensorProducts
