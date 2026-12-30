import Gln.GaussianModel.TensorProducts.LocalCalculus.Rules
import Gln.GaussianModel.TensorProducts.LocalCalculus.NegligibleClasses

noncomputable section
namespace GaussianTensorProducts.Values
open Grand.Limit Finset Theory

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ι κ : Type} {R t : ι → ℝ} {𝒯 : Theory R P} {X Y Z : ι → Loc P} {B U V W W' ϑ : ι → P → ℝ}
  {G G' : ι → Set P} {A : ι → Type} {s : ∀ i, Finset (A i)} {c : ι → ℂ}

variable (R G) in
abbrev all : Theory R P := ⟨G, fun _ _ => 0, fun _ => majorant⟩

theorem actual (h : Normed R V) : (all R G).Actual V := h.actual (all R G)
theorem good (h : Normed R V) : (all R G).Good V := (actual h).good
theorem slim (h : (all R G).Good V) (z : ∀ i p, 0 ≤ V i p) : (all R G).Slim V := ⟨h, h.size, fun i p _ => z i p⟩
theorem slim_abs_of_good (h : (all R G).Good V) : (all R G).Slim fun i p => |V i p| := .abs h h.size
theorem add_increment_pos (h : (all R G).Good V) : (all R G).Slim fun i p => max (V i p) 0 := .posPart h h.size
theorem all_le (l : ∀ i, G' i ⊆ G i) : (all R G).TheoryLe (all R G') := ⟨l, .refl, .zero⟩
theorem below_of_le (l : ∀ i, ∀ p ∈ 𝒯.good i, |V i p| ≤ |W i p|) : 𝒯.Below V W := Below.refl.abs.of_le l
theorem under_iff : Under R V B ↔ (all R fun _ => .univ).Below V B := by simp [Under, Below]
theorem under_add (a : Under R V B) (b : Under R W B) : Under R (fun i p => V i p + W i p) B := under_iff.2 ((under_iff.1 a).add (under_iff.1 b))
theorem under_le (a : Under R W B) (l : ∀ i p, |V i p| ≤ |W i p|) : Under R V B := under_iff.2 ((under_iff.1 a).abs.of_le fun i p _ => l i p)

theorem under_sum {V : ∀ i, A i → P → ℝ} (b : Bounded R fun i => (#(s i) : ℝ)) (h : Under (fun x : Σ i, s i => R x.1) (fun x => V x.1 x.2) fun x => B x.1) :
    Under R (fun i p => ∑ a ∈ s i, V i a p) B := under_iff.2 (.sum_finset b (under_iff.1 h))

theorem trim (g : (all R G).Good W) {δ : ι → ℝ} (d : Negligible R δ) :
    (all R G).Slim (fun i p => max (|W i p| - δ i * majorant p) 0) ∧ (all R G).Below W fun i p => max (|W i p| - δ i * majorant p) 0 :=
  ⟨add_increment_pos ((slim_abs_of_good g).good.sub ((good (.const .majorant)).const_mul d.bounded)), 1, δ, .const _, d, fun i p _ => by simp only [Pi.one_apply]; grind⟩

theorem below_min (a : 𝒯.Below W U) (b : 𝒯.Below W V) : 𝒯.Below W fun i p => min (U i p) (V i p) := by
  obtain ⟨⟨Q, δ, q, d, a⟩, Q', δ', q', d', b⟩ := And.intro a b
  refine ⟨_, _, q.max q', d.max d', fun i p g => ?_⟩
  have := majorant_pos p
  obtain e | e := min_choice (U i p) (V i p) <;> simp only [e]
  · refine (a i p g).trans ?_; gcongr <;> simp
  refine (b i p g).trans ?_; gcongr <;> simp

theorem exists_lower {U : (Σ i, s i) → P → ℝ} (g : (all R G).Good W) (u : ((all R G).terms s).Slim U) (h : ((all R G).terms s).Below (fun x => W x.1) U) :
    ∃ V, (all R G).Slim V ∧ (all R G).Below W V ∧ ∀ x, ∀ p ∈ G x.1, V x.1 p ≤ U x p := by
  obtain ⟨Q, δ, q, d, h⟩ := h
  obtain ⟨M, m, one, q⟩ := q.exists_uniform Sigma.fst
  obtain ⟨ε, e, -, d⟩ := d.exists_uniform Sigma.fst
  have pos (i) := one_pos.trans_le (one i)
  refine ⟨_, (trim g e).1.div_const (.inv_of_le one_pos one) fun i => (pos i).le, (trim g e).2.trans (.of_le_mul m fun i p _ => ?_), fun x p g => ?_⟩
  · rw [mul_div_cancel₀ _ (pos i).ne', abs_of_nonneg (le_max_right ..)]
  have z := u.nonneg x p g
  have := majorant_pos p
  refine (div_le_iff₀' (pos _)).2 (max_le (sub_le_iff_le_add.2 ((h x p g).trans ?_)) (mul_nonneg (pos _).le z))
  rw [abs_of_nonneg z]; gcongr
  exacts [le_of_abs_le (q x), le_of_abs_le (d x)]

variable (R G) in
structure Void (X : ι → Loc P) (W : ι → P → ℝ) : Prop where
  step (i) : Step (X i)
  out : ∃ U, (all R G).Slim U ∧ (all R G).Below W U ∧ (all R G).Null fun i => cut (U i) * X i

namespace Void
theorem mono (h : Void R G X W) (l : (all R G).Below V W) : Void R G X V := ⟨h.1, h.2.imp fun _ k => ⟨k.1, l.trans k.2.1, k.2.2⟩⟩
theorem of_le (h : Void R G X W) (l : ∀ i p, |V i p| ≤ |W i p|) : Void R G X V := h.mono (below_of_le fun i p _ => l i p)
theorem of_idle (h : ∀ i, Step (X i)) (z : (all R G).IsNegligibleAtGoodPlaces W) : Void R G X W := ⟨h, _, .zero, .below_of_isNegligibleAtGoodPlaces z, Null.zero.congr (by simp)⟩
protected theorem congr (h : Void R G X W) (e : ∀ i, X i = Y i) : Void R G Y W := funext e ▸ h

protected theorem add : Void R G X W → Void R G Y W → Void R G (fun i => X i + Y i) W
  | ⟨x, _, u, l, a⟩, ⟨y, _, v, m, b⟩ =>
    ⟨fun i => (x i).add (y i), _, u.min v, below_min l m, ((a.mul (.cut v)).add (b.mul (.cut u))).congr fun i => by rw [cut_min]; ring⟩

protected theorem smul (h : Void R G X W) (b : Bounded R c) : Void R G (fun i => c i • X i) W :=
  ⟨fun i => (h.1 i).smul _, h.2.imp fun _ k => ⟨k.1, k.2.1, (k.2.2.smul b).congr fun _ => (mul_smul_comm ..).symm⟩⟩

protected theorem sub (a : Void R G X W) (b : Void R G Y W) : Void R G (fun i => X i - Y i) W := (a.add (b.smul (.const (-1)))).congr fun _ => by module
theorem change (a : Void R G X W) (b : Void R G (fun i => X i - Y i) W) : Void R G Y W := (a.sub b).congr fun _ => sub_sub_cancel ..

protected theorem mul (h : Void R G X W) (y : (all R G).IsTest ϑ Y) (m : (all R G).Below W ϑ) : Void R G (fun i => X i * Y i) W :=
  let ⟨x, _, u, l, a⟩ := h; ⟨fun i => (x i).mul (y.step i), _, u.min y.slim, below_min l m, (a.mul y.tame).congr fun i => by rw [cut_min]; ring⟩

theorem union : Void R G X V → Void R G X W → Void R G X fun i p => V i p + W i p
  | ⟨x, U, u, l, a⟩, ⟨_, U', v, m, b⟩ => by
    refine ⟨x, _, u.max v, (l.trans (Below.refl.of_le fun i p g => ?_)).add (m.trans (Below.refl.of_le fun i p g => ?_)), ((a.add b).sub (a.mul (.cut v))).congr fun i => ?_⟩
    · simp [abs_of_nonneg (u.nonneg i p g)]
    · simp [abs_of_nonneg (v.nonneg i p g)]
    ext p s; by_cases a : s < U i p <;> by_cases b : s < U' i p <;> simp [cut, a, b]

theorem null (h : Void R G X ϑ) (x : (all R G).IsTest ϑ X) : (all R G).Null fun i => cut (ϑ i) * X i := let ⟨_, _, u, l, a⟩ := h; x.null u a l

theorem sum_finset {X : ∀ i, A i → Loc P} (g : (all R G).Good W) (b : Bounded R fun i => (#(s i) : ℝ))
    (h : Void (fun x : Σ i, s i => R x.1) (fun x => G x.1) (fun x => X x.1 x.2) fun x => W x.1) : Void R G (fun i => ∑ a ∈ s i, X i a) W := by
  obtain ⟨x, U, u, l, a⟩ := h
  obtain ⟨V, v, l, le⟩ := exists_lower g u l
  exact ⟨fun i => .sum fun a m => x ⟨i, a, m⟩, V, v, l,
    (Null.sum_finset (𝒯 := all R G) (X := fun i a => cut (V i) * X i a) b (a.lower (v.comp Sigma.fst) x le)).congr fun _ => (mul_sum ..).symm⟩

theorem sum_right {W : ∀ i, A i → P → ℝ} (x : (all R G).IsTest ϑ X) (b : Bounded R fun i => (#(s i) : ℝ)) (m : (all R G).Below (fun i p => ∑ a ∈ s i, W i a p) ϑ)
    (h : Void (fun x : Σ i, s i => R x.1) (fun x => G x.1) (fun x => X x.1) fun x => W x.1 x.2) : Void R G X fun i p => ∑ a ∈ s i, W i a p := by
  obtain ⟨-, U, u, l, a⟩ := h
  obtain ⟨U, rfl⟩ := exists_terms U
  have v := x.slim.min (.sum_finset b u)
  refine ⟨x.step, _, v, below_min m (.sum_finset b (l.trans (Below.refl.of_le fun x p g => ?_))),
    (x.mono v x.step (by simp)).null_sum b u a (Below.refl.of_le fun i p g => by simp [abs_of_nonneg (v.nonneg i p g)])⟩
  exact (abs_of_nonneg (u.nonneg x p g)).trans_le (single_le_sum (f := (U x.1 · p)) (fun a m => u.nonneg ⟨x.1, a, m⟩ p g) x.2.2)

theorem exists_test (h : Void R G (fun i => X i - Y i) W) (y : (all R G).IsTest ϑ Y) (m : (all R G).Below W ϑ) : ∃ U, (all R G).IsTest U X ∧ (all R G).Below W U :=
  let ⟨x, _, u, l, a⟩ := h
  ⟨_, (y.mono (u.min y.slim) y.step (by simp)).congr_null ((a.mul (.cut y.slim)).neg.congr fun i => by rw [cut_min]; ring)
    fun i => by simpa using (x i).add (y.step i), below_min l m⟩

protected theorem comp (h : Void R G X W) (e : κ → ι) : Void (fun k => R (e k)) (fun k => G (e k)) (fun k => X (e k)) fun k => W (e k) :=
  let ⟨x, _, u, l, a⟩ := h; ⟨fun _ => x _, _, u.comp e, l.comp e, a.comp e⟩

theorem shrink (h : Void R G X W) (m : ∀ i, G' i ⊆ G i) : Void R G' X W := let ⟨x, _, u, l, a⟩ := h; ⟨x, _, u.le (all_le m), l.shrink m, a.le (all_le m)⟩

end Void
end GaussianTensorProducts.Values
