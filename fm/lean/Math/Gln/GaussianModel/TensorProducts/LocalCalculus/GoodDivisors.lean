import Gln.GaussianModel.TensorProducts.LocalCalculus.Defs
import Gln.GaussianModel.TensorProducts.LocalCalculus.Positivity

noncomputable section
namespace GaussianTensorProducts.Theory
open Grand.Limit Finset

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {ι κ J : Type} {R : ι → ℝ} {𝒯 𝒮 : Theory R P} {A : ι → Type} {s : ∀ i, Finset (A i)}
  {u v u' v' U V H : ι → P → ℝ} {c t : ι → ℝ}

namespace IsNegligibleAtGoodPlaces
theorem of_zero (h : ∀ i, ∀ p ∈ 𝒯.good i, u i p = 0) : 𝒯.IsNegligibleAtGoodPlaces u := NegligibleOn.of_eq_zero h
protected theorem zero : 𝒯.IsNegligibleAtGoodPlaces fun _ _ => 0 := of_zero fun _ _ _ => rfl
theorem of_le (h : 𝒯.IsNegligibleAtGoodPlaces v) (l : ∀ i, ∀ p ∈ 𝒯.good i, |u i p| ≤ |v i p|) : 𝒯.IsNegligibleAtGoodPlaces u := NegligibleOn.of_le h l
protected theorem congr (h : 𝒯.IsNegligibleAtGoodPlaces u) (e : ∀ i, ∀ p ∈ 𝒯.good i, u i p = v i p) : 𝒯.IsNegligibleAtGoodPlaces v := NegligibleOn.congr h e
protected theorem add (a : 𝒯.IsNegligibleAtGoodPlaces u) (b : 𝒯.IsNegligibleAtGoodPlaces v) : 𝒯.IsNegligibleAtGoodPlaces fun i p => u i p + v i p := NegligibleOn.add a b
protected theorem sub (a : 𝒯.IsNegligibleAtGoodPlaces u) (b : 𝒯.IsNegligibleAtGoodPlaces v) : 𝒯.IsNegligibleAtGoodPlaces fun i p => u i p - v i p := NegligibleOn.sub a b
protected theorem neg (a : 𝒯.IsNegligibleAtGoodPlaces u) : 𝒯.IsNegligibleAtGoodPlaces fun i p => -u i p := NegligibleOn.neg a
protected theorem abs (a : 𝒯.IsNegligibleAtGoodPlaces u) : 𝒯.IsNegligibleAtGoodPlaces fun i p => |u i p| := a.of_le (by simp)
theorem const_mul (a : 𝒯.IsNegligibleAtGoodPlaces u) (b : Bounded R c) : 𝒯.IsNegligibleAtGoodPlaces fun i p => c i * u i p := NegligibleOn.mul a b
protected theorem comp (a : 𝒯.IsNegligibleAtGoodPlaces u) (e : κ → ι) : (𝒯.comp e).IsNegligibleAtGoodPlaces fun k => u (e k) := NegligibleOn.comp a e
end IsNegligibleAtGoodPlaces

namespace Near
theorem of_eq (e : ∀ i, ∀ p ∈ 𝒯.good i, u i p = v i p) : 𝒯.Near u v := IsNegligibleAtGoodPlaces.of_zero fun i p m => sub_eq_zero.2 (e i p m)
protected theorem refl : 𝒯.Near u u := of_eq fun _ _ _ => rfl
protected theorem symm (a : 𝒯.Near u v) : 𝒯.Near v u := NegligibleOn.symm a
protected theorem trans (a : 𝒯.Near u v) (b : 𝒯.Near v u') : 𝒯.Near u u' := NegligibleOn.triangle a b
protected theorem add (a : 𝒯.Near u u') (b : 𝒯.Near v v') : 𝒯.Near (fun i p => u i p + v i p) fun i p => u' i p + v' i p := (IsNegligibleAtGoodPlaces.add a b).congr fun _ _ _ => by ring
protected theorem sub (a : 𝒯.Near u u') (b : 𝒯.Near v v') : 𝒯.Near (fun i p => u i p - v i p) fun i p => u' i p - v' i p := (IsNegligibleAtGoodPlaces.sub a b).congr fun _ _ _ => by ring
protected theorem neg (a : 𝒯.Near u u') : 𝒯.Near (fun i p => -u i p) fun i p => -u' i p := (IsNegligibleAtGoodPlaces.neg a).congr fun _ _ _ => by ring
protected theorem min (a : 𝒯.Near u u') (b : 𝒯.Near v v') : 𝒯.Near (fun i p => min (u i p) (v i p)) fun i p => min (u' i p) (v' i p) :=
  ((IsNegligibleAtGoodPlaces.abs a).add (IsNegligibleAtGoodPlaces.abs b)).of_le fun _ _ _ => (abs_min_sub_min_le_max ..).trans ((max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)).trans (le_abs_self _))
protected theorem max (a : 𝒯.Near u u') (b : 𝒯.Near v v') : 𝒯.Near (fun i p => max (u i p) (v i p)) fun i p => max (u' i p) (v' i p) := by
  simpa [min_neg_neg] using (a.neg.min b.neg).neg
theorem const_mul (a : 𝒯.Near u u') (b : Bounded R c) : 𝒯.Near (fun i p => c i * u i p) fun i p => c i * u' i p := (IsNegligibleAtGoodPlaces.const_mul a b).congr fun _ _ _ => by ring
protected theorem sum {s : Finset J} {u v : J → ι → P → ℝ} (h : ∀ j ∈ s, 𝒯.Near (u j) (v j)) :
    𝒯.Near (fun i p => ∑ j ∈ s, u j i p) fun i p => ∑ j ∈ s, v j i p := by
  induction s using cons_induction with
  | empty => exact .refl
  | cons j s _ ih => rw [forall_mem_cons] at h; simpa only [sum_cons] using h.1.add (ih h.2)
theorem sum_finset {u v : ∀ i, A i → P → ℝ} (b : Bounded R fun i => (#(s i) : ℝ)) (h : (𝒯.terms s).Near (fun x => u x.1 x.2) fun x => v x.1 x.2) :
    𝒯.Near (fun i p => ∑ a ∈ s i, u i a p) fun i p => ∑ a ∈ s i, v i a p :=
  (NegligibleOn.sum_finset (u := fun i a p => u i a p - v i a p) b h).congr fun _ _ _ => sum_sub_distrib ..
protected theorem comp (a : 𝒯.Near u v) (e : κ → ι) : (𝒯.comp e).Near (fun k => u (e k)) fun k => v (e k) := IsNegligibleAtGoodPlaces.comp a e
theorem idle (a : 𝒯.Near u v) (b : 𝒯.IsNegligibleAtGoodPlaces v) : 𝒯.IsNegligibleAtGoodPlaces u := (IsNegligibleAtGoodPlaces.add a b).congr (by simp)
end Near

namespace Below
theorem of_le_mul (b : Bounded R c) (l : ∀ i, ∀ p ∈ 𝒯.good i, |u i p| ≤ c i * V i p) : 𝒯.Below u V :=
  ⟨_, _, b.abs, .zero, fun i p m => by simpa using (l i p m).trans (le_abs_self _)⟩
protected theorem refl : 𝒯.Below u u := ⟨_, _, .const 1, .zero, by simp⟩
theorem exists_uniform {u V : κ → P → ℝ} {e : κ → ι} (a : (𝒯.comp e).Below u V) : ∃ Q δ : ι → ℝ, Bounded R Q ∧ Negligible R δ ∧ (∀ i, 1 ≤ Q i) ∧ (∀ i, 0 < δ i) ∧
    ∀ k, ∀ p ∈ 𝒯.good (e k), |u k p| ≤ Q (e k) * |V k p| + δ (e k) * majorant p := by
  obtain ⟨_, _, q, d, l⟩ := a
  obtain ⟨Q, q, one, x⟩ := q.exists_uniform e
  obtain ⟨δ, d, z, y⟩ := d.exists_uniform e
  exact ⟨Q, δ, q, d, one, z, fun k p m => (l k p m).trans (by have := majorant_pos p; gcongr; exacts [le_of_abs_le (x k), le_of_abs_le (y k)])⟩
theorem exists_pos (a : 𝒯.Below u V) : ∃ Q δ : ι → ℝ, Bounded R Q ∧ Negligible R δ ∧ (∀ i, 1 ≤ Q i) ∧ (∀ i, 0 < δ i) ∧
    ∀ i, ∀ p ∈ 𝒯.good i, |u i p| ≤ Q i * |V i p| + δ i * majorant p := exists_uniform (e := id) a
theorem of_abs (h : 𝒯.Below v V) (l : ∀ i, ∀ p ∈ 𝒯.good i, |u i p| ≤ |v i p|) : 𝒯.Below u V :=
  let ⟨Q, δ, q, d, h⟩ := h; ⟨Q, δ, q, d, fun i p m => (l i p m).trans (h i p m)⟩
theorem of_add (a : 𝒯.Below u V) (b : 𝒯.Below v V) (l : ∀ i, ∀ p ∈ 𝒯.good i, |U i p| ≤ |u i p| + |v i p|) : 𝒯.Below U V :=
  let ⟨_, _, q, d, h⟩ := a; let ⟨_, _, q', d', k⟩ := b; ⟨_, _, q.add q', d.add d', fun i p m => by linarith [l i p m, h i p m, k i p m]⟩
protected theorem trans (a : 𝒯.Below u U) (b : 𝒯.Below U V) : 𝒯.Below u V := by
  obtain ⟨Q, δ, q, d, one, -, l⟩ := a.exists_pos
  obtain ⟨Q', δ', q', d', l'⟩ := b
  exact ⟨_, _, q.mul q', (q.mul_negligible d').add d, fun i p m => by nlinarith [l i p m, l' i p m, one i]⟩
theorem of_le (h : 𝒯.Below v V) (l : ∀ i, ∀ p ∈ 𝒯.good i, |u i p| ≤ v i p) : 𝒯.Below u V := h.of_abs fun i p m => (l i p m).trans (le_abs_self _)
protected theorem congr (h : 𝒯.Below u V) (e : ∀ i, ∀ p ∈ 𝒯.good i, u i p = v i p) : 𝒯.Below v V := h.of_abs fun i p m => by rw [e i p m]
theorem below_of_isNegligibleAtGoodPlaces (h : 𝒯.IsNegligibleAtGoodPlaces u) : 𝒯.Below u V := let ⟨_, d, l⟩ := h; ⟨_, _, .const 0, d, by simpa using l⟩
theorem idle (a : 𝒯.Below u V) (h : 𝒯.IsNegligibleAtGoodPlaces V) : 𝒯.IsNegligibleAtGoodPlaces u := by
  obtain ⟨_, δ, -, d, l⟩ := a.trans (below_of_isNegligibleAtGoodPlaces (V := fun _ _ => 0) h)
  exact ⟨δ, d, by simpa using l⟩
theorem near (h : 𝒯.Below v V) (e : 𝒯.Near u v) : 𝒯.Below u V := h.of_add (below_of_isNegligibleAtGoodPlaces e) fun _ _ _ => sub_le_iff_le_add'.1 (abs_sub_abs_le_abs_sub ..)
protected theorem zero : 𝒯.Below (fun _ _ => 0) V := below_of_isNegligibleAtGoodPlaces .zero
protected theorem add (a : 𝒯.Below u V) (b : 𝒯.Below v V) : 𝒯.Below (fun i p => u i p + v i p) V := a.of_add b fun _ _ _ => abs_add_le ..
protected theorem sub (a : 𝒯.Below u V) (b : 𝒯.Below v V) : 𝒯.Below (fun i p => u i p - v i p) V := a.of_add b fun _ _ _ => abs_sub ..
protected theorem neg (a : 𝒯.Below u V) : 𝒯.Below (fun i p => -u i p) V := a.of_abs (by simp)
protected theorem abs (a : 𝒯.Below u V) : 𝒯.Below (fun i p => |u i p|) V := a.of_abs (by simp)
protected theorem min (a : 𝒯.Below u V) (b : 𝒯.Below v V) : 𝒯.Below (fun i p => min (u i p) (v i p)) V :=
  a.of_add b fun _ _ _ => abs_min_le_max_abs_abs.trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
protected theorem max (a : 𝒯.Below u V) (b : 𝒯.Below v V) : 𝒯.Below (fun i p => max (u i p) (v i p)) V := by simpa [min_neg_neg] using (a.neg.min b.neg).neg
theorem const_mul (a : 𝒯.Below u V) (b : Bounded R c) : 𝒯.Below (fun i p => c i * u i p) V := (of_le_mul b.abs fun _ _ _ => (abs_mul ..).le).trans a.abs
protected theorem sum {s : Finset J} {u : J → ι → P → ℝ} (h : ∀ j ∈ s, 𝒯.Below (u j) V) : 𝒯.Below (fun i p => ∑ j ∈ s, u j i p) V := by
  induction s using cons_induction with
  | empty => exact .zero
  | cons j s _ ih => rw [forall_mem_cons] at h; simpa only [sum_cons] using h.1.add (ih h.2)
theorem sum_finset {u : ∀ i, A i → P → ℝ} (b : Bounded R fun i => (#(s i) : ℝ)) (h : (𝒯.terms s).Below (fun x => u x.1 x.2) fun x => V x.1) :
    𝒯.Below (fun i p => ∑ a ∈ s i, u i a p) V := by
  obtain ⟨Q, δ, q, d, -, -, l⟩ := h.exists_uniform
  exact ⟨_, _, b.mul q, b.mul_negligible d, fun i p m => (abs_sum_le_sum_abs ..).trans
    ((sum_le_card_nsmul _ _ (Q i * |V i p| + δ i * majorant p) fun a k => l ⟨i, a, k⟩ p m).trans (by simp [mul_assoc]))⟩
protected theorem comp (a : 𝒯.Below u V) (e : κ → ι) : (𝒯.comp e).Below (fun k => u (e k)) fun k => V (e k) :=
  let ⟨_, _, q, d, h⟩ := a; ⟨_, _, q.comp e, d.comp e, fun _ => h _⟩
theorem of_size (h : BoundedSize R u) : 𝒯.Below u fun _ => majorant := let ⟨_, b, l⟩ := h; of_le_mul b fun i p _ => l i p
theorem shrink (a : 𝒯.Below u V) (l : ∀ i, 𝒮.good i ⊆ 𝒯.good i) : 𝒮.Below u V := let ⟨Q, δ, q, d, h⟩ := a; ⟨Q, δ, q, d, fun i p m => h i p (l i m)⟩
end Below

namespace Standard
omit [Fintype I] [Setting I n P] in
theorem _root_.GaussianTensorProducts.Theory.exists_terms {M : Type} [Zero M] (f : (Σ i, s i) → M) : ∃ g : ∀ i, A i → M, f = fun x => g x.1 x.2 := by
  classical exact ⟨fun i a => if h : a ∈ s i then f ⟨i, a, h⟩ else 0, by simp⟩
theorem _root_.GaussianTensorProducts.Theory.size_uniform {u : (Σ i, s i) → P → ℝ} : BoundedSize (fun x => R x.1) u → ∃ M : ι → ℝ, Bounded R M ∧ ∀ x, SizeLE (u x) (M x.1)
  | ⟨_, b, s⟩ => let ⟨M, m, _, l⟩ := b.exists_uniform Sigma.fst; ⟨M, m, fun x => (s x).mono (le_of_abs_le (l x))⟩
theorem of_convex (c : ∀ i, IsConvex (u i)) (b : BoundedSize R u) (v : 𝒯.Vertical u) : 𝒯.Standard u := ⟨c, b, _, .const 0, by simpa⟩
theorem change (a : 𝒯.Standard H) (c : ∀ i, IsConvex (u i)) (b : BoundedSize R u) (v : 𝒯.Vertical fun i p => u i p - H i p) : 𝒯.Standard u :=
  let ⟨_, k, x⟩ := a.vertical; ⟨c, b, _, k, by simpa using v.add x⟩
theorem _root_.GaussianTensorProducts.Theory.size_sum {u : ∀ i, A i → P → ℝ} (b : Bounded R fun i => (#(s i) : ℝ)) (h : BoundedSize (fun x : Σ i, s i => R x.1) fun x => u x.1 x.2) :
    BoundedSize R fun i p => ∑ a ∈ s i, u i a p :=
  let ⟨M, m, l⟩ := size_uniform h; ⟨_, b.mul m, fun i => (SizeLE.sum (M := fun _ => M i) fun a k => l ⟨i, a, k⟩).mono (by simp)⟩
protected theorem zero : 𝒯.Standard fun _ _ => 0 := of_convex (fun _ => .zero) ⟨_, .const 0, fun _ => .zero le_rfl⟩ .zero
protected theorem add (a : 𝒯.Standard u) (b : 𝒯.Standard v) : 𝒯.Standard fun i p => u i p + v i p := let ⟨_, c, x⟩ := a.vertical; let ⟨_, d, y⟩ := b.vertical
  ⟨fun i => (a.convex i).add (b.convex i), a.size.add b.size, _, c.add d, (x.add y).congr fun _ _ _ => by ring⟩
theorem const_mul (a : 𝒯.Standard u) (b : Bounded R c) (z : ∀ i, 0 ≤ c i) : 𝒯.Standard fun i p => c i * u i p :=
  let ⟨_, c, x⟩ := a.vertical; ⟨fun i => (a.convex i).const_mul (z i), a.size.mul b, _, b.mul c, (x.const_mul b).congr fun _ _ _ => by ring⟩
theorem sum_finset {u : ∀ i, A i → P → ℝ} (b : Bounded R fun i => (#(s i) : ℝ)) (h : (𝒯.terms s).Standard fun x => u x.1 x.2) :
    𝒯.Standard fun i p => ∑ a ∈ s i, u i a p := by
  obtain ⟨c, k, x⟩ := h.vertical
  obtain ⟨c, rfl⟩ := exists_terms c
  exact ⟨fun i => .sum fun a m => h.convex ⟨i, a, m⟩, size_sum b h.size, _, .sum_finset b k,
    (Below.sum_finset (u := fun i a p => u i a p - c i a * 𝒯.hodge i p) b x).congr (by simp [sum_mul])⟩
protected theorem comp (a : 𝒯.Standard u) (e : κ → ι) : (𝒯.comp e).Standard fun k => u (e k) :=
  let ⟨_, c, x⟩ := a.vertical; ⟨fun _ => a.convex _, a.size.comp e, _, c.comp e, x.comp e⟩
theorem actual (a : 𝒯.Standard u) : 𝒯.Actual u := ⟨a.size, u, a, fun i => (a.convex i).dominates⟩
end Standard

namespace Actual
theorem divisor (a : 𝒯.Actual u) (i) : IsDivisor (u i) := let ⟨_, _, d⟩ := a.dominated; ⟨_, d i⟩
theorem good (a : 𝒯.Actual u) : 𝒯.Good u := ⟨u, a, .refl⟩
protected theorem congr (a : 𝒯.Actual u) (e : ∀ i p, u i p = v i p) : 𝒯.Actual v := funext₂ e ▸ a
protected theorem zero : 𝒯.Actual fun _ _ => 0 := Standard.zero.actual
theorem unit (m : ∀ i, u i ∈ units P) (b : BoundedSize R u) : 𝒯.Actual u := ⟨b, _, .zero, fun i => IsConvex.zero.dominates_unit (m i)⟩
theorem of_convex (c : ∀ i, IsConvex (u i)) (b : BoundedSize R u) (v : 𝒯.Vertical u) : 𝒯.Actual u := (Standard.of_convex c b v).actual
protected theorem add (a : 𝒯.Actual u) (b : 𝒯.Actual v) : 𝒯.Actual fun i p => u i p + v i p :=
  let ⟨s, _, h, d⟩ := a; let ⟨t, _, k, e⟩ := b; ⟨s.add t, _, h.add k, fun i => (d i).add (e i)⟩
protected theorem sub (a : 𝒯.Actual u) (b : 𝒯.Actual v) : 𝒯.Actual fun i p => u i p - v i p :=
  let ⟨s, _, h, d⟩ := a; let ⟨t, _, k, e⟩ := b; ⟨s.sub t, _, h.add k, fun i => (d i).sub (e i)⟩
protected theorem neg (a : 𝒯.Actual u) : 𝒯.Actual fun i p => -u i p := by simpa using Actual.zero.sub a
theorem const_mul (a : 𝒯.Actual u) (b : Bounded R c) : 𝒯.Actual fun i p => c i * u i p :=
  let ⟨s, _, h, d⟩ := a; ⟨s.mul b, _, h.const_mul b.abs fun _ => abs_nonneg _, fun i => (d i).mul le_rfl⟩
protected theorem sum {s : Finset J} {u : J → ι → P → ℝ} (h : ∀ j ∈ s, 𝒯.Actual (u j)) : 𝒯.Actual fun i p => ∑ j ∈ s, u j i p := by
  induction s using cons_induction with
  | empty => exact .zero
  | cons j s _ ih => rw [forall_mem_cons] at h; simpa only [sum_cons] using h.1.add (ih h.2)
theorem sum_finset {u : ∀ i, A i → P → ℝ} (b : Bounded R fun i => (#(s i) : ℝ)) (h : (𝒯.terms s).Actual fun x => u x.1 x.2) :
    𝒯.Actual fun i p => ∑ a ∈ s i, u i a p := by
  obtain ⟨H, k, d⟩ := h.dominated
  obtain ⟨H, rfl⟩ := exists_terms H
  exact ⟨size_sum b h.size, _, .sum_finset b k, fun i => .sum fun a m => d ⟨i, a, m⟩⟩
theorem of_concave (h : 𝒯.Standard H) (c : ∀ i, IsConvex fun p => H i p - u i p) (b : BoundedSize R u) (v : 𝒯.Vertical u) : 𝒯.Actual u := by
  simpa using h.actual.sub (h.change c (h.size.sub b) (by simpa using v.neg)).actual
protected theorem min (a : 𝒯.Actual u) (b : 𝒯.Actual v) (h : 𝒯.Vertical fun i p => min (u i p) (v i p)) : 𝒯.Actual fun i p => min (u i p) (v i p) :=
  let ⟨s, _, k, d⟩ := a; let ⟨t, _, l, e⟩ := b
  of_concave (k.add l) (fun i => (((d i).add_convex (l.convex i)).2.max ((k.convex i).add_dominates (e i)).2).congr fun _ => max_sub_sub_left ..) (s.min t) h
protected theorem max (a : 𝒯.Actual u) (b : 𝒯.Actual v) (h : 𝒯.Vertical fun i p => max (u i p) (v i p)) : 𝒯.Actual fun i p => max (u i p) (v i p) := by
  simpa [min_neg_neg] using (a.neg.min b.neg (by simpa [min_neg_neg] using h.neg)).neg
protected theorem comp (a : 𝒯.Actual u) (e : κ → ι) : (𝒯.comp e).Actual fun k => u (e k) := let ⟨s, _, h, d⟩ := a; ⟨s.comp e, _, h.comp e, fun _ => d _⟩
theorem of_dominates (g : 𝒯.Good H) (h : BoundedSize R H) (d : ∀ i, Dominates (H i) (u i)) (b : BoundedSize R u) : 𝒯.Actual u := by
  obtain ⟨v, ⟨s, K, k, e⟩, near⟩ := g
  exact ⟨b, _, k.change (fun i => (d i).convex.add (e i).2) (h.add (k.size.sub s)) (.below_of_isNegligibleAtGoodPlaces (IsNegligibleAtGoodPlaces.congr near fun _ _ _ => by ring)), fun i => (d i).add_convex (e i).2⟩
theorem full_iff : 𝒯.full.Actual u ↔ ∃ Q, Bounded R Q ∧ ∀ i, DominatedSizeLE (u i) (Q i) := by
  refine ⟨fun ⟨⟨_, m, s⟩, H, h, d⟩ => let ⟨_, k, t⟩ := h.size; ⟨_, m.max k, fun i => ⟨(s i).mono le_sup_left, _, (t i).mono le_sup_right, d i⟩⟩, fun ⟨Q, q, h⟩ => ?_⟩
  choose s H t d using h
  exact ⟨⟨Q, q, s⟩, H, .of_convex (fun i => (d i).convex) ⟨Q, q, t⟩ (.of_size ⟨Q, q, t⟩), d⟩
end Actual

namespace Good
theorem near (a : 𝒯.Good v) (e : 𝒯.Near u v) : 𝒯.Good u := let ⟨_, x, y⟩ := a; ⟨_, x, e.trans y⟩
protected theorem congr (a : 𝒯.Good u) (e : ∀ i, ∀ p ∈ 𝒯.good i, u i p = v i p) : 𝒯.Good v := a.near (Near.of_eq e).symm
theorem good_of_isNegligibleAtGoodPlaces (a : 𝒯.IsNegligibleAtGoodPlaces u) : 𝒯.Good u := ⟨_, .zero, a.congr (by simp)⟩
protected theorem zero : 𝒯.Good fun _ _ => 0 := Actual.zero.good
theorem size (a : 𝒯.Good u) : 𝒯.Below u fun _ => majorant := let ⟨_, x, y⟩ := a; (Below.of_size x.size).near y
protected theorem add (a : 𝒯.Good u) (b : 𝒯.Good v) : 𝒯.Good fun i p => u i p + v i p := let ⟨_, x, y⟩ := a; let ⟨_, x', y'⟩ := b; ⟨_, x.add x', y.add y'⟩
protected theorem sub (a : 𝒯.Good u) (b : 𝒯.Good v) : 𝒯.Good fun i p => u i p - v i p := let ⟨_, x, y⟩ := a; let ⟨_, x', y'⟩ := b; ⟨_, x.sub x', y.sub y'⟩
protected theorem neg (a : 𝒯.Good u) : 𝒯.Good fun i p => -u i p := let ⟨_, x, y⟩ := a; ⟨_, x.neg, y.neg⟩
theorem const_mul (a : 𝒯.Good u) (b : Bounded R c) : 𝒯.Good fun i p => c i * u i p := let ⟨_, x, y⟩ := a; ⟨_, x.const_mul b, y.const_mul b⟩
theorem div_const (a : 𝒯.Good u) (b : Bounded R fun i => (c i)⁻¹) : 𝒯.Good fun i p => u i p / c i := (a.const_mul b).congr fun _ _ _ => inv_mul_eq_div ..
protected theorem sum {s : Finset J} {u : J → ι → P → ℝ} (h : ∀ j ∈ s, 𝒯.Good (u j)) : 𝒯.Good fun i p => ∑ j ∈ s, u j i p := by
  choose! v x y using h; exact ⟨_, .sum x, .sum y⟩
theorem sum_finset {u : ∀ i, A i → P → ℝ} (b : Bounded R fun i => (#(s i) : ℝ)) (h : (𝒯.terms s).Good fun x => u x.1 x.2) :
    𝒯.Good fun i p => ∑ a ∈ s i, u i a p := by
  obtain ⟨v, x, y⟩ := h
  obtain ⟨v, rfl⟩ := exists_terms v
  exact ⟨_, .sum_finset b x, .sum_finset b y⟩
protected theorem min (a : 𝒯.Good u) (b : 𝒯.Good v) (h : 𝒯.Vertical fun i p => min (u i p) (v i p)) : 𝒯.Good fun i p => min (u i p) (v i p) :=
  let ⟨_, x, y⟩ := a; let ⟨_, x', y'⟩ := b; ⟨_, x.min x' (h.near (y.min y').symm), y.min y'⟩
protected theorem max (a : 𝒯.Good u) (b : 𝒯.Good v) (h : 𝒯.Vertical fun i p => max (u i p) (v i p)) : 𝒯.Good fun i p => max (u i p) (v i p) :=
  let ⟨_, x, y⟩ := a; let ⟨_, x', y'⟩ := b; ⟨_, x.max x' (h.near (y.max y').symm), y.max y'⟩
theorem max' (a : 𝒯.Good u) (b : 𝒯.Good v) (h : 𝒯.Vertical fun i p => min (u i p) (v i p)) : 𝒯.Good fun i p => max (u i p) (v i p) :=
  ((a.add b).sub (a.min b h)).congr fun _ _ _ => sub_eq_of_eq_add' (min_add_max ..).symm
protected theorem abs (a : 𝒯.Good u) (h : 𝒯.Vertical u) : 𝒯.Good fun i p => |u i p| := a.max a.neg (h.max h.neg)
theorem inf_finset {u : ∀ i, A i → P → ℝ} (ne : ∀ i, (s i).Nonempty) (b : Bounded R fun i => (#(s i) : ℝ)) (h : (𝒯.terms s).Good fun x => u x.1 x.2)
    (v : 𝒯.Vertical fun i p => (s i).inf' (ne i) (u i · p)) : 𝒯.Good fun i p => (s i).inf' (ne i) (u i · p) := by
  obtain ⟨w, ⟨size, H, k, d⟩, near⟩ := h
  obtain ⟨w, rfl⟩ := exists_terms w
  obtain ⟨H, rfl⟩ := exists_terms H
  have key {i} {f g : A i → ℝ} {c} (l : ∀ a ∈ s i, |f a - g a| ≤ c) : |(s i).inf' (ne i) f - (s i).inf' (ne i) g| ≤ c := by
    obtain ⟨a, m, e⟩ := exists_mem_eq_inf' (ne i) f
    obtain ⟨a', m', e'⟩ := exists_mem_eq_inf' (ne i) g
    exact abs_le.2 ⟨by linarith [inf'_le g m, (abs_le.1 (l a m)).1], by linarith [inf'_le f m', (abs_le.1 (l a' m')).2]⟩
  obtain ⟨δ, small, -, l⟩ := NegligibleOn.exists_uniform (R := R) Sigma.fst near
  obtain ⟨M, m, le⟩ := size_uniform size
  have near : 𝒯.Near (fun i p => (s i).inf' (ne i) (u i · p)) fun i p => (s i).inf' (ne i) (w i · p) := ⟨δ, small, fun i p g => key fun a m => l ⟨i, a, m⟩ p g⟩
  refine ⟨_, .of_concave (.sum_finset b k) (fun i => ?_) ⟨M, m, fun i p => ?_⟩ (v.near near.symm), near⟩
  · classical
    refine (IsConvex.sup' (ne i) (f := fun a p => ∑ a ∈ s i, H i a p - w i a p) fun a m => ?_).congr fun p => ?_
    · exact ((d ⟨i, a, m⟩).2.add (.sum (s := (s i).erase a) (f := H i) fun a m => k.convex ⟨i, a, mem_of_mem_erase m⟩)).congr fun p => by simp [m]
    obtain ⟨a, m, e⟩ := exists_mem_eq_inf' (ne i) (w i · p)
    exact (sup'_le _ _ fun a m => sub_le_sub_left (inf'_le (w i · p) m) _).antisymm (le_sup'_of_le _ m (by rw [e]))
  obtain ⟨a, m, e⟩ := exists_mem_eq_inf' (ne i) (w i · p)
  simpa only [e] using le ⟨i, a, m⟩ p
protected theorem comp (a : 𝒯.Good u) (e : κ → ι) : (𝒯.comp e).Good fun k => u (e k) := let ⟨_, x, y⟩ := a; ⟨_, x.comp e, y.comp e⟩
theorem of_forall {s : Finset J} {u : J → ι → P → ℝ} (h : ∀ j ∈ s, 𝒯.Good (u j)) : (𝒯.terms fun _ => s).Good fun x => u x.2 x.1 := by
  classical
  exact (Good.sum fun j m => ((h j m).comp (κ := Σ _, s) Sigma.fst).const_mul (c := fun x => if j = x.2 then 1 else 0)
    (.of_le_const 1 fun _ => by split_ifs <;> simp)).congr (by simp +contextual)
protected theorem inf' {s : Finset J} {u : J → ι → P → ℝ} (ne : s.Nonempty) (h : ∀ j ∈ s, 𝒯.Good (u j)) (v : 𝒯.Vertical fun i p => s.inf' ne (u · i p)) :
    𝒯.Good fun i p => s.inf' ne (u · i p) := inf_finset (s := fun _ => s) (u := fun i j => u j i) (fun _ => ne) (.const _) (of_forall h) v
theorem by_cases (q : ι → Prop) (a : (𝒯.comp (Subtype.val (p := q))).Good (u ·)) (b : (𝒯.comp (Subtype.val (p := (¬q ·)))).Good (u ·)) : 𝒯.Good u := by
  classical
  have key (q : ι → Prop) (a : (𝒯.comp (Subtype.val (p := q))).Good (u ·)) : 𝒯.Good fun i p => if q i then u i p else 0 :=
    (sum_finset (s := fun i => {_a : Unit | q i}) (u := fun i _ => u i) (.of_le_const 1 fun i => by by_cases h : q i <;> simp [h])
      (a.comp fun x : Σ i, ({_a : Unit | q i} : Finset _) => ⟨x.1, (mem_filter.1 x.2.2).2⟩)).congr fun i _ _ => by by_cases h : q i <;> simp [h]
  exact ((key _ a).add (key _ b)).congr fun i _ _ => by by_cases h : q i <;> simp [h]
theorem exists_nonneg (a : 𝒯.Good u) (z : ∀ i, ∀ p ∈ 𝒯.good i, 0 ≤ u i p) : ∃ v, 𝒯.Actual v ∧ 𝒯.Near u v ∧ ∀ i p, 0 ≤ v i p := by
  obtain ⟨v, x, y⟩ := a
  have h : 𝒯.IsNegligibleAtGoodPlaces fun i p => min (v i p) 0 := (y.symm.min .refl).idle (.of_zero fun i p m => min_eq_right (z i p m))
  exact ⟨_, x.sub (x.min .zero (.below_of_isNegligibleAtGoodPlaces h)), (IsNegligibleAtGoodPlaces.add y h).congr fun _ _ _ => by ring, by simp⟩
end Good

namespace GoodComplex
variable {w w' : ι → P → ℂ} {c : ι → ℂ}
theorem ofReal (a : 𝒯.Good u) : 𝒯.GoodComplex fun i p => u i p := ⟨a, .zero⟩
protected theorem congr (a : 𝒯.GoodComplex w) (e : ∀ i, ∀ p ∈ 𝒯.good i, w i p = w' i p) : 𝒯.GoodComplex w' :=
  ⟨a.re.congr fun i p m => by rw [e i p m], a.im.congr fun i p m => by rw [e i p m]⟩
protected theorem add (a : 𝒯.GoodComplex w) (b : 𝒯.GoodComplex w') : 𝒯.GoodComplex fun i p => w i p + w' i p := ⟨a.re.add b.re, a.im.add b.im⟩
protected theorem sub (a : 𝒯.GoodComplex w) (b : 𝒯.GoodComplex w') : 𝒯.GoodComplex fun i p => w i p - w' i p := ⟨a.re.sub b.re, a.im.sub b.im⟩
theorem const_mul (a : 𝒯.GoodComplex w) (b : Bounded R c) : 𝒯.GoodComplex fun i p => c i * w i p := by
  have x : Bounded R fun i => (c i).re := b.mono fun _ => Complex.abs_re_le_norm _
  have y : Bounded R fun i => (c i).im := b.mono fun _ => Complex.abs_im_le_norm _
  exact ⟨(a.re.const_mul x).sub (a.im.const_mul y), (a.im.const_mul x).add (a.re.const_mul y)⟩
theorem sum_finset {w : ∀ i, A i → P → ℂ} (b : Bounded R fun i => (#(s i) : ℝ)) (h : (𝒯.terms s).GoodComplex fun x => w x.1 x.2) :
    𝒯.GoodComplex fun i p => ∑ a ∈ s i, w i a p :=
  ⟨by simpa using Good.sum_finset (u := fun i a p => (w i a p).re) b h.re, by simpa using Good.sum_finset (u := fun i a p => (w i a p).im) b h.im⟩
protected theorem comp (a : 𝒯.GoodComplex w) (e : κ → ι) : (𝒯.comp e).GoodComplex fun k => w (e k) := ⟨a.re.comp e, a.im.comp e⟩
end GoodComplex

namespace Slim
protected theorem congr (a : 𝒯.Slim U) (e : ∀ i, ∀ p ∈ 𝒯.good i, U i p = V i p) : 𝒯.Slim V :=
  ⟨a.good.congr e, a.vertical.congr e, fun i p m => e i p m ▸ a.nonneg i p m⟩
protected theorem zero : 𝒯.Slim fun _ _ => 0 := ⟨.zero, .zero, by simp⟩
protected theorem add (a : 𝒯.Slim U) (b : 𝒯.Slim V) : 𝒯.Slim fun i p => U i p + V i p := ⟨a.1.add b.1, a.2.add b.2, fun i p m => add_nonneg (a.3 i p m) (b.3 i p m)⟩
protected theorem sub (a : 𝒯.Slim U) (b : 𝒯.Slim V) (l : ∀ i, ∀ p ∈ 𝒯.good i, V i p ≤ U i p) : 𝒯.Slim fun i p => U i p - V i p :=
  ⟨a.1.sub b.1, a.2.sub b.2, by simpa⟩
theorem const_mul (a : 𝒯.Slim U) (b : Bounded R c) (z : ∀ i, 0 ≤ c i) : 𝒯.Slim fun i p => c i * U i p :=
  ⟨a.1.const_mul b, a.2.const_mul b, fun i p m => mul_nonneg (z i) (a.3 i p m)⟩
theorem div_const (a : 𝒯.Slim U) (b : Bounded R fun i => (c i)⁻¹) (z : ∀ i, 0 ≤ c i) : 𝒯.Slim fun i p => U i p / c i :=
  (a.const_mul b (by simpa)).congr fun _ _ _ => inv_mul_eq_div ..
protected theorem min (a : 𝒯.Slim U) (b : 𝒯.Slim V) : 𝒯.Slim fun i p => min (U i p) (V i p) :=
  ⟨a.1.min b.1 (a.2.min b.2), a.2.min b.2, fun i p m => le_min (a.3 i p m) (b.3 i p m)⟩
theorem min_good (a : 𝒯.Slim U) (b : 𝒯.Good u) (z : ∀ i, ∀ p ∈ 𝒯.good i, 0 ≤ u i p) : 𝒯.Slim fun i p => min (U i p) (u i p) := by
  have z (i p m) := le_min (a.3 i p m) (z i p m)
  have v := a.2.of_le fun i p m => (abs_of_nonneg (z i p m)).trans_le inf_le_left
  exact ⟨a.1.min b v, v, z⟩
protected theorem max (a : 𝒯.Slim U) (b : 𝒯.Slim V) : 𝒯.Slim fun i p => max (U i p) (V i p) :=
  ⟨a.1.max b.1 (a.2.max b.2), a.2.max b.2, fun i p m => le_max_of_le_left (a.3 i p m)⟩
protected theorem posPart (a : 𝒯.Good u) (v : 𝒯.Vertical u) : 𝒯.Slim fun i p => max (u i p) 0 := ⟨a.max .zero (v.max .zero), v.max .zero, by simp⟩
protected theorem abs (a : 𝒯.Good u) (v : 𝒯.Vertical u) : 𝒯.Slim fun i p => |u i p| := ⟨a.abs v, v.abs, by simp⟩
protected theorem sum {s : Finset J} {U : J → ι → P → ℝ} (h : ∀ j ∈ s, 𝒯.Slim (U j)) : 𝒯.Slim fun i p => ∑ j ∈ s, U j i p :=
  ⟨.sum fun j m => (h j m).1, .sum fun j m => (h j m).2, fun i p g => sum_nonneg fun j m => (h j m).3 i p g⟩
theorem sum_finset {U : ∀ i, A i → P → ℝ} (b : Bounded R fun i => (#(s i) : ℝ)) (h : (𝒯.terms s).Slim fun x => U x.1 x.2) :
    𝒯.Slim fun i p => ∑ a ∈ s i, U i a p := ⟨.sum_finset b h.1, .sum_finset b h.2, fun i p g => sum_nonneg fun a m => h.3 ⟨i, a, m⟩ p g⟩
protected theorem comp (a : 𝒯.Slim U) (e : κ → ι) : (𝒯.comp e).Slim fun k => U (e k) := ⟨a.1.comp e, a.2.comp e, fun _ => a.3 _⟩
end Slim

namespace Flat
theorem _root_.GaussianTensorProducts.Theory.IsFlat.exists_le (a : 𝒯.IsFlat U u) {Q δ : ι → ℝ} (q : Bounded R Q) (d : Negligible R δ) (pos : ∀ i, 0 < δ i) :
    ∃ ε : ι → ℝ, Negligible R ε ∧ ∀ i (Z : P → ℝ), DominatedSizeLE Z (Q i) → (∀ p, 0 ≤ Z p) → (∀ p ∉ 𝒯.good i, Z p ≤ δ i * majorant p) →
      (∀ p ∈ 𝒯.good i, Z p ≤ Q i * |U i p| + δ i * majorant p) → Pos.ConvexProductsLe (cl Z * cl (u i)) (ε i) := by
  obtain ⟨ε, e, h⟩ := a.small
  obtain ⟨M, m, s⟩ := a.actual.size
  refine ⟨fun i => 3 * (Q i + δ i) * ε i + Pos.top P * δ i * (3 * M i), by bounded, fun i Z x z off le => ?_⟩
  refine .le_of_truncate_le (Pos.divisor x) z (pos i).le ⟨s i, _, s i, (a.convex i).dominates⟩ ?_
  have y := Pos.domLE_max_sub_mul_majorant (pos i).le x
  have l : Q i < 3 * (Q i + δ i) := by linarith [pos i, x.1.nonneg]
  generalize 3 * (Q i + δ i) = K at *
  have k := x.1.nonneg.trans_lt l
  have y := Pos.dom_mono (inv_mul_cancel₀ k.ne').le (Pos.dom_mul (inv_pos.2 k).le y)
  have z (p) : 0 ≤ K⁻¹ * max (Z p - δ i * majorant p) 0 := by positivity
  refine (((Pos.le_iff (Pos.divisor y) z (a.convex i)).2 fun j H => h i _ j H y z (fun p m => by simp [off p m]) fun p m => ?_).smul K).cast
    (by simp [cl_mul, k.ne', -Complex.coe_smul]) (by simp [abs_of_pos k])
  exact (inv_mul_le_iff₀ k).2 (max_le (by nlinarith [le p m, abs_nonneg (U i p)]) (by positivity))
theorem _root_.GaussianTensorProducts.Theory.IsFlat.change (a : 𝒯.IsFlat U u) (b : 𝒮.Actual u) (g : ∀ i, 𝒮.good i ⊆ 𝒯.good i) (l : 𝒮.Below V U) : 𝒮.IsFlat V u := by
  obtain ⟨Q, δ, q, d, one, pos, l⟩ := l.exists_pos
  obtain ⟨ε, e, h⟩ := a.exists_le q d pos
  refine ⟨b, a.convex, ε, e, fun i Z k H x z off le => (Pos.le_iff (Pos.divisor x) z (a.convex i)).1 ?_ k H⟩
  refine h i Z (Pos.dom_mono (one i) x) z (fun p m => off p (mt (g i ·) m) ▸ (mul_pos (pos i) (majorant_pos p)).le) fun p _ => ?_
  by_cases m : p ∈ 𝒮.good i
  · exact (le p m).trans (l i p m)
  have := one i; have := pos i; have := majorant_pos p
  rw [off p m]; positivity
theorem _root_.GaussianTensorProducts.Theory.IsFlat.mono (a : 𝒯.IsFlat U u) (l : 𝒯.Below V U) : 𝒯.IsFlat V u := a.change a.actual (fun _ => le_rfl) l
protected theorem _root_.GaussianTensorProducts.Theory.IsFlat.comp (a : 𝒯.IsFlat U u) (e : κ → ι) : (𝒯.comp e).IsFlat (fun k => U (e k)) fun k => u (e k) :=
  let ⟨_, d, h⟩ := a.small; ⟨a.actual.comp e, fun _ => a.convex _, _, d.comp e, fun _ => h _⟩
theorem good (a : 𝒯.Flat U u) : 𝒯.Good u := let ⟨_, x, y⟩ := a; ⟨_, x.actual, y⟩
theorem near (a : 𝒯.Flat U v) (e : 𝒯.Near u v) : 𝒯.Flat U u := let ⟨_, x, y⟩ := a; ⟨_, x, e.trans y⟩
theorem mono (a : 𝒯.Flat U u) (l : 𝒯.Below V U) : 𝒯.Flat V u := let ⟨_, x, y⟩ := a; ⟨_, x.mono l, y⟩
protected theorem comp (a : 𝒯.Flat U u) (e : κ → ι) : (𝒯.comp e).Flat (fun k => U (e k)) fun k => u (e k) := let ⟨_, x, y⟩ := a; ⟨_, x.comp e, y.comp e⟩
end Flat

theorem IsFlat.flat (a : 𝒯.IsFlat U u) : 𝒯.Flat U u := ⟨u, a, .refl⟩
theorem IsFlat.of_concave (a : 𝒯.Actual u) (c : ∀ i, IsConvex (u i)) (c' : ∀ i, IsConvex (v i)) (b : BoundedSize R v)
    (h : 𝒯.IsNegligibleAtGoodPlaces fun i p => min |U i p| |u i p + v i p|) : 𝒯.IsFlat U u := by
  obtain ⟨M, m, s⟩ := a.size.add b
  obtain ⟨δ, d, pos, l⟩ := h.exists_pos
  refine ⟨a, c, fun i => Pos.top P * δ i * (3 * (3 * (1 + δ i))) + Pos.top P * δ i * (3 * M i), by bounded, fun i Z k H x z off le => ?_⟩
  refine (Pos.le_iff (Pos.divisor x) z (c i)).1 (.summand (Pos.divisor x) z (c i) (c' i) ?_) k H
  refine Pos.le_of_apart x z (pos i).le ⟨s i, _, s i, ((c i).add (c' i)).dominates⟩ fun p lt => ?_
  have g : p ∈ 𝒯.good i := by_contra fun no => (mul_pos (pos i) (majorant_pos p)).not_gt (off p no ▸ lt)
  exact (min_le_iff.1 (le_of_abs_le (l i p g))).resolve_left (lt.trans_le (le p g)).not_ge

namespace TheoryLe
protected theorem refl (h : 𝒯.Good 𝒯.hodge) : 𝒯.TheoryLe 𝒯 := ⟨fun _ => le_rfl, .refl, h⟩
protected theorem comp (l : 𝒯.TheoryLe 𝒮) (e : κ → ι) : (𝒯.comp e).TheoryLe (𝒮.comp e) := ⟨fun _ => l.good _, l.roof.comp e, l.hodge.comp e⟩
theorem vertical (l : 𝒯.TheoryLe 𝒮) (a : 𝒯.Vertical u) : 𝒮.Vertical u := (a.shrink l.good).trans l.roof
end TheoryLe

theorem IsNegligibleAtGoodPlaces.le (a : 𝒯.IsNegligibleAtGoodPlaces u) (l : 𝒯.TheoryLe 𝒮) : 𝒮.IsNegligibleAtGoodPlaces u := NegligibleOn.mono a l.good
theorem Actual.le (a : 𝒯.Actual u) (l : 𝒯.TheoryLe 𝒮) : 𝒮.Actual u := by
  obtain ⟨s, H, h, d⟩ := a
  obtain ⟨c, b, ver⟩ := h.vertical
  obtain ⟨v, ⟨t, K, k, e⟩, near⟩ := l.hodge.const_mul b
  exact ⟨s, _, k.change (fun i => (d i).convex.add (e i).2) (h.size.add (k.size.sub t)) (((l.vertical ver).add (.below_of_isNegligibleAtGoodPlaces near)).congr fun _ _ _ => by ring),
    fun i => (d i).add_convex (e i).2⟩
theorem Good.le (a : 𝒯.Good u) (l : 𝒯.TheoryLe 𝒮) : 𝒮.Good u := let ⟨_, x, y⟩ := a; ⟨_, x.le l, IsNegligibleAtGoodPlaces.le y l⟩
theorem Slim.le (a : 𝒯.Slim u) (l : 𝒯.TheoryLe 𝒮) : 𝒮.Slim u := ⟨a.1.le l, l.vertical a.2, fun i p m => a.3 i p (l.good i m)⟩
theorem IsFlat.le (a : 𝒯.IsFlat U u) (l : 𝒯.TheoryLe 𝒮) : 𝒮.IsFlat U u := a.change (a.actual.le l) l.good .refl
theorem Flat.le (a : 𝒯.Flat U u) (l : 𝒯.TheoryLe 𝒮) : 𝒮.Flat U u := let ⟨_, x, y⟩ := a; ⟨_, x.le l, IsNegligibleAtGoodPlaces.le y l⟩
protected theorem TheoryLe.trans {𝒰 : Theory R P} (a : 𝒯.TheoryLe 𝒮) (b : 𝒮.TheoryLe 𝒰) : 𝒯.TheoryLe 𝒰 := ⟨fun i => (b.good i).trans (a.good i), b.vertical a.roof, a.hodge.le b⟩
theorem Actual.full (a : 𝒯.Actual u) : 𝒮.full.Actual u := let ⟨s, H, h, d⟩ := a; ⟨s, H, .of_convex h.convex h.size (.of_size h.size), d⟩
theorem Good.full (a : 𝒯.Good u) : 𝒯.full.Good u := let ⟨_, x, y⟩ := a; ⟨_, x.full, y⟩
theorem Slim.full (a : 𝒯.Slim u) : 𝒯.full.Slim u := ⟨a.1.full, a.1.size, a.3⟩
protected theorem IsFlat.full (a : 𝒯.IsFlat U u) : 𝒯.full.IsFlat U u := ⟨a.actual.full, a.convex, a.small⟩
protected theorem Flat.full (a : 𝒯.Flat U u) : 𝒯.full.Flat U u := let ⟨_, x, y⟩ := a; ⟨_, x.full, y⟩
theorem le_full (h : 𝒯.Good 𝒯.hodge) (r : 𝒯.Below 𝒯.roof fun _ => majorant) : 𝒯.TheoryLe 𝒯.full := ⟨fun _ => le_rfl, r, h.full⟩

section
variable (b : Bounded R fun i => Real.exp |t i|)
include b
protected theorem IsNegligibleAtGoodPlaces.flow (a : 𝒯.IsNegligibleAtGoodPlaces u) : (𝒯.flow t).IsNegligibleAtGoodPlaces fun i p => u i (GaussianTensorProducts.flow (t i) p) := Pos.negligible_flow b a
protected theorem Below.flow (a : 𝒯.Below u V) : (𝒯.flow t).Below (fun i p => u i (GaussianTensorProducts.flow (t i) p)) fun i p => V i (GaussianTensorProducts.flow (t i) p) := by
  obtain ⟨Q, δ, q, d, -, z, l⟩ := a.exists_pos
  obtain ⟨M, m, -, k⟩ := Pos.exists_flow P b
  exact ⟨Q, _, q, d.mul_bounded m, fun i p g => by nlinarith [l i _ g, k i p, z i]⟩
protected theorem Actual.flow (a : 𝒯.Actual u) : (𝒯.flow t).Actual fun i p => u i (GaussianTensorProducts.flow (t i) p) := let ⟨s, _, ⟨c, t, _, k, v⟩, d⟩ := a
  ⟨Pos.size_flow b s, _, ⟨fun i => (isMap_flow P _).convex (c i), Pos.size_flow b t, _, k, v.flow b⟩, fun i => (isMap_flow P _).dominates (d i)⟩
protected theorem Good.flow (a : 𝒯.Good u) : (𝒯.flow t).Good fun i p => u i (GaussianTensorProducts.flow (t i) p) := let ⟨_, x, y⟩ := a; ⟨_, x.flow b, IsNegligibleAtGoodPlaces.flow b y⟩
protected theorem Slim.flow (a : 𝒯.Slim u) : (𝒯.flow t).Slim fun i p => u i (GaussianTensorProducts.flow (t i) p) := ⟨a.1.flow b, a.2.flow b, fun i _ => a.3 i _⟩
protected theorem IsFlat.flow (a : 𝒯.IsFlat U u) : (𝒯.flow t).IsFlat (fun i p => U i (GaussianTensorProducts.flow (t i) p)) fun i p => u i (GaussianTensorProducts.flow (t i) p) := by
  obtain ⟨Q, q, one, l⟩ := Pos.exists_flow P (R := R) (t := (-t ·)) (by simpa)
  obtain ⟨δ, d, pos, -⟩ := (IsNegligibleAtGoodPlaces.zero (𝒯 := 𝒯)).exists_pos
  obtain ⟨ε, e, h⟩ := a.exists_le q d pos
  obtain ⟨M, m, move⟩ := Pos.exists_le_flow P b
  have c (i) := (isMap_flow P (t i)).convex (a.convex i)
  refine ⟨a.actual.flow b, c, _, m.mul_negligible e, fun i Z k H x z off le => (Pos.le_iff (Pos.divisor x) z (c i)).1 ?_ k H⟩
  have y := one_mul (Q i) ▸ Pos.dom_comp (isMap_flow P _) (l i) x
  have w (p : P) := mul_pos (pos i) (majorant_pos p)
  have back (p : P) : GaussianTensorProducts.flow (t i) (GaussianTensorProducts.flow (-t i) p) = p := by simp [flow_flow, flow_zero]
  simpa [flow_flow, flow_zero] using move i (Pos.divisor y) (a.actual.divisor i) <| h i _ y (fun _ => z _) (fun p m => (off _ (by simpa [back])).trans_le (w p).le)
    fun p m => (le _ (by simpa [back])).trans (by simp only [back]; nlinarith [w p, one i, abs_nonneg (U i p)])
protected theorem Flat.flow (a : 𝒯.Flat U u) : (𝒯.flow t).Flat (fun i p => U i (GaussianTensorProducts.flow (t i) p)) fun i p => u i (GaussianTensorProducts.flow (t i) p) :=
  let ⟨_, x, y⟩ := a; ⟨_, x.flow b, IsNegligibleAtGoodPlaces.flow b y⟩
protected theorem TheoryLe.flow (l : 𝒯.TheoryLe 𝒮) : (𝒯.flow t).TheoryLe (𝒮.flow t) := ⟨fun i => Set.preimage_mono (l.good i), l.roof.flow b, l.hodge.flow b⟩
end

end GaussianTensorProducts.Theory
