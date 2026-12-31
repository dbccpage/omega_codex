import Gln.GaussianModel.TensorProducts.CutsAndConvexity.Defs
import Gln.GaussianModel.TensorProducts.LocalCalculus.GoodDivisors

noncomputable section
namespace GaussianTensorProducts.Theory
open Grand.Limit Finset

variable {I P ι κ J : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R K : ι → ℝ} {𝒯 𝒮 : Theory R P} {u v w ε : ι → P → ℝ} {A : ι → Type}

theorem _root_.GaussianTensorProducts.Ages.idle (h : Negligible R K) : 𝒯.IsNegligibleAtGoodPlaces fun i p => K i * majorant p :=
  ⟨_, h.abs, fun i p _ => by simp [abs_of_pos (majorant_pos p)]⟩

namespace Cvx

theorem of_convex (c : ∀ i, IsConvex (u i)) (b : BoundedSize R u) : 𝒯.Cvx u := ⟨u, c, b, .refl⟩
theorem zero : 𝒯.Cvx fun _ _ => 0 := of_convex (fun _ => .zero) NegligibleSize.zero.boundedSize
theorem near (a : 𝒯.Cvx v) (e : 𝒯.Near u v) : 𝒯.Cvx u := a.imp fun _ h => ⟨h.1, h.2.1, e.trans h.2.2⟩
theorem congr (a : 𝒯.Cvx u) (e : ∀ i, ∀ p ∈ 𝒯.good i, u i p = v i p) : 𝒯.Cvx v := a.near (Near.of_eq e).symm

theorem add (a : 𝒯.Cvx u) (b : 𝒯.Cvx v) : 𝒯.Cvx fun i p => u i p + v i p :=
  let ⟨_, c, s, e⟩ := a; let ⟨_, c', s', e'⟩ := b; ⟨_, fun i => (c i).add (c' i), s.add s', e.add e'⟩

protected theorem max (a : 𝒯.Cvx u) (b : 𝒯.Cvx v) : 𝒯.Cvx fun i p => max (u i p) (v i p) :=
  let ⟨_, c, s, e⟩ := a; let ⟨_, c', s', e'⟩ := b; ⟨_, fun i => (c i).max (c' i), s.max s', e.max e'⟩

theorem const_mul (a : 𝒯.Cvx u) (b : Bounded R K) (z : ∀ i, 0 ≤ K i) : 𝒯.Cvx fun i p => K i * u i p :=
  let ⟨_, c, s, e⟩ := a; ⟨_, fun i => (c i).const_mul (z i), s.mul b, e.const_mul b⟩

theorem mono (a : 𝒯.Cvx u) (l : ∀ i, 𝒮.good i ⊆ 𝒯.good i) : 𝒮.Cvx u := a.imp fun _ h => ⟨h.1, h.2.1, NegligibleOn.mono h.2.2 l⟩

theorem comp (a : 𝒯.Cvx u) (f : κ → ι) : (𝒯.comp f).Cvx fun k => u (f k) := let ⟨_, c, s, e⟩ := a; ⟨_, fun _ => c _, s.comp f, e.comp f⟩

protected theorem sum (s : Finset J) {u : J → ι → P → ℝ} (h : ∀ j, 𝒯.Cvx (u j)) : 𝒯.Cvx fun i p => ∑ j ∈ s, u j i p := by
  induction s using cons_induction with
  | empty => exact zero
  | cons a s _ ih => simpa only [sum_cons] using (h a).add ih

theorem sum_finset {s : ∀ i, Finset (A i)} {u : ∀ i, A i → P → ℝ} (b : Bounded R fun i => (#(s i) : ℝ)) (h : (𝒯.terms s).Cvx fun x => u x.1 x.2) :
    𝒯.Cvx fun i p => ∑ a ∈ s i, u i a p := by
  obtain ⟨H, c, ⟨M, hM, size⟩, e⟩ := h
  obtain ⟨δ, d, -, e⟩ := NegligibleOn.exists_uniform Sigma.fst e
  refine ⟨fun i p => ∑ a : s i, H ⟨i, a⟩ p, fun i => .sum fun _ _ => c _,
    ⟨_, Bounded.sum_many (f := fun i a => M ⟨i, a⟩) (by simpa) hM, fun i => .sum fun _ _ => size _⟩, _, b.mul_negligible d, fun i p m => ?_⟩
  dsimp only; rw [← sum_coe_sort, ← sum_sub_distrib]
  exact (norm_sum_le_of_le _ fun a _ => e ⟨i, a⟩ p m).trans (by simp [mul_assoc])

theorem exists_le (a : 𝒯.Cvx u) : ∃ M : ι → ℝ, Bounded R M ∧ ∀ i, ∀ p ∈ 𝒯.good i, |u i p| ≤ M i * majorant p :=
  let ⟨H, _, ⟨_, b, s⟩, _, d, e⟩ := a
  ⟨_, b.add d.bounded, fun i p m => by
    linarith [(s i).abs_le p, show |u i p - H i p| ≤ _ from e i p m, abs_sub_abs_le_abs_sub (u i p) (H i p)]⟩

theorem of_sup [∀ i, Finite (A i)] {u : (Σ i, A i) → P → ℝ} (a : 𝒯.Cvx v) (b : (𝒯.comp Sigma.fst).Cvx u) (small : 𝒯.IsNegligibleAtGoodPlaces ε)
    (lo : ∀ i, ∀ p ∈ 𝒯.good i, v i p ≤ w i p + ε i p ∧ ∀ a, u ⟨i, a⟩ p ≤ w i p + ε i p)
    (hi : ∀ i, ∀ p ∈ 𝒯.good i, w i p ≤ v i p + ε i p ∨ ∃ a, w i p ≤ u ⟨i, a⟩ p + ε i p) : 𝒯.Cvx w := by
  have := fun i => Fintype.ofFinite (A i)
  obtain ⟨V, c, ⟨M, hM, s⟩, e⟩ := a
  obtain ⟨H, c', ⟨M', hM', s'⟩, e'⟩ := b
  obtain ⟨δ, d, d0, e⟩ := NegligibleOn.exists_pos e
  obtain ⟨δ', d', d0', e'⟩ := NegligibleOn.exists_uniform Sigma.fst e'
  obtain ⟨B, hB, -, le⟩ := hM'.exists_uniform Sigma.fst
  obtain ⟨η, hη, small⟩ := small
  let F (i p) (o : Option (A i)) := o.elim (V i p) fun a => H ⟨i, a⟩ p
  refine ⟨fun i p => univ.sup' univ_nonempty (F i p), fun i => IsConvex.sup' (f := fun o p => F i p o) univ_nonempty (by rintro (_ | _) _; exacts [c _, c' _]), ⟨_, hM.max hB, fun i p => ?_⟩,
    _, (d.add d').add hη, fun i p m => ?_⟩ <;> obtain ⟨o, -, eq⟩ := exists_mem_eq_sup' univ_nonempty (F i p)
  · dsimp only; rw [eq]
    cases o; exacts [(s i).mono (le_max_left ..) p, (s' _).mono (le_max_of_le_right (le_of_abs_le (le _))) p]
  have up (o) := le_sup' (F i p) (mem_univ o)
  have x := abs_le.1 (e i p m)
  have y (a) := abs_le.1 (e' ⟨i, a⟩ p m)
  have z := (abs_le.1 (small i p m)).2
  have := mul_pos (d0 i) (majorant_pos p)
  have := mul_pos (d0' i) (majorant_pos p)
  refine abs_le.2 (And.symm ⟨?_, ?_⟩) <;> dsimp only at x y ⊢
  · obtain h | ⟨a, h⟩ := hi i p m
    exacts [by linarith [show V i p ≤ _ from up none], by linarith [show H ⟨i, a⟩ p ≤ _ from up (some a), y a]]
  rw [eq]
  obtain _ | a := o <;> dsimp only [F, Option.elim]
  exacts [by linarith [(lo i p m).1], by linarith [(lo i p m).2 a, y a]]

theorem good_of_add (a : 𝒯.Cvx u) (b : 𝒯.Cvx v) (h : 𝒯.Good fun i p => u i p + v i p) : 𝒯.Good u :=
  let ⟨_, c, s, e⟩ := a; let ⟨_, c', s', e'⟩ := b
  ⟨_, .of_dominates (h.near (e.add e').symm) (s.add s') (fun i => (c i).dominates.add_convex (c' i)) s, e⟩

theorem good_of_vertical (a : 𝒯.Cvx u) (b : 𝒯.Good v) (h : 𝒯.Vertical fun i p => u i p - v i p) : 𝒯.Good u := by
  obtain ⟨U, c, s, e⟩ := a
  obtain ⟨V, ⟨s', H, ⟨-, s'', k, hk, vert⟩, d⟩, e'⟩ := b
  have st : 𝒯.Standard fun i p => U i p + (H i p - V i p) :=
    ⟨fun i => (c i).add (d i).2, s.add (s''.sub s'), k, hk, ((h.near (e.sub e').symm).add vert).congr fun _ _ _ => by ring⟩
  exact ⟨U, ⟨s, _, st, fun i => (c i).dominates.add_convex (d i).2⟩, e⟩

theorem good_of_add_vertical (a : 𝒯.Cvx fun i p => v i p + u i p) (b : 𝒯.Good v) (h : 𝒯.Vertical u) : 𝒯.Good u := by
  simpa using (a.good_of_vertical b (by simpa)).sub b

theorem good_hodge (a : 𝒯.Cvx 𝒯.hodge) : 𝒯.Good 𝒯.hodge :=
  let ⟨H, c, s, e⟩ := a; ⟨H, Standard.actual ⟨c, s, _, .const 1, .below_of_isNegligibleAtGoodPlaces (by simpa only [one_mul] using! e.symm)⟩, e⟩

end Cvx

theorem Good.exists_good_cvx_add_sub (a : 𝒯.Good u) : ∃ H, 𝒯.Good H ∧ 𝒯.Cvx H ∧ 𝒯.Cvx (fun i p => H i p + u i p) ∧ 𝒯.Cvx fun i p => H i p - u i p :=
  let ⟨_, ⟨s, H, h, d⟩, e⟩ := a
  ⟨H, h.actual.good, .of_convex h.convex h.size, ⟨_, fun i => (d i).1, h.size.add s, Near.refl.add e⟩, _, fun i => (d i).2, h.size.sub s, Near.refl.sub e⟩

theorem Good.exists_common {s : ∀ i, Finset (A i)} {u : (Σ i, s i) → P → ℝ} (b : Bounded R fun i => (#(s i) : ℝ)) (a : (𝒯.terms s).Good u) :
    ∃ H, 𝒯.Good H ∧ 𝒯.Cvx H ∧ ((𝒯.terms s).Cvx fun k p => H k.1 p + u k p) ∧ (𝒯.terms s).Cvx fun k p => H k.1 p - u k p := by
  classical
  obtain ⟨H, g, c, x, y⟩ := a.exists_good_cvx_add_sub
  have rest := Cvx.sum_finset (𝒯 := 𝒯.terms s) (s := fun k => univ.erase k.2) (u := fun k a => H ⟨k.1, a⟩)
    ((b.comp _).of_nonneg (fun _ => Nat.cast_nonneg _) fun k => Nat.cast_le.2 (card_erase_le.trans (by simp)))
    (c.comp fun k : Σ k : Σ i, s i, univ.erase k.2 => ⟨k.1.1, k.2⟩)
  have card : Bounded R fun i => (#(univ : Finset (s i)) : ℝ) := by simpa
  let e (k : Σ i, (univ : Finset (s i))) : Σ i, s i := ⟨k.1, k.2⟩
  refine ⟨fun i p => ∑ a, H ⟨i, a⟩ p, .sum_finset card (g.comp e), .sum_finset card (c.comp e), (x.add rest).congr ?_, (y.add rest).congr ?_⟩ <;>
    intro k p _ <;> rw [sum_erase_eq_sub (mem_univ _)] <;> ring

theorem _root_.GaussianTensorProducts.Ages.exists_top [Finite J] (f : J → ℝ) : ∃ D, 0 ≤ D ∧ (∀ j, f j ≤ D) ∧ (D = 0 ∨ ∃ j, D = f j) := by
  obtain ⟨o, h⟩ := Finite.exists_max fun o : Option J => o.elim 0 f
  exact ⟨_, h none, fun j => h j, by cases o <;> simp⟩

theorem Slim.exists_top {s : ∀ i, Finset (A i)} {u : (Σ i, s i) → P → ℝ} (b : Bounded R fun i => (#(s i) : ℝ)) (a : (𝒯.terms s).Good u) (h : 𝒯.Slim v)
    (l : ∀ k, ∀ p ∈ 𝒯.good k.1, u k p ≤ v k.1 p) : ∃ D, 𝒯.Slim D ∧ ∀ i p, (∀ a, u ⟨i, a⟩ p ≤ D i p) ∧ (D i p = 0 ∨ ∃ a, D i p = u ⟨i, a⟩ p) := by
  choose D z top using fun i p => Ages.exists_top (u ⟨i, ·⟩ p)
  obtain ⟨H, g, c, x, -⟩ := a.exists_common b
  refine ⟨D, ⟨(c.of_sup x .zero (fun i p _ => by simpa [z] using (top i p).1) fun i p _ => ?_).good_of_add_vertical g ?v, ?v, fun i p _ => z i p⟩, top⟩
  · exact (top i p).2.imp (by simp +contextual) (.imp (by simp +contextual))
  refine h.vertical.of_le fun i p m => (abs_of_nonneg (z i p)).trans_le ?_
  obtain e | ⟨a, e⟩ := (top i p).2 <;> rw [e]
  exacts [h.nonneg i p m, l ⟨i, a⟩ p m]

end GaussianTensorProducts.Theory
