import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.NarrowSection
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.Exhaustion

noncomputable section
namespace FormsAsCovers.Summit.Model
open Grand.Limit Filter Topology

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Model P d} {v w A H : P → ℝ}

variable (X) in
def Pseudo (w : P → ℝ) : Prop := ∀ ⦃t : ℝ⦄ ⦃H⦄, 0 < t → X.IsBig H → X.Effective (t • w + H)

namespace Pseudo

theorem of_nonneg (p : 0 ≤ w) : X.Pseudo w := fun _ _ t big => .of_nonneg (add_nonneg (smul_nonneg t.le p) big.2)

theorem mono (h : X.Pseudo v) (l : v ≤ w) : X.Pseudo w := fun _ _ t big => (h t big).mono (add_le_add (smul_le_smul_of_nonneg_left l t.le) le_rfl)

theorem add (h : X.Pseudo v) (k : X.Pseudo w) : X.Pseudo (v + w) := fun _ _ t big =>
  ((h t (big.smul one_half_pos)).add (k t (big.smul one_half_pos))).mono (le_of_eq (by module))

theorem smul (h : X.Pseudo w) {c : ℝ} (p : 0 ≤ c) : X.Pseudo (c • w) :=
  p.eq_or_lt'.elim (fun z => of_nonneg (by simp [z])) fun p t _ z big => mul_smul t c w ▸ h (mul_pos z p) big

theorem sum {ι : Type*} {s : Finset ι} {w : ι → P → ℝ} (h : ∀ i ∈ s, X.Pseudo (w i)) : X.Pseudo (∑ i ∈ s, w i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (of_nonneg le_rfl) h

theorem pull {X' : Model P' d'} {π} (h : X.Pseudo w) (f : X.Hom X' π) : X'.Pseudo (π w) := fun t U z big => by
  obtain ⟨s, x, p⟩ := ((big.eventually_smul (f.isPull.convex X.isConvex_first)).and eventually_mem_nhdsWithin).exists
  refine (x.add ((h z (X.isBig_first.smul p)).pull f)).mono (le_of_eq ?_)
  change U - s • f.isPull.linear _ + f.isPull.linear _ = t • f.isPull.linear _ + U
  simp only [map_add, map_smul]; abel

theorem of_limit (h : ∀ ε > (0 : ℝ), ∃ v, IsConvex v ∧ ∀ p, v p ≤ w p + ε * majorant p) : X.Pseudo w := fun t U z big => by
  obtain ⟨s, x, (p : 0 < s)⟩ := ((big.eventually_smul Divisors.majorant_mem).and eventually_mem_nhdsWithin).exists
  obtain ⟨v, c, l⟩ := h _ (div_pos p z)
  refine (x.add (.of_convex (c.const_mul z.le))).mono fun q => ?_
  dsimp; grw [l, mul_add, ← mul_assoc, mul_div_cancel₀ _ z.ne']; linarith

end Pseudo

variable (X) in
structure IsWall (b l W : P → ℝ) : Prop where
  convex : IsConvex W
  nonneg : 0 ≤ W
  le : X.Pseudo (l - W + b)
  ge : X.Pseudo (W - l + b)

namespace IsWall
variable {b b' l l' W W' : P → ℝ}

theorem of_le (c : IsConvex W) (p : 0 ≤ W) (h : X.Pseudo (b - W)) : X.IsWall b 0 W :=
  ⟨c, p, h.mono (le_of_eq (by abel)), h.mono fun x => by have := p x; dsimp at *; linarith⟩

theorem mono (h : X.IsWall b l W) (le : b ≤ b') : X.IsWall b' l W := ⟨h.1, h.2, h.3.mono (by gcongr), h.4.mono (by gcongr)⟩

theorem add (h : X.IsWall b l W) (k : X.IsWall b' l' W') : X.IsWall (b + b') (l + l') (W + W') :=
  ⟨h.1.add k.1, add_nonneg h.2 k.2, (h.3.add k.3).mono (le_of_eq (by abel)), (h.4.add k.4).mono (le_of_eq (by abel))⟩

theorem smul (h : X.IsWall b l W) {c : ℝ} (p : 0 ≤ c) : X.IsWall (c • b) (c • l) (c • W) :=
  ⟨h.1.const_mul p, smul_nonneg p h.2, (h.3.smul p).mono (le_of_eq (by module)), (h.4.smul p).mono (le_of_eq (by module))⟩

theorem sum {ι : Type*} {s : Finset ι} {b l W : ι → P → ℝ} (h : ∀ i ∈ s, X.IsWall (b i) (l i) (W i)) : X.IsWall (∑ i ∈ s, b i) (∑ i ∈ s, l i) (∑ i ∈ s, W i) := by
  induction s using Finset.cons_induction with
  | empty => exact of_le .zero le_rfl (.of_nonneg (by simp))
  | cons i s _ k => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sum_cons] using h.1.add (k h.2)

theorem pull {X' : Model P' d'} {ρ : P' → P} (h : X.IsWall b l W) (f : X.Hom X' (· ∘ ρ)) : X'.IsWall (b ∘ ρ) (l ∘ ρ) (W ∘ ρ) :=
  ⟨f.isPull.convex h.1, fun _ => h.2 _, h.3.pull f, h.4.pull f⟩

end IsWall

variable {r : ℕ} {f a : P → ℝ} {s : Fin r → P → ℝ} {W W' : ℝ → P → ℝ}

variable (X f a s W) in
def AreWalls : Prop := ∃ K, ∃ C ≥ (0 : ℝ), ∀ᶠ L in atTop, ∃ c : Fin r → ℝ, (∀ j, c j ∈ Set.Icc 0 K) ∧ X.IsWall (C • (Real.exp (-L) • f + a)) (∑ j, c j • s j) (W L)

namespace AreWalls

theorem of_base {C : ℝ} (p : 0 ≤ C) (h : ∀ᶠ L in atTop, X.IsWall (C • (Real.exp (-L) • f + a)) 0 (W L)) : X.AreWalls f a s W :=
  ⟨0, C, p, h.mono fun _ k => ⟨0, by simp, by simpa only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]⟩⟩

theorem of_line {K C : ℝ} (j) (p : 0 ≤ C) (h : ∀ L, ∃ t ∈ Set.Icc 0 K, X.IsWall (C • (Real.exp (-L) • f + a)) (t • s j) (W L)) : X.AreWalls f a s W :=
  ⟨K, C, p, .of_forall fun L => let ⟨t, m, k⟩ := h L; ⟨fun i => if i = j then t else 0, by grind, by simpa [-smul_add]⟩⟩

theorem zero : X.AreWalls f a s 0 := of_base le_rfl (.of_forall fun _ => .of_le .zero le_rfl (.of_nonneg (by simp)))

theorem add : X.AreWalls f a s W → X.AreWalls f a s W' → X.AreWalls f a s (W + W')
  | ⟨K, _, p, h⟩, ⟨K', _, q, k⟩ => ⟨K + K', _, add_nonneg p q, (h.and k).mono fun _ ⟨⟨c, m, x⟩, c', m', y⟩ =>
    ⟨c + c', fun j => ⟨add_nonneg (m j).1 (m' j).1, add_le_add (m j).2 (m' j).2⟩, by simpa only [Pi.add_apply, add_smul, Finset.sum_add_distrib] using x.add y⟩⟩

theorem sum {ι : Type*} {S : Finset ι} {W : ι → ℝ → P → ℝ} (h : ∀ i ∈ S, X.AreWalls f a s (W i)) : X.AreWalls f a s (∑ i ∈ S, W i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

theorem smul {t : ℝ} (z : 0 ≤ t) : X.AreWalls f a s W → X.AreWalls f a s (t • W)
  | ⟨K, _, p, h⟩ => ⟨t * K, _, mul_nonneg z p, h.mono fun _ ⟨c, m, x⟩ => ⟨(t * c ·), fun j => ⟨mul_nonneg z (m j).1, mul_le_mul_of_nonneg_left (m j).2 z⟩, by
    simpa only [mul_smul, Finset.smul_sum, Pi.smul_apply] using x.smul z⟩⟩

theorem comp {σ : ℝ → ℝ} (f0 : 0 ≤ f) (a0 : 0 ≤ a) (y : ℝ) (le : ∀ᶠ L in atTop, L + y ≤ σ L) : X.AreWalls f a s W → X.AreWalls f a s (W ∘ σ) := by
  refine .imp fun K ⟨C, p, h⟩ => ⟨C * max (Real.exp (-y)) 1, by positivity, ?_⟩
  filter_upwards [le, (tendsto_atTop_mono' _ le (tendsto_atTop_add_const_right _ y tendsto_id)).eventually h] with L l k
  refine k.imp fun _ => .imp_right fun k => k.mono fun x => ?_
  have : 0 ≤ f x := f0 x; have z : 0 ≤ a x := a0 x
  dsimp; rw [mul_assoc, mul_add (max _ _), ← mul_assoc]; gcongr _ * (?_ * _ + ?_)
  · grw [← le_max_left, ← Real.exp_add]; gcongr; linarith
  · exact le_mul_of_one_le_left z (le_max_right ..)

end AreWalls

theorem IsBig.exists_pseudo (big : X.IsBig H) (a : IsConvex A) : ∃ C > (0 : ℝ), X.Pseudo (C • H - A) := by
  obtain ⟨s, lt, (p : 0 < s)⟩ := (((X.tendsto_vol a big.1).eventually_lt_const (lt_two_mul_self big.pos)).and eventually_mem_nhdsWithin).exists
  suffices k : X.Pseudo (H - s • A) from ⟨s⁻¹, inv_pos.2 p, by simpa [smul_sub, p.ne'] using k.smul (inv_pos.2 p).le⟩
  have c : IsConvex (s • A) := a.const_mul p.le
  refine fun t U z u => (Effective.sub (A := t • H) (B := t • s • A) (big.1.const_mul z.le) (c.const_mul z.le) ?_).mono (by simpa [smul_sub] using u.2)
  rw [← smul_add, add_comm, X.vol_smul (show IsConvex (s • A + H) from c.add big.1) z.le, X.vol_smul big.1 z.le, mul_left_comm]; gcongr

end Model

namespace Cover
open Grand.Limit FormsAsCovers.Graph

variable {P : Type} {d : ℕ} [Meets d P] {fast slow G : P → ℝ} {a b : ℝ} {X : Model P (d + 1)}

theorem ArePencils.pseudo (h : ArePencils fast slow) (vol : X.vol = Tests.volume) (k : HasNumbers fast slow a b G) (p : 0 < a) (q : 0 < b) :
    X.Pseudo ((4 * a) • fast + (4 * b) • slow - G) := by
  obtain ⟨s, m, l⟩ := h.narrow vol k p.le
  refine .mono (fun _ _ t big => (l (p := 4 * a) q.le (by nlinarith) t big).1) fun x => ?_
  have : 0 ≤ slow x := h.2.2 x
  dsimp; nlinarith [m.2]

end FormsAsCovers.Summit.Cover
