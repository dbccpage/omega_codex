import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.Powers

namespace Maass
open GaussianFoundations Filter

variable {I : Type} {l : Filter I} [Unbounded l] {P : (I → ℕ) → Prop}

variable (l) in
def often : Filter (I → ℕ) where
  sets := {s | ∀ᶠ k in slow l, ∃ᶠ k' in slow l, ∀ᶠ m in slow l, k * k' * m ∈ s}
  univ_sets := by simp; infer_instance
  sets_of_superset := fun (h : ∀ᶠ _ in slow l, _) s => h.mono fun _ h => h.mono fun _ h => h.mono fun _ h => s h
  inter_sets := fun (h : ∀ᶠ _ in slow l, _) (h' : ∀ᶠ _ in slow l, _) => (h.and (slow_mul h')).mono fun k h => frequently_slow_of_mul <|
    (h.1.and_eventually h.2).mono fun a h => (h.2.and_eventually (slow_mul h.1)).mono fun b h => (h.2.and h.1).mono fun m h => by simpa [mul_assoc] using h

theorem eventually_often : (∀ᶠ u in often l, P u) ↔ ∀ᶠ k in slow l, ∃ᶠ k' in slow l, ∀ᶠ m in slow l, P (k * k' * m) := .rfl

theorem often_of_slow (h : ∀ᶠ u in slow l, P u) : ∀ᶠ u in often l, P u := eventually_often.2 ((slow_mul (slow_mul h)).mono fun _ => Eventually.frequently)

theorem frequently_often (h : ∀ u : I → ℕ, (∀ n, 0 < u n) → ∃ᶠ k in slow l, P (u * k)) : ∃ᶠ u in often l, P u := fun no => by
  obtain ⟨k, p, no⟩ := (slow_pos.and (eventually_often.1 no)).exists
  obtain ⟨k', no, p'⟩ := (no.and_eventually slow_pos).exists
  exact h (k * k') (fun n => mul_pos (p n) (p' n)) no

namespace Varieties
open Roofs
variable {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X Y R T : ∀ n, Sys (Ω n)} {θ ε : ℝ}

theorem precedes_of_dot {ξ} (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (e : ξ = 𝓕.cls Y - 𝓕.cls X) (p : 0 ≤ 𝓕.dot 𝓕.rulings ξ) (q : 0 ≤ 𝓕.dot ξ ξ) : 𝓕.Precedes X Y :=
  (riemann rfl x y e (by rwa [← dot_apply, dot_comm]) (by rwa [← dot_apply])).1

variable (𝓕) in
structure Tight (θ : ℝ) (X R : ∀ n, Sys (Ω n)) : Prop where
  left : 𝓕.Line X
  right : 𝓕.Line R
  incl : 𝓕.Incl X R
  le : 𝓕.cls R ≤ 𝓕.cls X + θ • 𝓕.rulings

theorem Line.tight (x : 𝓕.Line X) : 𝓕.Tight 0 X X := ⟨x, x, .refl x.over, by simp⟩

theorem Tight.mono (h : 𝓕.Tight ε X R) (l : ε ≤ θ) : 𝓕.Tight θ X R := { h with le := h.le.trans (add_le_add le_rfl (smul_rulings_le l)) }

theorem Tight.mul {a} (h : 𝓕.Tight θ X R) (t : 𝓕.Box T a) (l : ∀ i, a i ≤ ε) : 𝓕.Tight (θ + ε) X (R * T) := by
  refine ⟨h.left, h.right.mul t.line, h.incl.comp (incl_mul h.right.over t.even.over), ?_⟩
  rw [cls_mul h.right.rational t.even.rational, add_smul, ← add_assoc, t.cls_eq]
  exact add_le_add h.le (by rw [rulings, Finset.smul_sum]; exact Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_right (l i) (nef_ruling _ i).nonneg)

theorem Precedes.often (h : 𝓕.Precedes X Y) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (p : 0 < θ) :
    ∀ᶠ u in often (𝓕.𝒰 : Filter I), ∃ R, 𝓕.Incl (bundle u X) R ∧ (𝓕.scale u).Tight θ (bundle u Y) R := by
  refine eventually_often.2 <| ((h θ p).and (slow_mul (slow_pos.and (lifts y)))).mono fun k h => (h.1.and_eventually h.2).mono fun k' ⟨⟨R, r, i, j, le⟩, pos, y⟩ => ?_
  generalize k * k' = u at *
  filter_upwards [slow_pos, i.slow (x.over.pows u) r.over, j.slow y.rational.over r.over, r.slow_line, y.rational.slow_line,
    (up_mono le :), (lifts r :), (lifts y.rational :), lift_rulings (𝓕.scale u)] with m pos' i j a b le r y o
  rw [bundle_mul, bundle_mul, ← 𝓕.scale_scale pos pos']
  rw [map_add, map_smul, o, bundle_def, ← r.cls, ← y.cls] at le
  exact ⟨_, i, b, a, j, le⟩

theorem often_tight (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (p : 0 < θ) (h : ‖𝓕.cls X - 𝓕.cls Y‖ ≤ θ / 8) :
    ∀ᶠ u in often (𝓕.𝒰 : Filter I), ∃ R, (𝓕.scale u).Tight θ (bundle u X) R ∧ (𝓕.scale u).Tight θ (bundle u Y) R := by
  obtain ⟨T, t⟩ := 𝓕.exists_box (a := fun _ => 3 * θ / 8) fun _ => by positivity
  have key {X Y} (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (h : ‖𝓕.cls Y - 𝓕.cls X‖ ≤ θ / 8) :
      ∀ᶠ u in often (𝓕.𝒰 : Filter I), ∃ R, 𝓕.Incl (bundle u X) R ∧ (𝓕.scale u).Tight (θ / 2) (bundle u Y) R := by
    have e : (3 * θ / 8) • 𝓕.rulings + (𝓕.cls Y - 𝓕.cls X) = 𝓕.cls (Y * T) - 𝓕.cls X := by rw [cls_mul y t.even.rational, cls_box t]; abel
    generalize 𝓕.cls Y - 𝓕.cls X = ξ at h e
    have a := neg_le_of_abs_le ((abs_dot_le _ ξ).trans (mul_le_mul ((nef_rulings 𝓕).length_le.trans_eq dot_rulings_self) h (norm_nonneg _) zero_le_two))
    have b := neg_le_of_abs_le ((abs_dot_le ξ ξ).trans (mul_self_le_mul_self (norm_nonneg _) h))
    have z := y.mul t.even.rational
    filter_upwards [(precedes_of_dot x z e (by simp; linarith) (by simp [dot_comm ξ 𝓕.rulings]; nlinarith)).often (θ := θ / 8) x z (by positivity),
      often_of_slow (t.slow.and y.slow_line)] with u ⟨R, i, _, r, j, le⟩ ⟨t, y⟩
    rw [bundle_def] at t y
    rw [map_mul] at j le
    exact ⟨R, i, y, r, (incl_mul y.over t.even.over).comp j, le.trans_eq (by rw [cls_mul y.rational t.even.rational, cls_box t]; module)⟩
  filter_upwards [key x y ((norm_sub_rev ..).trans_le h), key y x h] with u ⟨R, i, t⟩ ⟨_, j, s⟩
  exact ⟨R, ⟨s.left, t.right, i, t.le.trans ((add_le_add ((Incl.cls_le (𝓕 := 𝓕.scale u) j t.left.over s.right.rational).trans s.le) le_rfl).trans_eq (by module))⟩,
    t.mono (by linarith)⟩

variable (𝓕) in
structure HasNearMaximalVolume (c : Fin 2 → ℝ) (η : ℝ) (ξ : 𝓕.Cl) : Prop where
  nef : Nef ξ
  degree (i) : 𝓕.degree i ξ ≤ c i + η
  vol : c 0 * c 1 - η ≤ 𝓕.vol ξ

theorem HasNearMaximalVolume.length_le {c η ξ ξ'} (h : 𝓕.HasNearMaximalVolume c η ξ) (h' : 𝓕.HasNearMaximalVolume c η ξ') (c1 : ∀ i, 1 ≤ c i) (e0 : 0 ≤ η) (p : 0 ≤ ε)
    (small : ((c 0 + c 1 + 2) * η) ^ 2 + 2 * (c 0 + c 1 + 1) * η ≤ ε ^ 2) : ‖ξ - ξ'‖ ≤ 2 * ε := by
  have key {ξ} (h : 𝓕.HasNearMaximalVolume c η ξ) : ‖ξ - (c 0 • 𝓕.ruling 0 + c 1 • 𝓕.ruling 1)‖ ≤ ε := by
    obtain ⟨n, d, v⟩ := h
    rw [vol_eq_dot] at v
    have ⟨a, b, x, y⟩ := And.intro (c1 0) (And.intro (c1 1) (And.intro (d 0) (d 1)))
    have := dot_self_le_degrees ξ
    have lo : c 0 - (c 0 + 1) * η ≤ 𝓕.degree 0 ξ := le_of_mul_le_mul_right (a := c 1 + η) (by
      have := n.degree_nonneg 0; have := (zero_le_one.trans a); nlinarith [mul_nonneg this e0]) (by linarith)
    have hi : c 1 - (c 1 + 1) * η ≤ 𝓕.degree 1 ξ := le_of_mul_le_mul_right (a := c 0 + η) (by
      have := n.degree_nonneg 1; have := (zero_le_one.trans b); nlinarith [mul_nonneg this e0]) (by linarith)
    have sq : (𝓕.degree 0 ξ - c 0 + (𝓕.degree 1 ξ - c 1)) ^ 2 ≤ ((c 0 + c 1 + 2) * η) ^ 2 := sq_le_sq' (by linarith) (by nlinarith)
    refine le_of_sq_le_sq ?_ p
    simp [length_sq, dot_rulings, dot_comm ξ (𝓕.ruling _), dot_ruling, degree_ruling]
    nlinarith
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add (key h) ((norm_sub_rev ..).trans_le (key h'))).trans (two_mul _).ge)

end Varieties
end Maass
