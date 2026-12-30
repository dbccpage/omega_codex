import Gln.GaussianModel.SteinbergForms.Crossing.GramMatrix

namespace SteinbergForms.Crossing.IsForm
open GaussianFoundations Filter Topology Finset

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} {N : ℕ} {a : Ideles.Place F → ℂ} {φ : (Full D)ˣ → ℂ} (f : IsForm a φ)
include f

theorem bounded (e : Smoothing N φ) (T : Cosets C N) : ∃ b, ∀ h ∈ CM.units, ∀ x : NormOneGroup D FullAdeleRing, ‖φ (x * h)‖ ≤ b := by
  choose b l using fun s : C.pairs => f.exists_bound s.1.2
  refine (T.finite.image b).bddAbove.imp fun _ le h m x => ?_
  obtain ⟨z, pair⟩ := (C.W.artin CM.baseFieldEmbedding₂).surjective (CM.det h)
  obtain ⟨s, m, u, eq : _ = z⟩ := T.cover ⟨(z, h), pair⟩ m
  obtain ⟨δ, y, k⟩ := exists_of_det (h := s.1.2 * u.1.2) (h' := x * h) (.trans (b := CM.det h)
    ((C.W.artin _).unique (mul_mem s.2 u.2.1) (by subst eq; exact pair)) (by simp [CM.det, show unitReducedNorm x.1 = 1 from x.2]))
  rw [← k, f.left, ← mul_assoc, e.level (h := u.1.2) _ u.2.2]; exact (l s y).trans (le ⟨s, m, rfl⟩)

theorem exists_ne {b} (bound : ∀ h ∈ CM.units, ∀ x : NormOneGroup D FullAdeleRing, ‖φ (x * h)‖ ≤ b) (ne : φ 1 ≠ 0) {p} [Fact p.Prime] {P : SplitPrime D p} {t} (trace : HasTrace P t φ)
    (small : ‖t‖ ≤ n) (big : (2 * n) ^ 2 ≤ p) : ∃ (h : _) (x : NormOneGroup D FullAdeleRing), φ (x * h) ≠ φ h := by
  by_contra! same
  obtain ⟨ι, _, k, card, sum⟩ := trace.sum
  have half (g) : 2 * ‖φ (g * P.full.gl (step p))‖ ≤ ‖φ g‖ := by
    have e := congrArg norm (sum g)
    rw [sum_eq_card_nsmul (b := φ (g * P.full.gl (step p))) fun i _ => by
      obtain ⟨δ, x, e⟩ := exists_of_det (h := g * P.full.gl (step p) * P.full.gl (k i)) (h' := g * P.full.gl (k i * step p)) (by simp only [map_mul]; ac_rfl)
      rw [← e, f.left, same, trace.unramified _ (k i).2], card_univ, card, nsmul_eq_mul] at e
    simp only [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _)] at e
    have l : (2 * n : ℝ) ≤ √p := Real.le_sqrt_of_sq_le (mod_cast big)
    have one : 1 ≤ √p := Real.one_le_sqrt.2 (Nat.one_le_cast.2 NeZero.one_le)
    replace l := l.trans (le_self_pow₀ one (n := m) (by have := two_le_m; omega))
    replace e := e.le
    grw [← single_le_sum (f := (p ^ ·)) (by simp) (self_mem_range_succ m), small, Nat.cast_pow] at e
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < √p ^ m * √p ^ m by positivity)
    nth_rw 1 [← mul_pow, Real.mul_self_sqrt p.cast_nonneg]
    linear_combination 2 * e + √p ^ m * ‖φ g‖ * l
  obtain ⟨j, lt⟩ := pow_unbounded_of_one_lt (b / ‖φ 1‖) (one_lt_two (α := ℝ))
  refine lt.not_ge ((le_div_iff₀ (norm_pos_iff.2 ne)).2 (le_trans ?_ (bound _ (pow_mem (inv_mem (gl_mem_units P (step p))) j) 1)))
  simpa using geom_le (u := fun j => ‖φ ((P.full.gl (step p))⁻¹ ^ j)‖) zero_le_two j fun i _ => by
    simpa only [pow_succ, inv_mul_cancel_right] using half ((P.full.gl (step p))⁻¹ ^ (i + 1))

end SteinbergForms.Crossing.IsForm
