import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.MirroredFunctions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.StandardLine

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda.Standard
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model RamanujanBound Matrix

variable {K F Ω : Type} [OpField K] [OpField F] [OpField Ω] [Consts K F] {S : Exchange K F} {φ : F →ₒ Ω} {R : Set Site} (W : Standard S φ R) {D E m n k : ℝ}
  {x q p y z : Up F} {τ b : Up Ω}

theorem κ_eq (z : 0 ≤ m) (l : m ≤ n) (l' : m ≤ k) (a : S.IsPoly (n - m, n - m) p) (b : S.IsPoly (k - m, k - m) q) (o : Lies Rᶜ x)
    (e : ∀ ⦃w a⦄, a ∈ S.O w → S.Θ (p • a) = x • S.Θ (q • a)) (y) : W.κ n (W.act m n (up φ p) y) = x • W.κ k (W.act m k (up φ q) y) := by
  refine sub_eq_zero.1 ((Submodule.mem_bot (Up K)ᵐᵒᵖ).1 (S.saturated_bot.comap (W.κ n ∘ₗ W.act m n (up φ p) - times K x ∘ₗ W.κ k ∘ₗ W.act m k (up φ q))
    (bot_unique ((Rk.anti_right (Submodule.span_le.2 ?_)).trans (W.dense z).le)) (Submodule.mem_top (x := y))))
  rintro y ⟨g, v, -, on, mem, h⟩
  change W.κ n (W.act m n (up φ p) y) - x • W.κ k (W.act m k (up φ q) y) = 0
  rw [h l a, h l' b, e mem, ← mul_smul, ← mul_smul, (Apart.commute ⟨R, on, o⟩).eq, sub_self]

theorem Rk_range (p : 0 ≤ m) (l : m ≤ n) (h : τ ∈ W.wide (n - m)) : .ofReal (‖τ‖ * m ^ 2) ≤ Rk (W.act m n τ).range ⊥ := by
  have k := (W.even (y := .of fun _ _ : Unit => τ) p l fun _ _ => h).1
  rw [Mx.rk_unit] at k
  exact (ENNReal.ofReal_le_of_le_toReal k).trans (le_trans (Rk.mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, ⟨x (), rfl⟩, funext (by simp [blocks_apply])⟩) (Submodule.map_bot _).le)
    (Rk.map_le (LinearMap.pi fun _ : Unit => .id) ..))

theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.le_of_shift {r s : ℝ} (h : ∀ᶠ n in atTop, r * (n - D) ^ 2 ≤ s * n ^ 2) : r ≤ s :=
  le_of_tendsto (tendsto_shift r D) ((h.and (eventually_gt_atTop 0)).mono fun _ l => (div_le_iff₀ (pow_pos l.2 2)).2 l.1)

namespace Jets
variable {W}

theorem raise (h : W.Jets D τ z) (p : 0 ≤ D) (l : D ≤ E) : W.Jets E τ z := ⟨W.mono l h.mem, h.lies, h.poly.mono ⟨l, l⟩, fun {n} k => by
  obtain ⟨m, e⟩ : ∃ m, n - E = m - D := ⟨_, (add_sub_cancel_right ..).symm⟩
  have one {t : ℝ} (p : 0 ≤ t) : S.IsPoly (t, t) 1 := Pads.IsPoly.one.mono ⟨p, p⟩
  have val {n} (l : m ≤ n) (x) : W.act m n (up φ 1) (W.act (m - D) m τ x) = W.act _ n τ x := by
    rw [W.act_act (by simpa using h.mem) (W.poly (sub_nonneg.2 l) (one (sub_nonneg.2 l))), map_one, one_mul]
  have le : m ≤ n := by linarith
  rw [e]; intro x
  rw [← val le, W.κ_eq (x := 1) (by linarith) le le_rfl (one (sub_nonneg.2 le)) (one (sub_self m).ge) (.of_fixed smul_one) (by simp), one_smul, val le_rfl, h.eq (by linarith)]⟩

theorem le_norm (h : W.Jets D τ z) (p : 0 ≤ D) : ‖τ‖ ≤ ‖z‖ := le_of_shift <| (eventually_ge_atTop D).mono fun n l => by
  have k := W.Rk_range (τ := τ) (sub_nonneg.2 l) (sub_le_self n p) (by simpa using h.mem)
  rw [← Rk.map_eq (W.injective (p.trans l)), Submodule.map_bot] at k
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← area_diag (p.trans l)]
  exact k.trans (S.even (LinearMap.map_le_range.trans (W.range (p.trans l)).le) (by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, (h.eq l x).symm⟩))

theorem norm_le (h : W.Jets D τ y) (k : W.Jets D b z) (p : 0 ≤ D) (m : S.IsMirrored x) (o : Lies Rᶜ x) : ‖x * y - z‖ ≤ ‖up φ x * τ - b‖ := le_of_forall_pos_le_add fun ρ pos => by
  obtain ⟨C, q, m, large⟩ := m ρ pos
  obtain ⟨E, big, le⟩ := exists_ge_ge C D
  replace h := h.raise p le; replace k := k.raise p le; replace p := p.trans le
  suffices ‖x * y - z‖ + ‖q‖ ≤ 1 + ‖up φ x * τ - b‖ by linarith
  refine le_of_shift (D := E) ((eventually_ge_atTop E).mono fun n l => ?_)
  have poly {q} (h : S.IsPoly (C, C) q) : S.IsPoly (n - (n - E), n - (n - E)) q := h.mono (by simpa)
  have wide {q} (h : S.IsPoly (C, C) q) := W.poly (by simpa) (poly h)
  have a := sub_nonneg.2 l; have c := sub_le_self n p
  obtain ⟨Z, eq⟩ : ∃ Z, Z = !![τ, up φ q; b, up φ (x * q)] := ⟨_, rfl⟩
  have rank : Mx.rk Z ≤ 1 + ‖up φ x * τ - b‖ := by
    rw [show Z = !![1; up φ x] * !![τ, up φ q] + !![0, 0; b - up φ x * τ, 0] by ext i j; fin_cases i <;> fin_cases j <;> simp [eq, vecMul, dotProduct]]
    grw [Mx.rk_add_le, Mx.rk_mul_le_right, Mx.rk_le_rows !![τ, _], Mx.rk_le_sum]; simp [norm_sub_rev]
  have upper := (W.even (y := Z) a c (by simpa [eq, Fin.forall_fin_two] using And.intro (And.intro h.mem (wide m.den)) (And.intro k.mem (wide m.num)))).2
  grw [rank] at upper
  have val (v) : blocks (W.act (n - E) n <| Z · ·) v = ![W.act _ n τ (v 0) + W.act _ n (up φ q) (v 1), W.act _ n b (v 0) + W.act _ n (up φ (x * q)) (v 1)] := by
    ext i; rw [blocks_apply, Fin.sum_univ_two, eq]; fin_cases i <;> rfl
  generalize blocks (W.act (n - E) n <| Z · ·) = f at val upper
  rw [len, ← ENNReal.le_ofReal_iff_toReal_le (Rk_ne_top (Submodule.fg_range _) _) (by positivity), ← Rk.map_add_ker (times K x ∘ₗ W.κ n ∘ₗ .proj 0 - W.κ n ∘ₗ .proj 1)] at upper
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), add_mul]
  refine ENNReal.ofReal_add_le.trans (le_trans (add_le_add ?_ ?_) upper)
  · rw [← area_diag a]
    refine (S.toPads.norm_le ..).trans ((Rk.map_bot ..).ge.trans (Rk.mono_left ?_))
    rintro _ ⟨_, mem, rfl⟩
    obtain ⟨v, rfl⟩ := (W.range a).ge (S.O_le _ mem)
    exact ⟨_, ⟨![v, 0], rfl⟩, by simp [val, h.eq l, k.eq l, sub_smul, mul_smul]⟩
  rw [← (up φ).rank_map]
  refine (W.Rk_range a c (wide m.den)).trans (le_trans (Rk.mono ?_ (Submodule.map_bot _).le) (Rk.map_le (.proj 0) ..))
  rintro _ ⟨v, rfl⟩
  exact ⟨_, ⟨⟨![0, v], rfl⟩, by simp [val, W.κ_eq a c c (poly m.num) (poly m.den) o m.eq, -map_mul]⟩, by simp [val]⟩

theorem mul_eq (h : W.Jets D τ y) (k : W.Jets D b z) (p : 0 ≤ D) (m : S.IsMirrored x) (o : Lies Rᶜ x) (e : up φ x * τ = b) : x * y = z := by
  simpa [e, sub_eq_zero] using h.norm_le k p m o

theorem eq_self (h : W.Jets D 1 1) (k : W.Jets D b z) (p : 0 ≤ D) (m : S.IsMirrored x) (e : up φ x = b) : x = z := by
  simpa using h.mul_eq k p m ((up φ).lies_iff.1 (e ▸ k.lies)) (by rwa [mul_one])

end FormsAsCovers.Summit.Prime.Yoneda.Standard.Jets
