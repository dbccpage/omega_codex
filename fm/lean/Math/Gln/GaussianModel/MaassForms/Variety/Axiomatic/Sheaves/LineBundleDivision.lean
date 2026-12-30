import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Sheaves.Rays
import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Sheaves.DivisionInOneField
import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.CutDegree
import Gln.GaussianModel.MaassForms.Variety.Order.Covering

namespace Maass.Varieties.Printed.Sheaves
open GaussianFoundations GaussianFoundations.Galois Filter Topology Real Growth
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {G : ℚ → ∀ n, Sys (Ω n)} {N A W D : ∀ n, (Ω n).Sub Unit} {U : I → Set Site} {ε : ℝ}

def system (W Y : ∀ n, (Ω n).Sub Unit) (n : I) : Sys (Ω n) := sys (W n) (Y n)

variable (𝓕) in
structure IsDivided (U : I → Set Site) (N A W D : ∀ n, (Ω n).Sub Unit) : Prop where
  «over» : 𝓕.Over (system N A)
  sites : ∀ᶠ n in 𝓕.𝒰, (U n).Countable ∧ On (U n)ᶜ (N n) ∧ On (U n)ᶜ (A n) ∧ On (U n) (W n) ∧ 𝓕.const n (W n) ∧ A n ≤ D n
  share : ∃ C, ∀ᶠ n in 𝓕.𝒰, exc (N n) (A n) * rk (W n) ≤ C * exc (N n ⊓ W n) (D n)
  rational : 𝓕.Rational (system (N ⊓ W) D)

theorem Ray.exists_term (g : Ray 𝓕 G) (d : IsDivided 𝓕 U N A W D) (h : 𝓕.Incl (G 1) (system N A)) (ε0 : 0 < ε) :
    ∃ Y, (𝓕.Rational Y ∧ ∀ i, 𝓕.deg Y i ≤ 2 * 𝓕.deg (system (N ⊓ W) D) i + ε) ∧
      (∀ᶠ n in 𝓕.𝒰, Mirrors (𝓕.const n) (U n) ε (N n) (A n) (W n) (D n) (Y n)) ∧ ∀ t : ℚ, 0 < t → t + ε ≤ 1 →
        ∃ E, (𝓕.Rational E ∧ ∀ i, 𝓕.deg E i ≤ 0 + ε) ∧ ∀ᶠ n in 𝓕.𝒰, Sys.Covers (𝓕.const n) ε (system (N ⊓ W) D n * E n) (Y n * G t n) := by
  obtain ⟨C, share⟩ := d.share
  obtain ⟨θ, θ0, half, e₁, e₂, e₃⟩ := (show ∀ᶠ θ in 𝓝 0, 1 < 2 * ((1 - 7 * (2 * θ) * C) * (1 - θ)) ∧ 1 - (1 - 7 * (2 * θ) * C) * (1 - θ) + θ < ε / 2 ∧
      7 * (2 * θ) < ε ∧ 0 < 1 - 7 * (2 * θ) * C ∧ 2 * θ < 1 by
    repeat' apply Eventually.and
    all_goals exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [ε0])).exists_gt
  have small (c : ℝ) {x : ℝ} (p : 0 < x) := (tendsto_const_div_atTop_nhds_zero_nat c).eventually_le_const p
  obtain ⟨l, ⟨P, V, j, p, v, root, time, s, X, le, cut⟩, l0, l₁, l₂⟩ := ((g.exists_cut d.over h θ0).and <| (eventually_gt_atTop 0).and <|
    (small 2 ε0).and (small ((2 / ε) ^ 2) θ0)).exists
  have r := d.rational.mul p.rational
  have x0 := exp_pos (-l)
  have s0 : 0 < s := lt_of_lt_of_le (mul_pos (by linarith [e₃.2]) x0) le
  obtain ⟨η, η0, zero, c⟩ := exists_slow_pos cut.cut
  obtain ⟨σ, Y, c, y⟩ := r.over.exists_isCut (V := V) (j := j) (η := fun n => η n * C) (P := fun n Y =>
    (1 - 7 * (2 * θ) * C) * ((X n).rank / ((system N A * P) n).rank) * ((system (N ⊓ W) D * P) n).rank ≤ Y.rank ∧
      Mirrors (𝓕.const n) (U n) (7 * (2 * θ)) (N n) (A n) (W n) (D n) Y) (by
    filter_upwards [d.over, d.sites, p.over, v.over, c, share, cut.share.eventually_const_lt s0, zero.eventually_lt (cut.share.const_mul (2 * θ)) (by positivity),
      (time.tendsto_pow.sub cut.share).abs.eventually_lt (cut.share.const_mul (2 * θ)) (by
        rw [abs_of_nonneg (sub_nonneg.2 (cut.share_le time))]
        linarith [mul_le_mul_of_nonneg_left le θ0.le, mul_lt_mul_of_pos_left e₃.2 (mul_pos θ0 x0)])] with n x ⟨u, o₁, o₂, o₃, w, l⟩ p v c share pos a b
    exact exists_mirror_mul (𝓕.term n).rich (𝓕.term n).swaps x p w v.source u o₁ o₂ o₃ l c (η0 n).le pos rfl b.le a.le share) (by simpa using zero.mul_const C)
  have big : (1 - 7 * (2 * θ) * C) * (1 - θ) * exp (-l) ≤ σ := le_trans (by rw [mul_assoc]; gcongr; exact e₃.1.le) <|
    le_of_tendsto_of_tendsto (cut.share.const_mul (1 - 7 * (2 * θ) * C)) c.share ((y.and r.over).mono fun n h => (le_div_iff₀ h.2.pos).2 h.1.1)
  replace half : exp (-l) ≤ 2 * σ := by linarith [mul_lt_mul_of_pos_right half x0]
  have σ0 : 0 < σ := by linarith
  refine ⟨Y, ⟨c.rational σ0 r, fun i => ?_⟩, y.mono fun n ⟨_, K, B, a, b, c, d, e⟩ => ⟨K, B, a, b, c, d, fun Z z => (e Z z).trans (by gcongr; simp)⟩, fun t t0 t1 => ?_⟩
  · refine ((deg_cut c time σ0 r v i).trans (show _ ≤ 2 * 𝓕.deg (system (N ⊓ W) D * P) i from (div_le_iff₀ σ0).2 ?_)).trans ?_
    · linarith [mul_le_mul_of_nonneg_right half (deg_nonneg (𝓕 := 𝓕) (system (N ⊓ W) D * P) i)]
    · rw [deg_mul d.rational p.rational, p.deg_eq]; linarith
  obtain ⟨m, lo, hi⟩ : ∃ m : ℕ, t * l < m ∧ m ≤ t * l + 1 := ⟨⌊t * l⌋₊ + 1, by simpa using Nat.lt_floor_add_one _, by simpa using Nat.floor_le (by positivity)⟩
  have m0 : 0 < m := Nat.cast_pos.1 (lt_trans (by positivity) lo)
  have gap : ε * l / 2 ≤ l - m := by
    have : (m : ℝ) ≤ t * l + 1 := mod_cast hi
    linarith [(div_le_iff₀ (by positivity)).1 l₁, mul_le_mul_of_nonneg_right t1 (l.cast_nonneg (α := ℝ))]
  have pos : 0 < ε * l / 2 := by positivity
  obtain ⟨E, e, i⟩ := ((g.divides t0 ((lt_mul_inv_iff₀ (by positivity)).2 lo)).trans (g.pow (by positivity) m0).2).trans (.of_incl (root.pow m))
  refine ⟨P * E, ⟨(p.mul e).rational, fun i => by simp [(p.mul e).deg_eq]; linarith⟩, ?_⟩
  rw [exp_neg, mul_inv_le_iff₀ (exp_pos _)] at big
  have var : l / (l - m : ℝ) ^ 2 ≤ θ := by grw [← gap, ← l₂]; exact le_of_eq (by field_simp)
  have o := c.over_left σ0
  filter_upwards [c.covers (ε := ε / 2) (m := m) time σ0 (by linarith) (by linarith), e.over, o,
    i.covers (g.even t0).over ((v.over.pow m).mul e.over) _ (half_pos ε0)] with n a e o b
  have := (a.mul_right e).trans (mul_assoc (Y n) _ (E n) ▸ b.mul_left o)
  simpa only [Pi.mul_apply, mul_assoc, add_halves] using this

theorem rational_diagonal {Y : ℕ → ∀ n, Sys (Ω n)} {a : ι → ℝ} (y : ∀ᶠ j : ℕ in atTop, 𝓕.Rational (Y j) ∧ ∀ i, 𝓕.deg (Y j) i ≤ a i + 1 / (j + 1)) :
    ∀ᶠ k in 𝓕.slow, 𝓕.Rational (fun n => Y (k n) n) ∧ ∀ i, 𝓕.deg (fun n => Y (k n) n) i ≤ a i := by
  have := rational_slow_diagonal (𝓕 := 𝓕) (X := Y) (u := fun _ _ => 1) (a := a)
  rw [show (𝓕.scale fun _ => 1) = 𝓕 from 𝓕.scale_one] at this
  refine this fun ε e => ?_
  filter_upwards [y, (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const e] with j y l using ⟨y.1, fun i => by linarith [y.2 i]⟩

theorem Ray.divide (g : Ray 𝓕 G) (d : IsDivided 𝓕 U N A W D) (h : 𝓕.Incl (G 1) (system N A)) :
    ∃ Y, 𝓕.Rational Y ∧ 𝓕.cls Y + 𝓕.cls (G 1) ≤ 𝓕.cls (system (N ⊓ W) D) ∧
      ∃ ε : I → ℝ, Tendsto ε 𝓕.𝒰 (𝓝 0) ∧ ∀ᶠ n in 𝓕.𝒰, Mirrors (𝓕.const n) (U n) (ε n) (N n) (A n) (W n) (D n) (Y n) := by
  choose Y y m c using fun j : ℕ => g.exists_term d h (ε := 1 / (j + 1)) (by positivity)
  have zero := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have covers (t : Set.Ioo (0 : ℚ) 1) : ∀ᶠ k in 𝓕.slow, ∃ E, 𝓕.Rational E ∧ 𝓕.cls E = 0 ∧ 𝓕.Covers (system (N ⊓ W) D * E) ((fun n => Y (k n) n) * G t) := by
    obtain ⟨E, e⟩ := (((zero.const_add (t.1 : ℝ)).eventually_le_const (u := 1) (by rw [add_zero]; exact_mod_cast t.2.2)).mono fun j => c j t t.2.1).choice
    filter_upwards [rational_diagonal (e.mono fun _ h => h.1), slow_of_eventually (e.mono fun _ h => h.2), slow_tendsto] with k r c top
    refine ⟨_, r.1, cls_eq_zero fun i => (r.2 i).antisymm (deg_nonneg _ i), fun ε e => ?_⟩
    filter_upwards [c, (zero.comp top).eventually_le_const e] with n c using c.mono
  obtain ⟨k, ⟨y, -⟩, c, m, top⟩ := ((rational_diagonal (.of_forall y)).and <| (eventually_countable_forall.2 covers).and <|
    (slow_of_eventually (.of_forall m)).and slow_tendsto).exists
  refine ⟨_, y, le_of_forall_le_add (𝓕.cls (G 1)) fun ε e => ?_, _, zero.comp top, m⟩
  obtain ⟨t, lo, hi⟩ := exists_rat_btwn (max_lt one_pos (sub_lt_self 1 e))
  have t0 : 0 < t := mod_cast (max_lt_iff.1 lo).1
  obtain ⟨E, e, z, c⟩ := c ⟨t, t0, mod_cast hi⟩
  have := c.cls_le (d.rational.mul e) (y.mul (g.rational t0))
  rw [cls_mul d.rational e, cls_mul y (g.rational t0), z, add_zero, g.cls_eq t0] at this
  grw [← this, add_assoc, ← add_smul]
  exact add_le_add le_rfl (le_smul_of_one_le_left (Nef.cls _).nonneg (by linarith [(max_lt_iff.1 lo).2]))

end
end Maass.Varieties.Printed.Sheaves
