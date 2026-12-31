import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.Subsheaves
import Gln.GaussianModel.RankTwo.TameSystems.Limit.Defs

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {N A Y : ∀ n, (Ω n).Sub Unit}

theorem Sheaf.exists_terms {ρ : I → ℝ} {t : Fin 2 → ℝ → ℝ} {d : Fin 2 → ℝ}
    (o : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (N n) ∧ 𝓕.field n (A n) ∧ 0 < ρ n ∧ exc (N n) (A n) ≤ ρ n)
    (tilt : ∀ i Λ, 0 ≤ Λ → t i Λ ≤ d i ∧ Tendsto (fun n => tiltHt (Λ * 𝓕.unit n) (((𝓕.term n).height i).emb (N n ⊓ A n)) / ρ n / 𝓕.unit n) 𝓕.𝒰 (𝓝 (t i Λ)))
    (deg : ∀ i, Tendsto (t i) atTop (𝓝 (d i))) : ∃ B ≤ N, (∀ n, 𝓕.field n (B n) ∧ ∀ i, Bdl (((𝓕.term n).height i).emb (B n))) ∧
      Tendsto (fun n => dist (B n) (N n ⊓ A n) / ρ n) 𝓕.𝒰 (𝓝 0) ∧
        ∀ i, Tendsto (fun n => ht (((𝓕.term n).height i).emb (B n)) / ρ n / 𝓕.unit n) 𝓕.𝒰 (𝓝 (d i)) := by
  let α (n) := {B // B ≤ N n ∧ 𝓕.field n B ∧ ∀ i, Bdl (((𝓕.term n).height i).emb B)}
  have ne (n) : Nonempty (α n) := ⟨⊥, bot_le, Class.bot _, by simp⟩
  let H (i n) (B : α n) := ht (((𝓕.term n).height i).emb B.1) / ρ n / 𝓕.unit n
  let D (n) (B : α n) := dist B.1 (N n ⊓ A n) / ρ n
  have step (m : ℕ) : ∀ᶠ n in 𝓕.𝒰, ∃ B : α n, H 0 n B + H 1 n B + m * D n B ≤ d 0 + d 1 + 2 * (1 / (m + 1)) := by
    have e : (0 : ℝ) < 1 / (m + 1) := by positivity
    obtain ⟨Λ, l, h⟩ := exists_bundle_near m.cast_nonneg e
    generalize (1 / (m + 1) : ℝ) = ε at *
    filter_upwards [o, ((tilt 0 Λ l).2.add (tilt 1 Λ l).2).eventually_le_const (u := d 0 + d 1 + ε) (by linarith [(tilt 0 Λ l).1, (tilt 1 Λ l).1])]
      with n ⟨k, f, p, le⟩ b
    have u := 𝓕.unit_pos n
    obtain ⟨B, s, x, h⟩ := h _ (𝓕.term n) _ _ _ u k f
    refine ⟨⟨B, s, x⟩, ?_⟩
    grw [le, Fin.sum_univ_two, Fin.sum_univ_two] at h
    rw [div_div, div_div, ← add_div, div_le_iff₀ (by positivity)] at b
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) (h.trans (by linarith))) (mul_pos p u)
    simp only [H, D]; field_simp
  choose B b using fun m => skolem.1 (step m)
  obtain ⟨k, b, top⟩ := ((slow_of_eventually (.of_forall b)).and slow_tendsto).exists
  have nonneg : ∀ᶠ n in 𝓕.𝒰, 0 ≤ D n (B (k n) n) ∧ ∀ i, 0 ≤ H i n (B (k n) n) := o.mono fun n ⟨_, _, p, _⟩ =>
    ⟨by positivity, fun i => div_nonneg (div_nonneg (Degrees.ht_nonneg ((B _ n).2.2.2 i)) p.le) (𝓕.unit_pos n).le⟩
  have hi (Λ ε : ℝ) (e : 0 < ε) : ∀ᶠ n in 𝓕.𝒰, H 0 n (B (k n) n) + H 1 n (B (k n) n) + Λ * D n (B (k n) n) ≤ d 0 + d 1 + ε := by
    filter_upwards [b, nonneg, (tendsto_natCast_atTop_atTop.comp top).eventually_ge_atTop Λ,
      top.eventually ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (half_pos e))] with n b p (l : Λ ≤ k n) s
    linarith [mul_le_mul_of_nonneg_right l p.1]
  have zero : Tendsto (fun n => D n (B (k n) n)) 𝓕.𝒰 (𝓝 0) := tendsto_order.2 ⟨fun _ h => nonneg.mono fun _ p => h.trans_le p.1, fun ε e => by
    filter_upwards [hi ((|d 0 + d 1| + 2) / ε) 1 one_pos, nonneg] with n h p
    refine lt_of_mul_lt_mul_left (a := (|d 0 + d 1| + 2) / ε) ?_ (by positivity)
    rw [div_mul_cancel₀ _ e.ne']; linarith [p.2 0, p.2 1, le_abs_self (d 0 + d 1)]⟩
  have lo (i c) (h : c < d i) : ∀ᶠ n in 𝓕.𝒰, c < H i n (B (k n) n) := by
    obtain ⟨Λ, l, h⟩ := ((eventually_ge_atTop 0).and ((deg i).eventually_const_lt h)).exists
    filter_upwards [o, ((tilt i Λ l).2.sub (zero.const_mul Λ)).eventually_const_lt (u := c) (by simpa)] with n ⟨c, f, p, _⟩ h
    have u := 𝓕.unit_pos n
    grw [tiltHt_le (by positivity) ((B (k n) n).2.2.2 i), ((𝓕.term n).height i).emb.dist_eq (B (k n) n).2.2.1 (Class.inf _ ((𝓕.term n).le c) f)] at h
    exact h.trans_eq (by simp only [H, D]; field_simp; ring)
  refine ⟨fun n => (B (k n) n).1, fun n => (B _ n).2.1, fun n => (B _ n).2.2, zero, fun i => tendsto_order.2 ⟨lo i, fun c h => ?_⟩⟩
  have e : 0 < (c - d i) / 2 := by linarith
  filter_upwards [hi 0 _ e, lo 0 _ (sub_lt_self _ e), lo 1 _ (sub_lt_self _ e)] with n a b c'
  change H i n _ < c
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals linarith

theorem Subsheaf.exists_terms (y : 𝓕.Subsheaf Y) : ∃ X, 𝓕.Subsheaf X ∧ 𝓕.gap X Y = 0 ∧ (∀ n, (𝓕.term n).family.Subsheaf fun _ => X n) ∧
    ∀ i, Tendsto (fun n => letI 𝓖 := (𝓕.term n).family; 𝓖.degree i (𝓖.chern fun _ => X n) / 𝓕.unit n) 𝓕.𝒰 (𝓝 (𝓕.degree i (𝓕.chern Y))) := by
  obtain ⟨X, -, x, zero, t⟩ := Sheaf.exists_terms (𝓕 := 𝓕) (N := ⊤) (ρ := 1) (y.field.mono fun n y => ⟨Class.top _, y, one_pos, (excess_le_rk₂ ..).trans (rk_le_one _)⟩)
    (fun i Λ l => ⟨y.tilt_le i l, by simpa only [Pi.top_apply, top_inf_eq, Pi.one_apply, div_one] using tendsto_tiltHt_quot y.field i l⟩) y.tendsto_tilt
  have g : 𝓕.gap X Y = 0 := 𝓕.lim_eq (by simpa using zero)
  have s (n) := subsheaf_family_iff.2 (x n)
  exact ⟨X, y.of_gap (.of_forall (x · |>.1)) g, g, s, fun i => (t i).congr fun n => by rw [(s n).degree_family, Pi.one_apply, div_one]⟩

theorem Rational.exists_converges (x : 𝓕.Rational fun n => sys (N n) (A n)) : ∃ B ≤ N,
    Tendsto (fun n => dist (B n) (N n ⊓ A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 0) ∧ 𝓕.Converges fun n => sys (N n) (B n) := by
  have o := Eventually.mono x.over fun _ => Sys.over_sys.1
  obtain ⟨B, le, b, zero, t⟩ := Sheaf.exists_terms (o.mono fun n ⟨a, b, c⟩ => ⟨a, b, c, le_rfl⟩)
    (fun i Λ l => ⟨x.over.tilt_le_of_nat (x.tilt_le i) l, (x.over.tendsto_tilt i l).congr' (o.mono fun n ⟨a, b, _⟩ => by
      simp only [Height.tilt_sys _ ((𝓕.term n).le a) b, PHom.map_inf _ ((𝓕.term n).le a) b])⟩) x.tendsto_deg
  have one : Tendsto (fun n => exc (N n) (B n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 1) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero' (.of_forall fun _ => dist_nonneg) (o.mono fun n ⟨_, _, p⟩ => by
      rw [Real.dist_eq, div_sub_one p.ne', abs_div, abs_of_pos p]
      gcongr
      rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (le n), sub_sub_sub_cancel_left, abs_sub_comm]; exact abs_rk_sub_le ..) zero
  have y : 𝓕.Over fun n => sys (N n) (B n) := by
    filter_upwards [o, one.eventually_const_lt one_pos] with n ⟨k, _, p⟩ h using Sys.over_sys.2 ⟨k, (b n).1, (div_pos_iff_of_pos_right p).1 h⟩
  have i₁ : 𝓕.Incl (fun n => sys (N n) (B n)) fun n => sys (N n) (A n) := fun ε e => by
    filter_upwards [o, zero.eventually_le_const e] with n ⟨_, _, p⟩ h
    exact Sys.incl_sys le_rfl (by rwa [inf_eq_right.2 (le n), ← div_le_iff₀ p]) (by rw [sub_self]; positivity)
  have i₂ : 𝓕.Incl (fun n => sys (N n) (A n)) fun n => sys (N n) (B n) := fun ε e => by
    filter_upwards [o, zero.eventually_lt (one.const_mul ε) (by simpa)] with n ⟨_, _, p⟩ h
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right p] at h
    exact Sys.incl_sys le_rfl (by rw [inf_eq_right.2 (le n), dist_comm]; exact h.le) (by rw [sub_self]; exact dist_nonneg.trans h.le)
  have r := i₁.rational y x
  have fixed := Eventually.mono y fun n y => Sheaf.rational_fixed y (le n) (b n).2
  refine ⟨B, le, zero, r, fixed.mono fun _ h => h.1, fun i => ?_⟩
  rw [(i₁.deg_le y x i).antisymm (i₂.deg_le x.over r i), ← div_one (𝓕.deg _ i)]
  refine ((t i).div one one_ne_zero).congr' ?_
  filter_upwards [fixed, o] with n h ⟨_, _, p⟩
  rw [h.2, Pi.div_apply, div_right_comm, div_div_div_cancel_right₀ p.ne']

theorem Subsheaf.exists_converges (y : 𝓕.Subsheaf Y) (p : 0 < 𝓕.corank Y) : ∃ X, 𝓕.Subsheaf X ∧ 𝓕.gap X Y = 0 ∧ 𝓕.Converges (quot X) := by
  obtain ⟨X, -, zero, c⟩ := (y.rational p).exists_converges
  refine ⟨X, ⟨Eventually.mono c.rational.over fun _ h => (Sys.over_sys.1 h).2.1, fun _ => c.rational⟩, ?_, c⟩
  simp only [top_inf_eq, Sheaf.excess_top_eq_one_sub_rank] at zero
  simpa [p.ne'] using tendsto_nhds_unique ((tendsto_gap X Y).div (tendsto_corank Y) p.ne') zero

end
end Maass.Varieties
