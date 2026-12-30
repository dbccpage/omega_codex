import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Relations.GrowthTransfer
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Relations.WideBaseGrowth
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Hulls.HullGrowth

namespace SteinbergRankThree.Descent.Relations
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Family Filter Topology

variable {G : HaarGroup} {F : Base G} {𝓕 : Family F.V} {X Z : ℕ → Sys F.Ω} {L : ℕ → Frame F.Ω G F.P} {N B : ℕ → F.Ω.Sub Unit} {ψ : Profile G}
  {d t w η θ a c μ : ℝ}

theorem eventually_width_mul (z : ∀ n, Thick F.V (w * 𝓕.unit n) (η * 𝓕.unit n) (Z n)) (p : 0 < η) (q : 0 < t) : ∀ᶠ p in 𝓕.pads (t * 𝓕.unit ·),
    ((𝓕.Over fun n => (p n).1) ∧ ∀ᶠ n in 𝓕.𝒰, 0 < (p n).2) ∧ ∀ᶠ n in 𝓕.𝒰, F.V.Width ((p n).1 * Z n) ((w + t + 3 * η) * 𝓕.unit n) :=
  (𝓕.pads_over fun n => mul_pos q (𝓕.unit_pos n)).and <| pads_of_eventually (P := fun n p => F.V.Width (p.1 * Z n) ((w + t + 3 * η) * 𝓕.unit n)) <|
    .of_forall fun n => (Pads.Thin.eventually_width F _ (mul_pos p (𝓕.unit_pos n))).mono fun _ h => F.V.width_mono (F.V.width_mul h (z n).width) (by linarith)

theorem thick_term_le (x : 𝓕.Rational X) (l : F.H ⬝ 𝓕.proj X < d) (q : 0 < t) (k : 2 ≤ a) : ∀ᶠ η in 𝓝 0, 0 < η → ∀ᶠ w in atTop, ∀ Z : ℕ → Sys F.Ω,
    (∀ n, Thick F.V (w * 𝓕.unit n) (η * 𝓕.unit n) (Z n)) →
      ∀ᶠ n in 𝓕.𝒰, ∀ᶠ p in F.V.pads (t * 𝓕.unit n), 𝓕.term (Z * X) (a * w ^ 2) (n, p) ≤ (w + t) ^ 2 + 2 * w * d := by
  obtain ⟨e, l, l'⟩ := exists_between l
  obtain ⟨δ, δ0, h⟩ := exists_hull_le x l k
  filter_upwards [eventually_le_nhds q, eventually_le_nhds (show 0 < δ / 15 by positivity)] with η thin small p
  filter_upwards [(tendsto_atTop_add_const_right _ t tendsto_id).eventually h, eventually_ge_atTop t,
    (tendsto_id.atTop_mul_const (sub_pos.2 l')).eventually_ge_atTop (t * e)] with w h wide big Z z
  have u := 𝓕.unit_pos; have w0 := q.trans_le wide
  refine eventually_of_pads ?_
  filter_upwards [eventually_width_mul z p q, Pads.hullIn_pad (X := Z) (.of_forall fun n => F.V.width_over (z n).width) q,
    Pads.hullIn_pad (X := Z * X) (Over.mul (.of_forall fun n => F.V.width_over (z n).width) x.over) q,
    pads_of_eventually (.of_forall fun n => (z n).full (mul_le_mul_of_nonneg_right thin (u n).le) (mul_le_mul_of_nonneg_right wide (u n).le))]
    with P ⟨⟨_, κ⟩, width⟩ e₁ e₂ full
  have y := Rational.of_width width
  simp only [term, Pi.mul_apply, ← mul_assoc _ (Z _), id] at e₂ h big ⊢
  replace h := h _ y (le_of_le_of_eq (ge_of_tendsto (tendsto_hullIn y.over κ (sq_nonneg _)) ?_) (e₁ _ (sq_nonneg _)))
    ((Surface.Var.degree_le_of_width width).trans (by linarith))
  · refine (tendsto_hullIn (y.mul x).over κ (by positivity)).eventually_le_const ((e₂ _ (by positivity)).trans_lt ?_)
    refine (hull_mono (y.mul x).over (by positivity) ?_).trans_lt (h.trans_le (by linarith))
    rw [mul_pow]; gcongr <;> nlinarith
  filter_upwards [full, κ] with n full κ
  have := u n
  replace full := full (𝓕.unit n ^ 2 * (w + t) ^ 2) (by positivity)
  rw [min_eq_left (by linarith), ← mul_assoc (P n).2] at full
  linear_combination (norm := (apply le_of_eq; field)) full / 𝓕.unit n ^ 2 + w * (30 * small + p.le) + 2 * t * δ0.le

variable (m : ∀ n, L n ∈ F.v.frames) (size : ∀ n, (L n).width = t * 𝓕.unit n) (b : ∀ n, F.v.const (N n) ∧ F.v.field (B n))
  (o : ∀ n, On (L n).sitesᶜ (N n) ∧ On (L n).sitesᶜ (B n)) (r : 𝓕.Rational fun n => sys (N n) (B n))
include m size b o r

theorem thin_degree_jets (l : F.H ⬝ 𝓕.proj (fun n => sys (N n) (B n)) + t < d) : ∃ᶠ ψ : Profile G in thin G,
    letI J n := sys (N n ⊓ (L n).space) (F.v.jets (L n) (𝓕.unit n • ψ) (B n)); 𝓕.Rational J ∧ F.H ⬝ 𝓕.proj J ≤ d := fun no => by
  have u := 𝓕.unit_pos
  have t0 : 0 < t := (mul_pos_iff_of_pos_right (u 0)).1 (size 0 ▸ (L 0).width_pos)
  obtain ⟨U, near, ε, ε0, no⟩ := Level.eventually_thin.1 (Level.thin_bot.le no)
  obtain ⟨e, lo, hi⟩ := exists_between (lt_sub_iff_add_lt.2 l)
  have e0 := (Growth.degree_nonneg F.v.tower.nef_H r).trans_lt lo
  obtain ⟨θ, θ0, hi⟩ := (((show Continuous fun θ => (1 + θ) ^ 3 * e by fun_prop).tendsto 0).eventually_lt_const (u := d - t) (by simpa)).exists_gt
  obtain ⟨a, a2, c, c0, μ, ⟨μ0, μ1⟩, η, ψ, supp, cells⟩ := exists_cells F.S θ0 (mem_nhdsSet_iff_forall.1 near 1 rfl)
  grw [← μ1] at hi
  obtain ⟨s, s0, few, thin, narrow, small, le⟩ := (((continuous_const_mul η).tendsto' 0 0 (mul_zero η)).eventually <|
    (thick_term_le r lo t0 (a := 4 * a) (by linarith)).and <| (eventually_le_nhds ε0).and <| (eventually_le_nhds t0).and <|
    (((show Continuous fun η => 3 * ((29 + 8 * c) * η) by fun_prop).tendsto 0).eventually_le_const (u := 1) (by simp)).and <|
    ((show Continuous fun η => t + μ * (e + 15 * η) + 24 * η + 14 * ((29 + 8 * c) * η) by fun_prop).tendsto 0).eventually_le_const (u := d) (by linarith)).exists_gt
  replace cells := cells.smul s0
  replace supp := (Divisor.tsupport_smul_subset s ψ).trans supp
  generalize η * s = η at *
  generalize s • ψ = ψ at *
  have fit : Small F.S η ψ := let ⟨_, _, _, h, _⟩ := cells; h _ (by simp)
  have η0 := fit.pos
  refine no ψ fit.ne Level.bot_fixes supp ((le_mul_of_one_le_left ψ.peak_nonneg F.S.one_le_bound).trans (fit.wide.trans thin)) ?_
  have J : 𝓕.Over fun n => sys (N n ⊓ (L n).space) (F.v.jets (L n) (𝓕.unit n • ψ) (B n)) := Eventually.mono r.over fun n h => by
    have f := (fit.smul (u n)).fits (F.v.subset (m n)) (by grw [size, narrow]; exact (u n).le)
    have k := F.v.excess_inf_space_jets₂ (m n) f ⟨(b n).2, (o n).2⟩ (b n).1 (o n).1
    rw [Lin.Sub.pow_unit] at k
    exact Sys.over_sys.2 ⟨Class.inf _ (b n).1 (F.v.const_space (m n)), F.v.field_jets (m n) f ⟨(b n).2, (o n).2⟩,
      k ▸ mul_pos (mul_pos (L n).unit_pos (Divisor.area_pos.2 (fit.smul (u n)).ne)) (Sys.over_sys.1 h).2.2⟩
  refine (degree_le_of_slow J (by positivity) (by positivity) small ?_).imp_right le.trans'
  filter_upwards [few η0, eventually_ge_atTop t, eventually_ge_atTop 1, (tendsto_id.atTop_mul_const η0).eventually_ge_atTop (t ^ 2 / 2)] with w few wide one big
  choose Z Z' W z z' sub h using fun n => (cells.smul (u n)).exists_base F.v θ0 a2 (m n) ((mul_le_mul_of_nonneg_right narrow (u n).le).trans (size n).ge)
    ((size n).trans_le (mul_le_mul_of_nonneg_right wide (u n).le)) (b n).1 (o n).1 ⟨(b n).2, (o n).2⟩
  replace h := (Eventually.and r.over (few Z z)).mono fun n k => h n (e * 𝓕.unit n) (Sys.over_sys.1 k.1).2.2 <| by
    rw [size]
    filter_upwards [k.2] with p k
    rw [term, ← div_div, div_le_iff₀ (𝓕.sq_unit_pos n)] at k
    convert! k using 1 <;> [congr 2; skip] <;> ring
  obtain ⟨σ, share⟩ := 𝓕.exists_hasShare (.of_forall sub)
  have stable (X) := eventually_imp_distrib_left.2 fun x : 𝓕.Over X => Pads.hullIn_pad x η0
  obtain ⟨q, h, ⟨⟨o, κ⟩, width⟩, e₁, e₂⟩ := ((pads_of_frequently h).and_eventually <| (eventually_width_mul z' η0 η0).and <| (stable W).and
    (stable (W * fun n => sys (N n ⊓ (L n).space) (F.v.jets (L n) (𝓕.unit n • ψ) (B n))))).exists
  have y := share.mul_left o
  have low : w ^ 2 - w * ((29 + 8 * c) * η) ≤ _ := ge_of_tendsto (share.share.mul (y.sourced.tendsto_hullIn κ (sq_nonneg w))) <| h.mono fun n h => by
    rw [← div_div, ← mul_div_assoc, le_div_iff₀ (𝓕.sq_unit_pos n)]
    convert! h.1 using 1 <;> [skip; congr 3] <;> ring
  have x := share.over (.of_forall fun n => F.V.width_over (z' n).width) (share.nonneg.lt_of_ne' fun e => by rw [e] at low; nlinarith only [low, small, one])
  refine ⟨_, _, _, σ, y, κ, width.mono fun n h => F.V.width_mono h (mul_le_mul_of_nonneg_right (by nlinarith only [η0, c0]) (u n).le), e₁ x,
    mul_assoc _ W _ ▸ e₂ (x.mul J), low, le_trans (b := (w + t) ^ 2 + 2 * w * (μ * (e + 15 * η) + 23 * η)) ?_ (by rw [id] at big; linarith only [big])⟩
  refine le_of_tendsto (share.share.mul ((y.sourced.mul J.sourced).tendsto_hullIn κ (by positivity))) (h.mono fun n h => ?_)
  rw [← div_div, ← mul_div_assoc, div_le_iff₀ (𝓕.sq_unit_pos n), mul_assoc _ W]
  convert! h.2 using 1 <;> [congr 3; rw [size]] <;> ring

end SteinbergRankThree.Descent.Relations
