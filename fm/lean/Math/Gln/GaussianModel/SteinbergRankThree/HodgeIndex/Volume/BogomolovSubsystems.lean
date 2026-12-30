import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.BogomolovHulls
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Powers.Classes
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Mixtures
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Width

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Family

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {X : Sys Ω} {η ε : ℝ}

variable (V) in
theorem exists_norm_sub_le (e : 0 < ε) :
    ∃ C ≥ 0, ∀ X Y : Sys Ω, V.Finite X → Y.IsSub V.const X → ε * X.rank ≤ Y.rank → ‖V.cls Y‖ ≤ C * ‖V.cls X‖ := by
  obtain ⟨H, -, -, t⟩ := exists_timelike (V := V)
  obtain ⟨B, b, h⟩ := exists_norm_le_dot t
  refine ⟨B / ε * ‖form (V.cls H)‖, by positivity, ?_⟩
  rintro _ _ x ⟨C, N, A, c, l, rfl, rfl⟩ s
  have a := (nef_cls H).dot_le (chern_add_le x c l)
  simp only [chern, dot_add, dot_smul] at a
  have : ε * (V.cls H ⬝ V.cls (sys C A)) ≤ V.cls H ⬝ V.cls (sys N A) := le_of_mul_le_mul_left (by
    linarith [mul_le_mul_of_nonneg_right s (cls_dot_nonneg (V := V) H (sys C A)),
      mul_nonneg (sys N (A ⊔ C)).rank_nonneg (cls_dot_nonneg (V := V) H (sys N (A ⊔ C)))]) x.over.pos
  linear_combination (norm := (apply le_of_eq; field))
    h _ (nef_cls (sys C A)) + B / ε * this.trans ((Real.le_norm_self _).trans ((form (V.cls H)).le_opNorm _))

theorem eventually_hull_le (x : V.Finite X) (n : 0 < η) (e : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ᶠ p in V.pads (η * m), ∀ Y : Sys Ω,
    Y.IsSub V.const (p.1 * X ^ m) → ε * (p.1 * X ^ m).rank ≤ Y.rank → ∀ Λ ∈ Set.Icc 0 ε⁻¹,
      Y.hull V.const (p.2 * m ^ 2 * Λ) ≤ p.2 * m ^ 2 * (√(Λ * (V.cls Y ⬝ V.cls Y)) / m + ε) := by
  by_contra! no
  obtain ⟨m, mono, bad⟩ := extraction_of_frequently_atTop (no.and_eventually (eventually_gt_atTop 0))
  have m0 (i) : (0 : ℝ) < m i := Nat.cast_pos.2 (bad i).2
  let 𝓕 := ofUnit V (m ·) m0 (tendsto_natCast_atTop_atTop.comp mono.tendsto_atTop)
  have r := (pure_pow (𝓕 := 𝓕) (m := m) x (hasVolume x) (tendsto_const_nhds.congr fun i => (div_self (m0 i).ne').symm)).1.rational
  obtain ⟨C, c⟩ := V.pad_width
  obtain ⟨p, bad, h, pad, c⟩ := ((pads_of_frequently (𝓕 := 𝓕) (.of_forall fun i => (bad i).1)).and_eventually ((r.hullIn_le_sqrt n).and
    ((𝓕.eventually_isPad n).and (pads_of_eventually (.of_forall fun i => c _ (mul_pos n (m0 i))))))).exists
  simp only [Filter.skolem, eventually_and] at bad
  obtain ⟨Y, sub, large, L, mem, bad⟩ := bad
  obtain ⟨σ, s⟩ := exists_hasShare sub
  have r := pad.rational.mul r
  have s0 : 0 < σ := e.trans_le (ge_of_tendsto s.share ((large.and r.over).mono fun _ h => (le_div_iff₀ h.2.pos).2 h.1))
  have y := s.rational r s0
  have l := (𝓕.lim_mem mem).1
  have t := 𝓕.tendsto_lim mem
  generalize 𝓕.lim L = Λ at l t
  obtain ⟨δ, d, lt⟩ : ∃ δ > 0, 𝓕.hullIn Y (fun i => (p i).2) Λ < √(Λ * (𝓕.vol Y - δ)) + ε :=
    (((show Continuous fun δ => √(Λ * (𝓕.vol Y - δ)) + ε by fun_prop).tendsto 0).eventually_const_lt ((h Y σ s0 s Λ l).trans_lt (by simpa))).exists_gt
  obtain ⟨A, a0, a⟩ := V.exists_norm_sub_le e
  obtain ⟨B, b⟩ := V.exists_norm_cls_le
  have v := vol_le_cls (B := A * (B * C * η + ‖V.cls X‖)) y (by
    filter_upwards [sub, large, c] with i sub large ⟨c, _⟩
    have f := (Polarised.Finite.of_width c).mul (x.pow (m i))
    refine ⟨f.of_isSub sub ((mul_pos e f.over.pos).trans_le large), ?_⟩
    grw [a _ _ f sub large, cls_mul (.of_width c) (x.pow _), cls_pow x, norm_add_le, b _ _ c, norm_smul]
    exact le_of_eq (by simp [𝓕]; ring)) d
  have near := ((tendsto_hullIn y.over pad.pos l).add (t.sub_const Λ).abs).eventually_lt ((t.mul_const (𝓕.vol Y - δ)).sqrt.add_const ε) (by simpa)
  obtain ⟨i, bad, near, v, ⟨l', -⟩, z, o⟩ := (bad.and (near.and (v.and (mem.and (pad.pos.and (y.over.sourced.isHull pad.pos)))))).exists
  have := m0 i
  have k := (le_abs_self _).trans (o.abs_sub_le l' l)
  simp only [show 𝓕.unit i = m i from rfl] at k near v
  grw [← v, ← mul_assoc, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq this.le] at bad
  exact bad.not_ge (by linear_combination (norm := (apply le_of_eq; field)) (p i).2 * m i ^ 2 * (k + near.le))

end SteinbergRankThree.Hodge.Variety
