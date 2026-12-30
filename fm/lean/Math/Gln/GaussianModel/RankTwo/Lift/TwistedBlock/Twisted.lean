import Gln.GaussianModel.RankTwo.Lift.TwistedBlock.GeneralMatrixSolutions

noncomputable section

namespace RankTwoForms.Lift.Kit

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝒦 : Kit K P} {B N Q : Amb K P} {U T : Set Site} {W X Γ : K.Mod Unit}
  {Θ θ ε a n : ℝ} {ν : Numbers} {C : ℕ}

theorem Scale.le_unit (h : 𝒦.Scale a) : 𝒦.H ≤ 𝒦.unit 2 := by
  have := h.large.trans h.le_H
  obtain ⟨N, _, -, g, d, _, _⟩ := 𝒦.exists_system_of_generation 2 true 0 0 ∅
  have f : 𝒦.Frame N := by amb
  have r := f.valid.rank_pos
  have dim := 𝒦.dim_le N 2 N.source
  rw [Amb.vol, d, Data.dim, Data.length, div_le_iff₀ (𝒦.scale_pos f.valid), g] at dim
  have one := N.share_source 𝒦.w 2
  have zero := f.share_zero 2
  rw [Amb.share, div_le_iff₀ r] at zero
  rw [Amb.share, div_eq_iff r.ne', show 𝒦.w.mass = 1 by simp] at one
  have l : 𝒦.zero N 2 ≤ N.source := by amb
  have := 𝒦.w.lenShare_le_add_len (vanish N.source N.kernel fun _ => 2) N.source (𝒦.zero N 2)
  rw [show 𝒦.w.mass = 1 by simp] at this
  refine le_of_mul_le_mul_right ?_ (mul_pos 𝒦.η_pos r)
  linarith [mul_le_mul_of_nonneg_right (h.tiny 0) r.le, mul_le_mul_of_nonneg_right (h.tiny 1) r.le]

namespace Block

variable (b : 𝒦.Block Θ ε a B U W)

include b

theorem le_rk : a * B.rank ≤ rk (span W) := by
  have v := b.late.valid
  have := v.rank_pos
  have := b.a_pos
  have Θ0 : 0 < Θ := by linarith [b.two_le]
  have big : Θ ≤ 𝒦.dim B Θ W := by
    linarith only [b.large, mul_le_mul_of_nonneg_left (b.less 0 0 1 1).1 Θ0.le, b.less 1 10 1 1, mul_le_mul_of_nonneg_right b.two_le (b.less 1 1 1 0).2.le]
  rw [Data.dim, Data.length, le_div_iff₀ (𝒦.scale_pos v), b.gen] at big
  grw [← b.scale.le_unit, ← b.scale.le_H, len_le_mul_rk Θ0.le ((twist_le_twist le_rfl b.le).trans (𝒦.twist_le_zero B Θ))] at big
  exact le_of_mul_le_mul_left big Θ0

theorem le_inv : 999 * (Θ ^ 2 * ε) ≤ Θ⁻¹ ∧ ε ≤ Θ ^ 2 * ε := by
  have := b.ε_pos
  have h : 1 ≤ Θ := by linarith [b.two_le]
  refine ⟨?_, le_mul_of_one_le_left this.le (one_le_pow₀ h)⟩
  rw [← one_div, le_div_iff₀ (by positivity)]
  linarith [b.ε_le, mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h (show 3 ≤ 4 by norm_num)) this.le]

theorem equations (hn : a ∈ Set.Icc n ((1 + ε) * n)) (late : 𝒦.Late N) (g : N.gen ∈ Set.Icc 3 4) (d : Disjoint N.sites U)
    (deg : ∀ i, N.deg i ∈ Set.Icc 1 Θ) (count : N.count ≤ Θ) (hθ : θ ∈ Set.Icc 0 Θ) (x : X ≤ N.source * W) :
    𝒦.dim (N * B) θ X ≤ n * (∑ i, N.deg (!i) * (N * B).share (𝒦.page i) θ X + Θ⁻¹) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := b.facts
  have room := b.room
  have ε0 := b.ε_pos
  have Θ2 := b.two_le
  have n0 : 0 < n := pos_of_mul_pos_right (b.a_pos.trans_le hn.2) (by positivity)
  have a2 : a ≤ 2 * n := by linarith only [hn.2, mul_le_mul_of_nonneg_right b.ε_small n0.le, n0]
  have Θn : Θ ≤ ε * n := le_of_mul_le_mul_right
    (by linarith only [b.mul_ε_le, b.less 0 0 1 2, mul_le_mul_of_nonneg_right a2 (sq_nonneg ε)]) ε0
  have x' : X ≤ (N * B).source := x.trans (by amb)
  have key := b.narrow N θ X ⟨late.plain, .inr ⟨late, g⟩⟩ d (by degs [deg true, deg false]) hθ x
  have each (i) : (a + N.deg i) * (ε + N.deg !i) * (N * B).share (𝒦.page i) θ X ≤ n * (N.deg (!i) * (N * B).share (𝒦.page i) θ X + 4 * (Θ ^ 2 * ε)) := by
    have u0 := (N * B).share_nonneg (𝒦.page i) θ X
    have u1 : (N * B).share (𝒦.page i) θ X ≤ Θ := by grw [𝒦.proportion_part_le i (N * B) θ X, (N * B).share_le_depth 𝒦.w θ X, hθ.2]
    have d0 := late.valid.deg_nonneg !i
    have c : (1 + 2 * ε) * (ε + N.deg !i) ≤ N.deg (!i) + 4 * Θ * ε := by
      linarith only [mul_le_mul_of_nonneg_right (deg !i).2 ε0.le, mul_le_mul_of_nonneg_right Θ2 ε0.le, b.less 0 2 0 1]
    grw [show a + N.deg i ≤ n * (1 + 2 * ε) by linarith only [hn.2, (deg i).2, Θn], mul_assoc n, c]
    linarith only [mul_le_mul_of_nonneg_left u1 (show 0 ≤ n * Θ * ε by positivity)]
  grw [show a + N.tot ≤ 4 * n by degs [deg true, deg false], show ε ^ 10 ≤ Θ ^ 2 * ε by linarith only [b.le_inv.2, b.less 0 10 0 1]] at key
  grw [← b.le_inv.1]
  simp only [Bool.not_not, Fintype.sum_bool] at key ⊢
  linarith only [key, each true, each false, show 0 ≤ n * (Θ ^ 2 * ε) by positivity]

theorem solutions (G : IsGeneral (𝒦.admissibleTestSubmodules B (U ∪ T)) U T W Γ) (m : Q.IsMatrix B n) (eq : .const (U ∪ T) Γ = Q) (hn : a ∈ Set.Icc n (2 * n))
    (late : 𝒦.Late N) (g : N.gen ∈ Set.Icc 3 4) (d : Disjoint N.sites Q.sites) (deg : ∀ i, N.deg i ∈ Set.Icc 1 Θ) (count : N.count ≤ Θ)
    (hθ : θ ∈ Set.Icc 0 Θ)
    (split : ∀ i, ∃ M F, 𝒦.Late M ∧ 𝒦.Plain F ∧ F.gen = 0 ∧ M.deg i = 1 ∧ F.deg (!i) = 0 ∧ Disjoint M.sites F.sites ∧ M * F = N)
    (x : X ≤ (N * Q).source) :
    𝒦.dim (N * Q) θ X ≤ ∑ i, (N.deg i - 1) * N.deg (!i) * (N * Q).share (𝒦.page i) θ X + Θ⁻¹ + 𝒦.H ^ 3 * (N * B).share 𝒦.w θ X := by
  have room := b.room
  have ε0 := b.ε_pos
  have Θ2 := b.two_le
  have size : N.size ≤ 3 * Θ := by degs [deg true, deg false]
  obtain ⟨q, v, sub, le, rank⟩ := id m
  have o : 𝒦.Over (N * Q) (N * B) :=
    ⟨N, B, Q, late.valid, v, q, d, sub, le, by rw [rank, mul_div_cancel_right₀ _ v.rank_pos.ne']; degs, rfl, rfl⟩
  obtain ⟨_, -, incl⟩ := o.facts
  have x' := x.trans incl
  have x0 := (N * B).share_nonneg 𝒦.w θ X
  have fr : 𝒦.Frame (N * Q) := by amb
  obtain ⟨S, _, _⟩ := exists_lies X
  obtain ⟨D, E, sep, _⟩ := 𝒦.exists_separator' _ (Q.sites ∪ N.sites ∪ S) b.depth_mem
  have := sep.plain
  have := sep.size
  have := sep.gen
  have Θε := mul_le_mul_of_nonneg_right b.two_le (pow_pos b.ε_pos 4).le
  have μ0 (i) : 0 ≤ (N.deg i - 1) * N.deg !i := mul_nonneg (sub_nonneg.2 (deg i).1) (by degs)
  have μ1 (i) : (N.deg i - 1) * N.deg (!i) * 𝒦.η ≤ ε ^ 10 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ 𝒦.η_pos.le) (b.tiny 2)
    rw [sq]; apply mul_le_mul <;> degs
  have key := sep.dim_le_of_layers (c := fun _ => 0) (e := 103 * (Θ * ε ^ 4) + 𝒦.H ^ 2 * (N * B).share 𝒦.w θ X) (m := μ0) (N * Q) θ X
    fun i σ s Y σ0 hs σs y _ l => by
      have := sep.le i
      have := sep.lies i
      have y' := y.trans incl
      have z : Y * E i ≤ (N * Q * D).source := by amb
      have off : (N * Q * D).share (𝒦.page !i) s (Y * E i) ≤ 𝒦.η := by grw [(N * Q).share_mul_le_right _ D s Y (E i), hs.2, sep.share i]
      have sol : (N * B * D).share 𝒦.w s (Y * E i) ≤ (N * B).share 𝒦.w θ X + 𝒦.H * 𝒦.η := by
        grw [(N * B).share_mul_le_left _ D s Y (E i), ← (N * B).share_twist _ σ s Y, σs,
          (N * B).share_le_of_le_sup _ θ l (l' := inf_le_left.trans incl)]
        exact add_le_add le_rfl (o.share_le inf_le_left (by grw [show θ ≤ 𝒦.H by degs, 𝒦.share_rel fr]))
      have u : (N * Q * D).share 𝒦.w s (Y * E i) ≤ (N * Q).share (𝒦.page i) s Y + 𝒦.η := by
        grw [← 𝒦.share_page_add_share_page_not i, off, (N * Q).share_mul_le_left _ D s Y (E i)]
      have u' : (N.deg i - 1) * (N * Q * D).share 𝒦.w s (Y * E i) ≤ Θ * ε ^ 3 := mul_le_mul (by linarith only [(deg i).2])
        (((N * Q * D).share_le_depth 𝒦.w s (Y * E i)).trans hs.2) ((N * Q * D).share_nonneg 𝒦.w s (Y * E i)) (by positivity)
      obtain ⟨M, F, _, f, gen, one, rod, _, rfl⟩ := split i
      have e (L : Amb K P) : M * D * L * F = M * F * L * D := by ac_rfl
      have key := b.dim_solutions_le_deg_mul_share (N := M * D) (i := i) (Z := Y * E i) G m eq hn hs (by amb) (by degs) (by sites) (by degs [sep.deg i])
        (by degs [sep.deg !i, deg !i]) (by degs) f gen rod (by degs) (by sites) (by rwa [e]) (by rwa [e])
      rw [e, e, show F.deg i = (M * F).deg i - 1 by simp [one], show (M * D).deg (!i) = (M * F).deg (!i) + ε ^ 3 by simp [rod, sep.deg]] at key
      grw [sol] at key
      linarith only [key, mul_le_mul_of_nonneg_left u (μ0 i), μ1 i, mul_le_mul_of_nonneg_left u' room.1.le, b.tiny 3, Θε, b.less 0 10 0 4,
        mul_le_mul_of_nonneg_left (b.less 0 6 0 4).1 (show 0 ≤ Θ by positivity)]
  have η0 := 𝒦.η_pos
  have k : θ / ε ^ 3 + 1 ≤ 2 * (Θ / ε ^ 3) := by rw [two_mul]; gcongr; exacts [hθ.2, (one_le_div room.1).2 (by linarith only [room])]
  have k' : Θ / ε ^ 3 ≤ 𝒦.H / 4 := by
    grw [← b.scale.le_H, div_le_iff₀ room.1]
    exact le_of_mul_le_mul_right (by linarith only [b.mul_ε_le, b.less 0 0 1 4]) ε0
  grw [k, show 𝒦.H ^ 2 * 𝒦.η ≤ Θ * ε ^ 4 by linarith only [b.tiny 2, Θε, b.less 0 10 0 4]] at key
  simp only [Fintype.sum_bool] at key ⊢
  linarith only [key, μ1 true, μ1 false, b.le_inv, b.less 0 10 0 1, show Θ / ε ^ 3 * (Θ * ε ^ 4) = Θ ^ 2 * ε by field_simp,
    mul_le_mul_of_nonneg_right k' (show 0 ≤ 𝒦.H ^ 2 * (N * B).share 𝒦.w θ X by positivity)]

omit b in
theorem twisted (b : 𝒦.Block ν.Θ ε a B U W) (G : IsSample (𝒦.admissibleTestSubmodules B (U ∪ T)) U T W Γ (ν.n * B.rank)) (hn : a ∈ Set.Icc ν.n ((1 + ε) * ν.n))
    (c : 3 ≤ C) : 𝒦.Twisted ν C B (U ∪ T) Γ := by
  obtain ⟨late, _, _, _, _, _, _⟩ := b.facts
  obtain ⟨G, r⟩ := G
  rw [min_eq_left ((mul_le_mul_of_nonneg_right hn.1 late.valid.rank_pos.le).trans b.le_rk)] at r
  have n0 : 0 < ν.n := pos_of_mul_pos_right (b.a_pos.trans_le hn.2) (by linarith [b.ε_pos])
  refine ⟨r, fun l g d deg count hθ x => b.equations hn l g (by sites) deg count hθ (x.trans (mul_le_mul_of_apart le_rfl G.le)),
    fun {N θ X} l g d deg count hθ split x => ?_⟩
  have := (N * B).share_nonneg 𝒦.w θ X (l := x.trans (by amb))
  grw [b.solutions G (G.isMatrix r) rfl ⟨hn.1, hn.2.trans (by gcongr; linarith [b.ε_small])⟩ l g d deg count hθ split x,
    pow_le_pow_right₀ 𝒦.one_le c]

end Block

end RankTwoForms.Lift.Kit
