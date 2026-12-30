import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.QuotientClassBound

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology SubsystemClass Lin.Sub
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}
  {K X : ∀ n, SubsystemClass (Ω n)} {Z : ∀ n, Sys (Ω n)} {ξ η ν : NS 𝓕} {θ ε τ v Λ : ℝ}

local notation "d" => Fintype.card ι

open Varieties in
theorem hull_le_of_vol [DecidableEq ι] (z : 𝓕.Rational Z) (v0 : 0 ≤ v) (t : 0 < τ) (l : 0 ≤ Λ)
    (h : ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ, ∀ (Y : ∀ n, Sys (Ω n)) (σ), (∀ᶠ n in 𝓕.𝒰, (Y n).IsSub (𝓕.const n) (T.sys n * Z n)) →
      Tendsto (fun n => (Y n).rank / (T.sys n * Z n).rank) 𝓕.𝒰 (𝓝 σ) → τ ≤ σ → 𝓕.Rational Y ∧ 𝓕.vol (𝓕.cls Y) ≤ v) : 𝓕.hull Z Λ ≤ v + τ * Λ := by
  refine sub_le_iff_le_add.1 (le_of_forall_gt_imp_ge_of_dense fun p vp => ?_)
  have p0 := v0.trans_lt vp
  obtain lp | lp := le_total Λ p
  · linarith [price_hull_le_parameter₂ z.over l, mul_nonneg t.le l]
  obtain ⟨g, ⟨g0, gap⟩, root⟩ := (Eventually.and (Ioo_mem_nhdsLT p0) (((continuous_pow d).continuousWithinAt (x := p)).eventually_const_lt
    ((mul_lt_mul_of_pos_right vp (pow_pos p0 _)).trans_eq (mul_pow_sub_one Fintype.card_ne_zero p)))).exists
  obtain ⟨T, h, late⟩ := (h.and ((tendsto_hullOver .univ z.over p0.le).eventually_lt_const (lt_add_of_pos_right _ (mul_pos t (sub_pos.2 gap))))).exists
  rw [hullOver_univ z.over p0.le, show T.unit .univ = T.κ by ext; simp [Pad.unit]] at late
  have pad := T.isPad
  have o := pad.box.even.over.mul z.over
  choose N A e using fun n => (T.sys n * Z n).exists_rep
  let Y n := minimiser (𝓕.const n) (p * T.κ n) (N n) (A n)
  have min : ∀ᶠ n in 𝓕.𝒰, IsMinimiser (𝓕.const n) (p * T.κ n) (N n) (A n) (Y n) ∧ 0 < exc (N n) (A n) := o.mono fun n o => by
    rw [Pi.mul_apply, ← e, Sys.over_sys] at o
    exact ⟨isMinimiser o.1 (mul_pos p0 (pad.unit_pos n)).le _, o.2.2⟩
  obtain ⟨σ, -, -, share⟩ := exists_isSubsystem (min.mono fun _ h => h.1.mem) (min.mono fun _ h => h.1.le) A
  have lim {p} (l : 0 ≤ p) := tendsto_hullIn o pad.unit_pos l
  simp only [Pi.mul_apply, ← e, Sys.hull_sys] at lim
  have tangent : 𝓕.hullIn (T.sys * Z) T.κ Λ ≤ 𝓕.hullIn (T.sys * Z) T.κ p + (Λ - p) * σ :=
    le_of_tendsto_of_tendsto (lim l) ((lim p0.le).add (share.const_mul _)) <| min.mono fun n ⟨m, r⟩ => by
      have k := pad.unit_pos n
      beta_reduce
      grw [m.tangent (mul_nonneg l k.le)]
      apply le_of_eq; field_simp
  suffices σ < τ by nlinarith [pad.hull_le z.over l, hullIn_le o pad.unit_pos p0.le]
  by_contra! big
  have sub : ∀ᶠ n in 𝓕.𝒰, (sys (Y n) (A n)).IsSub (𝓕.const n) (T.sys n * Z n) := min.mono fun n m => ⟨_, _, _, m.1.mem, m.1.le, rfl, e n⟩
  have share' : Tendsto (fun n => (sys (Y n) (A n)).rank / (T.sys n * Z n).rank) 𝓕.𝒰 (𝓝 σ) := by simpa only [← e, Sys.rank_sys]
  obtain ⟨y, vol⟩ := h _ σ sub share' big
  have bog : 𝓕.hull (fun n => sys (Y n) (A n)) p ≤ g := le_of_pow_le_pow_left₀ (Fintype.card_ne_zero (α := ι)) g0.le <| by
    grw [← root, ← vol]; simpa [volume_eq_vol (Nef.cls _)] using hull_pow_le y p0.le
  obtain ⟨c, lo, hi⟩ := exists_between late
  have := pad.hull_le_sub (c := c - p * σ) z.over p0.le (by
    filter_upwards [sub, min, ((lim p0.le).sub (share.const_mul p)).eventually_le_const (sub_lt_sub_right lo _)] with n s ⟨m, r⟩ b
    have k := pad.unit_pos n
    refine ⟨s, ?_⟩
    simp only [← e, Sys.size_sys, Sys.rank_sys]
    grw [← b, m.eq, excess_of_ge₂ m.le]
    apply le_of_eq; field_simp; ring) share'
  nlinarith

omit [∀ n, Complete (Ω n)] [Nonempty ι] in
theorem exists_subsystemClassMk_le {n} {X : SubsystemClass (Ω n)} {Y : Sys (Ω n)} (x : X.Over (𝓕.const n) (𝓕.field n)) (h : Y.IsSub (𝓕.const n) X.sub) :
    ∃ W ≤ X, W.Over (𝓕.const n) (𝓕.field n) ∧ W.sub = Y := by
  obtain ⟨C, N, A, rfl⟩ := X.exists_rep
  obtain ⟨D, C', A', c, l, rfl, e⟩ := h
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 (e.trans (sub_subsystemClassMk ..))
  exact ⟨_, subsystemClassMk_le ((perm g).mono l), x.of_le (by simpa) (((perm g).mono l).trans (over_subsystemClassMk.1 x).2.1), by simp⟩

theorem Flat.cls_le (f : Flat 𝓕 (fun n => (X n).whole) ξ η) (e : 0 ≤ η) (h : IsIdeal 𝓕 K) (x : IsPart 𝓕 X) :
    limShare 𝓕 X • (NS.cls 𝓕 fun n => (X n).sub) ≤ limShare 𝓕 X • (ξ - divisor 𝓕 K) + ((NS.cls 𝓕 fun n => (X n).whole) - ξ + η + localShare 𝓕 K X) := by
  obtain ⟨C, N, A, eq⟩ := exists_subsystemClassMk X
  suffices (1 - limShare 𝓕 X) • ξ ≤ (1 - limShare 𝓕 X) • NS.cls 𝓕 (fun n => sys (N n) (A n ⊔ C n)) + η by
    have q := cls_quot_le h x eq
    rw [divisor.eq_1 𝓕 X] at q
    class_combination this + q
  obtain z | z := x.share_mem.2.eq_or_lt
  · simpa [z]
  subst eq
  have w : 𝓕.Rational fun n => sys (N n) (A n) := by simpa using x.2
  have s := x.isSubsystem
  have t := tendsto_id.mono_left (nhdsWithin_le_nhds (a := 1 - limShare 𝓕 fun n => subsystemClassMk (C n) (N n) (A n)) (s := .Iio (1 - limShare 𝓕 fun n => subsystemClassMk (C n) (N n) (A n))))
  refine le_of_tendsto_of_tendsto (t.smul_const _) ((t.smul_const _).add_const _) <| Eventually.mono (Ioo_mem_nhdsLT (sub_pos.2 z)) fun σ m =>
    f Varieties.Rational.one.over ((w.pieces (s.const.and s.le) s.share).2.1 z) m.1 ?_
  filter_upwards [w.over, s.le, s.share.eventually_le_const (lt_sub_comm.1 m.2)] with n o l h
  simp only [id, Pi.one_apply, mul_one, whole_subsystemClassMk, Sys.rank_sys, Hulls.exc_sup_eq_sub_of_le l]
  exact ⟨⟨_, _, _, inf_le_right.trans le_sup_left, rfl, rfl⟩, by linarith [(div_le_iff₀ (Sys.over_sys.1 o).2.2).1 h]⟩

theorem Flat.hull_le (f : Flat 𝓕 (fun n => (X n).whole) ξ η) (e : 0 ≤ η) (h : IsIdeal 𝓕 K) (x : IsPart 𝓕 X) (nef : ν.Nef) (le : ξ - divisor 𝓕 K ≤ ν)
    {ρ : NS 𝓕} (r0 : 0 ≤ ρ) (err : (NS.cls 𝓕 fun n => (X n).whole) - ξ + η + localShare 𝓕 K X ≤ ρ) (t0 : 0 < θ) (e0 : 0 < ε) (l : 0 ≤ Λ)
    (small : Cyc.deg 𝓕 ((ν : Cyc 𝓕) ^ (d - 1) * ρ) < θ * ε * Cyc.deg 𝓕 ((ν : Cyc 𝓕) ^ d)) :
    limShare 𝓕 X * 𝓕.hull (fun n => (X n).sub) Λ ≤ limShare 𝓕 X * ((1 + ε) ^ d * ν.vol) + θ * Λ := by
  classical
  obtain z | p := x.share_mem.1.eq_or_lt
  · simpa [← z] using mul_nonneg t0.le l
  have m := (Cyc.Moving.of nef).pow (d - 1)
  have v0 := nef.vol_nonneg
  rw [mul_comm] at small
  have pos := pos_of_mul_pos_right ((Cyc.deg_mul_nonneg r0 m).trans_lt small) (by positivity)
  obtain ⟨δ, d0, thin⟩ := exists_pos_mul_lt (sub_pos.2 small) (Cyc.deg 𝓕 (NS.H 𝓕 * (ν : Cyc 𝓕) ^ (d - 1)))
  grw [hull_le_of_vol (v := (1 + ε) ^ d * ν.vol) (x.rational p) (by positivity) (div_pos t0 p) l]
  · apply le_of_eq; field_simp
  filter_upwards [Varieties.eventually_width_le_of_mem .univ d0] with T width Y σ sub share big
  have t := isIdeal_full T.isPad.box.even.rational
  have xt := x.mul t.1
  obtain ⟨W, w⟩ := skolem.1 ((xt.1.and sub).mono fun n h => exists_subsystemClassMk_le (Y := Y n) h.1 (by simpa [mul_comm] using h.2))
  have whole : ∀ᶠ n in 𝓕.𝒰, (W n).whole = (X n).whole * T.sys n := w.mono fun n h => by simp [whole_eq_of_le h.1]
  have part : IsPart 𝓕 W := xt.of_whole (w.mono fun _ h => (whole_eq_of_le h.1).symm) (w.mono fun _ h => h.2.1)
  have sh : θ ≤ limShare 𝓕 W := by
    rw [limShare_eq (X := W) ((share.mul x.tendsto).congr' ?_)]
    · exact (div_le_iff₀ p).1 big
    filter_upwards [w, whole, (x.rational p).over, T.isPad.box.even.over] with n w e a b
    have := a.pos; have := b.pos
    simp only [SubsystemClass.share, w.2.2, e, Sys.rank_mul]; field_simp
  refine ⟨(part.rational (t0.trans_le sh)).of_eventuallyEq (w.mono fun _ h => h.2.2), ?_⟩
  have a := Flat.cls_le (ξ := ξ) (fun M Q s o q p c => f.mul_right T.isPad.box.even.over o q p ((c.and whole).mono fun n h => by simpa only [h.2, Pi.mul_apply] using h.1)) e h part
  rw [NS.cls, NS.cls, Varieties.cls_congr whole, Varieties.cls_congr (w.mono fun _ h => h.2.2), ← NS.cls, ← NS.cls, NS.cls_fun_mul x.2 T.isPad.box.even.rational] at a
  have b : NS.cls 𝓕 T.sys ≤ δ • NS.H 𝓕 := by
    rw [← map_smul, NS.cls, T.isPad.box.cls_eq, Varieties.rulings, Finset.smul_sum]
    exact NS.mk_mono (Finset.sum_le_sum fun i m => smul_le_smul_of_nonneg_right (width i m) (𝓕.nef_ruling i).nonneg)
  have c : limShare 𝓕 W • NS.cls 𝓕 Y ≤ limShare 𝓕 W • ν + ρ + δ • NS.H 𝓕 := by
    class_combination a + b + err + smul_le_smul_of_nonneg_left le part.share_mem.1 + localShare_mono h part xt (w.mono fun _ h => h.1) + localShare_mul_right h x t.1
  replace c := Cyc.deg_mul_mono c m
  simp only [NS.coe_add, NS.coe_smul, add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul, mul_pow_sub_one (Fintype.card_ne_zero (α := ι))] at c
  replace c : Cyc.deg 𝓕 (NS.cls 𝓕 Y * (ν : Cyc 𝓕) ^ (d - 1)) ≤ (1 + ε) * Cyc.deg 𝓕 ((ν : Cyc 𝓕) ^ d) :=
    le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right sh (mul_pos e0 pos).le]) (t0.trans_le sh)
  rw [← NS.vol_mk, NS.vol, NS.vol, ← mul_div_assoc]
  gcongr
  refine le_of_mul_le_mul_left ((NS.teissier_inequality₂ nef (NS.nef_cls Y)).trans ?_) (pow_pos pos _)
  rw [mul_left_comm, pow_sub_one_mul Fintype.card_ne_zero, ← mul_pow, mul_comm]
  exact pow_le_pow_left₀ (Cyc.deg_mul_nonneg (NS.cls_nonneg Y) m) c _

theorem Flat.hull_le_vol (f : Flat 𝓕 (fun n => (X n).whole) (NS.cls 𝓕 fun n => (X n).whole) 0) (h : IsIdeal 𝓕 K) (x : IsPart 𝓕 X) (nef : ν.Nef)
    (le : (NS.cls 𝓕 fun n => (X n).whole) - divisor 𝓕 K ≤ ν) (err : localShare 𝓕 K X ≤ 0) (p : 0 < limShare 𝓕 X) (l : 0 ≤ Λ) :
    𝓕.hull (fun n => (X n).sub) Λ ≤ ν.vol := by
  have c : Continuous fun t : ℝ => (1 + t) ^ d * (ν + t • NS.H 𝓕).vol + t * Λ :=
    (Continuous.mul (by fun_prop) (NS.continuous_vol_line ..)).add (by fun_prop)
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ((c.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun t (t0 : 0 < t) => ?_)
  have n := (NS.nef_H (𝓕 := 𝓕)).smul t0.le
  have v : 0 < (ν + t • NS.H 𝓕).vol := (n.vol_mono (nef.add n) (le_add_of_nonneg_left nef.nonneg)).trans_lt' (by rw [NS.vol_smul, NS.vol_H]; positivity)
  replace v := (div_pos_iff_of_pos_right (by positivity)).1 v
  refine le_of_mul_le_mul_left ((f.hull_le le_rfl h x (nef.add n) (le_add_of_le_of_nonneg le n.nonneg) le_rfl (by simpa) (mul_pos p t0) t0 l ?_).trans_eq (by ring)) p
  rw [NS.coe_zero, mul_zero, map_zero]; positivity

end RankTwoForms.Hybrid
