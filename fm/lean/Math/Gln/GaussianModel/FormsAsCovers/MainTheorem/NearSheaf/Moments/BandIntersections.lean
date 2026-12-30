import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Nodes.FarBandNodes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.Main
import Gln.GaussianModel.AllRanks.Chain.Field.MatrixAction

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Space NumberField Fibres Filter
open FormsAsCovers.Near.Copy (whole)
open Grand (HasField Fld frank fdeg)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair graph step IsGauss IsFinite base)
open FormsAsCovers.Infinity.True (IsFamily)
open GaussianFoundations.Ideles (Place)
open Exact (scale place)
open scoped ContDiff

structure IsBell (r : ℝ) (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  nonneg (t) : 0 ≤ ψ t
  le (t) : ψ t ≤ 1
  pos : 0 < ψ 0
  near {t} : ψ t ≠ 0 → |t| ≤ r

theorem IsBell.compact {r ψ} (h : IsBell r ψ) : HasCompactSupport ψ :=
  .of_support_subset_isCompact (isCompact_closedBall 0 r) fun _ ne => mem_closedBall_zero_iff.2 (h.near ne)

theorem IsBell.radius {r ψ} (h : IsBell r ψ) : 0 ≤ r := (abs_nonneg _).trans (h.near h.pos.ne')

theorem IsBell.eighth {r ψ} (h : IsBell r ψ) : IsBell r (ψ · / 8) :=
  ⟨h.1.div_const 8, fun t => by linarith [h.nonneg t], fun t => by linarith [h.le t], by linarith [h.pos], fun ne => h.near (div_ne_zero_iff.1 ne).1⟩

variable {P Q : Type} [Divisors P] [Divisors Q] {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [IsGauss (Fld n)] {pr : P → Pair n}
  {S s : Finset (Place (Fld n))} {𝔭 : Place (Fld n)} {ψ ψ' : ℝ → ℝ} {σ η r L : ℝ} {V R B D : P → ℝ} {p : P}

set_option linter.unusedSectionVars false

structure IsStrip (pr : P → Pair n) (S : Finset (Place (Fld n))) (ψ : ℝ → ℝ) (σ : ℝ) (V : P → ℝ) : Prop where
  concave : IsConvex (-V)
  le {p : P} : IsFinite (pr p).det → V p ≤ Graph.band (pr p).det fun t => ψ (t - σ)
  eq {𝔭 : Place (Fld n)} {p : P} : 𝔭 ∉ S → 0 < special pr 𝔭 p → V p = Graph.band (pr p).det fun t => ψ (t - σ)
  pole {p : P} : 0 < (pr p).det.z → 0 < (pr p).det.mirror.z → 0 < V p → ψ (Infinity.Pole.spot (pr p).det - σ) ≠ 0

structure IsInner (pr : P → Pair n) (V R : P → ℝ) : Prop where
  div : R ∈ (whole P).Div
  le {p : P} : 0 < R p → R p ≤ V p
  legs {p : P} : 0 < R p → ((pr p).det.z = 0 ↔ (pr p).det.mirror.z = 0)

theorem det_zp_eq_zero_of_leg_pos (h : IsFamily pr) (good : ↑N ∉ 𝔭.asIdeal) (q : 0 < leg pr 𝔭 p) : (pr p).det.zp N = 0 :=
  (Infinity.True.Base.zp_det_eq_zp_chain ..).trans ((atPrime h good).isGood.choose_spec.2.level ⟨p, sharp_of_leg q⟩ (q.trans_eq (congrFun on_leg (⟨p, sharp_of_leg q⟩ : sharp pr))))

theorem scale_mirror (x : Pair n) : (scale σ x).det.mirror.z = Real.exp (-σ) * x.det.mirror.z := by
  have e := Exact.shrink_position (n := base n) (L := -σ)
  rw [Exact.shrink] at e; dsimp only at e
  rw [Exact.scalar_neg, map_inv, inv_inv] at e
  rw [Exact.scale_det, Tests.Global.look, Grand.Chain.z, Tube.mirror_anomaly 2 two_ne_zero, ← neg_injective e, Real.exp_log (Grand.𝔸.absDet_pos _), Grand.Chain.z,
    ← mul_div_assoc, mul_max_of_nonneg _ _ (Grand.𝔸.absDet_pos _).le, mul_zero, mul_neg]

theorem isStrip_place {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (fam : IsFamily pr) {k ε o V} {A : Exact.TubeFamily N (Exact.moved k pr) ε} (h : A.IsBand o ψ V)
    (good : ∀ 𝔭 ∉ S, ↑N ∉ 𝔭.asIdeal ∧ ↑A.d ∉ 𝔭.asIdeal) (σ) : IsStrip pr S (ψ · / 8) σ (V ∘ place k σ) := by
  have z p : (scale σ (pr p)).det.z = (pr p).det.z := Grand.Chain.smul_z ..
  have zp p m : (scale σ (pr p)).det.zp m = (pr p).det.zp m := Grand.Chain.smul_fibreWeight ..
  have eq {p} (f : IsFinite (pr p).det) : V (place k σ p) = Graph.band (pr p).det (fun t => ψ (t - σ) / 8) - ((pr p).det.zp N + (pr p).det.zp A.d) / 8 := by
    have : Graph.band (scale σ (pr p)).det ψ = 4 * (2 * V (place k σ p)) + ((scale σ (pr p)).det.zp N + (scale σ (pr p)).det.zp A.d) :=
      (h.strict.hasSum (q := place k σ p) ⟨(z p).trans f.1, (scale_mirror _).trans (mul_eq_zero_of_right _ f.2)⟩).tsum_eq
    simp only [band_det_scale, zp] at this
    simp only [Graph.band, ← mul_div_assoc, tsum_div_const] at this ⊢; linarith
  have : NeZero A.d := ⟨A.ne⟩
  refine ⟨Exact.pulls_place σ h.concave, fun {p} f => (eq f).trans_le (by linarith [(pr p).det.fibreWeight_nonneg N, (pr p).det.fibreWeight_nonneg A.d]),
    fun {𝔭 p} out q => (eq (finite_of_special q)).trans ?_, fun {p} a b v => ?_⟩
  · simp [det_zp_eq_zero_of_leg_pos fam (good 𝔭 out).1 (lt_min_iff.1 q).1, det_zp_eq_zero_of_leg_pos fam (good 𝔭 out).2 (lt_min_iff.1 q).1]
  obtain ⟨ball, -, blurred, -⟩ := (Infinity.Patch.exists_base_points hi two).choose_spec _ (scale σ (pr p)).det_fixed (z p ▸ a) (by rw [scale_mirror]; positivity)
  have back {g : GL (Fin (base n)) Grand.𝔸} {c : Grand.Chain (base n)} (h : (g • c).IsSmoothedChain ball) : ∃ b : Grand.BlurredBall (base n) (base n), c.IsSmoothedChain b :=
    (Grand.Chain.Motion.exists_isBlurred h g⁻¹).imp fun _ k => inv_smul_smul g c ▸ k.1
  have le : 4 * (2 * V (place k σ p)) + (A.M + 4) * (scale σ (pr p)).det.z ≤ _ * ψ (Infinity.Pole.spot (scale σ (pr p)).det) :=
    (h.strict.pole.choose_spec.2 (place k σ p) ⟨Pair.det_fixed _, back blurred⟩).1
  have : Infinity.Pole.spot (scale σ (pr p)).det = Infinity.Pole.spot (pr p).det - σ := by
    rw [Infinity.Pole.spot, z, scale_mirror, show Infinity.Pole.depth (scale σ (pr p)).det = _ from Infinity.Pole.depth_smul, mul_div_assoc, mul_assoc,
      Real.log_mul (by positivity) (by positivity), Real.log_exp, neg_add_eq_sub]; rfl
  refine div_ne_zero (fun zero => ?_) (by simp)
  rw [this, zero, z, mul_zero] at le
  linarith [mul_nonneg A.nonneg a.le, show 0 < V (place k σ p) from v]

theorem IsStrip.pull {ρ : Q → P} (h : IsStrip pr S ψ σ V) (k : Exact.Pulls ρ) : IsStrip (pr <| ρ ·) S ψ σ (V ∘ ρ) :=
  ⟨k h.concave, @fun q => @h.le (ρ q), @fun 𝔭 q => @h.eq 𝔭 (ρ q), @fun q => @h.pole (ρ q)⟩

theorem IsStrip.div (h : IsStrip pr S ψ σ V) : V ∈ (whole P).Div := Exact.div_of_concave h.concave

theorem IsStrip.le_graph (h : IsStrip pr S ψ σ V) (bell : IsBell r ψ) (small : r ≤ 1 / 4) (f : IsFinite (pr p).det) (pos : 0 < V p) :
    ∃ t, |t - σ| ≤ r ∧ V p ≤ graph (pr p).det t := by
  obtain ⟨t, ne⟩ : ∃ t, graph (pr p).det t * ψ (t - σ) ≠ 0 := by
    by_contra! z; exact (pos.trans_le (h.le f)).ne' ((tsum_congr z).trans tsum_zero)
  have near := bell.near (right_ne_zero_of_mul ne)
  refine ⟨t, near, (h.le f).trans ?_⟩
  rw [band_eq_graph_mul (fun _ z => (bell.near z).trans small) (left_ne_zero_of_mul ne) (near.trans small)]
  exact mul_le_of_le_one_right (Graph.graph_nonneg ..) (bell.le _)

theorem IsStrip.exists_inner (h : IsStrip pr S ψ 0 V) (fam : IsFamily pr) (bell : IsBell r ψ) :
    ∃ u ∈ Grand.Limit.units P, IsConvex (-(V ⊓ u)) ∧ IsInner pr V (V ⊓ u) ∧ ∀ p, IsFinite (pr p).det → V p ≤ u p := by
  obtain ⟨u, unit, big, finite⟩ := fam.dets.exists_cover bell.smooth.continuous bell.compact
  exact ⟨u, unit, neg_inf V u ▸ Divisors.sup_mem h.concave (Divisors.unit_mem (neg_mem unit)), ⟨inf_div h.div (Space.mem_div (unit_convex unit)), fun _ => min_le_left ..,
    fun {p} q => ⟨fun z => (finite p (.inl z) (lt_min_iff.1 q).2).2, fun z => (finite p (.inr z) (lt_min_iff.1 q).2).1⟩⟩, fun p f => le_trans (by simpa using h.le f) (big p f)⟩

namespace IsInner

variable (h : IsInner pr V R)
include h

theorem mono (div : D ∈ (whole P).Div) (le : D ≤ R ⊔ 0) : IsInner pr V D :=
  have key {p} (q : 0 < D p) : D p ≤ R p := (le_max_iff.1 (le p)).resolve_right q.not_ge
  ⟨div, fun q => (key q).trans (h.le (q.trans_le (key q))), fun q => h.legs (q.trans_le (key q))⟩

theorem posPart : IsInner pr V (R ⊔ 0) := h.mono (sup_div h.div (zero_mem _)) le_rfl

theorem pull {ρ : Q → P} (k : Exact.Pulls ρ) : IsInner (pr <| ρ ·) (V ∘ ρ) (R ∘ ρ) := ⟨k.div h.div, @fun q => @h.le (ρ q), @fun q => @h.legs (ρ q)⟩

theorem finite (m : p ∈ sharp pr) (q : 0 < R p) : IsFinite (pr p).det := have z := (Graph.z_eq_of_fieldAnomaly (pr p).first).trans m; ⟨z, (h.legs q).1 z⟩

variable (pos : 0 ≤ R) (near : IsStrip pr S ψ 0 V) (bell : IsBell η ψ) (small : η ≤ 1 / 10)
include pos near bell small

theorem onBand : OnBand pr η R := ⟨h.div, pos, small, 1, one_pos, fun _ m q =>
  (near.le_graph bell (by linarith) (h.finite m q) (q.trans_le (h.le q))).imp fun t k => ⟨sub_zero t ▸ k.1, by linarith [h.le q]⟩⟩

theorem meet (fam : IsFamily pr) (far : IsStrip pr S ψ' (-L) B) (bell' : IsBell r ψ') (narrow : r ≤ 1 / 4) (long : 1 < L) (div : D ∈ (whole P).Div) (nonneg : 0 ≤ D)
    {c : ℝ} (hc : 0 < c) (le : ∀ p, 0 < D p → D p ≤ c * B p) (all : ∀ 𝔭 (j : ℕ), |j * step 𝔭 - L| ≤ η + r → 𝔭 ∈ s) : ∀ᶠ c in atTop, Meet R D c pr s := by
  have on {p} (q : 0 < D p) := pos_of_mul_pos_right (q.trans_le (le p q)) hc.le
  refine exists_meet (r := r) (L := L) fam (h.onBand pos near bell small) div nonneg (fun p out => not_lt.1 fun q => ?_) (by linarith)
    ⟨c, hc, fun p m a b => (far.le_graph bell' narrow (h.finite m a) (on b)).imp fun t k => ⟨sub_neg_eq_add t L ▸ k.1, by grw [le p b, k.2]⟩⟩
    fun 𝔭 j l => all 𝔭 j (abs_sub_comm L _ ▸ l)
  rw [lt_min_iff] at q
  have ne : (pr p).det.z ≠ 0 := fun z => out ((Graph.z_eq_of_fieldAnomaly (pr p).first).symm.trans z)
  have a := (pr p).det.z_nonneg.lt_of_ne' ne
  have b := (pr p).det.mirror.z_nonneg.lt_of_ne' (mt (h.legs q.1).2 ne)
  linarith [abs_le.1 (bell.near (near.pole a b (q.1.trans_le (h.le q.1)))), abs_le.1 (bell'.near (far.pole a b (on q.2)))]

end IsInner

variable (n) in
theorem exists_window (long : r < L) : ∃ (s : Finset (Place (Fld n))) (j : Place (Fld n) → ℕ),
    (∀ 𝔭 ∈ s, |j 𝔭 * step 𝔭 - L| ≤ r) ∧ ∀ 𝔭 (j : ℕ), |j * step 𝔭 - L| ≤ r → 𝔭 ∈ s := by
  have finite : {𝔭 : Place (Fld n) | ∃ j : ℕ, |j * step 𝔭 - L| ≤ r}.Finite := by
    refine ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 (Fld n)) ⌊Real.exp (L + r)⌋₊).preimage (f := fun 𝔭 : Place (Fld n) => 𝔭.asIdeal)
      fun _ _ _ _ => IsDedekindDomain.HeightOneSpectrum.ext).subset fun 𝔭 ⟨j, l⟩ => Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 ?_))
    rw [abs_le] at l
    obtain _ | j := j <;> push_cast at l
    · linarith
    · change step 𝔭 ≤ _; linarith [mul_nonneg j.cast_nonneg (Graph.GraphBandOrders.step_pos (v := 𝔭)).le]
  choose! j near using fun 𝔭 (m : 𝔭 ∈ finite.toFinset) => finite.mem_toFinset.1 m
  exact ⟨_, j, near, fun 𝔭 j l => finite.mem_toFinset.2 ⟨j, l⟩⟩

end FormsAsCovers.Summit.Near
