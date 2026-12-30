import Gln.Motives.AbelianVarieties.Covers.Curve.Defs
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace AbelianMotives.Cloth
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Crossings GaussianFoundations.Graphs GaussianFoundations.Places MeasureTheory Set Filter
open GaussianFoundations.Motives (Onto constIndicatorProfile GalQ Qbar)
open GaussianFoundations.Flag (extendedHeight)
open ShtukaTheory.Positive.Cover (CompositumGroupData URep Embeds HasCoords)
variable {L : Lin} [World L] [Sheaves L] [Places L] {𝒵 𝒵' : Flow} {c : Curve L 𝒵} [MovingDivisors c] [Graphs c] [GraphBoxes c]
  {G₀ : QGroup} {Γ : Type} [Group Γ]

variable {p q : Nat.Primes} {B C : 𝒵 → ℝ} {a b h h' w ξ : ℝ} {π : Onto 𝒵 𝒵'} {U U' : Set 𝒵'} {v : L.Place}

theorem ae_above_iff {P : L.Place → Prop} : (∀ᵐ v ∂above c p, P v) ↔ ∀ᵐ v, 0 < c.ord p v → P v := by
  simp [above, ae_withDensity_iff (Crossings.measurable_ord c p).ennreal_ofReal]

theorem ae_ord_pos : ∀ᵐ v ∂above c p, 0 < c.ord p v := ae_above_iff.2 (.of_forall fun _ => id)

theorem Drawn.ae_regular (d : Drawn c p) : ∀ᵐ v ∂above c p, Motives.RegularPlace v := by
  obtain ⟨V, n, e⟩ := d
  refine ae_above_iff.2 ?_
  filter_upwards [Motives.ae_hasOrder n, e] with v o e pos
  exact o.regular (e ▸ pos)

theorem width_one : (c.factor 1).width = 1 := by simp [c.width_factor]

theorem van_anti {J J' : c.regulars} (l : J.1 ≤ᵐ[volume] J'.1) : (c.factor 1).van J' ≤ (c.factor 1).van J := by
  obtain ⟨f, -, e⟩ := c.exists_frame_eq one_pos
  rw [e]
  exact pack_mono (c.σ.van_anti J.2 J'.2 l _)

theorem van_add {J J' : c.regulars} (d : ∀ᵐ v, J.1 v = 0 ∨ J'.1 v = 0) :
    (c.factor 1).van (J + J') = (c.factor 1).van J ⊓ (c.factor 1).van J' := by
  obtain ⟨f, -, e⟩ := c.exists_frame_eq one_pos
  rw [e]
  refine .trans (congrArg (pack f.Φ) ((c.σ.vanLaws.congr ?_ f.k).trans (c.σ.vanLaws.sup J.2 J'.2 f.k))) (f.packing.packs.pack_inf ..)
  filter_upwards [d, Constants.Regular.nonneg J.2, Constants.Regular.nonneg J'.2] with v d (n : 0 ≤ J.1 v) (n' : 0 ≤ J'.1 v)
  show J.1 v + J'.1 v = max (J.1 v) (J'.1 v)
  obtain d | d := d <;> simp [d, n, n']

theorem neutral_fil (p w) : Neutral (fil c p w) := Factor.neutral_van ..

theorem fil_mono (p) : Monotone (fil c p) := fun _ _ l => van_anti (.of_forall fun _ =>
  mul_le_mul_of_nonneg_right (max_le_max_right 0 (sub_le_sub_left l 1)) (Crossings.ord_nonneg ..))

theorem fil_one (p) : fil c p 1 = ⊤ := (congrArg (c.factor 1).van (Subtype.ext (by simp; rfl))).trans (c.factor 1).van_zero

theorem kf_anti (b : IsProfile B) (k : IsProfile C) (l : B ≤ C) (w) : kf c p C w ≤ kf c p B w :=
  inf_le_inf_right _ ((c.factor 1).K_anti b k l)

theorem kf_sup (b : IsProfile B) (k : IsProfile C) (w) : kf c p (B ⊔ C) w = kf c p B w ⊓ kf c p C w := by
  rw [kf, kf, kf, Curve.kernel, (c.factor 1).K_sup b k, inf_inf_distrib_right]

theorem kernel_congr (b : IsProfile B) (k : IsProfile C) (e : B =ᵐ[volume] C) : c.kernel 1 B = c.kernel 1 C := by
  have := (c.factor 1).dist_K_le b k
  rw [width_one, one_mul, show 𝒵.dist₁ B C = 0 from integral_eq_zero_of_ae (e.mono fun _ e => by simp [e])] at this
  exact dist_le_zero.1 this

theorem kernel_anti_ae (b : IsProfile B) (k : IsProfile C) (l : B ≤ᵐ[volume] C) : c.kernel 1 C ≤ c.kernel 1 B :=
  ((c.factor 1).K_anti (b.inf k) k inf_le_right).trans (kernel_congr (b.inf k) b (l.mono fun _ l => min_eq_left l)).le

theorem preimage_subset (o : ∀ z ∈ U, 𝒵'.pos z ∈ Icc a b) : π ⁻¹' U ⊆ 𝒵.pos ⁻¹' Icc a b := fun z m =>
  show 𝒵.pos z ∈ _ from π.pos_hom z ▸ o _ m

theorem profile_lift (m : MeasurableSet U) (o : ∀ z ∈ U, 𝒵'.pos z ∈ Icc a b) (n : 0 ≤ h) : IsProfile (lift π h U) :=
  .const (π.measurePreserving.measurable m) ((𝒵.isCompact_preimage_pos isCompact_Icc).isBounded.subset (preimage_subset o)) n

theorem open_lift (m : IsOpen U) (o : ∀ z ∈ U, 𝒵'.pos z ∈ Icc a b) (n : 0 ≤ h) : IsOpenProfile (lift π h U) :=
  Motives.Local.isOpenProfile_constIndicatorProfile_Icc n (m.preimage π.hom.continuous) (preimage_subset o)

theorem mass_lift (m : MeasurableSet U) : mass (lift π h U) = h * volume.real U := by
  rw [mass, lift, constIndicatorProfile, integral_indicator_const _ (π.measurePreserving.measurable m), smul_eq_mul, mul_comm, Measure.real, Measure.real,
    π.measurePreserving.measure_preimage m.nullMeasurableSet]

open Classical in
theorem lift_apply (z) : lift π h U z = if π z ∈ U then h else 0 := by simp [lift, constIndicatorProfile, indicator]

theorem lift_mono (s : U ⊆ U') (n : 0 ≤ h') (l : h ≤ h') : lift π h U ≤ lift π h' U' := fun z => by
  have := @s (π z)
  simp only [lift_apply]; grind

theorem lift_union (n : 0 ≤ h) : lift π h (U ∪ U') = lift π h U ⊔ lift π h U' := by
  ext z; simp only [lift_apply, Pi.sup_apply, mem_union]; grind

theorem inPeriod_lift (m : MeasurableSet U) (o : ∀ z ∈ U, 𝒵'.pos z ∈ Icc ξ (ξ + Real.log p)) (n : 0 ≤ h) :
    InPeriod p ξ h (lift π h U) :=
  ⟨profile_lift m o n, fun z => by rw [lift_apply]; grind, fun k => preimage_subset (π := π) o (mem_of_indicator_ne_zero (f := fun _ => h) k)⟩

theorem InPeriod.nonneg (i : InPeriod p ξ h B) : 0 ≤ h := (i.profile.nonneg 1).trans (i.le 1)

theorem InPeriod.ae_le_band_of_inPeriod (i : InPeriod p ξ h B) : B ≤ᵐ[volume] intervalSlab 𝒵 h ξ (ξ + Real.log p) := by
  filter_upwards [𝒵.measurePreserving_pos.quasiMeasurePreserving.preimage_ae_eq (Ioo_ae_eq_Icc (a := ξ) (b := ξ + Real.log p))] with z e
  by_cases k : B z = 0
  · exact k.le.trans ((isProfile_band i.nonneg).nonneg z)
  · exact (i.le z).trans_eq (indicator_of_mem (Eq.mpr e (i.mem k)) fun _ => h).symm

theorem mass_period : mass (intervalSlab 𝒵 h ξ (ξ + Real.log p)) = h * Real.log p := by
  rw [mass_intervalSlab (by linarith [log_pos p])]; ring

theorem InPeriod.mass_le (i : InPeriod p ξ h B) : mass B ≤ h * Real.log p :=
  (integral_mono_ae i.profile.integrable (isProfile_band i.nonneg).integrable i.ae_le_band_of_inPeriod).trans_eq mass_period

namespace IsRed
variable {R : Type} [CompleteLattice R] [GaussianFoundations.RankLattice R] [CompleteSpace R] {s : GaussianFoundations.Flag.Map (L.Sub Unit) R} (r : IsRed v a s) (pos : 0 < a) {X Y : L.Sub Unit}
include r pos

theorem le (e : excessUpToDepth X Y v a = 0) : s X ≤ s Y :=
  GaussianFoundations.excess_eq_zero₂.1 ((mul_eq_zero.1 ((r.gap X Y).trans e)).resolve_left pos.ne')

omit pos in
theorem inf_le (X Y) : s (X ⊓ Y) ≤ s X ⊓ s Y := have _ := r; s.inf_le X Y

omit pos in
theorem len_eq (X) : GaussianFoundations.rk (s X) = rk X := r.grade.rk_eq X

theorem gap_inf (X Y) : a * GaussianFoundations.exc (s X ⊓ s Y) (s (X ⊓ Y)) = a * exc X Y - excessUpToDepth X Y v a := by
  have _ := pos
  rw [← r.gap, GaussianFoundations.excess_of_ge₂ (r.inf_le X Y), GaussianFoundations.excess_eq_rank_sub_rank_inf₂ (s X), r.len_eq, r.len_eq, excess_eq_rank_sub_rank_inf₂]; ring

theorem inf (e : Clean X Y v) : s (X ⊓ Y) = s X ⊓ s Y := by
  have := r.gap_inf pos X Y
  rw [e.excessUpToDepth_eq_of_clean pos.le, sub_self] at this
  exact (r.inf_le X Y).antisymm (GaussianFoundations.excess_eq_zero₂.1 ((mul_eq_zero.1 this).resolve_left pos.ne'))

end IsRed

variable [Arith c]

instance : IsProbabilityMeasure (above c p) := ⟨by
  rw [above, withDensity_apply _ .univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal (Crossings.integrable_ord c p)
    (.of_forall (Crossings.ord_nonneg c p)), Crossings.integral_ord, ENNReal.ofReal_one]⟩

theorem degree_ord (n : 0 ≤ a) : c.square.degree (⟨a • c.ord p, Crossings.regular_ord c p n⟩ : c.regulars) = a := by
  show ∫ v, a * c.ord p v = a
  rw [integral_const_mul, Crossings.integral_ord, mul_one]

theorem rk_fil (m : w ∈ Icc 0 1) : rk (fil c p w) = w := by
  have := (c.factor 1).rk_van (⟨max (1 - w) 0 • c.ord p, Crossings.regular_ord c p (le_max_right ..)⟩ : c.regulars)
  rw [degree_ord (le_max_right ..), width_one, one_mul] at this
  rw [fil, this]; grind

theorem rk_kf (b : IsProfile B) (m : w ∈ Icc 0 1) : rk (kf c p B w) = w - min w (mass B) := by
  have := (c.factor 1).rk_van_K (⟨max (1 - w) 0 • c.ord p, Crossings.regular_ord c p (le_max_right ..)⟩ : c.regulars) b le_rfl
  rw [degree_ord (le_max_right ..), Factor.T_width, inf_top_eq, width_one, one_mul] at this
  rw [kf, fil, inf_comm, this]; grind

theorem ht_kf (f : c.square.Fin B) (l : w ≤ 1) :
    Bdl (kf c p B w) ∧ ht (kf c p B w) ≤ max (w - mass B) 0 * comass B + c.square.E B := by
  have k := (c.factor 1).bundle_kernel_inf_truncation f (l.trans_eq width_one.symm)
  have := (c.factor 1).ht_van_K (⟨max (1 - w) 0 • c.ord p, Crossings.regular_ord c p (le_max_right ..)⟩ : c.regulars) f.isOpen le_rfl
  rw [degree_ord (le_max_right ..), Factor.T_width, inf_top_eq, width_one, show 1 - max (1 - w) 0 = w by grind] at this
  rw [width_one, one_mul] at k
  rw [kf, fil, inf_comm]
  exact ⟨(this k.1).1, (this k.1).2.trans_le k.2⟩

theorem le_ht_kf (o : IsOpenProfile B) (b : Bdl (kf c p B w)) (m : w ∈ Icc 0 1) : (w - mass B) * comass B ≤ ht (kf c p B w) := by
  refine .trans ?_ ((c.factor 1).comass_mul_le o b inf_le_left)
  rw [rk_kf o.profile m, mul_comm]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (min_le_right ..) _) (comass_nonneg o.profile)

theorem excTo_of_kills {J : c.regulars} (b : IsProfile B) (m : mass B < 1) (k : Kills c J.1 B v a) :
    excessUpToDepth ((c.factor 1).van J) (c.kernel 1 B) v a = 0 := by
  have _ := ‹Arith c›
  obtain ⟨f, one, e⟩ := c.exists_frame_eq one_pos
  rw [Curve.kernel, e]
  refine excTo_eq_zero.2 fun d l => ?_
  obtain ⟨g, x, fin⟩ := exists_approx c.square b
  refine (tendsto_nhds_unique ((tendsto_excAt tendsto_const_nhds (x.K f.factor) v d).congr fun i =>
    excAt_const f (c.σ.vanLaws.const ..) (c.σ.vanLaws.on ..) (fin i) v d) ((tendsto_excAt tendsto_const_nhds (x.curve f.k) v d).div_const _)).trans ?_
  rw [excTo_eq_zero.1 (k _ (by simpa [one])) d l, zero_div]

omit [Arith c] in
theorem excess_le_excessAt {V X Y : L.Sub Unit} (pos : 0 < a) (e : excessUpToDepth V X v a = 0) (k : Clean V Y v) : exc V Y ≤ excessAtDepth X Y v 0 := by
  refine ge_of_tendsto ((continuousWithinAt_excessAtDepth X Y v 0).mono Ioi_subset_Ici_self) ?_
  filter_upwards [Ioo_mem_nhdsGT pos] with d m
  refine le_of_mul_le_mul_left ?_ m.1
  linarith [k.excessUpToDepth_eq_of_clean m.1.le, excTo_triangle V X Y v d, monotone_excessUpToDepth V X v m.2.le, excessUpToDepth_le_mul X Y v m.1.le]

theorem ae_unit (ne : p ≠ q) : ∀ᵐ v ∂above c q, ∀ ξ h w B, InPeriod q ξ h B → w ∈ Icc (h * Real.log q) 1 →
    c.kernel 1 B ⊔ fil c p w = ⊤ ∧ Clean (c.kernel 1 B) (fil c p w) v := by
  refine ae_above_iff.2 ?_
  filter_upwards [ae_kills c q] with v kills pos ξ h w B i m
  have n := i.nonneg
  have mw : w ∈ Icc 0 1 := ⟨(mul_nonneg n (log_pos q).le).trans m.1, m.2⟩
  have mB := i.mass_le.trans m.1
  have top : c.kernel 1 B ⊔ fil c p w = ⊤ := by
    have h₁ := rk_sup_add_inf (c.kernel 1 B) (fil c p w)
    have h₂ := rk_K_eq (c.factor 1) i.profile ((mB.trans m.2).trans_eq width_one.symm)
    have h₃ : rk (c.kernel 1 B ⊓ fil c p w) = _ := rk_kf i.profile mw
    rw [width_one, one_mul] at h₂
    rw [h₂, h₃, rk_fil mw, min_eq_right mB] at h₁
    exact rk_eq_card.1 (by rw [Nat.card_unique, Nat.cast_one]; linarith)
  refine ⟨top, ?_⟩
  rw [Clean, exc, top, rk_top, rk_fil mw, Nat.card_unique, Nat.cast_one, sub_le_comm]
  refine le_of_forall_gt_imp_ge_of_dense fun b lt => sub_le_comm.1 ?_
  obtain l | l := le_total 1 b
  · exact (sub_nonpos.2 l).trans (excAt_nonneg ..)
  have nb := mw.1.trans lt.le
  have lt' := m.1.trans_lt lt
  let J : c.regulars := ⟨b • c.ord q, Crossings.regular_ord c q nb⟩
  let J' : c.regulars := ⟨max (1 - w) 0 • c.ord p, Crossings.regular_ord c p (le_max_right ..)⟩
  have z := excTo_of_kills (J := J) (isProfile_band n) (mass_period.trans_lt (lt'.trans_le l)) (kills pos b h ξ _ n lt' le_rfl)
  replace z := ((excTo_mono le_rfl (kernel_anti_ae i.profile (isProfile_band n) i.ae_le_band_of_inPeriod)).trans z.le).antisymm (excessUpToDepth_nonneg ..)
  have nJ := (c.factor 1).neutral_van J
  refine .trans ?_ (excess_le_excessAt (by have := sub_pos.2 lt'; positivity) z
    (.of_sheaf nJ.1 (neutral_fil p w).1 (Sheaf.sheaf_sup nJ (neutral_fil p w))))
  have h₁ := (c.factor 1).rk_van J
  have h₂ := (c.factor 1).rk_van (J + J')
  rw [van_add ((c.ord_disjoint ne.symm).mono fun v d => d.imp (mul_eq_zero_of_right _) (mul_eq_zero_of_right _)),
    show c.square.degree (J + J') = b + max (1 - w) 0 from (map_add ..).trans (congrArg₂ (· + ·) (degree_ord nb) (degree_ord (le_max_right ..))),
    width_one, one_mul] at h₂
  rw [degree_ord nb, width_one, one_mul] at h₁
  rw [excess_eq_rank_sub_rank_inf₂, h₁, fil, h₂]; grind

end AbelianMotives.Cloth
