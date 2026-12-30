import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Cover.Squeeze
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Cover.BadPrimePeriodAvoidance
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Nodes.CrossingFormula
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FibreIndependence

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space NumberField Fibres Filter
open RamanujanBound.Statement (IsCuspForm HasSatake)
open FormsAsCovers.Near.Copy (whole)
open Grand (HasField Fld frank fdeg)
open Grand.Limit (Divisors units)
open FormsAsCovers.Graph (Pair graph step IsGauss base)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Tests.Cusp (weight IsTame)
open GaussianFoundations.Ideles (Place)

variable {P : Type} [Divisors P] {n N d j : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [NeZero d] [IsGauss (Fld n)]
  {pr : P → Pair n} {𝔭 𝔮 : Place (Fld n)} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {α : Fin (frank n) → ℂ} {ρ ρ' : ℝ → ℂ} {f : Lattices n N → ℝ} {η σ σ' : ℝ}
  {W : P → ℝ} {𝓛 : Submodule ℚ ((P → ℝ) × ℝ)} {p : P}

set_option linter.unusedSectionVars false

variable (pr) in
noncomputable def fastPencil (p : P) : ℝ := (pr p).det.z / fdeg n

noncomputable abbrev profileNearTestProduct (pr : P → Pair n) (φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ) (f : Lattices n N → ℝ) (𝔭 : Place (Fld n)) (ρ : ℝ → ℂ) : Operator P :=
  fun T χ => test pr T (weight N φ ρ) (special pr 𝔭) (test pr T f (special pr 𝔭) χ)

theorem eq_of_legs (a : 0 < leg pr 𝔭 p) (b : 0 < leg pr 𝔮 p) : 𝔭 = 𝔮 := by
  have key {𝔭} (a : 0 < leg pr 𝔭 p) : (pr p).det.prime = 𝔭 := by
    by_contra ne
    exact a.ne' (mul_eq_zero_of_left (by unfold Grand.Chain.zFin; grind) _)
  exact (key a).symm.trans (key b)

theorem sum_legs_eq {s : Finset (Place (Fld n))} (m : 𝔭 ∈ s) (q : 0 < leg pr 𝔭 p) : ∑ 𝔮 ∈ s, leg pr 𝔮 p = leg pr 𝔭 p :=
  Finset.sum_eq_single_of_mem 𝔭 m fun _ _ ne => (not_lt.1 fun l => ne (eq_of_legs l q)).antisymm (leg_nonneg p)

namespace OnBand

variable (band : OnBand pr η W)
include band

theorem exists_periods : ∃ c > 0, ∀ ⦃𝔭 p⦄, 0 < special pr 𝔭 p → 0 < W p → ∃ t, |t| ≤ η ∧ W p ≤ c * graph (pr p).det t ∧
    ∀ s, 0 < graph (pr p).det s → ∃ j : ℤ, s = t - j * step 𝔭 := by
  obtain ⟨c, pos, le⟩ := band.le
  refine ⟨c, pos, fun 𝔭 p q w => ?_⟩
  replace q := lt_min_iff.1 q
  obtain ⟨t, near, le⟩ := le p (sharp_of_leg q.1) w
  obtain ⟨u, h⟩ := (Graph.isProgression (pr p).det_fixed (v := 𝔭) (pos_of_mul_pos_left q.1 Graph.GraphBandOrders.step_pos.le)
    (pos_of_mul_pos_left q.2 Graph.GraphBandOrders.step_pos.le)).support
  refine ⟨t, near, le, fun s x => ?_⟩
  obtain ⟨⟨i, rfl⟩, k, rfl⟩ := And.intro ((h t).1 (pos_of_mul_pos_right (w.trans_le le) pos.le).ne') ((h s).1 x.ne')
  exact ⟨i - k, show u + k * step 𝔭 = u + i * step 𝔭 - _ by push_cast; ring⟩

theorem period_eq {t : ℝ} {j : ℤ} (a : |t| ≤ η) (b : |t - j * step 𝔭| ≤ 1 / 4) : j = 0 := by
  have half : 1 / 2 < step 𝔭 := half_lt_log 𝔭
  have := band.small
  rw [abs_le] at a b
  have : |(j : ℝ)| < 1 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)

theorem own (𝔭) : IsOwn (special pr 𝔭) W pr 0 := by
  obtain ⟨c, pos, h⟩ := band.exists_periods
  refine ⟨⌈c⌉₊, fun p s q near g => (le_or_gt (W p) 0).elim (·.trans (by positivity)) fun w => ?_⟩
  obtain ⟨t, a, le, h⟩ := h q w
  obtain ⟨j, e⟩ := h s g
  obtain rfl : s = t := by simpa [band.period_eq a (e ▸ sub_zero s ▸ near)] using e
  grw [le, ← Nat.le_ceil]

variable (h : IsFamily pr)
include h

theorem isLeg (F : Summit.Cover.AreFibres (n := base n) (fun p => (pr p).det) 𝔭 𝓛) : IsLeg (fastPencil pr) (special pr 𝔭) (leg pr 𝔭) W 𝓛 (step 𝔭) where
  pencil := ((whole P).Div.smul_mem_iff (Graph.GraphBandOrders.step_pos (v := 𝔭)).ne').1
    (((whole P).Div.sub_mem_iff_right (isInside_leg h 𝔭).div).1 (Space.mem_div (unit_convex (F.unit F.mem))))
  special := (isNode_special h 𝔭).div
  band := band.div
  zero q := div_eq_zero_iff.2 (.inl (Graph.GraphBandOrders.sharp_of_pos (pos_of_mul_pos_left (lt_min_iff.1 q).1 Graph.GraphBandOrders.step_pos.le)))
  meet := (band.meets 𝔭).imp fun _ k => ⟨k.1.le, fun p _ _ => k.2 p⟩
  nonneg := leg_nonneg
  countable := F.countable
  mem := F.mem
  unit := F.unit
  below := F.below
  inf := F.inf

variable (rank : 2 ≤ frank n) (good : ↑N ∉ 𝔭.asIdeal)
include rank good

theorem profile_congr (x : IsShort (weight N φ ρ) σ) (y : IsShort (weight N φ ρ') σ') (eq : ∀ t (j : ℤ), |t| ≤ η → ρ (t - j * step 𝔭) = ρ' (t - j * step 𝔭)) :
    ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn (special pr 𝔭)) a χ → ∀ M, T.LiesOn (special pr 𝔭) M → T.LiesOn W M →
      test pr T (weight N φ ρ) (special pr 𝔭) χ M = test pr T (weight N φ ρ') (special pr 𝔭) χ M :=
  (isSpecial h rank good).congr_weight x y band.div fun p z a b c => by
    obtain ⟨t, near, -, k⟩ := band.exists_periods.choose_spec.2 a b
    obtain ⟨j, e⟩ := k _ c
    rw [weight, weight, e, eq t j near]

variable {𝓜} (F : Summit.Cover.AreFibres (n := base n) (fun p => (pr p).det) 𝔭 𝓛) (F' : Summit.Cover.AreFibres (n := base n) (fun p => (pr p).det) 𝔮 𝓜)
  (good' : ↑N ∉ 𝔮.asIdeal)
include F F' good'

theorem res_fibre (w : IsShort f 0) (x : IsShort (weight N φ ρ) 0) {J} (m : J ∈ 𝓛) (pos : 0 ≤ J.1) : ∀ᶠ T in theories P d, ∀ ⦃a χ M⦄, T.IsTest (fun _ => True) a χ →
    T.LiesOn W M → T.res J.1 (profileNearTestProduct pr φ f 𝔭 ρ T χ) M = J.2 / step 𝔮 * T.res (leg pr 𝔮) (profileNearTestProduct pr φ f 𝔮 ρ T χ) M := by
  have l := band.isLeg h F; have l' := band.isLeg h F'
  have s := isSpecial h rank good; have s' := isSpecial h rank good'
  have j : Fibres.Crosses (special pr 𝔭) W J.1 := ⟨l.div m, pos, by
    obtain ⟨c, hc, le⟩ := l.below m
    refine (below_of_le (le_inf pos band.nonneg) (c + 1) fun p => ?_).trans (band.below 𝔭)
    rw [Pi.inf_apply, Pi.inf_apply, mul_min_of_nonneg _ _ (by positivity), min_comm]
    exact min_le_min (le_mul_of_one_le_left (band.nonneg p) (by simpa)) (by linarith [le_of_abs_le (le p), leg_nonneg (pr := pr) (𝔭 := 𝔭) p])⟩
  have j' : Fibres.Crosses (special pr 𝔮) W (leg pr 𝔮) := ⟨l'.div l'.mem, leg_nonneg, inf_comm W _ ▸ band.below 𝔮⟩
  have u (k : ℕ) : (whole P).Dominates 0 ((k : ℝ) • (J.1 + (-(J.2 / step 𝔮)) • leg pr 𝔮)) := dominates_unit <| (units P).smul_mem _ <| by
    convert sub_mem (l.unit m) ((units P).smul_mem (J.2 / step 𝔮) (l'.unit l'.mem)) using 1
    rw [smul_sub, smul_smul, div_mul_cancel₀ _ Graph.GraphBandOrders.step_pos.ne', neg_smul]; abel
  filter_upwards [s.res_same w band.div j (band.own 𝔭) s' j' (band.own 𝔮), s.res_same x band.div j (band.own 𝔭) s' j' (band.own 𝔮), (s.isLocal w).bound,
    (s'.isLocal w).bound, j.eventually band.div, j'.eventually band.div, eventually_theories_of_rich (eventually_countable_forall.2 fun k => (u k).eventually)]
    with T first second ⟨_, b⟩ ⟨_, b'⟩ ⟨e, _⟩ ⟨e', _⟩ dom a χ M k on
  have part {Q} := k.mono (Q' := Q) fun _ _ => trivial
  refine second (b part) (b' part) (first part part fun M _ => ?_) M on
  have : T.op (.X (J.1 + (-(J.2 / step 𝔮)) • leg pr 𝔮)) χ M = 0 := eq_zero_of_bounded fun i =>
    thick_top.op_X_smul k (M := M) trivial (add_mem e.1 (T.Div.smul_mem _ e'.1)) i ▸ (thick_top.isTest_X k le_rfl (dom i 1 (by simpa using T.nef))).le trivial
  rw [thick_top.op_X_add k.1 trivial e.1 (T.Div.smul_mem _ e'.1), thick_top.op_X_smul k trivial e'.1] at this
  rw [thick_top.res_eq_op e k.1 trivial, thick_top.res_eq_op e' k.1 trivial]
  linarith

theorem res_crossed (tame : IsTame N φ) (cusp : IsCuspForm φ) (satake : HasSatake 𝔭 φ α) (pos : j ≠ 0) (lip : LocallyLipschitz ρ)
    (supp : ∀ t, ρ t ≠ 0 → |t + j * step 𝔭| ≤ 1 / 5) (w : Cusp.IsWeight f) (near : ∀ z, f z ≠ 0 → |spot z| ≤ 1 / 5) :
    ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (fun _ => True) a χ → HasParts T (special pr 𝔭) χ → ∀ M, T.LiesOn W M → ∀ J ∈ 𝓛, 0 ≤ J.1 →
      T.res J.1 (profileNearTestProduct pr φ f 𝔭 ρ T χ) M = J.2 * (T.res (leg pr 𝔮) (profileNearTestProduct pr φ f 𝔮 (crossed 𝔭 α j ρ) T χ) M / step 𝔮) := by
  have l := band.isLeg h F
  have s := isSpecial h rank good
  have short : IsShort f 0 := ⟨w, fun z => by rw [sub_zero]; exact (near _ z).trans (by norm_num)⟩
  have x := isShort_crossed (N := N) (α := α) tame lip supp
  have loc {ρ σ} (x : IsShort (weight N φ ρ) σ) : IsLocal (special pr 𝔭) d (profileNearTestProduct pr φ f 𝔭 ρ) := (s.isLocal x).comp (s.isLocal short) l.special
  filter_upwards [l.vanishes (isLocal_sub (loc (isShort_weight (σ := -(j * step 𝔭)) tame lip (by simpa only [sub_neg_eq_add]))) (loc x))
    ((crossing h rank good tame cusp satake pos lip supp w near band).mono fun T k a χ test M on => by rw [map_sub]; exact sub_eq_zero.2 (k test on)),
    l.all fun J m => eventually_imp_distrib_left.2 (band.res_fibre (d := d) h rank good F F' good' short x m)] with T zero same a χ k parts M on J m p
  have := zero (k.mono fun _ _ => trivial) parts on J m p
  rw [map_sub, Pi.sub_apply, sub_eq_zero] at this
  rw [this, same J m p k on]; ring

end OnBand

end FormsAsCovers.Summit.Near
