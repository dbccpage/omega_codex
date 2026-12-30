import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Growth.FixedSystems
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.NumericalClasses.DiskantInequality

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Fintype ι] [Nonempty ι] {V : Variety Ω ι} {Z W : Sys Ω} {X Y : ℕ → Sys Ω} {u k k' : ℕ → ℕ} {t Λ : ℝ}

local notation "d" => Fintype.card ι
local notation "𝒩" => (Ultrafilter.toFilter (hyperfilter ℕ))

namespace Powers

omit [Nonempty ι] in
theorem covers (z : Z.Over V.const V.field) {a b : ℕ} (l : b ≤ a) : Sys.Covers V.const 0 (Z ^ a) (Z ^ b) :=
  pow_mul_pow_sub Z l ▸ Sys.covers_mul V.rich (z.pow _) (z.pow _)

omit [Complete Ω] [Nonempty ι] in
theorem isOver (z : V.family.Rational fun _ => Z) : Z.Over V.const V.field := z.over.exists.choose_spec

variable (top : Tendsto u 𝒩 atTop)
include top

theorem tendsto_self : Tendsto (fun i => (u i / u i : ℝ)) 𝒩 (𝓝 1) :=
  tendsto_const_nhds.congr' ((top.eventually_gt_atTop 0).mono fun _ _ => (div_self (by positivity)).symm)

theorem tendsto_div (r : ℕ) : Tendsto (fun i => ((u i / r : ℕ) / u i : ℝ)) 𝒩 (𝓝 (r : ℝ)⁻¹) := by
  simpa [Function.comp_def, inv_mul_eq_div, Nat.floor_div_eq_div] using
    (tendsto_nat_floor_mul_div_atTop (a := (r : ℝ)⁻¹) (by positivity)).comp (tendsto_natCast_atTop_atTop.comp top)

theorem eventually_le {s : ℝ} (h : Tendsto (fun i => (k i / u i : ℝ)) 𝒩 (𝓝 s)) (h' : Tendsto (fun i => (k' i / u i : ℝ)) 𝒩 (𝓝 t)) (l : s < t) :
    ∀ᶠ i in 𝒩, k i ≤ k' i := by
  filter_upwards [h.eventually_lt h' l, top.eventually_gt_atTop 0] with i l p
  exact_mod_cast ((div_lt_div_iff_of_pos_right (by positivity)).1 l).le

variable (z : V.family.Rational fun _ => Z) (h : Tendsto (fun i => (k i / u i : ℝ)) 𝒩 (𝓝 t))
include z h

omit [Complete Ω] [Nonempty ι] in
theorem rational : (V.family.scale u).Rational fun i => Z ^ k i := (Growth.even_pow z top h).rational

theorem cls_eq : (NS.cls (V.family.scale u) fun i => Z ^ k i) = t • NS.cls (V.family.scale u) fun i => Z ^ u i := by
  have t0 : 0 ≤ t := ge_of_tendsto' h fun _ => by positivity
  have key {k k' : ℕ → ℕ} {s t : ℝ} (h : Tendsto (fun i => (k i / u i : ℝ)) 𝒩 (𝓝 s)) (h' : Tendsto (fun i => (k' i / u i : ℝ)) 𝒩 (𝓝 t)) (a b : ℕ) (l : a * s < b * t) :
      (a : ℝ) • (NS.cls (V.family.scale u) fun i => Z ^ k i) ≤ (b : ℝ) • NS.cls (V.family.scale u) fun i => Z ^ k' i := by
    rw [← NS.cls_pow (rational top z h), ← NS.cls_pow (rational top z h')]
    refine NS.mk_mono (Covers.cls_le (covers_of_zero ?_) ((rational top z h').pow _) ((rational top z h).pow _))
    filter_upwards [eventually_le (k := (a * k ·)) (k' := (b * k' ·)) top (by simpa [mul_div_assoc] using h.const_mul (a : ℝ))
      (by simpa [mul_div_assoc] using h'.const_mul (b : ℝ)) l] with i l
    simpa only [Pi.pow_apply, ← pow_mul'] using! covers (isOver z) l
  have lim (c : ℝ) : Tendsto (fun m : ℕ => (⌊t * m⌋₊ / m + c / m) • NS.cls (V.family.scale u) fun i => Z ^ u i) atTop (𝓝 ((t + 0) • _)) :=
    (((tendsto_nat_floor_mul_div_atTop t0).comp tendsto_natCast_atTop_atTop).add (tendsto_const_div_atTop_nhds_zero_nat c)).smul_const _
  simp only [add_zero, ← add_div, div_eq_inv_mul, ← mul_add, mul_smul] at lim
  refine le_antisymm (ge_of_tendsto (lim 1) ?_) (le_of_tendsto (lim (-1)) ?_) <;> filter_upwards [eventually_gt_atTop 0] with m p
  · rw [le_inv_smul_iff_of_pos (by positivity)]
    exact_mod_cast key h (tendsto_self top) m (⌊t * m⌋₊ + 1) (by simpa [mul_comm] using Nat.lt_floor_add_one (t * m))
  rw [inv_smul_le_iff_of_pos (by positivity)]
  have := Nat.floor_le (a := t * m) (by positivity)
  rcases e : ⌊t * m⌋₊ with _ | a
  · exact (smul_nonpos_of_nonpos_of_nonneg (by simp) (NS.cls_nonneg _)).trans (smul_nonneg m.cast_nonneg (NS.cls_nonneg _))
  · simpa using key (tendsto_self top) h a m (by rw [e] at this; push_cast at this; linarith)

theorem le_hull (l : 0 ≤ Λ) : min (NS.cls (V.family.scale u) fun i => Z ^ k i).vol Λ ≤ (V.family.scale u).hull (fun i => Z ^ k i) Λ := by
  classical
  have o := (rational top z h).over
  refine le_of_forall_lt_imp_le_of_dense fun w lt => (le_or_gt w 0).elim (·.trans (hull_nonneg o l)) fun w0 => ?_
  rw [cls_eq top z h, NS.vol_smul, Growth.vol_line z (top.eventually_ge_atTop 1), lt_min_iff] at lt
  have t0 : 0 < t := (ge_of_tendsto' h fun _ => by positivity).lt_of_ne (by rintro rfl; simp at lt; linarith)
  refine Degree.le_of_small (fun ε => (V.family.scale u).hull (fun i => Z ^ k i) Λ + ε * (t ^ d + w)) fun ε e => sub_le_iff_le_add.1 ?_
  refine ge_of_tendsto (x := 𝓝[>] 0) ((tendsto_hullAt o l).comp ((continuous_pi fun _ : ι => continuous_id (X := ℝ)).continuousWithinAt.tendsto_nhdsWithin
    fun _ p _ => p)) (eventually_nhdsWithin_of_forall fun a (a0 : 0 < a) => ?_)
  obtain ⟨δ, d0, mono⟩ := Stable.hullAt_le_hullIn V.family e
  obtain ⟨η, vol, e0, small⟩ := ((hasVolume z (w / t ^ d) (by positivity) ε e).and (Ioo_mem_nhdsGT (show 0 < δ * a / t by positivity))).exists
  rw [volume_eq_vol (.cls _), min_eq_right ((div_le_iff₀' (by positivity)).2 lt.1.le)] at vol
  refine le_trans (le_of_eq (by field_simp; ring)) (le_of_tendsto_of_tendsto ((h.pow d).const_mul (w / t ^ d - ε - ε * (w / t ^ d)))
    (Volume.tendsto_term_hull o (fun _ => a0) l) ?_)
  have big : Tendsto k 𝒩 atTop := tendsto_natCast_atTop_iff.1 (Tendsto.num (tendsto_natCast_atTop_atTop.comp top) t0 h)
  filter_upwards [big.eventually vol, big.eventually_gt_atTop 0, top.eventually_ge_atTop 1, (h.const_mul η).eventually_lt_const ((lt_div_iff₀ t0).1 small),
    ((h.pow d).const_mul (w / t ^ d)).eventually_lt_const (u := Λ) (by rw [div_mul_cancel₀ _ (by positivity)]; exact lt.2)] with i vol k0 u0 thin price
  have x : V.family.Over fun _ => Z ^ k i := z.over.pow _
  obtain ⟨T, κ, pad, eq⟩ := exists_isPad (fun _ : Unit => x) (a := fun _ => a * u i) fun _ => by positivity
  have := (mono (b := fun _ => η * k i) (Λ := w / t ^ d * k i ^ d) x pad (fun _ => ⟨by positivity, by field_simp at thin; linarith⟩) (by positivity)).trans
    (add_le_add_left (hullIn_mono (Λ' := Λ * u i ^ d) (pad.box.even.over.mul x) pad.unit_pos (by positivity)
      ((div_le_iff₀ (by positivity)).1 (by simpa only [div_pow, mul_div_assoc] using price.le))) _)
  rw [(eq ()).2 _ (by positivity)] at this
  replace vol := (le_div_iff₀ (by positivity)).1 (neg_le_sub_iff_le_add'.1 (abs_le.1 vol).1 |> sub_le_iff_le_add'.2)
  simp only [hullAt, Pi.pow_apply, Variety.family_term, Variety.family_unit, one_pow, mul_one, div_one, Varieties.lim_const] at this vol
  simp only [scale_unit, scale_term, Variety.family_term, Variety.family_unit, one_mul, max_eq_left (Nat.one_le_cast.2 u0 : (1 : ℝ) ≤ _), id, div_pow, ← mul_div_assoc _ (_ ^ d)]
  gcongr ?_ / _
  linarith

end Powers

variable (V u) in
structure Exact (X : ℕ → Sys Ω) : Prop where
  rational : (V.family.scale u).Rational X
  mem : NS.cls (V.family.scale u) X ∈ closure {ξ | ∃ (Z : _) (r : ℕ), (V.family.Rational fun _ => Z) ∧ 0 < r ∧
    (V.family.scale u).Covers X (fun i => Z ^ (u i / r)) ∧ ξ = (r : ℝ)⁻¹ • NS.cls (V.family.scale u) fun i => Z ^ u i}

namespace Exact
open Powers

theorem of_mem (x : (V.family.scale u).Rational X)
    (h : NS.cls (V.family.scale u) X ∈ closure {ξ | ∃ Y, Exact V u Y ∧ (V.family.scale u).Covers X Y ∧ ξ = NS.cls _ Y}) : Exact V u X :=
  by
    refine ⟨x, closure_minimal ?_ isClosed_closure h⟩
    rintro _ ⟨Y, y, c, rfl⟩
    refine closure_mono ?_ y.mem
    exact fun _ ⟨Z, r, z, p, c', e⟩ => ⟨Z, r, z, p, c.trans c', e⟩

theorem mul (x : Exact V u X) (y : Exact V u Y) : Exact V u (X * Y) := by
  refine ⟨x.1.mul y.1, NS.cls_mul x.1 y.1 ▸ map_mem_closure₂ continuous_add x.2 y.2 ?_⟩
  rintro _ ⟨Z, r, z, r0, c, rfl⟩ _ ⟨W, s, w, s0, c', rfl⟩
  have key {Z : Sys Ω} (z : V.family.Rational fun _ => Z) (r s) : (V.family.scale u).Covers (fun i => Z ^ (u i / r)) fun i => (Z ^ s) ^ (u i / (r * s)) :=
    covers_of_zero (.of_forall fun i => by rw [← pow_mul, ← Nat.div_div_eq_div_mul]; exact covers (isOver z) (Nat.mul_div_le ..))
  refine ⟨Z ^ s * W ^ r, r * s, (z.pow s).mul (w.pow r), by positivity, ?_, ?_⟩
  · simpa only [mul_pow, mul_comm s] using! (c.trans (key z r s)).mul (c'.trans (key w s r)) y.1.over ((z.pow s).over.pows _)
  rw [show (fun i => (Z ^ s * W ^ r) ^ u i) = (fun i => Z ^ u i) ^ s * (fun i => W ^ u i) ^ r from funext fun i => by simp [mul_pow, pow_right_comm _ (u i)],
    NS.cls_mul ((rational_line z u).pow s) ((rational_line w u).pow r), NS.cls_pow (rational_line z u), NS.cls_pow (rational_line w u)]
  match_scalars <;> field_simp

variable (top : Tendsto u 𝒩 atTop)
include top

theorem pow (z : V.family.Rational fun _ => Z) (h : Tendsto (fun i => (k i / u i : ℝ)) 𝒩 (𝓝 t)) : Exact V u fun i => Z ^ k i := by
  have t0 : 0 ≤ t := ge_of_tendsto' h fun _ => by positivity
  have lim : Tendsto (fun m : ℕ => ((⌈t * m⌉₊ - 1 : ℕ) / m : ℝ)) atTop (𝓝 t) := by
    have c := (tendsto_nat_ceil_mul_div_atTop t0).comp tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (sub_zero t ▸ c.sub (tendsto_const_div_atTop_nhds_zero_nat 1)) c (fun m => ?_) fun m => ?_ <;>
      simp only [Function.comp, ← sub_div] <;> gcongr
    · exact sub_le_iff_le_add.2 (mod_cast le_tsub_add)
    · simp
  refine ⟨Powers.rational top z h, cls_eq top z h ▸ mem_closure_of_tendsto (lim.smul_const _) ((eventually_gt_atTop 0).mono fun m p => ?_)⟩
  refine ⟨Z ^ (⌈t * m⌉₊ - 1), m, z.pow _, p, covers_of_zero ?_, ?_⟩
  · have : ∀ᶠ i in 𝒩, (⌈t * m⌉₊ - 1) * (u i / m) ≤ k i := by
      rcases e : ⌈t * m⌉₊ with _ | a
      · simp
      exact eventually_le top (by simpa [mul_div_assoc] using (tendsto_div top m).const_mul (a : ℝ)) h
        ((mul_inv_lt_iff₀ (by positivity)).2 (Nat.lt_ceil.1 (a.lt_succ_self.trans_eq e.symm)))
    exact this.mono fun i l => pow_mul Z _ _ ▸ covers (isOver z) l
  · simp only [pow_right_comm Z _ (u _)]
    rw [div_eq_inv_mul, mul_smul, ← NS.cls_pow (rational_line z u)]; rfl

theorem hull_eq (x : Exact V u X) (l : 0 ≤ Λ) : (V.family.scale u).hull X Λ = min (NS.cls (V.family.scale u) X).vol Λ := by
  have lo {Λ} (l : 0 ≤ Λ) : min (NS.cls (V.family.scale u) X).vol Λ ≤ (V.family.scale u).hull X Λ := by
    obtain ⟨ξ, h, t⟩ := mem_closure_iff_seq_limit.1 x.2
    choose Z r z _ c e using h
    replace e (m) := (e m).trans (cls_eq top (z m) (tendsto_div top _)).symm
    refine le_of_tendsto' ((NS.tendsto_vol (.of_forall fun m => e m ▸ NS.nef_cls _) t).min tendsto_const_nhds) fun m => e m ▸ ?_
    exact (le_hull top (z m) (tendsto_div top _) l).trans ((c m).hull_le x.1.over ((z m).over.pows _) l)
  refine le_antisymm (le_min ?_ (price_hull_le_parameter₂ x.1.over l)) (lo l)
  have v0 := (NS.nef_cls (𝓕 := V.family.scale u) X).vol_nonneg
  obtain le | le := le_total Λ (NS.cls (V.family.scale u) X).vol
  · exact (price_hull_le_parameter₂ x.1.over l).trans le
  have e := (volume_eq_vol (.cls (𝓕 := V.family.scale u) X)).trans (NS.vol_mk _).symm
  obtain z | p := v0.eq_or_lt
  · exact z ▸ le_of_pow_le_pow_left₀ (Fintype.card_ne_zero (α := ι)) le_rfl (by simpa only [e, ← z, zero_mul, zero_pow Fintype.card_ne_zero] using hull_pow_le x.1 l)
  · simpa only [e, sub_self, mul_zero, sub_nonpos] using hull_sub_le x.1 p le ((price_hull_le_parameter₂ x.1.over v0).antisymm ((min_self _).ge.trans (lo v0)))

end Exact
end RankTwoForms.Hybrid
