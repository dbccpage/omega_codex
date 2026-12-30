import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Reduction

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window log_prime_pos)
open Rules (IsOpenProfile mass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {h ξ a κ τ r : ℝ} {U V : Set Z} {ω : PrimePlace L}
  {X : L.Sub Unit}

structure IsRegion (ξ : ℝ) (U : Set Z) : Prop where
  isOpen : IsOpen U
  subset : U ⊆ Z.pos ⁻¹' Icc ξ (ξ + 0.6)

namespace IsRegion
variable (u : IsRegion ξ U)
include u
theorem union (v : IsRegion ξ V) : IsRegion ξ (U ∪ V) := ⟨u.1.union v.1, union_subset u.2 v.2⟩
theorem finite : volume U ≠ ⊤ := measure_ne_top_of_subset u.2 (by simp [Z.volume_preimage_pos])
theorem profile (p : 0 ≤ h) : IsOpenProfile (constIndicatorProfile h U) := Local.isOpenProfile_constIndicatorProfile_Icc p u.1 u.2
theorem mass_eq : mass (constIndicatorProfile h U) = volume.real U * h := integral_indicator_const _ u.1.measurableSet
end IsRegion

theorem nearly_apart (u : MeasurableSet U) (v : MeasurableSet V) (f : volume U ≠ ⊤) (p : 0 < volume.real V) (q : 0 < κ) (l : volume.real U ≤ κ ^ 2) :
    Nearly (onBand Z ξ) κ fun z => volume.real (U ∩ (· * z⁻¹) ⁻¹' V) ≤ κ * volume.real V := by
  have m : MeasurableSet {x : Z × Z | x.2 ∈ U ∧ x.2 * x.1⁻¹ ∈ V} := (measurable_snd u).inter (v.preimage (by fun_prop))
  have e : ∫⁻ z, volume (U ∩ (· * z⁻¹) ⁻¹' V) = volume V * volume U := by
    refine ((Measure.prod_apply m).symm.trans (Measure.prod_apply_symm m)).trans (.trans (lintegral_congr fun x => ?_) (lintegral_indicator_const u _))
    by_cases k : x ∈ U <;> simp [k]
    simpa [div_eq_mul_inv, preimage] using (Measure.measurePreserving_div_left volume x).measure_preimage v.nullMeasurableSet
  have g : Measurable fun z : Z => volume (U ∩ (· * z⁻¹) ⁻¹' V) := measurable_measure_prodMk_left m
  have i := integrable_toReal_of_lintegral_ne_top g.aemeasurable (e ▸ ENNReal.mul_ne_top (ENNReal.toReal_pos_iff.1 p).2.ne f)
  refine .of_integral i.restrict (.of_forall (by simp)) (by positivity) ((setIntegral_le_integral i (.of_forall (by simp))).trans ?_)
  rw [integral_toReal g.aemeasurable (.of_forall fun _ => measure_lt_top_of_subset inter_subset_left f), e, ENNReal.toReal_mul]
  change volume.real V * volume.real U ≤ _
  grw [l]; linarith

namespace Stage
variable {A : Stage D Z}

theorem At.red_union (o : A.At ω) (u : IsRegion ξ U) (v : IsRegion ξ V) (p : 0 < h) (q : 0 < a) (m : volume.real (U ∪ V) * h < A.w) :
    redAt ω.2 a (A.C.K A.w (constIndicatorProfile h (U ∪ V))) = redAt ω.2 a (A.C.K A.w (constIndicatorProfile h U)) ⊓ redAt ω.2 a (A.C.K A.w (constIndicatorProfile h V)) := by
  have w := u.union v; have pw := A.w_pos
  rw [← w.mass_eq] at m
  have lu : constIndicatorProfile h U ≤ constIndicatorProfile h (U ∪ V) := indicator_le_indicator_of_subset subset_union_left fun _ => p.le
  have lv : constIndicatorProfile h V ≤ constIndicatorProfile h (U ∪ V) := indicator_le_indicator_of_subset subset_union_right fun _ => p.le
  have fits {φ} (k : IsOpenProfile φ) (l : φ ≤ constIndicatorProfile h (U ∪ V)) := (Rules.mass_mono k.profile (w.profile p.le).profile l).trans_lt m
  have anti {φ ψ} (j : IsOpenProfile φ) (k : IsOpenProfile ψ) (l : φ ≤ ψ) (l' : ψ ≤ constIndicatorProfile h (U ∪ V)) := (redAt ω.2 a).mono (A.C.K_anti j k (fits k l') l)
  refine eq_of_le_of_rk_le (le_inf (anti (u.profile p.le) (w.profile p.le) lu le_rfl) (anti (v.profile p.le) (w.profile p.le) lv le_rfl))
    (le_of_forall_pos_le_add fun e n => ?_)
  obtain ⟨φ, k, l, -⟩ := (u.profile p.le).exists_within (mul_pos n pw)
  have s : tsupport φ ⊆ U := fun z j => mem_of_indicator_ne_zero ((k.profile.nonneg z).trans_lt (k.3 z j)).ne'
  have v' : IsRegion ξ (V \ tsupport φ) := ⟨v.1.sdiff (isClosed_tsupport φ), sdiff_subset.trans v.2⟩
  have l₁ := k.le (u.profile p.le)
  have l₂ : constIndicatorProfile h (V \ tsupport φ) ≤ constIndicatorProfile h V := indicator_le_indicator_of_subset sdiff_subset fun _ => p.le
  have top := o.regular.sup_eq_top q <| o.sharp.apart k.isOpen (v'.profile p.le) (fits (k.isOpen.sup (v'.profile p.le)) (sup_le (l₁.trans lu) (l₂.trans lv)))
    fun i z j => indicator_of_notMem (fun c => by
      replace j := subset_tsupport φ j.ne'
      obtain rfl | i0 := eq_or_ne i 0
      · exact c.2 (by simpa)
      have x := u.2 (s j); have y := v.2 c.1
      have : log 2 ≤ log ω.1 := log_le_log two_pos (mod_cast ω.1.2.two_le)
      simp [A.C.pos_frob] at x y
      obtain d | d := le_abs.1 (mod_cast Int.one_le_abs i0 : 1 ≤ |(i : ℝ)|) <;> nlinarith [log_two_gt_d9]) _
  have r := rk_sup_add_inf (redAt ω.2 a (A.C.K A.w (constIndicatorProfile h U))) (redAt ω.2 a (A.C.K A.w (constIndicatorProfile h V)))
  have t := excess_sup_sup (redAt ω.2 a (A.C.K A.w φ)) (redAt ω.2 a (A.C.K A.w (constIndicatorProfile h (V \ tsupport φ)))) (redAt ω.2 a (A.C.K A.w (constIndicatorProfile h U)))
    (redAt ω.2 a (A.C.K A.w (constIndicatorProfile h V)))
  rw [top, excess_of_ge₂ le_top, excess_of_ge₂ (anti k.isOpen (u.profile p.le) l₁ lu), excess_of_ge₂ (anti (v'.profile p.le) (v.profile p.le) l₂ lv)] at t
  have : rk (A.C.K A.w φ) + rk (A.C.K A.w (constIndicatorProfile h (V \ tsupport φ))) ≤ rk (A.C.K A.w (constIndicatorProfile h (U ∪ V))) + e + 1 := by
    have : volume.real (U ∪ V) ≤ volume.real U + volume.real (V \ tsupport φ) :=
      (measureReal_mono (by clear * - s; grind) (u.union v').finite).trans (measureReal_union_le ..)
    rw [A.C.rk_K k.isOpen (fits k.isOpen (l₁.trans lu)), A.C.rk_K (v'.profile p.le) (fits (v'.profile p.le) (l₂.trans lv)), A.C.rk_K (w.profile p.le) m,
      w.mass_eq, v'.mass_eq]
    rw [u.mass_eq] at l; grw [this]; field_simp; linarith
  simp at r t ⊢; linarith

theorem Level.fills_half (l : A.Level τ r X) (o : A.At ω) (p : 0 < h) (hR : h ≤ A.R) (q : 0 < a) (e : A.ε ≤ κ) (wide : 6 * A.b ≤ κ * A.w)
    (thick : A.w ≤ κ ^ 2 * h) (ξ ξ') :
    Nearly (onBand Z ξ') κ fun z => Z.pos z ∈ Icc ξ (ξ + 1 / 2) → r - 3 * κ ≤ share (redAt ω.2 a (A.K h z)) (redAt ω.2 a X) := by
  have pw := A.w_pos; have pκ := A.ε_pos.trans_le e; have pm := A.mass_pos.trans_le A.mass_inner_le
  let O := {z | 0 < A.inner z}
  have region {z} (m : Z.pos z ∈ Icc ξ (ξ + 1 / 2)) : IsRegion (ξ - A.t) ((· * z⁻¹) ⁻¹' O) :=
    ⟨(A.open_inner.lsc.isOpen_preimage 0).preimage (by fun_prop), fun x k => by
      have := A.pos_mem (lt_of_lt_of_le k (A.inner_le _)); simp at this; constructor <;> linarith [m.1, m.2, A.ι_small]⟩
  have le (z) : constIndicatorProfile h ((· * z⁻¹) ⁻¹' O) ≤ Z.shift z (h • A.outer) :=
    indicator_le' (fun x k => by change _ ≤ h * _; rw [A.outer_eq k, mul_one]) fun x _ => (A.isOpen_outer p.le z).nonneg x
  have vol (z : Z) : volume.real ((· * z⁻¹) ⁻¹' O) = volume.real O := by simp [Measure.real]
  have k := region (z := Z.real ξ) (by simp)
  have upper := Rules.mass_mono (k.profile p.le).profile (A.isOpen_outer p.le _).profile (le _)
  have lower := Rules.mass_mono (A.isOpen_inner p.le (Z.real ξ)).profile (k.profile p.le).profile <|
    le_indicator (fun _ _ => mul_le_of_le_one_right p.le ((A.inner_le _).trans (A.outer_le _))) fun _ n => mul_nonpos_of_nonneg_of_nonpos p.le (not_lt.1 n)
  rw [k.mass_eq, vol, Rules.mass_shift, Rules.mass_smul, mul_comm h, mul_le_mul_iff_left₀ p] at upper lower
  by_contra bad
  have find {U} (u : IsRegion (ξ - A.t) U) (m : volume.real U * h ≤ A.w) : ∃ z, Z.pos z ∈ Icc ξ (ξ + 1 / 2) ∧
      volume.real (U ∩ (· * z⁻¹) ⁻¹' O) ≤ κ * volume.real O ∧ share (redAt ω.2 a (A.K h z)) (redAt ω.2 a X) < r - 3 * κ := by
    by_contra! n
    exact bad ((nearly_apart u.1.measurableSet (A.open_inner.lsc.isOpen_preimage 0).measurableSet u.finite (A.mass_pos.trans_le lower) pκ
      (le_of_mul_le_mul_right (m.trans thick) p)).imp fun z a b => n z b a)
  have empty : IsRegion (ξ - A.t) (∅ : Set Z) := ⟨by simp, by simp⟩
  have pack (n : ℕ) (m : n * (h * mass A.outer) < A.w) : ∃ U, IsRegion (ξ - A.t) U ∧ n * (1 - 2 * κ) * mass A.outer ≤ volume.real U ∧
      volume.real U ≤ n * mass A.outer ∧ exc (redAt ω.2 a X) (redAt ω.2 a (A.C.K A.w (constIndicatorProfile h U))) ≤ n * ((r - 3 * κ) * (h * A.μ)) := by
    induction n with
    | zero => exact ⟨∅, empty, by simp, by simp, by simp [show constIndicatorProfile h (∅ : Set Z) = 0 from indicator_empty _, A.C.K_zero (w := A.w) (mod_cast pw), exc]⟩
    | succ n ih =>
      push_cast at m ⊢
      obtain ⟨U, u, x, y, t⟩ := ih (by linarith [mul_pos p pm])
      obtain ⟨z, i, j, s⟩ := find u (by grw [y]; linarith [mul_pos p pm])
      have v := region i
      have y' : volume.real (U ∪ (· * z⁻¹) ⁻¹' O) ≤ (n + 1) * mass A.outer := by grw [measureReal_union_le, vol]; linarith
      refine ⟨_, u.union v, ?_, y', ?_⟩
      · have := measureReal_union_add_inter v.1.measurableSet u.finite v.finite
        grw [upper] at j
        linarith [vol z, A.mass_le, mul_le_mul e A.mass_inner_le A.mass_pos.le pκ.le]
      · rw [share, Spec.rk_eq, A.rk_K p.le hR, sub_sub_cancel, div_lt_iff₀ (mul_pos p A.μ_pos)] at s
        grw [o.red_union u v p q (by grw [y']; linarith), excess_inf_le₂]
        grw [show A.K h z ≤ _ from A.C.K_anti (v.profile p.le) (A.isOpen_outer p.le z) (A.fits hR z) (le z)] at s; linarith
  obtain ⟨n, n₁, n₂⟩ : ∃ n : ℕ, n * (h * mass A.outer) < A.w ∧ A.w - 1 ≤ n * (h * mass A.outer) := by
    obtain ⟨n, k⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (div_pos pw (mul_pos p pm)))
    rw [Nat.ceil_eq_iff (by simp), lt_div_iff₀ (by positivity), div_le_iff₀ (by positivity)] at k
    exact ⟨n, k.1, by push_cast at k; linarith [A.mul_outer_le_one hR]⟩
  obtain ⟨U, u, x, y, t⟩ := pack n n₁
  obtain ⟨z, -, -, s⟩ := find empty (by simp)
  replace s := (share_nonneg ..).trans s.le
  have c := rk_le_rk_add_excess (redAt ω.2 a X) (redAt ω.2 a (A.C.K A.w (constIndicatorProfile h U)))
  grw [Spec.rk_eq, Spec.rk_eq, t, A.C.rk_K (u.profile p.le) (by grw [u.mass_eq, y]; linarith), u.mass_eq, ← x] at c
  have d := l.le_rk.trans (mul_le_mul_of_nonneg_left c pw.le) |>.trans_eq (c := A.w - n * (h * mass A.outer) * (1 - r + κ)) (by unfold μ; field_simp; ring)
  nlinarith [l.mem.2, A.one_le_b, A.small]

theorem Level.fills (l : A.Level τ r X) (o : A.At ω) (p : 0 < h) (hR : h ≤ A.R) (q : 0 < a) (e : A.ε ≤ κ) (wide : 6 * A.b ≤ κ * A.w)
    (thick : A.w ≤ κ ^ 2 * h) (ξ) : Nearly (onBand Z ξ) (2 * κ) fun z => r - 3 * κ ≤ share (redAt ω.2 a (A.K h z)) (redAt ω.2 a X) :=
  have k := l.fills_half o p hR q e wide thick
  ((k ξ ξ).and (k (ξ + 1 / 2) ξ)).mono_ae (two_mul κ).ge <| ae_restrict_of_forall_mem (band_measurableSet Z ξ) fun z m k =>
    (le_total (Z.pos z) (ξ + 1 / 2)).elim (fun j => k.1 ⟨m.1, j⟩) fun j => k.2 ⟨j, by linarith [m.2]⟩

end GaussianFoundations.SlidingFunctions.Cells.Stage
