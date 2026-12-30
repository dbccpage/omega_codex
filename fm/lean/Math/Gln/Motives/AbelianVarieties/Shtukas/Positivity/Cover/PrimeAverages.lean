import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Means.CoverAveragesOneIndex
import Gln.Motives.AbelianVarieties.Shtukas.Galois.PrimeIntervalSum
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Positive.Cover.Limit
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Set

def mass (T : Finset ℕ) : ℝ := ∑ q ∈ T, Real.log q / q

theorem mass_mono {T T' : Finset ℕ} (h : T ⊆ T') : mass T ≤ mass T' :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

theorem tendsto_mass_inter {α : Type} {l : Filter α} {x ν : α → ℝ} (hx : Tendsto x l atTop) (h1 : ∀ i, 1 ≤ ν i)
    (hν : Tendsto ν l (𝓝 1)) :
    Tendsto (fun i => mass (Galois.window ∅ (x i) ∩ Galois.window ∅ (ν i * x i))) l (𝓝 (1 / 2)) := by
  obtain ⟨c, -, h⟩ := sum_pWeight
  have lν : Tendsto (fun i => Real.log (ν i)) l (𝓝 0) := by simpa using hν.log one_ne_zero
  have la := lν.add_atTop (Real.tendsto_log_atTop.comp hx)
  have e := ((Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp la).atBot_div_const
    (show (0 : ℝ) < 5 by simp))).const_mul c).add lν
  rw [mul_zero, add_zero] at e
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ e)
  filter_upwards [hx.eventually_gt_atTop 0, la.eventually_ge_atTop 0, lν.eventually_le_const one_half_pos] with i x0 a0 small
  have ν0 : 0 < ν i := one_pos.trans_le (h1 i)
  have l0 := Real.log_nonneg (h1 i)
  set T := Galois.window ∅ (x i) ∩ Galois.window ∅ (ν i * x i)
  let s : Finset Nat.Primes := T.subtype Nat.Prime
  have mem (q : Nat.Primes) : q ∈ s ↔ Real.log (ν i) + Real.log (x i) ≤ Real.log q.val ∧ Real.log q.val ≤ 1 / 2 + Real.log (x i) := by
    have q0 : (0 : ℝ) < q.val := Nat.cast_pos.2 q.2.pos
    have w {y : ℝ} (p : 0 < y) : q.val ∈ Galois.window ∅ y ↔ Real.log y ≤ Real.log q.val ∧ Real.log q.val ≤ 1 / 2 + Real.log y := by
      rw [Real.log_le_log_iff p q0, Real.log_le_iff_le_exp q0, Real.exp_add, Real.exp_log p, Galois.mem_window]
      simp [q.2]
    refine Finset.mem_subtype.trans ?_
    rw [Finset.mem_inter, w x0, w (mul_pos ν0 x0), Real.log_mul ν0.ne' x0.ne']
    grind
  have sum : ∑ q ∈ s, AbelianMotives.pWeight q = mass T :=
    Finset.sum_subtype_of_mem (fun q : ℕ => Real.log q / q) fun q m => (Galois.mem_window.1 (Finset.mem_inter.1 m).1).1
  have k := h _ (1 / 2 + Real.log (x i)) s ∅ a0 (by dsimp; linarith) (by dsimp; linarith) (fun q => (mem q).1)
    fun q _ a b => (mem q).2 ⟨a.le, b.le⟩
  simp only [sum, Function.comp_apply, Finset.sum_empty, zero_mul, Real.norm_eq_abs, abs_le] at k ⊢
  constructor <;> linarith

theorem tendsto_mass : Tendsto (fun x => mass (Galois.window ∅ x)) atTop (𝓝 (1 / 2)) := by
  simpa using tendsto_mass_inter (ν := fun _ => 1) tendsto_id (fun _ => le_rfl) tendsto_const_nhds

variable {W : HeightedPlaceSystem} (X : Colours W) {Ω : Type}

def density (T : Finset ℕ) (q : ℕ) : ℝ := if q ∈ T then Real.log q / q else 0

def avgOn (T : Finset ℕ) (s : ℝ) (D : W.Place → W.Flag Ω) : W.Flag Ω := @HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul s⁻¹ <| X.hn fun ω =>
  if W.char ω ∈ T then ((s * (Real.log (W.char ω) / W.char ω) : ℝ) • D ω) else 0

structure Usable (T : Finset ℕ) : Prop where
  means : X.Means
  large : ∀ q ∈ T, q.Prime ∧ X.q₀ ≤ q
  pos : 0 < mass T
  le : mass T ≤ 1

variable {X}

theorem usable_window (m : X.Means) : ∀ᶠ x in atTop, Usable X (Galois.window ∅ x) := by
  filter_upwards [eventually_ge_atTop (X.q₀ : ℝ), tendsto_mass.eventually_const_lt one_half_pos,
    tendsto_mass.eventually_le_const one_half_lt_one] with x a b c
  exact ⟨m, fun q h => ⟨(Galois.mem_window.1 h).1, Nat.cast_le.1 (a.trans (Galois.mem_window.1 h).2.2.1)⟩, b, c⟩

namespace Usable
variable {T T' : Finset ℕ} (u : Usable X T) {s s' B : ℝ} {D D' : W.Place → W.Flag Ω}
include u

theorem step (f : ℕ → ℝ) : X.Step fun ω => density T (W.char ω) * f (W.char ω) :=
  (Colours.Visible.char fun q => density T q * f q).step T u.large fun ω h => by simp [density, h]

theorem integral (f : ℕ → ℝ) : ∫ ω, density T (W.char ω) * f (W.char ω) = ∑ q ∈ T, Real.log q / q * f q := by
  have i := (u.step f).integrable
  have e (q) : ∫ ω, density T (W.char ω) * f (W.char ω) ∂W.above q = ∫ _, density T q * f q ∂W.above q :=
    integral_congr_ae ((W.ae_above q).mono fun ω h => by simp only [h])
  rw [W.volume_eq_sum_above] at i ⊢
  rw [integral_sum_measure i, tsum_eq_sum (s := T) fun q h => by rw [e]; simp [density, h]]
  refine Finset.sum_congr rfl fun q h => ?_
  have := W.isProbability_above (.inr (u.large q h).1)
  rw [e]; simp [density, h]

def wt : ColourProbabilityWeights X where
  means := u.means
  d ω := density T (W.char ω) * (mass T)⁻¹
  nonneg _ := by have := u.pos; unfold density; split_ifs <;> positivity
  simple := u.step fun _ => _
  total := (u.integral fun _ => _).trans (by rw [← Finset.sum_mul]; exact mul_inv_cancel₀ u.pos.ne')

theorem mem {ω : W.Place} (h : u.wt.d ω ≠ 0) : W.char ω ∈ T := by
  contrapose! h; simp [wt, density, h]

theorem eq (hs : 0 < s) (D : W.Place → W.Flag Ω) : avgOn X T s D = ((mass T : ℝ) • u.wt.avg (mass T * s) D) := by
  have p := u.pos
  rw [ColourProbabilityWeights.avg, GaussianFoundations.Flag.smul_smul _ p.le (by positivity), avgOn]
  congr 1
  · field_simp
  · congr 1; funext ω
    simp only [wt, density]
    split_ifs
    · congr 1; field_simp
    · simp

variable [Finite Ω] [Nonempty Ω]

theorem dist_le (hs : 0 < s) (v : X.Visible D) (v' : X.Visible D') (h : ∀ ω, W.char ω ∈ T → dist (D ω) (D' ω) ≤ B) :
    dist (avgOn X T s D) (avgOn X T s D') ≤ B := by
  rw [u.eq hs, u.eq hs, dist_dil u.pos.le]
  exact (mul_le_of_le_one_left dist_nonneg u.le).trans (Means.dist_avg_le (mul_pos u.pos hs) v v' fun ω n => h ω (u.mem n))

theorem dist_scale (hs : 0 < s) (hs' : 0 < s') (v : X.Visible D) (h : ∀ ω, ‖D ω‖ ≤ B) :
    dist (avgOn X T s' D) (avgOn X T s D) ≤ 2 * B * |Real.log (s' / s)| := by
  rw [dist_comm, u.eq hs, u.eq hs', dist_dil u.pos.le, ← mul_div_mul_left s' s u.pos.ne']
  exact (mul_le_of_le_one_left dist_nonneg u.le).trans
    (Means.dist_avg_scale (mul_pos u.pos hs) (mul_pos u.pos hs') v fun ω _ => h ω)

theorem dist_subset (hs : 0 < s) (v : X.Visible D) (h : ∀ ω, ‖D ω‖ ≤ B) (le : T' ⊆ T) :
    dist (avgOn X T s D) (avgOn X T' s D) ≤ B * √(mass T - mass T') := by
  have B0 : 0 ≤ B := (GaussianFoundations.Flag.norm_nonneg _).trans (h (Classical.arbitrary _))
  have d0 := sub_nonneg.2 (mass_mono le)
  have p := u.pos
  have e : avgOn X T' s D = avgOn X T s fun ω => if W.char ω ∈ T' then D ω else 0 := by
    unfold avgOn; congr 2; funext ω
    by_cases m : W.char ω ∈ T'
    · simp [m, le m]
    · simp [m]
  have v' : X.Visible fun ω => if W.char ω ∈ T' then D ω else 0 :=
    (Colours.Visible.char id).comp₂ v fun q y => if q ∈ T' then y else 0
  let f (q : ℕ) := if q ∈ T' then 0 else B ^ 2
  have k := (Means.dist_avg_sq (w := u.wt) (mul_pos p hs) v v').trans <|
    integral_mono_of_nonneg (g := fun ω => f (W.char ω)) (.of_forall fun _ => sq_nonneg _)
      (Means.integrable_marks (Colours.Visible.char f)) (.of_forall fun ω => by
        simp only [f]; split_ifs
        exacts [by simp, pow_le_pow_left₀ dist_nonneg ((FiniteCoverTheory.Flags.dist_origin _).trans_le (h ω)) 2])
  have i : ∫ ω, f (W.char ω) ∂u.wt.law = (mass T - mass T') * ((mass T)⁻¹ * B ^ 2) := by
    rw [ColourProbabilityWeights.integral_law]
    simp only [wt, mul_assoc]
    rw [u.integral fun q => (mass T)⁻¹ * f q, ← Finset.sum_sdiff le, Finset.sum_eq_zero (s := T') fun q m => by simp [f, m],
      show mass T - mass T' = _ from (Finset.sum_sdiff_eq_sub le).symm, Finset.sum_mul, add_zero]
    exact Finset.sum_congr rfl fun q m => by simp [f, (Finset.mem_sdiff.1 m).2]
  rw [← sq_le_sq₀ dist_nonneg (by positivity), e, u.eq hs, u.eq hs, dist_dil p.le, mul_pow, mul_pow, Real.sq_sqrt d0]
  grw [k, i]
  exact le_trans (le_of_eq (by field_simp)) (mul_le_of_le_one_left (by positivity) u.le)

theorem affine (hs : 0 < s) (v : X.Visible D) {t : ℝ} (ht : 0 < t) (c : ℝ) :
    avgOn X T s (fun ω => GaussianFoundations.Flag.shift ((t : ℝ) • D ω) c) = GaussianFoundations.Flag.shift ((t : ℝ) • avgOn X T (t * s) D) (mass T * c) := by
  rw [u.eq hs, u.eq (mul_pos ht hs), Means.avg_shift (w := u.wt) (mul_pos u.pos hs) (v.comp (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul t)) (.const c),
    Means.avg_dil _ (mul_pos u.pos hs) ht, GaussianFoundations.Flag.smul_shift _ u.pos.le, dil_comm, mul_left_comm]
  simp

theorem inCap (hs : 0 < s) (v : X.Visible D) (h : ∀ ω, (D ω ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0))) : avgOn X T s D ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0) := by
  rw [u.eq hs]
  exact FiniteCoverTheory.Flags.InCap.mono (FiniteCoverTheory.Flags.InCap.dil (Means.inCap_avg (w := u.wt) (mul_pos u.pos hs) v fun ω _ => h ω) u.pos.le) (by linarith [u.le]) (by simp)

end Usable

def placed (C : ℝ → X.Γ → W.Flag Ω) (x : ℝ) (a : X.Γ × X.Γ) (ω : W.Place) : W.Flag Ω := C (W.char ω / x) (a.1 * X.lab ω * a.2)

theorem visible_placed {C : ℝ → X.Γ → W.Flag Ω} {N : Subgroup GalQ} (h : ∀ u, X.Simple N (C u)) (x a) :
    X.Visible (placed C x a) := ⟨N, _, fun q : ℕ => (h (q / x)).translate a.1 a.2, fun _ => rfl⟩

def twisted (C : ℝ → X.Γ → W.Flag Ω) (x s : ℝ) (a : X.Γ × X.Γ) : W.Flag Ω := avgOn X (Galois.window ∅ x) s (placed C x a)

theorem graph_eq (C : ℝ → X.Γ → W.Flag Ω) (x s ν γ) : X.graph x s C ν γ = twisted C (ν * x) (ν * s) (1, γ⁻¹) := by
  simp only [Colours.graph, Colours.mean, twisted, avgOn, placed, one_mul]

theorem horizontal_eq (C : ℝ → X.Γ → W.Flag Ω) (x s γ) : X.horizontal x s C γ = twisted C x s (γ, γ⁻¹) := rfl

end ShtukaTheory.Positive.Cover.Limit
