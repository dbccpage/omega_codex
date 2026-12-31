import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.Folner
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Statements

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations Lin.Sub Filter Topology

section
variable {L : Lin} [Ranked L] {κ : Type} [Finite κ]

theorem dist_le_natCard (X Y : L.Sub κ) : dist X Y ≤ Nat.card κ := by
  linarith [dist_eq_rk X Y, rk_le_card (X ⊔ Y), rk_nonneg (X ⊓ Y)]
theorem dist_unit_le (X Y : L.Sub Unit) : dist X Y ≤ 1 := by simpa using dist_le_natCard X Y
theorem abs_excess_le_natCard (X Y : L.Sub κ) : |exc X Y| ≤ Nat.card κ := by grw [abs_of_nonneg (exc_nonneg ..), excess_le_rk₂, rk_le_card]
theorem abs_excess_sub_excess_le (X Y X' Y' : L.Sub κ) : |exc X Y - exc X' Y'| ≤ dist X X' + dist Y Y' := by
  have k (X Y X' Y' : L.Sub κ) : exc X Y - exc X' Y' ≤ dist X X' + dist Y Y' := by
    linarith [excess_triangle₄ X X' Y, excess_triangle₄ X' Y' Y, excess_le_dist₂ X X', excess_le_dist₂ Y' Y, dist_comm Y Y']
  exact abs_sub_le_iff.2 ⟨k .., by rw [dist_comm X, dist_comm Y]; apply k⟩
theorem abs_excess_sub_excess_left_le (X X' Y : L.Sub κ) : |exc X Y - exc X' Y| ≤ dist X X' := by simpa using abs_excess_sub_excess_le X Y X' Y

end

variable {K : Lin} [Tensor K] {ι κ J T : Type} [Finite κ] [TopologicalSpace T]

namespace Val
variable (P : Val K) (X Y : K.Sub κ)

theorem rk_red : rk (P.red X) = rk X := by simp
theorem excess_reduction_le₃ : exc (P.red X) (P.red Y) ≤ exc X Y := (RankTwoForms.ValuedField.red.toSpec.excess_spec_le ..).trans_eq (by simp)
theorem dist_red_le : dist (P.red X) (P.red Y) ≤ dist X Y := add_le_add (P.excess_reduction_le₃ ..) (P.excess_reduction_le₃ ..)
@[fun_prop] theorem continuous_red {X : T → K.Sub κ} (h : Continuous X) : Continuous fun t => P.red (X t) := (LipschitzWith.mk_one P.dist_red_le).continuous.comp h

end Val

namespace Coords
variable [Datum] (𝒞 : Coords K) {ε : ℝ}

@[fun_prop] theorem continuous_val (a y s) : Continuous (𝒞.val a y s) := continuous_iff_continuousAt.2 fun u => by
  rw [ContinuousAt, ← map_add_left_nhds_zero, tendsto_map'_iff]
  exact Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ e => (𝒞.continuous a e).mono fun _ h => h y s u

theorem eventually_dist_red (a) (e : 0 < ε) : ∀ᶠ v in 𝓝 0, ∀ (P : Val K) y s u, dist (P.red (𝒞.val a y s (u + v))) (P.red (𝒞.val a y s u)) ≤ ε :=
  (𝒞.continuous a e).mono fun _ h P y s u => (P.dist_red_le ..).trans (h y s u)

def periodGroup (a : 𝒞.A) : AddSubgroup Addr where
  carrier := 𝒞.periods a
  zero_mem' _ _ _ := by rw [add_zero]
  add_mem' h k y s u := by rw [← add_assoc, k, h]
  neg_mem' h y s u := by rw [← h, neg_add_cancel_right]

theorem zero_mem_periods (a) : 0 ∈ 𝒞.periods a := (𝒞.periodGroup a).zero_mem

section
variable (P : Val K) (R : ℝ) (a : 𝒞.A) (y y' y'' : CMPoint) (u u' u'' v v' : Addr)

theorem gap_nonneg : 0 ≤ 𝒞.gap P a y y' u u' := dist_nonneg
theorem gap_le_one : 𝒞.gap P a y y' u u' ≤ 1 := dist_unit_le ..
theorem abs_gap_le : |𝒞.gap P a y y' u u'| ≤ 1 := abs_dist.trans_le (dist_unit_le ..)
@[simp] theorem gap_self : 𝒞.gap P a y y u u = 0 := dist_self _
theorem gap_comm : 𝒞.gap P a y y' u u' = 𝒞.gap P a y' y u' u := dist_comm ..
theorem gap_triangle : 𝒞.gap P a y y'' u u'' ≤ 𝒞.gap P a y y' u u' + 𝒞.gap P a y' y'' u' u'' := dist_triangle ..
theorem gap_le_dist : 𝒞.gap P a y y' u u' ≤ dist (𝒞.val a y 0 u) (𝒞.val a y' 0 u') := P.dist_red_le ..
theorem abs_gap_sub_le : |𝒞.gap P a y y' u u' - 𝒞.gap P a y y' v v'| ≤ 𝒞.gap P a y y u v + 𝒞.gap P a y' y' u' v' := dist_dist_dist_le ..
@[fun_prop] theorem continuous_gap {u u' : T → Addr} (h : Continuous u) (h' : Continuous u') : Continuous fun t => 𝒞.gap P a y y' (u t) (u' t) := by
  unfold gap; fun_prop

theorem meanGap_nonneg : 0 ≤ 𝒞.meanGap P R a y y' u u' := mean_nonneg fun _ => dist_nonneg
theorem abs_meanGap_le : |𝒞.meanGap P R a y y' u u'| ≤ 1 := abs_mean_le fun _ _ => abs_gap_le ..
theorem meanGap_le_one : 𝒞.meanGap P R a y y' u u' ≤ 1 := le_of_abs_le (abs_meanGap_le ..)
@[simp] theorem meanGap_self : 𝒞.meanGap P R a y y u u = 0 := by simp [meanGap]
@[simp] theorem meanGap_zero : 𝒞.meanGap P 0 a y y' u u' = 𝒞.gap P a y y' u u' := by simp [meanGap]
theorem meanGap_comm : 𝒞.meanGap P R a y y' u u' = 𝒞.meanGap P R a y' y u' u := mean_congr fun _ _ => gap_comm ..
theorem meanGap_triangle : 𝒞.meanGap P R a y y'' u u'' ≤ 𝒞.meanGap P R a y y' u u' + 𝒞.meanGap P R a y' y'' u' u'' := mean_le_add fun _ _ => gap_triangle ..
theorem abs_meanGap_sub_le : |𝒞.meanGap P R a y y' u u' - 𝒞.meanGap P R a y y' v v'| ≤ 𝒞.meanGap P R a y y u v + 𝒞.meanGap P R a y' y' u' v' := by
  unfold meanGap
  rw [← mean_sub]
  exact (abs_mean_le_mean ..).trans (mean_le_add fun _ _ => abs_gap_sub_le ..)
@[fun_prop] theorem continuous_meanGap {u u' : T → Addr} (h : Continuous u) (h' : Continuous u') : Continuous fun t => 𝒞.meanGap P R a y y' (u t) (u' t) := by
  unfold meanGap; fun_prop

theorem eventually_gap (e : 0 < ε) : ∀ᶠ v in 𝓝 0, ∀ P y u, 𝒞.gap P a y y (u + v) u ≤ ε := (𝒞.eventually_dist_red a e).mono fun _ h P y u => h P y 0 u
theorem eventually_meanGap (e : 0 < ε) : ∀ᶠ v in 𝓝 0, ∀ P R y u, 𝒞.meanGap P R a y y (u + v) u ≤ ε :=
  (𝒞.eventually_gap a e).mono fun _ h _ _ _ _ => mean_le fun _ _ => by rw [add_right_comm]; apply h

theorem eventually_meanGap_shift (r : ℝ) (e : 0 < ε) : ∀ᶠ R in atTop, ∀ P a y y' u u' v, ‖v‖ ≤ r →
    |𝒞.meanGap P R a y y' (u + re v) (u' + re v) - 𝒞.meanGap P R a y y' u u'| ≤ ε := (eventually_mean_shift 1 r e).mono fun R h P a y y' u u' v l => by
  simpa only [meanGap, add_assoc, add_comm (re v)] using h (fun t => 𝒞.gap P a y y' (u + t) (u' + t)) (by fun_prop) (fun _ => abs_gap_le ..) v l

variable {a v v'}

theorem gap_add_period (h : v ∈ 𝒞.periods a) (h' : v' ∈ 𝒞.periods a) : 𝒞.gap P a y y' (u + v) (u' + v') = 𝒞.gap P a y y' u u' := by
  rw [gap, h, h', gap]
theorem meanGap_add_period (h : v ∈ 𝒞.periods a) (h' : v' ∈ 𝒞.periods a) : 𝒞.meanGap P R a y y' (u + v) (u' + v') = 𝒞.meanGap P R a y y' u u' :=
  mean_congr fun _ _ => by rw [add_right_comm u, add_right_comm u', 𝒞.gap_add_period _ _ _ _ _ h h']

end

variable {𝒞}

@[fun_prop] theorem Letter.continuous_val (l : 𝒞.Letter ι) (y) {u : T → ι → Addr} {v : T → Addr} (a : Continuous u) (b : Continuous v) :
    Continuous fun t => l.val y (u t) (v t) := by unfold Letter.val; fun_prop

namespace Gauge
variable [Finite J] (P : Val K) (Γ : 𝒞.Gauge ι J) (y : ι → CMPoint) {Y Y' : Addr → P.L.Res.Sub (J × Unit)}

theorem result_nonneg (Y u) : 0 ≤ Γ.result P y Y u := mean_nonneg fun _ => mean_nonneg fun _ => exc_nonneg ..
theorem abs_result_le (Y u) : |Γ.result P y Y u| ≤ Nat.card J := abs_mean_le fun _ _ => abs_mean_le fun _ _ => (abs_excess_le_natCard ..).trans (by simp)
@[fun_prop] theorem continuous_result {u : T → ι → Addr} (h : Continuous Y) (a : Continuous u) : Continuous fun t => Γ.result P y Y (u t) := by
  unfold result; fun_prop

theorem abs_result_sub_le {u u' : ι → Addr} {δ : ℝ} (h : Continuous Y) (h' : Continuous Y')
    (a : ∀ j t v, dist (P.red ((Γ.letter j).val y (u · + re t) (re v))) (P.red ((Γ.letter j).val y (u' · + re t) (re v))) ≤ ε)
    (b : ∀ v, dist (Y (re v)) (Y' (re v)) ≤ δ) : |Γ.result P y Y u - Γ.result P y Y' u'| ≤ Nat.card J * ε + δ := by
  have := Fintype.ofFinite J
  refine abs_mean_sub_le fun t _ => abs_mean_sub_le fun v _ => ?_
  grw [abs_excess_sub_excess_le, b, dist_pi, Finset.sum_le_sum fun j _ => a j t v]; simp

end Gauge
end Coords
end SteinbergRankThree.Separation
