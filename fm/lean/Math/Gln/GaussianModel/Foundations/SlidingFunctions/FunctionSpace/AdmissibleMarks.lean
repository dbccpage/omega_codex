import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Constructions
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Styles
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Weights
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} {A : Style M Z} {N n k : ℕ} {H : Subgroup GalQ} {B : ℝ}

namespace Style

def Alike (A : Style M Z) (η : ℝ) (ζ' ζ : Z) : Prop :=
  A.strength ζ' = A.strength ζ ∧ (A.strength ζ ≠ 0 → A.type ζ' = A.type ζ ∧ ∀ x, dist (A.shift ζ' x) (A.shift ζ x) ≤ η)

def Plain (A : Style M Z) (γ : Z → GalQ) (H : Subgroup GalQ) (J : Finset ℝ) (ρ : ℝ) : Prop :=
  ∀ ζ u, γ u ∈ H → (∀ a ∈ J, |Z.pos u| < |Z.pos ζ - a|) → A.Alike (ρ * |Z.pos u|) (ζ * u) ζ

theorem Fits.integral_le (h : A.Fits B k) : ∫ ζ, A.strength ζ ≤ B ^ 2 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {ζ | A.strength ζ ≠ 0}) (by simp), sq]
  refine (le_norm_self _).trans ((norm_setIntegral_le_of_norm_le_const (h.volume_le.trans_lt ENNReal.ofReal_lt_top)
    fun ζ _ => (norm_of_nonneg (A.nonneg ζ)).trans_le (h.le ζ)).trans ?_)
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal h.nonneg h.volume_le) h.nonneg

theorem steady (p : 0 < N) (l : N + M.slack ≤ n) (lev : H ≤ M.level n) (f : A.Fits B k) {U E : Set Z} {v η : ℝ} (hv : 0 ≤ v) (hη : 0 ≤ η)
    (m : MeasurableSet E) (vol : volume E ≤ .ofReal v) (h : ∀ ζ ∉ E, ∀ u ∈ U, T.galois u ∈ H → A.Alike η (ζ * u) ζ) :
    T.Steady U H (v * (2 * B) + B ^ 2 * (c.C * (ℓ ^ N * η) ^ (3⁻¹ : ℝ))) (A.marks c N n T.galois) := by
  have := f.nonneg; have := c.C_pos
  have i : Integrable (E.indicator fun _ => 2 * B) := (integrableOn_const (vol.trans_lt ENNReal.ofReal_lt_top).ne).integrable_indicator m
  have j := A.narrow.confined.integrable_volume.mul_const (c.C * (ℓ ^ N * η) ^ (3⁻¹ : ℝ))
  refine ⟨_, i.add j, ?_, fun ζ u hu g => ?_⟩
  · rw [integral_add' i j, integral_indicator_const _ m, integral_mul_const, smul_eq_mul]
    gcongr; exacts [ENNReal.toReal_le_of_le_ofReal hv vol, f.integral_le]
  have := A.nonneg ζ
  by_cases e : ζ ∈ E
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    grw [indicator_of_mem e, d2_triangle _ 0, d2_comm 0, d2_zero, d2_zero, norm_marks_le, norm_marks_le, f.le, f.le, two_mul]
  · obtain ⟨a, b⟩ := h ζ e u hu g
    rw [Pi.add_apply, indicator_of_notMem e, zero_add, marks, marks, a, d2_smul _ _ this]
    by_cases z : A.strength ζ = 0
    · simp [z]
    rw [(b z).1, map_mul, c.mark_congr (M.residue_form_mul (lev g) ..)]
    gcongr; exact c.d2_mark_le (M.ample p l ..) (A.finitary_shift _) (A.finitary_shift _) (b z).2

theorem Plain.steady {J ρ r} (h : A.Plain T.galois H J ρ) (p : 0 < N) (l : N + M.slack ≤ n) (lev : H ≤ M.level n) (f : A.Fits B k)
    (hρ : 0 ≤ ρ) (hr : 0 ≤ r) :
    T.Steady {u | |Z.pos u| ≤ r} H (J.card * (2 * r) * (2 * B) + B ^ 2 * (c.C * (ℓ ^ N * (ρ * r)) ^ (3⁻¹ : ℝ))) (A.marks c N n T.galois) := by
  have m : MeasurableSet (⋃ a ∈ J, Metric.closedBall a r) := J.measurableSet_biUnion fun _ _ => measurableSet_closedBall
  refine A.steady T c p l lev f (by positivity) (by positivity) (Z.measurable_pos m) ?_ fun ζ e u (hu : _ ≤ r) g => ?_
  · grw [Z.volume_preimage_pos m, measure_biUnion_finset_le]; simp
  · refine (h ζ u g fun a m => hu.trans_lt (lt_of_not_ge fun l => e (mem_biUnion m l))).imp_right fun k z => (k z).imp_right fun k x => ?_
    grw [k x, hu]

theorem eventually_fine (M : Coefs ℓ) (B : ℝ) : ∀ᶠ j : ℕ in atTop, ∀ {N n k H J ρ} {A : Style M Z}, 0 < N → N + M.slack ≤ n → Tame j H →
    H ≤ M.level n → A.Fits B k → (∀ ζ, A.strength ζ ≠ 0 → |Z.pos ζ| ≤ log j) → A.Plain T.galois H J ρ → J.card ≤ j → 0 ≤ ρ →
      ℓ ^ N * ρ ≤ exp (j / 2) → T.Fine j H (A.marks c N n T.galois) := by
  have t := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_cast_ge (B ^ 4 * gauss4), t.eventually_ge_atTop 12, t.eventually_ge_atTop (8 * B + B ^ 2 * c.C)]
    with j a (b : _ ≤ √j) (d : _ ≤ √j) N n k H J ρ A p l tame lev f s h card hρ rate
  have m := A.isMarking c p l (map_continuous T.galois) f.le s
  refine ⟨{ m with moment := fun ζ => le_trans (m.moment ζ) (ENNReal.ofReal_le_ofReal a) }, tame, (h.steady T c p l lev f hρ (exp_pos _).le).imp fun e h => ⟨h.1, h.2.1.trans ?_, h.2.2⟩⟩
  have := f.nonneg; have := c.C_pos; have := j.cast_nonneg (α := ℝ)
  have u : (ℓ ^ N * (ρ * exp (-j))) ^ (3⁻¹ : ℝ) ≤ exp (-j / 6) := by
    grw [← mul_assoc, rate, ← exp_add, ← exp_mul]; gcongr; linarith
  have v : J.card * (2 * exp (-j)) ≤ 4 * exp (-j / 6) := by
    grw [card, show -j / 6 ≥ j / 2 + -(j : ℝ) by linarith, exp_add]
    nlinarith [exp_pos (-j), add_one_le_exp (j / 2)]
  have w : 8 * B + B ^ 2 * c.C ≤ exp (-√j - -j / 6) := by nlinarith [add_one_le_exp (-√j - -j / 6), sq_sqrt this]
  rw [exp_sub, le_div_iff₀ (exp_pos _)] at w
  grw [u, v]; linarith

end GaussianFoundations.SlidingFunctions.Style
