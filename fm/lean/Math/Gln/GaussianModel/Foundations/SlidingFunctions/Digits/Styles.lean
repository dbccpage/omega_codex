import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Marks
import Gln.GaussianModel.Foundations.SlidingFunctions.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Set Function Matrix MeasureTheory Filter Topology
variable {L : Lin} [World L] {ℓ r n N : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ}

namespace Coefs
variable (M : Coefs ℓ)

def slack : ℕ := (exists_solve M.independent).choose

theorem exists_values (σ) (w : M.TypeIndex → ℤ_[ℓ]) : ∃ v, ∀ i, M.form i σ ⬝ᵥ v = ℓ ^ M.slack * w i :=
  let ⟨v, e⟩ := (exists_solve M.independent).choose_spec w
  ⟨M.act σ⁻¹ *ᵥ v, by simpa [form, slack, ← dotProduct_mulVec, ← map_mul]⟩

theorem ample (p : 0 < N) (l : N + M.slack ≤ n) (i σ) : Ample N n (M.form i σ) :=
  let ⟨_, e⟩ := M.exists_values σ 1; .of_eq ((e i).trans (mul_one _)) p l

theorem eventually_slack : ∀ᶠ n in atTop, ∀ N, 10 * N ≤ n → N + M.slack ≤ n := (eventually_ge_atTop (2 * M.slack)).mono (by omega)

def gate (r n : ℕ) : GalQ →* Gate Digit (Fin ℓ) := (linear r n).comp M.act.toMonoidHom.toHomUnits

theorem gate_on (g) : GateOn (block r M.s 0 n) (M.gate r n g).1 := linear_on _
theorem gate_eq_one {g} (h : g ∈ M.level n) : M.gate r n g = 1 := linear_eq_one h
@[simp] theorem gate_inr (g x) : pull (M.gate r n g) x ∘ .inr = x ∘ .inr := linear_inr _ x

theorem coefficient_gate (i σ g x) : coefficient r n (M.form i σ) (pull (M.gate r n g) x) = coefficient r n (M.form i (σ * g⁻¹)) x :=
  (coefficient_linear _ x).trans (by simp only [form, vecMul_vecMul, map_mul]; rfl)

theorem gate_mul_push {e : Controls ℓ → Fin M.s → ℤ_[ℓ]} (h : Finitary e) (g) :
    M.gate r n g * push r n e = push r n (M.act g *ᵥ e ·) * M.gate r n g := linear_mul_push h _

theorem residue_form_mul {g} (h : g ∈ M.level n) (i σ) : residue n (M.form i (σ * g)) = residue n (M.form i σ) := by
  rw [form, map_mul, ← vecMul_vecMul, residue_vecMul, show (PadicInt.toZModPow n).mapMatrix (M.act g) = 1 from h, vecMul_one, form]

theorem continuous_residue_form (n i) : Continuous fun σ => residue n (M.form i σ) := by
  have : Continuous (PadicInt.toZModPow (p := ℓ) n) := continuous_of_continuousAt_zero _ <| by
    have := NeZero.pos ℓ
    rw [ContinuousAt, nhds_discrete (ZMod _), tendsto_pure, map_zero]
    filter_upwards [Metric.closedBall_mem_nhds 0 (show 0 < (ℓ : ℝ) ^ (-n : ℤ) by positivity)] with x h
    rwa [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← mem_closedBall_zero_iff]
  exact continuous_pi fun k => this.comp ((continuous_apply k).comp (continuous_const.matrix_vecMul M.act.continuous))

end Coefs

variable {M : Coefs ℓ} {Z : Flow}

theorem Lead.galois_mark (c : Lead R) (i σ g δ) :
    R.gate (M.gate 0 n g) • c.mark N n (M.form i σ) δ = c.mark N n (M.form i (σ * g⁻¹)) δ := c.digit_lemma1 (by simp [M.coefficient_gate])

namespace Style
variable (A : Style M Z) (c : Lead R) {γ : Z → GalQ} {B ξ : ℝ}

theorem finitary_shift (ζ) : Finitary (A.shift ζ) := A.narrow.finitary.imp fun _ h => h ζ
theorem neutral_marks (N n γ ζ) : (A.marks c N n γ ζ).In (Neutral ·) := (c.neutral_mark _ _ _ _).smul (isLat_class _) _
@[simp] theorem mean_marks (N n γ ζ) : (A.marks c N n γ ζ).mean = 0 := by simp [marks, mean_smul, A.narrow.nonneg]
theorem marks_eq_zero {ζ} (h : A.strength ζ = 0) : A.marks c N n γ ζ = 0 := by simp [marks, h]

theorem norm_marks_le (N n γ ζ) : ‖A.marks c N n γ ζ‖ ≤ A.strength ζ :=
  (Flag.norm_smul _ (A.narrow.nonneg ζ)).trans_le (mul_le_of_le_one_right (A.narrow.nonneg ζ) (c.norm_le ..))

theorem on_marks (N n γ) {ζ S} (d : DependsOn (A.shift ζ) S) : (A.marks c N n γ ζ).In (On (R.site '' (block 0 M.s 0 n ∪ .inr '' S)) ·) :=
  (c.on_mark N n _ d).smul (isLat_class _) _

variable (p : 0 < N) (l : N + M.slack ≤ n) (g : Continuous γ)
include p l g

theorem measurable_marks : StronglyMeasurable fun ζ => Sq.mk (A.marks c N n γ ζ) := by
  obtain ⟨K, d⟩ := A.narrow.finitary
  have m : Measurable fun v : Z × M.TypeIndex => residue n (M.form v.2 (γ v.1)) :=
    measurable_from_prod_countable_left fun i => ((M.continuous_residue_form n i).comp g).measurable
  exact Sq.continuous_smul.comp_stronglyMeasurable (A.narrow.measurable_strength.stronglyMeasurable.prodMk
    (c.measurable_mark (fun _ => M.ample p l _ _) (m.comp (measurable_id.prodMk A.measurable_type)) d A.narrow.measurable_shift))

theorem continuousAt_marks {ζ} (h : ContinuousAt A.strength ζ) (t : ∀ᶠ z in 𝓝 ζ, A.type z = A.type ζ) (k : ∀ u, ContinuousAt (A.shift · u) ζ) :
    ContinuousAt (fun ζ => Sq.mk (A.marks c N n γ ζ)) ζ := by
  obtain ⟨K, d⟩ := A.narrow.finitary
  refine ((c.converges_mark (M.ample p l _ _) ?_ (d ζ) d k).smul h).sq
  have := ((M.continuous_residue_form n (A.type ζ)).comp g).tendsto ζ
  rw [nhds_discrete (_ → ZMod _), tendsto_pure] at this
  filter_upwards [t, this] with z t e using t ▸ e

theorem isMarking (h : ∀ ζ, A.strength ζ ≤ B) (k : ∀ ζ, A.strength ζ ≠ 0 → |Z.pos ζ| ≤ ξ) : IsMarking (B ^ 4 * gauss4) ξ (A.marks c N n γ) :=
  ⟨A.measurable_marks c p l g, A.neutral_marks c N n γ, A.mean_marks c N n γ, fun ζ => Boxes.momentLE_mono (c.momentLE_smul _ _ (A.narrow.nonneg ζ))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (A.narrow.nonneg ζ) (h ζ) 4) gauss4_nonneg), fun e => k _ (mt (A.marks_eq_zero c) e)⟩

theorem exists_isMarking : ∃ B ξ, IsMarking B ξ (A.marks c N n γ) :=
  let ⟨_, h⟩ := A.narrow.bounded; ⟨_, _, A.isMarking c p l g (fun ζ => (h ζ).1) fun ζ => (h ζ).2⟩

end GaussianFoundations.SlidingFunctions.Style
