import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Chain
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Bogomolov.WeightedFiltration.LargeGapFlag
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations Lin.Sub MeasureTheory Filter Finset
open MeanPreservingPlacing (excess chernCls tiltCls IsPiece IsFlag)
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {ν ι : Type} [Fintype ν] [Fintype ι] {τ : Bool → ℍ} {V : ι → Twist τ ν}

namespace MeanPreservingPlacing
variable (C : Chain K V) {Z Z' : Cls ν}

omit [Complete K] in
theorem isPiece (i) : IsPiece V (C.bot i) (C.top i) := ⟨C.algebraic _, C.algebraic _, C.mono i.castSucc_le_succ⟩

theorem integrable_iff (z : Z.Nonneg) : (∀ i, Integrable (excess V (C.bot i) (C.top i) Z)) ↔ C.spread Z ≠ ⊤ := by
  simp [(isPiece C _).integrable_iff z, Chain.spread]

theorem truncated (z : Z.Pos) (z' : Z'.Nonneg) (h : C.spread (Z + Z') ≠ ⊤) {R : ℝ} (p : 0 ≤ R) :
    (chernCls V Z + ∑ i, C.size i • (C.slope i * Z * C.slope i)).deg Z' + ∑ i, ∫ u in -R..R, excess V (C.bot i) (C.top i) Z u ≤
      ∑ i, ∫ u, excess V (C.bot i) (C.top i) (Z + Z') u := by
  obtain ⟨F, f, t, b⟩ : ∃ F, IsFlag V C.n F ∧ (∀ i : Fin C.n, F i.rev = C.top i) ∧ ∀ i : Fin C.n, F (i.rev + 1) = C.bot i := by
    refine ⟨fun j => C.U ⟨C.n - j, by omega⟩, ⟨fun _ _ l => C.mono (Nat.sub_le_sub_left l _), C.last, by simpa using C.zero, fun _ => C.algebraic _⟩, ?_, ?_⟩ <;>
      exact fun i => congrArg C.U (by ext; simp; omega)
  have := f.bogomolov z z' (fun j l => by
      have := (integrable_iff C (nonneg_add z z')).2 h (Fin.rev ⟨j, l⟩); rwa [← t, ← b, Fin.rev_rev] at this)
    (g := fun j => (rk (F j) - rk (F (j + 1)))⁻¹ • (cls V (F j) - cls V (F (j + 1))))
    (fun j f => by rw [Pi.smul_apply, Pi.sub_apply]; exact ((isSymm_cls f).sub (isSymm_cls f)).smul _) p
  rw [sum_range, sum_range, ← Equiv.sum_comp Fin.revPerm, ← Equiv.sum_comp (M := ℝ) Fin.revPerm] at this
  have e (i) : tiltCls V Z (C.slope i) (C.top i) - tiltCls V Z (C.slope i) (C.bot i) = -(C.size i • (C.slope i * Z * C.slope i)) := by
    by_cases o : C.size i = 0; · simp [tiltCls, Chain.slope, o]
    have : C.size i • C.slope i = _ := smul_inv_smul₀ o _
    rw [tiltCls, tiltCls, ← mul_sub, ← mul_smul_comm, ← mul_neg]; congr 1
    unfold Chain.size at *; linear_combination (norm := module) (2 : ℝ) • this
  simp only [Fin.revPerm_apply, t, b] at this
  erw [sum_congr rfl fun i _ => e i, sum_neg_distrib, sub_neg_eq_add, sum_sub_distrib] at this; linarith

theorem σ_sq [Nonempty ι] (z : Z.Nonneg) (h : C.spread Z ≠ ⊤) : C.σ Z ^ 2 = (2 * ∑ i, ∫ u, excess V (C.bot i) (C.top i) Z u) / Fintype.card ι := by
  have : 0 ≤ C.g.form Z Z := by unfold Law.form Law.mean; exact sum_nonneg fun i _ => mul_nonneg (C.g.nonneg i) (mul_self_nonneg _)
  rw [Chain.σ, Real.sq_sqrt (by positivity),
    Chain.σ₀, Real.sq_sqrt (by positivity), Chain.spread, ENNReal.toReal_sum (ENNReal.sum_ne_top.1 h),
    show C.g.form Z Z = ∑ i, C.size i / Fintype.card ι * ((C.slope i).deg Z * (C.slope i).deg Z) from rfl, mul_sum, sum_div, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun i m => ?_
  rw [(isPiece C i).integral_excess z (ENNReal.sum_ne_top.1 h i m), Chain.slope, smul_deg, ← Chain.size]
  by_cases o : C.size i = 0; · simp [o]
  field_simp

theorem mean_eq [Nonempty ι] : (chains K V).M.form Z Z' - (chains K V).M.bracket Z Z' + C.g.bracket Z Z' =
    (chernCls V Z + ∑ i, C.size i • (C.slope i * Z * C.slope i)).deg Z' / Fintype.card ι := by
  change ∑ j, (Fintype.card ι : ℝ)⁻¹ * ((V j).cls.deg Z * (V j).cls.deg Z') - ∑ j, (Fintype.card ι : ℝ)⁻¹ * ((V j).cls * Z * (V j).cls).deg Z' +
    ∑ i, C.size i / Fintype.card ι * (C.slope i * Z * C.slope i).deg Z' = _
  simp only [chernCls, add_deg, sum_deg, sub_deg, smul_deg, sum_sub_distrib, div_eq_inv_mul, mul_add, mul_sub, mul_sum, mul_assoc]

end MeanPreservingPlacing

theorem Chain.bogomolov [Nonempty ι] (C : Chain K V) {Z Z' : Cls ν} (z : Z.Pos) (z' : Z'.Nonneg) (h : C.spread (Z + Z') ≠ ⊤) : C.spread Z ≠ ⊤ ∧
    (chains K V).M.form Z Z' - (chains K V).M.bracket Z Z' + C.g.bracket Z Z' ≤ (C.σ (Z + Z') ^ 2 - C.σ Z ^ 2) / 2 := by
  have n := MeanPreservingPlacing.nonneg_of_pos z
  have p := MeanPreservingPlacing.isPiece C
  have l := (eventually_ge_atTop (0 : ℝ)).mono fun R r => le_sub_iff_add_le'.2 (MeanPreservingPlacing.truncated C z z' h r)
  have k (i) : Integrable (excess V (C.bot i) (C.top i) Z) :=
    integrable_of_intervalIntegral_norm_bounded _ (fun R => ((p i).integrable_excess n (-R) R).1) tendsto_neg_atTop_atBot tendsto_id
      ((l.and (eventually_ge_atTop 0)).mono fun R l => le_trans (by
        simp only [Real.norm_of_nonneg ((p i).excess_nonneg n _)]
        exact single_le_sum (fun j _ => intervalIntegral.integral_nonneg (neg_le_self l.2) fun u _ => (p j).excess_nonneg n u) (mem_univ i)) l.1)
  have s := (MeanPreservingPlacing.integrable_iff C n).1 k
  have := le_of_tendsto (tendsto_finsetSum _ fun i _ => intervalIntegral_tendsto_integral (k i) tendsto_neg_atTop_atBot tendsto_id) l
  refine ⟨s, ?_⟩
  rw [MeanPreservingPlacing.mean_eq, MeanPreservingPlacing.σ_sq C n s, MeanPreservingPlacing.σ_sq C (MeanPreservingPlacing.nonneg_add z z') h]; linear_combination this / (Fintype.card ι : ℝ)
