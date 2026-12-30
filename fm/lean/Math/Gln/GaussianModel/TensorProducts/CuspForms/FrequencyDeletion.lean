import Gln.GaussianModel.AllRanks.CuspForms.Dual
import Gln.AutomorphicForms.UnramifiedPlaces.Genericity
import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.LocalMatrices
import Gln.GaussianModel.AllRanks.CuspForms.Whittaker
import Gln.GaussianModel.AllRanks.TestFunctions.AdeleComparison
import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.Main
import Gln.GaussianModel.TensorProducts.CuspForms.FrequencyDeletion.CauchyIdentity

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianTensorProducts.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Grand.Cusp Automorphic.Tate

variable {E : Type} [Field E] [NumberField E] {n : ℕ}

def LastIntegral (v : Place E) (g : GA (n + 1) E) : Prop := ∀ j, ‖comp v g (.last n) j‖ ≤ 1

def IsBasic (v : Place E) (g : GA n E) : Prop := ∃ y, ∃ k ∈ maximalCompact n v, comp v g = upper y * k

theorem selfDual_rat (v : Place ℚ) : SelfDual (localAdditiveCharacter₂ 1 v) := by
  have key (x) : localAdditiveCharacter₂ 1 v x = 1 ↔ ‖x‖ ≤ 1 := by
    obtain ⟨⟨a, b⟩, e⟩ := Grand.𝔸.toAdele.surjective (adeleAt v x)
    obtain rfl : a = 0 := abs_eq_zero.1 ((Grand.𝔸.norm_arch_toAdele (a, b)).symm.trans (by classical simp [e]))
    rw [localAdditiveCharacter₂_eq_one, map_one, one_mul, ← e, Grand.𝔸.psi_toAdele, Grand.𝔸.psi_finite_eq_one, ← Grand.𝔸.toAdele_mem_integral (x := (0, b)), e]
    refine ⟨fun h => by simpa using h v, fun h w => ?_⟩
    obtain rfl | ne := eq_or_ne w v <;> simp [*]
  simp only [SelfDual, key]
  exact fun x => ⟨fun h => by simpa using h 1, fun h u l => by simpa using norm_mul_le_of_le l h⟩

namespace Delete
open RamanujanBound.Change.Whittaker RamanujanBound.Lat

variable {v : Place E} {f : GA n E → ℂ} {α : Fin n → ℂ}

theorem isBasic_iff {g : GA n E} : IsBasic v g ↔ gr (comp v g • std _ _ n : LatAt n v) = 0 := by
  have this (y) : (∃ k ∈ maximalCompact n v, comp v g = upper y * k) ↔ upper y • (std _ _ n : LatAt n v) = comp v g • std _ _ n := by
    rw [smul_std_eq_iff, QuotientGroup.eq]; simp only [← inv_mul_eq_iff_eq_mul, exists_eq_right']
  simp only [IsBasic, this]
  exact ⟨fun ⟨y, e⟩ => by simp [← e], fun h => (iwasawa (comp v g • std _ _ n : LatAt n v)).imp fun y =>
    (congrArg (upper y • ·) ((congrArg _ h).trans RamanujanBound.Lat.diag_zero)).symm.trans⟩

theorem lastIntegral_iff {g : GA (n + 1) E} : LastIntegral v g ↔ 0 ≤ gr (comp v g • std _ _ _ : LatAt (n + 1) v) (.last n) := by
  have : (comp v g • std _ _ _ : LatAt (n + 1) v).sub ≤ (ball _ (Loc v) 0).comap (.proj (.last n)) ↔ LastIntegral v g := by
    rw [sub_smul_std, Submodule.span_le, Set.range_subset_iff]
    exact forall_congr' fun j => (mem_ball_iff (a := 0)).trans (by simp)
  rw [← this, ← ball_le (O := v.adicCompletionIntegers E) (K := Loc v)]
  exact ⟨fun h t m => let ⟨_, a, _, e⟩ := mem_gr.1 m; e ▸ h a, fun h x m => h (mem_gr.2 ⟨x, m, fun j l => (l.not_ge j.le_last).elim, rfl⟩)⟩

theorem hasSatake_whittaker (c : Continuous f) (s : HasSatake v f α) (a) : HasSatake v (whittaker a f) α := by
  refine hasSatake_iff.2 ⟨fun k m g => by simp only [whittaker, ← mul_assoc, s.1 k m], fun j => funext fun g => ?_⟩
  have := congrFun ((hasSatake_iff.1 s).2 j)
  simp only [heckeOp, Pi.smul_apply, smul_eq_mul, whittaker, ← integral_const_mul] at this ⊢
  rw [← integral_finsetSum _ fun x _ => integrable_cell (Series.continuous_integrand c _)]
  simp only [← mul_assoc, ← Finset.sum_mul, this]

theorem detNorm_down {j} {A : LatAt n v} (m : A ∈ down j (std _ _ n)) : detNorm (matrixAt v A.rep) = (v.asIdeal.absNorm ^ j : ℝ)⁻¹ := by
  rw [detNorm_eq_exp, Constant.detPos_at, Whittaker.norm_det, rep_smul, show A.level = -j by linarith [level_std.symm.trans (mem_up.1 (mem_down.1 m)).2.2],
    neg_neg, Real.exp_log (zpow_pos (pnorm_pos v) _), zpow_neg, zpow_natCast]

theorem hasSatake_div (s : HasSatake v f α) : HasSatake v (fun g => f g / detNorm g) fun i => v.asIdeal.absNorm * α i := by
  refine hasSatake_iff.2 ⟨fun k m g => ?_, fun j => funext fun g => ?_⟩
  · have : (1 : GL (Fin n) (Loc v)) • (std _ _ n : LatAt n v) = k • std _ _ n := smul_std_eq_iff.2 (QuotientGroup.eq.2 (by simpa))
    simp [s.1 k m, detNorm_eq_exp (matrixAt v k), Constant.detPos_at, Whittaker.norm_det, ← this]
  have : RamanujanBound.esym (fun i => v.asIdeal.absNorm * α i) j = v.asIdeal.absNorm ^ j * RamanujanBound.esym α j := by
    rw [RamanujanBound.esym, RamanujanBound.esym, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S m => by simp [Finset.prod_mul_distrib, Finset.mem_powersetCard_univ.1 m]
  rw [heckeOp, Finset.sum_congr rfl fun A m => by rw [map_mul, detNorm_down m], ← Finset.sum_div, ← heckeOp, (hasSatake_iff.1 s).2]
  simp [RamanujanBound.heckeValue, this, div_eq_mul_inv]; ring

theorem hecke_eq (s : HasSatake v f α) (h) (k : ℕ) (g) : value α (gen n n ^ k) * hecke v h k f g = value α h * f g := by
  have this (h) : hecke v h k f g = value α h * hecke v 1 k f g := by
    conv_lhs => rw [← one_mul h, ← add_zero (k : ℤ), hecke_mul s.1, hecke_satake s]
    exact map_smul (atOne _ 1 k) (value α h) _
  have e : hecke v (1 * gen n n ^ k) (0 + k) f g = f g := (atOne_shift k).trans (congrFun (hecke_one s.1) g)
  rw [← e, one_mul, zero_add, this h, this (_ ^ k), mul_left_comm]

theorem matrixAt_upper (y : Above n → Loc v) : matrixAt v (upper y) = upper fun p => adeleAt v (y p) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [matrixAt_apply]
  obtain l | rfl | l := lt_trichotomy i j
  exacts [by simp [upper_apply, l, l.ne], by simp, by simp [upper_of_lt _ l, l.ne']]

open Classical in
theorem hecke_trunc {W : GA (n + 1) E → ℂ} {α a} (left : ∀ y g, W (upper y * g) = adeleClassCharacter a (simple y) * W g) (s : HasSatake v W α) (d : SelfDual (localAdditiveCharacter₂ a v)) (g) :
    hecke v (∏ i, factor (n + 1) (α i)) (n + 1 : ℕ) (fun g => if LastIntegral v g then W g else 0) g = if IsBasic v g then W g else 0 := by
  obtain ⟨g, x, e, rfl⟩ : ∃ g' x, comp v g' = 1 ∧ g' * matrixAt v x = g := ⟨g * (matrixAt v (comp v g))⁻¹, comp v g, by simp⟩
  have at_v (x) : comp v (g * matrixAt v x) = x := by simp [e]
  have w : IsWhittaker (localAdditiveCharacter₂ a v) fun x => W (g * matrixAt v x) := ⟨fun y x => by
    rw [map_mul, (commute_matrixAt e _).left_comm, matrixAt_upper, left, waveAt_apply, simple, simple, map_sum (adeleAt v)], spherical_iff.1 s.1 g⟩
  have eig (h) : act _ h (fun A : LatAt _ v => W (g * matrixAt v A.rep)) = value α h • fun A => W (g * matrixAt v A.rep) := funext fun A => by
    have := w.spherical.atOne_eq (h := h) (m := 0) A.rep
    rw [rep_smul, neg_zero, RamanujanBound.Lat.scale_zero, ← hecke_matrixAt, hecke_satake s] at this
    exact this.symm
  let T := trunc fun A : LatAt _ v => W (g * matrixAt v A.rep)
  have t (x) : (if LastIntegral v (g * matrixAt v x) then W (g * matrixAt v x) else 0) = T (x • std _ _ _) := by
    simp only [T, trunc, w.spherical.rep x]
    by_cases z : W (g * matrixAt v x) = 0
    · simp [z]
    refine if_congr ?_ rfl rfl
    rw [lastIntegral_iff, at_v]
    exact ⟨fun h i => h.trans ((isWhittakerEquivariant_rep w).antitone (Whittaker.dual d) ((w.spherical.rep x).trans_ne z) i.le_last), (· _)⟩
  have u : Spherical (v.adicCompletionIntegers E) fun x : GL (Fin (n + 1)) (Loc v) => T (x • std _ _ _) := fun k m x => by simp only [mul_smul, m]
  rw [hecke_matrixAt]
  simp only [t]
  refine (u.atOne_eq x).trans ?_
  simp only [rep_smul]
  exact (act_trunc (isWhittakerEquivariant_rep w) (Whittaker.dual d) eig _).trans (if_congr (by rw [isBasic_iff, at_v]) (w.spherical.rep x) rfl)

end Delete

open Classical Delete in
theorem exists_delete {v : Place E} {f : GA (n + 1) E → ℂ} {α} (cusp : IsCusp f) (sat : HasSatake v f α) (d : SelfDual (localAdditiveCharacter₂ 1 v)) :
    ∃ (s : Finset (GL (Fin (n + 1)) (Loc v))) (c : GL (Fin (n + 1)) (Loc v) → ℂ) (κ : ℂ),
      (∀ g, ∑ h ∈ s, c h * (if LastIntegral v (g * matrixAt v h) then whittaker 1 f (g * matrixAt v h) else 0) =
        κ * if IsBasic v g then whittaker 1 f g else 0) ∧
      ∀ g, ∑ h ∈ s, c h * (f (g * matrixAt v h) / detNorm (matrixAt v h)) = f g := by
  obtain rfl | ne := eq_or_ne f 0
  · exact ⟨∅, 0, 0, by simp, by simp⟩
  have generic := UnramifiedPlaces.absNorm_mul_ne (isCuspForm_iff.2 ⟨ne, cusp⟩) sat
  let H := ∏ i, factor (n + 1) (α i)
  let V := value fun i => v.asIdeal.absNorm * α i
  have z : V H ≠ 0 := by
    simp only [V, H, map_prod, value_factor, Finset.prod_ne_zero_iff, sub_ne_zero]
    exact fun i _ j _ => generic i j
  obtain ⟨s, c, e, -⟩ := exists_sum H (n + 1 : ℕ) (v.adicCompletionIntegers E) (Loc v)
  refine ⟨s, fun h => V (gen _ (n + 1) ^ (n + 1)) / V H * c h, V (gen _ (n + 1) ^ (n + 1)) / V H, fun g => ?_, fun g => ?_⟩ <;>
    simp only [mul_assoc, ← Finset.mul_sum]
  · exact congrArg _ ((e _).symm.trans (hecke_trunc (whittaker_upper cusp.left) (hasSatake_whittaker cusp.continuous sat 1) d g))
  have := hecke_eq (hasSatake_div sat) H (n + 1) g
  simp only [hecke, e, map_mul, Complex.ofReal_mul, div_mul_eq_div_div_swap, ← mul_div_assoc _ _ (detNorm g : ℂ), ← Finset.sum_div] at this
  rw [div_mul_eq_mul_div, (div_left_inj' (by simp)).1 this]
  exact mul_div_cancel_left₀ _ z

end GaussianTensorProducts.Cusp
