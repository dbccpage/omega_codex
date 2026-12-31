import Gln.GaussianModel.RationalPoints.Construction.Plane.Defs
import Gln.GaussianModel.RationalPoints.Construction.Plane.Limit.GradedFlag
import Gln.GaussianModel.RationalPoints.Construction.Instability.Sublinearity

noncomputable section
namespace GaussianFoundations.Points.Construction.Plane.Member
open MeasureTheory Filter Topology Zeros SlopeInstability Limit
open scoped ENNReal
variable {Z : Flow} {S : Spectrum Z} {e : S.N} {I α : Type*} [Fintype I] [DecidableEq I] [Lattice α] [BoundedOrder α] [RankLattice α] (M : Member e I α)
  (f g : M.ι → ℝ)

theorem isFinite_Φ : (M.Φ f).IsFinite :=
  (Set.finite_range fun s : Finset M.ι => s.sup M.H).subset (Set.range_subset_iff.2 fun u => ⟨_, (M.Φ_apply f u).symm⟩)

theorem sup_H : Finset.univ.sup M.H = ⊤ := by
  obtain ⟨l, _, L⟩ := exists_levels (M.isFinite_Φ 0)
  exact top_unique (by rw [← L.top, M.Φ_apply]; exact Finset.sup_mono (Finset.subset_univ _))

theorem rk_sup_H (s : Finset M.ι) : rk (s.sup M.H) = ∑ a ∈ s, rk (M.H a) := by
  classical
  have H (s : Finset M.ι) : rk (s.sup M.H) ≤ ∑ a ∈ s, rk (M.H a) := Finset.apply_sup_le_sum rk_bot (rk_sup_le ..) s
  have := rk_sup_le (s.sup M.H) (sᶜ.sup M.H)
  rw [← Finset.sup_union, s.union_compl, sup_H, ← M.rk_H, ← s.sum_add_sum_compl] at this
  linarith [H s, H sᶜ]

theorem fin_sup_H (s : Finset M.ι) : M.V.Fin (s.sup M.H) := s.sup_induction M.V.isLat.bot (fun _ p _ => M.V.isLat.sup p) fun a _ => M.fin_H a

theorem Φ_mem : (M.Φ f).In M.V.Fin := fun u => M.Φ_apply f u ▸ M.fin_sup_H _

theorem joint_Φ : (M.Φ f).joint (M.Φ g) = ∑ a, (rk (M.H a)).toNNReal • Measure.dirac (f a, g a) := Flag.joint_eq _ _ fun s t => by
  classical
  have := rk_sup_add_inf (M.Φ f s) (M.Φ g t)
  rw [eq_sub_of_add_eq' this, M.Φ_apply, M.Φ_apply, ← Finset.sup_union, rk_sup_H, rk_sup_H, rk_sup_H, ← Finset.sum_union_inter, add_sub_cancel_left,
    ← Finset.filter_and, Finset.sum_filter, Measure.real, Measure.finsetSum_apply, ENNReal.toReal_sum fun _ _ => by finiteness]
  congr! 1 with a
  simp only [Measure.smul_apply, Measure.dirac_apply, Set.indicator_apply, Set.mem_prod, Set.mem_Ici]
  split_ifs <;> simp [NNReal.smul_def]

theorem integrable_joint_Φ (φ : ℝ × ℝ → ℝ) : Integrable φ ((M.Φ f).joint (M.Φ g)) :=
  M.joint_Φ f g ▸ integrable_finsetSum_measure.2 fun _ _ => (integrable_dirac enorm_lt_top).smul_measure_nnreal

theorem integral_joint_Φ (φ : ℝ × ℝ → ℝ) : ∫ p, φ p ∂(M.Φ f).joint (M.Φ g) = ∑ a, rk (M.H a) * φ (f a, g a) := by
  rw [joint_Φ, integral_finsetSum_measure fun _ _ => (integrable_dirac enorm_lt_top).smul_measure_nnreal]; simp [NNReal.smul_def]

theorem pair_Φ : (M.Φ f).pair (M.Φ g) = ∑ a, rk (M.H a) * (f a * g a) := M.integral_joint_Φ ..
theorem d2_Φ : (M.Φ f).d2 (M.Φ g) = √(∑ a, rk (M.H a) * (f a - g a) ^ 2) := congrArg _ (M.integral_joint_Φ ..)
theorem norm_Φ_sq : ‖M.Φ f‖ ^ 2 = ∑ a, rk (M.H a) * f a ^ 2 := by simpa [sq] using M.pair_Φ f f

theorem Φ_mul {t : ℝ} (p : 0 ≤ t) : M.Φ (t * f ·) = t • M.Φ f := Flag.eq_of_le_pair <| by
  simp only [Flag.norm_smul _ p, Flag.pair_smul_right _ _ p, mul_pow, norm_Φ_sq, pair_Φ, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => by linarith

theorem level_Φ_le (c : SlopeInstability.Chain M.V.Fin) (k : ℕ) : ∑ j ∈ .range c.n, c.rank j * level c (M.Φ f) j ^ (2 * k) ≤ ∑ a, rk (M.H a) * f a ^ (2 * k) := by
  refine (level_pow_le c _ ?_).trans_eq (by rw [← Flag.integral_fst _ (M.Φ f) (· ^ (2 * k)), integral_joint_Φ])
  rw [← Flag.joint_fst _ (M.Φ f), integrable_map_measure (by fun_prop) (by fun_prop)]; exact M.integrable_joint_Φ ..

variable {p : Module.Dual ℝ (Forms e I)} {c : SlopeInstability.Chain M.V.Fin}

theorem le_flagDeg_Φ (deg : IsDegree M.V.Fin (M.V.along p)) : ∑ a, f a * (rk (M.H a) * p (M.γ a)) ≤ flagDeg (M.V.along p) (M.Φ f) := by
  classical
  have H (s : Finset M.ι) : ∑ a ∈ s, rk (M.H a) * p (M.γ a) ≤ M.V.along p (s.sup M.H) := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s n ih =>
      have A := deg.super (M.fin_H a) (M.fin_sup_H s)
      have B := rk_sup_add_inf (M.H a) (s.sup M.H)
      rw [← Finset.sup_insert, rk_sup_H, rk_sup_H, s.sum_insert n, add_eq_left, rk_eq_zero] at B
      rw [B, deg.bot, M.V.along_apply, M.deg_H, map_smul, smul_eq_mul] at A
      rw [s.sum_insert n, s.sup_insert]; linarith
  refine (Flag.Integrates.sum _ fun a => integrates_step ..).le (hasDeg_of_finite (M.isFinite_Φ f) deg.bot).integrates fun u => ?_
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, M.Φ_apply, ← M.V.mean_linear M.split, M.mean_split]
  exact sub_le_sub (H _) (by simp)

theorem mean_split_le (deg : IsDegree M.V.Fin (M.V.along p)) (fin : c.heat (M.V.along p) ≠ ∞) : M.V.mean M.split (p · ^ 2) ≤ M.V.heat c p := by
  refine le_trans ?_ ((ENNReal.ofReal_le_iff_le_toReal fin).1 (c.flagDeg_le deg (M.Φ_mem fun a => p (M.γ a))))
  grw [← M.le_flagDeg_Φ _ deg, norm_Φ_sq, M.mean_split, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun _ _ => by linarith

theorem spread_le (fin : M.V.FiniteMeanSquareSlope c) (m : ∃ P, (dirs e I).mix P = p) {t : ℝ} (pos : 0 < t) :
    spread c (M.Φ fun a => p (M.γ a)) (fun j => p (M.V.chern c j)) ≤
      M.V.mean c (p · ^ 2) - M.V.mean M.split (p · ^ 2) + t⁻¹ * M.V.instability c p + t * M.V.mean M.split (p · ^ 2) := by
  have q := (inv_pos.2 pos).le
  obtain ⟨P, k⟩ : ∃ P, (dirs e I).mix P = t⁻¹ • p := let ⟨P, k⟩ := m; ⟨t⁻¹.toNNReal • P, by simp [k, pos.le]⟩
  have deg := k ▸ M.V.isDegree_mix P
  have fin := k ▸ fin.mix P
  have A := (flagDeg_le_centred c _ (fun j => (t⁻¹ • p) (M.V.chern c j)) deg (M.Φ_mem fun a => p (M.γ a))
    (hasDeg_of_finite (M.isFinite_Φ _) deg.bot))
  rw [← DegreeData.centred, ENNReal.ofReal_le_iff_le_toReal (DegreeData.instability_eq fin).1, ← (DegreeData.instability_eq fin).2, M.V.instability_smul _ _ q] at A
  have B := M.le_flagDeg_Φ (fun a => p (M.γ a)) deg
  have E a : p (M.γ a) * (rk (M.H a) * (t⁻¹ * p (M.γ a))) = t⁻¹ * (rk (M.H a) * p (M.γ a) ^ 2) := by ring
  simp only [LinearMap.smul_apply, smul_eq_mul, mul_assoc, E, ← Finset.mul_sum, norm_Φ_sq] at A B
  grw [← B] at A
  rw [spread_eq, M.mean_split, norm_Φ_sq, DegreeData.mean]
  refine le_of_sub_nonneg ((mul_nonneg pos.le (sub_nonneg.2 A)).trans_eq ?_)
  field_simp; ring

theorem forgets_eq (ξ) : M.forgets ξ = grPair M.chain (M.flag .A ξ) (M.flag .M ξ) - (M.flag .A ξ).pair (M.flag .M ξ) := by rw [flag, flag, pair_Φ]; rfl

private theorem continuous_entry (σ) (g : Forms e I) : Continuous fun ξ => entry σ ξ ξ g := by
  change Continuous fun ξ : I → ℝ => ∑ i, ξ i * ∑ j, _ * ξ j; fun_prop

private theorem entry_smul (σ) (t : ℝ) (ξ) (g : Forms e I) : entry σ (t • ξ) (t • ξ) g = t ^ 2 * entry σ ξ ξ g := by
  simp [entry, Matrix.mulVec_smul, sq, mul_assoc]

theorem forgets_spec : Continuous M.forgets ∧ 0 ≤ M.forgets ∧ ∀ (t : ℝ) s, M.forgets (t • s) = t ^ (4 * 1) * M.forgets s := by
  have c := continuous_entry (e := e) (I := I)
  refine ⟨.sub (continuous_iff_continuousAt.2 fun ξ => tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (fun _ => abs_grPair_sub_le M.chain ..) (Continuous.tendsto' ?_ _ _ (by simp))) (by fun_prop),
    fun ξ => (sub_nonneg.2 (pair_le_grPair ..)).trans (M.forgets_eq ξ).ge, fun t s => ?_⟩
  · have this f : ‖M.Φ f‖ = √(∑ a, rk (M.H a) * f a ^ 2) := by simp [← norm_Φ_sq]
    simp only [flag, d2_Φ, this]; fun_prop
  · simp only [forgets_eq, flag, entry_smul, M.Φ_mul _ (sq_nonneg t), grPair, gr, Flag.map_smul, Flag.pair_smul_left _ _ (sq_nonneg t),
      Flag.pair_smul_right _ _ (sq_nonneg t), ← Finset.mul_sum]
    ring

theorem moment_spec (σ k) : Continuous (M.moment σ k) ∧ 0 ≤ M.moment σ k ∧ ∀ (t : ℝ) s, M.moment σ k (t • s) = t ^ (4 * k) * M.moment σ k s := by
  have c := continuous_entry (e := e) (I := I)
  refine ⟨by unfold moment; fun_prop, fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (rk_nonneg _) ((even_two_mul k).pow_nonneg _), fun t s => ?_⟩
  simp only [moment, entry_smul, Finset.mul_sum]; congr! 1; ring

end GaussianFoundations.Points.Construction.Plane.Member
