import Gln.GaussianModel.RankTwo.SignComparison.Twist.LocalBound.ConstantRankLattice
import Gln.GaussianModel.RankTwo.SignComparison.Twist.GenericSolutions.Defs
import Gln.GaussianModel.RankTwo.Descent.Sides.AuxiliarySystems.Basic
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.ConcreteSurfaceFit

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Descent ValuedField Filter Topology Real
variable {Ω : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] {S : GenericSurface Ω} {τ : _} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L}
  {Y : Coordinate W} {R : S.Realises Y} {F : Far W} {f : SitedFieldEmbedding S.const.lin F.K} {ξ : ℝ}

theorem size_unscale (s : 1 ≤ exp ξ) (m : Member) : (m * (Member.of 1 (exp ξ))⁻¹).size ≤ (1 + |ξ|) * m.size := by
  have := m.pos 0; have := m.pos 1
  have k : |log (m.scale 0 / (m.scale 1 * (exp ξ)⁻¹))| ≤ m.skew + |ξ| := by
    rw [← div_div, div_inv_eq_mul, log_mul (by positivity) (by positivity), log_exp]; exact abs_add_le ..
  have : 0 ≤ m.skew := abs_nonneg _
  calc _ = (m.scale 0 + m.scale 1 * (exp ξ)⁻¹) * (1 + |log (m.scale 0 / (m.scale 1 * (exp ξ)⁻¹))|) := by simp [Member.size, Member.skew, exp_pos]
    _ ≤ (m.scale 0 + m.scale 1 * 1) * ((1 + |ξ|) * (1 + m.skew)) := by
      gcongr ?_ * ?_
      exacts [by grw [inv_le_one_of_one_le₀ s], by nlinarith [abs_nonneg ξ]]
    _ = _ := by rw [Member.size]; ring

theorem bridge (good : F.IsGood R f) {ξ : LogLeg} (s : 1 ≤ exp ξ.1) : ∃ low : Multiset Member → Multiset Member, (∀ t, Member.total (low t) ≤ (1 + |ξ.1|) * Member.total t) ∧
    ∀ A > 0, ∀ {P : ℝ × ℝ → Prop}, (∀ᶠ p in Descent.late, P p) → ∀ᶠ p in whole A, ∃ q, P q ∧ ∀ {Z U e}, (huge good ξ).Q.Typed (huge good ξ).sides Z U A q e →
      ∃ M : Samp F.K (F.sample R f).P, Sided ((F.sample R f).turn ξ.2) F.surface M Z.rank U A p e ∧
        ∀ t, letI Z' := Z * sysOver S (huge good ξ).f (S.prod (low t)); Z'.rank = Z.rank * (1 / 2) ^ t.card ∧ (huge good ξ).coeff.surf.Fixed Z' ∧
          IsBoth (F.sample R f) F.surface (.exp ξ) Z' (M * ((F.sample R f).turn ξ.2).plain t) := by
  refine ⟨.map (· * (Member.of 1 (exp ξ.1))⁻¹), fun t => ?_, fun A A0 P h => whole_le A0 (eventually_curry_iff.2 ?_)⟩
  · rw [Member.total, Member.total, Multiset.map_map, ← Multiset.sum_map_mul_left]
    exact Multiset.sum_map_le_sum_map _ _ fun m _ => size_unscale s m
  filter_upwards [eventually_curry_iff.1 h, eventually_mem_nhdsWithin] with δ h (δ0 : 0 < δ)
  filter_upwards [(tendsto_id.atTop_mul_const ξ.1.exp_pos).eventually h, eventually_gt_atTop 0] with r h r0
  refine ⟨_, h, fun {Z U e} ⟨fixed, _, M, l, a, b⟩ => ?_⟩
  have o := over_iff_fnField.1 fixed.over.exists.choose_spec
  obtain ⟨M', both, rank, cut⟩ := exists_both (Q := (F.sample R f).leg (.exp ξ)) (good.generic.twist _) (good.generic_gauss.twist _) o l
  have both (t : Multiset Member) := both.mul_plain (t.map (· * (Member.of 1 (exp ξ.1))⁻¹))
  have plain (t) : ((F.sample R f).leg (.exp ξ)).plain t = ((F.sample R f).turn ξ.2).plain (t.map (· * .of 1 (exp ξ.1))) := by
    simp only [Sample.plain_twist, Multiset.map_map, Function.comp_def, Symmetry.act_member, mul_assoc, of_mul_nearTurn, log_exp]
  simp only [plain, Multiset.map_map, Function.comp_def, inv_mul_cancel_right, Multiset.map_id'] at both
  have side {U α β} (h : (huge good ξ).Q.HasRect (M.map red) Z.rank U A (δ, r * exp ξ.1) α β e) : HasSide ((F.sample R f).turn ξ.2) F.surface M' Z.rank U A (δ, r) α e := by
    obtain ⟨d, le, h⟩ := h
    have m : skew δ (r * exp ξ.1) * .of 1 (exp ξ.1) = skew δ r := by
      ext : 1 <;> simp [skew, Member.of, funext_iff, Leg.ext_iff, log_div, log_mul, δ0.ne', r0.ne']; ring
    have eq : ((F.sample R f).leg (.exp ξ)).plain (blocksOf (δ, r * exp ξ.1) A 0) = ((F.sample R f).turn ξ.2).plain (blocksOf (δ, r) A 0) := by
      rw [plain]; congr 1; simp [blocksOf, blocks, m]
    exact ⟨d, le, eq ▸ cut (F.w.restrict_le _) (by rw [Samp.size_map, Sample.size_plain]) h.left⟩
  refine ⟨M', ⟨o.pos, rank, fun t => (both t).steady fun _ _ p m => F.sample_steady R f p _, by simpa using side a, by simpa using side b⟩,
    fun t => ⟨by simp [S.rank_prod], fixed.mul (fixed_prod S _ _), both t⟩⟩

end RankTwoForms.Same.Twist
