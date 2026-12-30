import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.Bezout
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.FrobeniusJacobian
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.Inertia
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.Stabiliser
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.Main
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Uniqueness.RealGroupInvariance

noncomputable section
namespace SteinbergRankThree.Gauss.Parabolic
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge Fibre
open scoped ENNReal NNReal

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ} {𝓢 : Setting 𝓜 x}
  {O : Set G} {A : 𝓢.F.Sub Unit} {δ δ' : ℝ} {N : ℕ} {ζ : 𝓢.B.Pt} {X : 𝓜.Fn.Sub Unit}

variable (x) in
def most (O : Set G) : Filter CMPoint := (typical x.s x.𝒟.emb ⊓ 𝓟 {a | a.γ ∈ O}).map Periodic.y

theorem most_ordinary : ∀ᶠ y in most x O, y.Ordinary x.𝒟.emb x.s := eventually_map.2 (.of_forall Periodic.ordinary)

variable (x) in
theorem many {γ : G} (l : γ ∈ levi x.s) (o : O ∈ 𝓝 γ) :
    ∃ V ∈ 𝓝 (1 : G), ∃ c > 0, ∀ᶠ n in atTop, Many V (c * (x.p : ℝ) ^ (6 * n)) (periodic x.s x.𝒟.emb O n) := by
  obtain ⟨V, v, c, pos, h⟩ := Count.many x.isAt x.selects isOpen_interior ⟨γ, mem_interior_iff_mem_nhds.2 o, mem_levi_iff_single.1 l⟩
  refine ⟨_, G.isOpenEmbedding_toGt.continuous.tendsto' 1 1 (map_one _) v, c, pos, h.mono fun n ⟨t, sparse, card, k⟩ =>
    ⟨t, fun y m => ?_, fun y m y' m' n g k e => n ((sparse y m _ k (e ▸ m')).symm.trans e), card⟩⟩
  obtain ⟨γ, o, p⟩ := k y m
  exact ⟨⟨n, γ, y, mem_levi_iff_single.2 p.levi, p.ordinary, by rw [slopeAt_pow]; exact p.fixed⟩, (interior_subset o :), rfl, rfl⟩

theorem congruence (r : X ∈ 𝓜.v.regular) {y : CMPoint} (o : y.Ordinary x.𝒟.emb x.s) (φ) (n : ℕ) :
    (𝓢.cm y).x (𝓢.act (φ * x.frobPair ^ n) (𝓢.old X)) = (𝓢.cm y).x (𝓢.act φ (𝓢.old X)) := by
  obtain ⟨y', m⟩ := Place.Fixes.of_ordinary o φ⁻¹
  replace m : W.Moves φ.1 y' y := by simpa using m.inv
  exact (Setting.cm_moves r (m.mul (moves_pow o n))).trans (Setting.cm_moves r m).symm

variable (𝓢 O δ X) in
structure Fine : Prop where
  regular : X ∈ 𝓜.v.regular
  level : ∃ N : ℕ, ‖(N : ℚ_[x.p])‖ = 1 ∧ ∀ u ∈ G.level N, exc X (𝓜.v.act (G.toGt u) X) ≤ δ / 12
  pos : 0 < δ
  zeros : Zeros 𝓢 O (𝓢.old X) δ
  thin : Steady ((most x O).map 𝓢.cm) (𝓢.old X) δ
  separated : ∃ C : Set G, IsCompact C ∧ ∀ y y' : CMPoint, y.Ordinary x.𝒟.emb x.s → y'.Ordinary x.𝒟.emb x.s →
    exc ((𝓢.cm y).x (𝓢.old X)) ((𝓢.cm y').x (𝓢.old X)) ≤ δ → ∃ g ∈ C, G.toGt g • y = y'

variable (𝓢 O A δ δ' N ζ X) in
structure Inputs : Prop extends Fine 𝓢 O δ X where
  unit : ‖(N : ℚ_[x.p])‖ = 1
  compact : IsCompact O
  nhds : ∀ γ ∈ G.level N, O ∈ 𝓝 γ
  small : ∀ γ ∈ O, ∃ r, ∃ u ∈ G.level N, G.real r * u = γ
  steady : Steady ((most x O).map 𝓢.cm) A δ'
  unique : IsUnique N 𝓢.ρ A δ' ζ

theorem shift_conj (k) : shift x (slopeAt x.s * k * (slopeAt x.s)⁻¹) = x.frobPair ^ 3 * shift x k * (x.frobPair ^ 3)⁻¹ := by
  rw [← (commute_contraction _).inv_mul_cancel, contraction, map_mul, map_mul, map_inv]; group

theorem normalises {J : Subgroup x.pairs} (m : x.frobPair ∈ J) : slopeAt x.s ∈ Subgroup.normalizer (J.comap (shift x) : Set G) :=
  Subgroup.mem_normalizer_iff.2 fun k => by
    rw [Subgroup.mem_comap, Subgroup.mem_comap, shift_conj, mul_mem_cancel_right (inv_mem (pow_mem m 3)), mul_mem_cancel_left (pow_mem m 3)]

theorem commutator_mem (r : 𝓢.Regular A) {k : G} {z : Share 𝓢} (a : x.frobPair ∈ inertia A z) (b : x.frobPair ∈ inertia A (k⁻¹ • z)) :
    shift x (slopeAt x.s * k * (slopeAt x.s)⁻¹ * k⁻¹) ∈ inertia A z := by
  have := mul_mem (pow_mem a 3) (smul_inv_smul k z ▸ conj_mem_inertia r (inv_mem (pow_mem b 3)) k)
  rw [map_mul, shift_conj, map_inv]; simpa only [mul_assoc] using this

namespace Inputs
variable (h : Inputs 𝓢 O A δ δ' N ζ X)
include h

theorem exists_conj {𝒰 : Ultrafilter CMPoint} (l : ↑𝒰 ≤ most x O) :
    ∃ u ∈ G.level N, Tendsto (fun y => (𝓢.cm y).type) 𝒰 (𝓝 (ζ.move 𝓢.ρ (G.toGt u)).type) ∧ Tendsto (share 𝓢) 𝒰 (𝓝 (u • .of ζ)) := by
  obtain ⟨u, m, t⟩ := h.unique.exists_tendsto (𝒰 := 𝒰.map 𝓢.cm) fun t ε e => (h.steady t ε e).filter_mono (map_mono l)
  exact ⟨u, m, t, tendsto_share (ζ := ζ.move 𝓢.ρ (G.toGt u)) ((most_ordinary.filter_mono l).mono fun _ => .of_ordinary) t⟩

theorem laws (M : Multiplicity 𝓢.V) : Laws x.s x.𝒟.emb O (share 𝓢) Test.eval N := by
  have orbit {z} (m : z ∈ limits x.s x.𝒟.emb O (share 𝓢)) : ∃ u ∈ G.level N, u • Share.of ζ = z := by
    obtain ⟨𝒰, l, t⟩ := mapClusterPt_iff_ultrafilter.1 (show MapClusterPt z (most x O) (share 𝓢) from m)
    exact (h.exists_conj l).imp fun _ k => ⟨k.1, tendsto_nhds_unique k.2.2 t⟩
  have reg : 𝓢.Regular _ := Setting.regular_baseChange h.regular
  obtain ⟨N', unit, level⟩ := h.level
  refine ⟨x.integral, h.unit, share_smul, fun _ _ => Share.ext, fun g t => ⟨t.act (shift x g), fun _ => rfl⟩, h.compact, h.nhds, h.small,
    fun _ l _ => many x l, fun z m r => ?_, fun z m w m' => ?_, fun z m w m' k => ?_,
    ⟨fun z => (inertia (𝓢.old X) z).comap (shift x), fun g k z m => ?_, fun z m => ?_⟩, h.zeros.bezout M h.pos,
    N', unit, h.zeros.jacobian M h.pos (fun u m => by rw [𝓢.toAction_baseChange_eq_baseChange_act]; exact (𝓢.old.toPoint.excess_spec_le ..).trans (level u m)) h.thin fun y n o => ?_⟩
  · obtain ⟨u, a, rfl⟩ := orbit m
    rw [← mul_smul, ← (commute_real a r).eq, mul_smul]
    exact congrArg _ (Share.ext fun t => by rw [t.eval_smul_of, h.unique.real, t.eval_of])
  · obtain ⟨u, a, rfl⟩ := orbit m
    obtain ⟨v, b, rfl⟩ := orbit m'
    exact ⟨_, mul_mem b (inv_mem a), by rw [mul_smul, inv_smul_smul]⟩
  · rw [slopeAt_smul m, slopeAt_smul m', ← shift_smul k (_ • _), ← mul_smul, ← (commute_contraction k).eq, mul_smul, smul_left_cancel_iff, shift_smul]
  · rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]; exact conj_mem_inertia reg m g
  · have S := frobPair_mem m reg fun y φ o => pow_one x.frobPair ▸ congruence h.regular o φ 1
    obtain ⟨C, cpt, sep⟩ := h.separated
    exact ⟨isClosed_inertia.preimage continuous_shift, normalises S, fun k e => commutator_mem reg S (by rwa [inv_smul_eq_iff.2 e.symm]), C, cpt,
      fun g i l => mem_of_inertia m reg cpt h.pos i l sep⟩
  · simpa only [one_mul, 𝓢.act.one_apply] using congruence (𝓢 := 𝓢) h.regular o 1 n

theorem exists_ne {ξ : 𝓢.B.Pt} (m : .of ξ ∈ limits x.s x.𝒟.emb O (share 𝓢)) : ∃ g A,
    ξ.x (𝓢.ρ.toAction (G.toGt (x.s.sl g)) (𝓢.old (𝓜.act x.S (A : 𝓜.Fn.Sub Unit)))) ≠ ξ.x (𝓢.ρ.toAction (G.toGt (x.s.sl g)) (𝓢.old A)) := by
  by_contra! same
  have reg : 𝓢.Regular _ := Setting.regular_baseChange h.regular
  have S (g) : x.frobPair ∈ inertia (𝓢.old X) (x.s.sl g • Share.of ξ) := mem_inertia_of (ζ := ξ.move 𝓢.ρ (G.toGt (x.s.sl g))) reg fun φ => by
    rw [𝓢.act.mul_apply, 𝓢.act_original, 𝓢.act_original]; exact same g _
  obtain ⟨C, cpt, sep⟩ := h.separated
  obtain ⟨k, entry⟩ : ∃ k : Matrix.SpecialLinearGroup (Fin 3) ℚ_[x.p], k 0 1 = 1 := ⟨⟨!![1, 1, 0; 0, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩, rfl⟩
  have := isParabolic_of_radical (k := x.s.sl k) (H := (inertia (𝓢.old X) (.of ξ)).comap (shift x)) (isClosed_inertia.preimage continuous_shift)
    (normalises (by simpa only [_root_.map_one, one_smul] using S 1)) (fun u v => ?_) cpt fun g i l => mem_of_inertia m reg cpt h.pos i l sep
  · rw [IsParabolic, x.s.slAt_sl, entry] at this; exact one_ne_zero this.1
  have := commutator_mem (k := unip x.s (u / (((x.p : ℚ_[x.p]) ^ 3)⁻¹ - 1)) (v / (((x.p : ℚ_[x.p]) ^ 3)⁻¹ - 1))) reg (S k)
    (by rw [← sl_unip, ← map_inv, ← mul_smul, ← map_mul]; exact S _)
  rw [commutator_unip, mul_div_cancel₀ _ cube_ne, mul_div_cancel₀ _ cube_ne] at this
  simpa only [Subgroup.mem_comap, map_mul, map_inv, inv_inv, inv_smul_smul] using conj_mem_inertia reg this (x.s.sl k)⁻¹

theorem exists_limit (M : Multiplicity 𝓢.V) : ∃ 𝒰 : Ultrafilter CMPoint, ↑𝒰 ≤ most x O ∧ ∃ u ∈ G.level N, let ξ := ζ.move 𝓢.ρ (G.toGt u)
    Tendsto (fun y => (𝓢.cm y).type) 𝒰 (𝓝 ξ.type) ∧ .of ξ ∈ limits x.s x.𝒟.emb O (share 𝓢) ∧
      ∀ g : G, IsParabolic x.s g ↔ ∀ A, 𝓢.Regular A → ∀ Y, ξ.type (𝓢.ρ.toAction (G.toGt g) A, red (𝓢.incl Y)) = ξ.type (A, red (𝓢.incl Y)) := by
  obtain ⟨z, one, stab⟩ := (h.laws M).exists_limit
  obtain ⟨𝒰, l, t⟩ := mapClusterPt_iff_ultrafilter.1 (show MapClusterPt z (most x O) (share 𝓢) from one.ge rfl)
  obtain ⟨u, m, a, b⟩ := h.exists_conj l
  obtain rfl : z = .of (ζ.move 𝓢.ρ (G.toGt u)) := tendsto_nhds_unique t b
  refine ⟨𝒰, l, u, m, a, one.ge rfl, fun g => ?_⟩
  simp only [← stab, Share.ext_iff, Test.eval_smul_of, Test.eval_of, ← 𝓢.c_const]
  exact ⟨fun e A r Y => e ⟨(A, _), r, Y, rfl⟩, fun e t => let ⟨Y, c⟩ := t.2.2; c ▸ e _ t.2.1 Y⟩

end Inputs
end SteinbergRankThree.Gauss.Parabolic
