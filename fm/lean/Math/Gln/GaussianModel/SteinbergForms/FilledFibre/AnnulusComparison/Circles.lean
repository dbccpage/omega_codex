import Gln.GaussianModel.SteinbergForms.Sheets.GenericPointOffGraphs
import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.BaseFunctions.ColumnsNearGraph
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.PackedFamilies

noncomputable section
namespace SteinbergForms
open GaussianFoundations Maass RankTwoForms ValuedField MeasureTheory Filter Topology Set Filling Filling.Stokes
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Roots Rim ell_gt ell_gt_zero)
open scoped NNReal
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {𝒦 : Ultrafilter ℕ} {P : Sheets.Power K 𝒦} {j : ℕ} {c : Rim}

theorem Leaf.Roots.size_of_nnnorm_eq_power {y : Roots ℂ_[ℓ]} {d : ℝ} (h : ‖y‖₊ = Leaf.pw d) : y.size = (1 - (ℓ : ℝ)⁻¹) * d := by
  rw [Roots.size, ← coe_nnnorm, h, Limit.coe_power₂, Real.logb_rpow ell_gt_zero ell_gt.ne', neg_mul_neg]

def Leaf.Rim.HasKind (c : Rim) (j : ℕ) : Prop := Roots.log c.centre ≠ 0 ∧ ∃ d > 1, c.size 0 = Leaf.pw d ∧ |Real.logb ℓ ((1 - (ℓ : ℝ)⁻¹) * d) - j| < 2 / 3

namespace Sheets.Fibre
variable (F : Fibre P)

def IsGeneric (c : Rim) : Prop := ∀ k x, ∀ᶠ i in P.inner k, ‖Roots.up (F.pt (k, i)) - x‖₊ = c.size x

def About (y : Roots Cl) (d : ℚ) : Prop := (∀ i, ‖F.pt i - y‖ ≤ Leaf.pw d) ∧ P.Spread F.pt (Leaf.pw d)

theorem norm_times (j : ℕ) (y : Roots Cl) : ‖(ℓ : ℚ_[ℓ]) ^ j • y‖ = ‖y‖ ^ (ℓ : ℝ) ^ j := by rw [Roots.norm_smul (by simp [NeZero.ne])]; simp

@[simps pt] def times (j : ℕ) : Fibre P where
  pt i := (ℓ : ℚ_[ℓ]) ^ j • F.pt i
  small i := by
    grw [norm_times, Real.rpow_le_self_of_le_one (norm_nonneg _) (Roots.norm_lt_one _).le (one_le_pow₀ ell_gt.le)]; exact F.small i
  spread := let ⟨r, p, h⟩ := F.spread; ⟨r ^ (ℓ : ℝ) ^ j, by positivity, fun k x => (h k (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • x)).mono fun _ l => by
    grw [l, ← norm_times, smul_sub, smul_inv_smul₀ (by simp [NeZero.ne])]⟩

variable {F} {y : Roots Cl} {d : ℚ}

theorem About.times (h : F.About y d) (j : ℕ) : (F.times j).About ((ℓ : ℚ_[ℓ]) ^ j • y) (d * ℓ ^ j) := by
  rw [About, show (Leaf.pw (d * ℓ ^ j : ℚ) : ℝ) = (Leaf.pw d : ℝ) ^ (ℓ : ℝ) ^ j by simp only [Limit.coe_power₂, ← Real.rpow_mul ell_gt_zero.le]; simp]
  exact ⟨fun i => by grw [times_pt, ← smul_sub, norm_times, h.1 i], fun k x => (h.2 k (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • x)).mono fun _ l => by
    grw [l, ← norm_times, smul_sub, smul_inv_smul₀ (by simp [NeZero.ne])]; rfl⟩

theorem off_times (h : Local.Off (range F.pt) Roots.up) (j) : Local.Off (range (F.times j).pt) Roots.up := by
  obtain ⟨⟨R, l, a⟩, c, p, b⟩ := h
  refine ⟨⟨R, l, forall_mem_range.2 fun i => le_trans ?_ (a _ ⟨i, rfl⟩)⟩, ‖(ℓ : ℚ_[ℓ]) ^ j‖ * c, mul_pos (norm_pos_iff.2 (by simp [NeZero.ne])) p, forall_mem_range.2 fun i => ?_⟩
  · rw [Roots.norm_up, Roots.norm_up, times_pt, norm_times]; exact Real.rpow_le_self_of_le_one (norm_nonneg _) (Roots.norm_lt_one _).le (one_le_pow₀ ell_gt.le)
  · grw [b _ ⟨i, rfl⟩, times_pt, _root_.map_smul, _root_.map_smul, norm_smul]

theorem About.exists_isGeneric_size_eq_max (h : F.About y d) (o : Local.Off (range F.pt) Roots.up) (p : 0 < d) :
    ∃ c, F.IsGeneric c ∧ Roots.log c.centre ≠ 0 ∧ c.size 0 = max ‖y‖₊ (Leaf.pw d) := by
  obtain ⟨i⟩ := nonempty_of_neBot (P.inner 0).1
  have tri {a b : Roots ℂ_[ℓ]} (l : ‖a - b‖₊ ≤ Leaf.pw d) (x) : max ‖a - x‖₊ (Leaf.pw d) ≤ max ‖b - x‖₊ (Leaf.pw d) :=
    max_le (by grw [← sub_add_sub_cancel' b x a, IsUltrametricDist.nnnorm_add_le_max, l]) le_sup_right
  have e (i x) : max ‖Roots.up (F.pt i) - x‖₊ (Leaf.pw d) = max ‖Roots.up y - x‖₊ (Leaf.pw d) :=
    have l : ‖Roots.up (F.pt i) - Roots.up y‖₊ ≤ Leaf.pw d := by rw [← _root_.map_sub, Roots.nnnorm_up]; exact h.1 i
    (tri l x).antisymm (tri (by rwa [← nnnorm_neg, neg_sub]) x)
  obtain ⟨_, q, k⟩ := o.off
  refine ⟨⟨Roots.up (F.pt (0, i)), d, p⟩, fun k x => ?_, norm_pos_iff.1 (q.trans_le (k _ ⟨(0, i), rfl⟩)), by simpa [Rim.size] using e (0, i) 0⟩
  rw [Rim.size, ← nnnorm_neg (x - _), neg_sub]
  suffices ∀ᶠ a in P.inner k, Leaf.pw d ≤ ‖Roots.up (F.pt (k, a)) - x‖₊ from this.mono fun a l => (max_eq_left l).symm.trans ((e (k, a) x).trans (e (0, i) x).symm)
  by_cases! n : ∀ a, Leaf.pw d ≤ ‖Roots.up (F.pt (k, a)) - x‖₊; · exact .of_forall n
  obtain ⟨b, n⟩ := n
  refine (h.2 k (F.pt (k, b))).mono fun a l => (le_max_iff.1 (le_trans ?_ (IsUltrametricDist.nnnorm_add_le_max (Roots.up (F.pt (k, a)) - x)
    (-(Roots.up (F.pt (k, b)) - x))))).resolve_right
    (by rw [nnnorm_neg]; exact n.not_ge)
  rw [neg_sub, sub_add_sub_cancel, ← _root_.map_sub, Roots.nnnorm_up]; exact l

theorem OnCircle.exists_isGeneric_hasKind {M : ℕ} (h : F.OnCircle M) (o : Local.Off (range F.pt) Roots.up) (l : 1 ≤ M) (j) : ∃ c, (F.times j).IsGeneric c ∧ c.HasKind j := by
  have two : (2 : ℝ) ≤ ℓ := mod_cast (Fact.out : ℓ.Prime).two_le
  have a : F.About Roots.unity (ℓ ^ M) := by simpa [About, Limit.coe_power₂, radius] using And.intro h.near h.spread
  obtain ⟨c, g, z, e⟩ := (a.times j).exists_isGeneric_size_eq_max (off_times o j) (by have := NeZero.pos ℓ; positivity)
  have u : ‖(Roots.unity : Roots Cl)‖ = (ℓ : ℝ) ^ (-(ℓ / (ℓ - 1)) : ℝ) := by
    have := Roots.size_unity (K := Cl); have : (0 : ℝ) < ℓ - 1 := by linarith
    rw [eq_comm, ← Real.logb_eq_iff_rpow_eq ell_gt_zero ell_gt.ne' (by simp)]; simp only [Roots.size] at *; field_simp at *; linarith
  have q : (0 : ℝ) < ℓ - 1 := by linarith
  refine ⟨c, g, z, ℓ / (ℓ - 1) * ℓ ^ j, one_lt_mul_of_lt_of_le ((one_lt_div q).2 (by simp)) (one_le_pow₀ ell_gt.le), ?_, ?_⟩
  · rw [e, show ‖(ℓ : ℚ_[ℓ]) ^ j • (Roots.unity : Roots Cl)‖₊ = Leaf.pw (ℓ / (ℓ - 1) * ℓ ^ j) from
      NNReal.eq (by rw [coe_nnnorm, norm_times, u, Limit.coe_power₂, ← Real.rpow_mul ell_gt_zero.le, neg_mul])]
    refine max_eq_left (Leaf.negPower_anti ?_); push_cast; gcongr ?_ * _
    exact (div_le_self ell_gt_zero.le (by linarith)).trans (le_self_pow₀ ell_gt.le (by omega))
  rw [show (1 - (ℓ : ℝ)⁻¹) * (ℓ / (ℓ - 1) * ℓ ^ j) = ℓ ^ j by field_simp]; simp [Real.logb_pow, Real.logb_self_eq_one ell_gt]

variable (K) in
theorem exists_middle (free : (𝒦 : Filter ℕ) ≤ atTop) (big : 9 ≤ ℓ) :
    ∃ (F : Fibre (.plain K free)) (c : Rim), Local.Off (range F.pt) Roots.up ∧ F.IsGeneric c ∧ ∀ j ≤ 1, c.HasKind j := by
  have q : 2⁻¹ < 1 - (ℓ : ℝ)⁻¹ := by rify at big; grw [← big]; norm_num
  have s : 3 ≤ √ℓ := Real.le_sqrt_of_sq_le (mod_cast big)
  have near : ∀ᶠ d in 𝓝 (√ℓ / (1 - (ℓ : ℝ)⁻¹)), d ∈ Ioo (1 : ℝ) ℓ ∧ Real.logb ℓ ((1 - (ℓ : ℝ)⁻¹) * d) ∈ Ioo (1 / 3) (2 / 3) := by
    have p : 0 < 1 - (ℓ : ℝ)⁻¹ := by linarith
    refine .and (Ioo_mem_nhds ((one_lt_div p).2 (by linarith [inv_pos.2 ell_gt_zero])) ((div_lt_iff₀ p).2 (by nlinarith [Real.mul_self_sqrt ell_gt_zero.le, ell_gt_zero])))
      ((ContinuousAt.logb (by fun_prop) (by positivity)).eventually (Ioo_mem_nhds ?_ ?_)) <;> beta_reduce <;>
      rw [mul_div_cancel₀ _ p.ne', Real.sqrt_eq_rpow, Real.logb_rpow ell_gt_zero ell_gt.ne'] <;> norm_num
  obtain ⟨d, ⟨one, lt⟩, lo, hi⟩ := Rat.denseRange_cast.mem_nhds near
  have pd : 0 < d := Rat.cast_pos.1 (one_pos.trans one)
  obtain ⟨π, r⟩ := Leaf.exists_scalar (d / ℓ)
  replace r : ‖π‖ = (ℓ : ℝ) ^ (-(d / ℓ) : ℝ) := by simpa [Limit.coe_power₂] using congrArg NNReal.toReal r
  obtain ⟨x, e⟩ := Roots.exists_apply_one (c := 1 + π) (by simpa [r] using Real.rpow_lt_one_of_one_lt_of_neg ell_gt (neg_neg_of_pos (div_pos (one_pos.trans one) ell_gt_zero)))
  have n : ‖(ℓ : ℚ_[ℓ]) ^ 1 • x‖ = Leaf.pw d := by
    rw [norm_times, Circles.norm_eq, e, add_sub_cancel_left, r, ← Real.rpow_mul ell_gt_zero.le, Limit.coe_power₂]; · simp
    rw [e, add_sub_cancel_left, r, ← Real.rpow_neg_one]; exact Real.rpow_lt_rpow_of_exponent_lt ell_gt (neg_lt_neg ((div_lt_one ell_gt_zero).2 lt))
  have p : (0 : ℝ) < Leaf.pw d := by simp
  obtain ⟨F, a, b⟩ := exists_fibre (K := K) free (c := 0) (norm_pos_iff.1 (p.trans_eq n.symm)) (by simp)
    ((pow_le_of_le_one (norm_nonneg _) (Roots.norm_lt_one _).le two_ne_zero).trans (by
      rw [n, Limit.coe_power₂, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le ell_gt.le (by linarith)))
  rw [n] at a b
  obtain ⟨G, le, s, off⟩ := F.exists_off p b
  obtain ⟨c, g, z, e⟩ := About.exists_isGeneric_size_eq_max (y := 0) ⟨fun i => let ⟨j, e⟩ := le ⟨i, rfl⟩; e ▸ a j, s⟩ off pd
  exact ⟨G, c, off, g, fun j l => ⟨z, d, one, by simp [e], abs_lt.2 (by rify at l; constructor <;> linarith [j.cast_nonneg (α := ℝ)])⟩⟩

end Sheets.Fibre

namespace Filling.Stokes
variable [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} [IsTopologicalGroup G]
  [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] [m.AtLeastTwo] {S : Shared L} {U : Set Site}

variable (L) in
theorem exists_setting_off (c : U.Countable) : ∃ L' : Setting K (m + 1) Γ G, L'.toG = L.toG ∧ L'.toSL = L.toSL ∧ Disjoint U L'.sites := by
  obtain ⟨T, -, i, d⟩ := Stage.exists_room c
  obtain ⟨p, -, l⟩ := Limit.exists_perm_into (T := T) countable_empty L.countable (by simpa)
  exact ⟨L.translate p 1 1, rfl, rfl, d.mono_right ((L.transport p 1 1).sites_eq.trans_le (by simpa using l))⟩

theorem exists_shared_off (c : U.Countable) (d : Disjoint U L.sites) : ∃ S : Shared L, Disjoint U (S.room 4) := by
  obtain ⟨S⟩ : Nonempty (Shared L) := inferInstance
  obtain ⟨T, -, i, k⟩ := Stage.exists_room (c.union L.countable)
  rw [disjoint_union_left] at k
  obtain ⟨p, f, l⟩ := Limit.exists_perm_into (T := T) L.countable (S.countable 4) (by rwa [k.2.symm.sdiff_eq_left])
  exact ⟨⟨⟨S.two, ⟨(p '' S.room ·), fun _ _ l => image_mono (S.room.mono l)⟩, (congrArg _ S.room_zero).trans (Site.image_of_fix f), fun k => (S.countable k).image p,
    fun k => ((S.infinite k).image p.injective.injOn).mono (image_sdiff p.injective ..).le, S.unit, S.unit_pos, S.leaves⟩, S.back, S.unit_eq, S.leaves_eq, S.full⟩,
    ((d.mono_right inter_subset_right).union_right k.1).mono_right l⟩

theorem _root_.SteinbergForms.Sheets.Fibre.IsGeneric.built {F : Sheets.Fibre P} (h : F.IsGeneric c) (X : Indexed F) (Z R d b e) : (Built.of (S := S) X Z R d b e).IsGeneric c := h

variable {B : Fin 2 → Built 𝒦 S}

theorem Passage.packs {X : Region L} (P : Passage B X) : Crossing.Fibres.Packs P.annulus := fun k p U c => by
  have : Nonempty (Fin k) := ⟨0, p⟩
  obtain ⟨Q⟩ := FilledFibreForms.nonempty_packing (K := K) (ι := Fin k) ((L.countable.union X.countable).union c)
  have off {a : Bop K} (o : a.On (L.sites ∪ X.sites ∪ U)ᶜ) : a.On (L.sites ∪ X.sites)ᶜ ∧ a.On Uᶜ := by rw [compl_union] at o; exact ⟨o.mono inter_subset_left, o.mono inter_subset_right⟩
  have mem {a : Bop K} (o) (n : ‖a‖ ≤ 1) : X.incl (X.const a o) ∈ X.ring.sec 0 := Region.mem_sec (c := countable_empty) (zero_mem _)
    (Region.ge_anti (fun _ => by simp) (Region.const_mem o (o.mono (by simp)) (Bop.deep_zero_iff.2 n)))
  refine ⟨fun j => ⟨_, mem (off (Q.on_u j)).1 (Q.norm_u j)⟩, fun j => ⟨_, mem (off (Q.on_w j)).1 (Q.norm_w j)⟩, fun i => ?_⟩
  let V := (B i).V
  refine ⟨⟨fun j => limitBoundedOperator V fun _ => Q.u j, fun j => limitBoundedOperator V fun _ => Q.w j, limitBoundedOperator V fun _ => Q.q, fun j => norm_limitBoundedOperator_le V (.of_forall fun _ => Q.norm_u j),
    fun j => norm_limitBoundedOperator_le V (.of_forall fun _ => Q.norm_w j), fun j => on_limitBoundedOperator V (.of_forall fun _ => (off (Q.on_u j)).2),
    fun j => on_limitBoundedOperator V (.of_forall fun _ => (off (Q.on_w j)).2), fun j => by rw [← limitBoundedOperator_mul V, Q.w_u], fun n => by rw [← limitBoundedOperator_mul V, Q.w_u_ne n, limitBoundedOperator_zero], ?_, ?_⟩,
    eventually_all.2 fun _ => ((P.isLimit i).incl _).and ((P.isLimit i).incl _)⟩
  · simp only [← limitBoundedOperator_mul V (.const _) (.const _)]; rw [← limitBoundedOperator_sum V _ (a := fun j _ => Q.u j * Q.w j), Q.sum, limitBoundedOperator_one]
  refine (congrArg _ ?_).trans Q.rank_q
  exact tendsto_nhds_unique (Bop.tendsto_len _) ((Bop.tendsto_len Q.q).congr fun t => congrArg (· / t) (tendsto_const_nhds_iff.1 (tendsto_len_limitBoundedOperator V t (.const Q.q))))

theorem exists_passage (free : (𝒦 : Filter ℕ) ≤ atTop) {c : Fin 2 → Rim} (gen : ∀ i, (B i).IsGeneric (c i)) (kind : ∀ i, (c i).HasKind j) :
    ∃ (A : _) (Z : AnnulusStageData L A), Nonempty (Passage B (S.region Z 𝒦 free)) ∧ Chow.Stocks S.back (S.region Z 𝒦 free) ∧
      (∀ i, ∀ 𝒟 ⊇ Chow.inward (m + 1), Chow.Surrounds A (c i) 𝒟) ∧ ∀ y ∈ A.set 0, Cover.Points.HasKind j y := by
  choose off d one size near using kind
  have q : 0 < 1 - (ℓ : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ ell_gt)
  have iff {d : ℝ} (p : 0 < d) : |Real.logb ℓ ((1 - (ℓ : ℝ)⁻¹) * d) - j| < 2 / 3 ↔
      (ℓ : ℝ) ^ (j - 2 / 3 : ℝ) / (1 - (ℓ : ℝ)⁻¹) < d ∧ d < (ℓ : ℝ) ^ (2 / 3 + j : ℝ) / (1 - (ℓ : ℝ)⁻¹) := by
    rw [div_lt_iff₀' q, lt_div_iff₀' q, ← Real.lt_logb_iff_rpow_lt ell_gt (mul_pos q p), ← Real.logb_lt_iff_lt_rpow ell_gt (mul_pos q p), abs_lt]; grind
  obtain ⟨A, ⟨g⟩, h⟩ := exists_geometry (c := c) (lo := Leaf.pw ((ℓ : ℝ) ^ (2 / 3 + j : ℝ) / (1 - (ℓ : ℝ)⁻¹))) (hi := Leaf.pw (max 1 ((ℓ : ℝ) ^ (j - 2 / 3 : ℝ) / (1 - (ℓ : ℝ)⁻¹))))
    (fun i => have k := (iff (one_pos.trans (one i))).1 (near i); size i ▸ ⟨Leaf.powNeg_lt_powNeg_iff.2 k.2, Leaf.powNeg_lt_powNeg_iff.2 (max_lt (one i) k.1)⟩) (finite_range (c · |>.centre))
  obtain ⟨Z, ruled, full, -⟩ := exists_ruled A S.back Nat.AtLeastTwo.prop (fun _ => ∅) (by simp) (by simp)
  refine ⟨A, Z, nonempty_passage B g free gen ruled, ⟨full⟩, fun i 𝒟 sub => ⟨off i, ?_, 3⁻¹, 1, by simp, by norm_num, ?_,
    fun y k => ?_, fun z k => sub ?_⟩, fun y k => ⟨log_ne_of_mem k le_rfl, ?_⟩⟩
  · obtain ⟨r, k, p⟩ := ((Make.eventually_disc A 0).and self_mem_nhdsWithin).exists
    exact ⟨⟨r, le_of_lt p⟩, p, fun y m => le_of_not_ge fun l => (h _ (k y m _ ((norm_sub_rev ..).trans_le l))).1 ⟨i, rfl⟩⟩
  · exact_mod_cast (one i).trans_le (Leaf.negPower_le_negPower.1 (le_sup_right.trans (size i).le))
  · rw [sub_eq_add_neg]; refine (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le ((h y k).2.2.le.trans (by simp)) ?_)
    simpa using (le_sup_left.trans (size i).le).trans (Leaf.negPower_anti (one i).le)
  · have := (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le k (((nnnorm_neg _).trans_le (le_sup_left.trans (size i).le)).trans
      (Leaf.negPower_anti (by push_cast; linarith [one i]))))
    simpa [Chow.inward, Limit.coe_power₂] using NNReal.coe_le_coe.2 this
  have e := (Limit.pw_neg_logb_of_pos (nnnorm_pos.2 (Roots.ne_of_log (log_ne_of_mem k le_rfl)))).symm
  obtain ⟨a, b⟩ := (h y k).2
  rw [e, Leaf.powNeg_lt_powNeg_iff] at a b; rw [max_lt_iff] at b
  exact Roots.size_of_nnnorm_eq_power e ▸ ((iff (one_pos.trans b.1)).2 ⟨b.2, a⟩).le

end Filling.Stokes
end SteinbergForms
