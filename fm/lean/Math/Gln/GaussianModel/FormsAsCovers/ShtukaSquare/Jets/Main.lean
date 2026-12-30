import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Jets.ThetaRows
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Volumes
namespace FormsAsCovers.Blur.Thin
open Grand GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Function MeasureTheory 𝔸 Matrix HaarGroup Set Pointwise
open Curves (V)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {W : ℝ} {l : Filter (Frame (Sht (matrices L) n) (FarGroup n) (V n))}

variable (W l) in
structure IsThinBase : Prop where
  pos : 0 < W
  frame : ∀ᶠ T in l, T ∈ (Sht.line (matrices L) n).frames ∧ T.width = W ∧ T.K 0 = ⊤
  sum_le (s : Sight n (Sht (matrices L) n)) : IsLegLineHeight s → ∃ C > 0, ∀ (α : Profile (FarGroup n)) (χ : Test (Fin n) ℝ), (∀ u, α (shift u) = χ u) →
    ∀ A : Finset (V n), (A : Set (V n)).PairwiseDisjoint α.about → 2 * (A.card * α.mass) ≤ W → ∀ Λ > 0,
      ∀ᶠ T in l, ∑ a ∈ A, tiltHt Λ (s.emb (T.K (α.about a))) ≤ C * (W + wiener χ)

variable (L n) in
theorem exists_thinBase (p : 0 < W) : ∃ l : Filter (Frame (Sht (matrices L) n) (FarGroup n) (V n)), l.NeBot ∧ IsThinBase W l := by
  obtain ⟨S⟩ : Nonempty (Stage (matrices L) n) := inferInstance
  obtain ⟨l, fresh, _, base⟩ := Curves.exists_sharp S.generated S.full S.pointed
  have whole : ∀ᶠ T in l, _ := fresh Base.fresh_frame
  obtain ⟨U, u⟩ : ∃ U : _ → Frame (Sht (matrices L) n) (FarGroup n) (V n), ∀ᶠ T in l, (U T ∈ (Sht.line (matrices L) n).frames ∧ (U T).width = W ∧ (U T).K 0 = ⊤) ∧
      ∀ ψ, S.ext.emb ((U T).K (((Level.ofEquiv (.refl _) W p).profile ψ).about 0)) = S.flow.emb W (T.K (ψ.about S.var.base)) := by
    refine Eventually.choice (r := fun T (U : Frame _ _ _) => (U ∈ (Sht.line (matrices L) n).frames ∧ U.width = W ∧ U.K 0 = ⊤) ∧
      ∀ ψ, S.ext.emb (U.K (((Level.ofEquiv (.refl _) W p).profile ψ).about 0)) = S.flow.emb W (Frame.K T (ψ.about S.var.base))) (whole.mono fun T ⟨m, w, top⟩ => ?_)
    obtain ⟨T', m', maps⟩ := S.frame_log p m
    obtain ⟨U, mem, width, -, -, K⟩ := Maass.Descent.exists_frame_below (Sht.isGeneric _ n).isFull_line S.ext m'.1 (S.base ▸ S.isOver.const_eq ▸ m'.2)
    have e ψ : S.ext.emb (U.K (((Level.ofEquiv (.refl _) W p).profile ψ).about 0)) = S.flow.emb W (T.K (ψ.about S.var.base)) := by
      rw [K, ← S.base]; exact (((S.pointed p).maps m m' maps).K ψ).symm
    exact ⟨U, ⟨mem, by rw [width, maps.width, w, Level.scale_ofEquiv _ _ _ (.id _), mul_one], S.ext.emb.isometry.injective (by simpa [top] using e 0)⟩, e⟩
  refine ⟨l.map U, inferInstance, p, u.mono fun _ => And.left, fun s line => ?_⟩
  obtain ⟨h, rfl, A, z, rows⟩ := line.exists_lens S
  obtain ⟨c, base, sharp⟩ := base h
  obtain ⟨T', takes⟩ := h.exists_frames (T := id) p (whole.mono fun _ => And.left)
  have c0 := one_pos.trans_le (base p takes).one_le
  refine ⟨c * (2 * A + 1) + 1, by positivity, fun α χ e B d wide Λ q => eventually_map.2 ?_⟩
  have apart : Pairwise (Disjoint on fun a : B => (α.about (shift a.1)).about h.var.base) := fun a b ne => Grand.Jets.disjoint_of_free h.free <|
    Divisor.disjoint_def.2 fun g => by
      have := Divisor.disjoint_def.1 (d a.2 b.2 (Subtype.coe_ne_coe.2 ne)) (shift.symm g)
      simp only [about_shift, Divisor.about_group_apply, ← div_eq_mul_inv] at this ⊢; exact this
  filter_upwards [u, whole, takes, (rows.hasPoles z h.free e fun a : B => a.1).sum_le (sharp W p T' takes) (base p takes) apart (by simpa using wide) q p] with T u m t k
  have same (ψ : Profile (FarGroup n)) : (S.sight h).emb ((U T).K (ψ.about 0)) = h.height.emb ((T' T).K (ψ.about h.var.base)) := by
    rw [← Relabel.profile_profile (.refl _) p ψ]
    exact (congrArg (h.rationalConstantsEmbedding ·) (u.2 _)).trans (congrArg (h.height.emb ·) (((h.takes_after S.pointed h.takes p).maps m.1 t.1 t.2).K _))
  simp only [← same] at k
  simp only [Divisor.about_about, shift_smul, add_zero, Fintype.card_coe] at k
  have := wiener_nonneg χ
  rw [← Finset.sum_coe_sort]; refine k.trans ?_
  linarith [mul_le_mul_of_nonneg_left wide (mul_nonneg c0.le z), show 0 ≤ c * A * W + (c + 1) * wiener χ by positivity]

theorem exists_cover {X Y : Type*} [PartialOrder Y] [OrderBot Y] (f : X → Y) (N : Finset X) (k : ℕ) (h : ∀ A ⊆ N, (A : Set X).PairwiseDisjoint f → A.card ≠ k) :
    ∃ A : Finset X, A.card ≤ k ∧ ∀ x ∈ N, ∃ a ∈ A, x = a ∨ ¬Disjoint (f x) (f a) := by
  classical
  obtain ⟨A, m, max⟩ := (N.powerset.filter fun A : Finset X => (A : Set X).PairwiseDisjoint f).exists_max_image Finset.card ⟨∅, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at m max
  refine ⟨A, not_lt.1 fun lt => ?_, fun x mem => ?_⟩
  · obtain ⟨B, sub, e⟩ := Finset.exists_subset_card_eq lt.le
    exact h B (sub.trans m.1) (m.2.subset sub) e
  by_contra! far
  have := max (insert x A) ⟨Finset.insert_subset mem m.1, Finset.coe_insert x A ▸ m.2.insert fun a i _ => (far a i).2⟩
  simp [Finset.card_insert_of_notMem fun i => (far x i).1 rfl] at this

namespace IsThinBase
variable (h : IsThinBase W l) {s : Sight n (Sht (matrices L) n)} (line : IsLegLineHeight s) {α₀ : Profile (FarGroup n)} (smooth : α₀ ∈ Base.smooth n) (pos : 0 < α₀.mass)

def _root_.FormsAsCovers.Blur.Thin.Fits (W : ℝ) (α₀ α : Profile (FarGroup n)) : Prop :=
  2 * α.mass ≤ W ∧ ∃ g : GL (Fin n) 𝔸, ∀ u, α (shift u) = α₀ (shift (g.1 *ᵥ u))

include h line smooth pos

theorem volume_le : ∃ C > 0, ∀ α, Fits W α₀ α → ∀ B, IsCompact B → ∀ Λ > 0,
    ∀ᶠ T in l, volume {a ∈ B | C * α.mass < tiltHt Λ (s.emb (T.K (α.about a)))} ≤ .ofReal C := by
  classical
  obtain ⟨C, C0, sum⟩ := h.sum_le s line
  obtain ⟨χ, eχ⟩ : ∃ χ : Test (Fin n) ℝ, ∀ u, α₀ (shift u) = χ u := ⟨⟨_, smooth⟩, fun _ => rfl⟩
  have c : HasCompactSupport χ := funext eχ ▸ α₀.hasCompactSupport.comp_homeomorph shift
  obtain ⟨D, compact, sub⟩ := exists_compact_superset ((c.isCompact.add c.isCompact.neg).insert 0)
  have W0 := h.pos; have := wiener_nonneg χ
  obtain ⟨c, c0, big⟩ : ∃ c > 0, 4 * (C * (W + wiener χ)) < c * W := ⟨4 * (C * (W + wiener χ)) / W + 1, by positivity, by rw [add_mul, div_mul_cancel₀ _ W0.ne']; linarith⟩
  refine ⟨c + 1 + W / α₀.mass * volume.real (D + D), by positivity, fun α ⟨wide, g, e⟩ B b Λ q => ?_⟩
  have e' u : α (shift u) = (g⁻¹ • χ) u := by rw [e, eχ, Test.act_apply, inv_inv]
  have mass : α.mass = (absDet g)⁻¹ * α₀.mass := by rw [mass_eq e', Test.integral_act, mass_eq eχ]; simp
  have d0 := absDet_pos g
  have m0 : 0 < α.mass := by rw [mass]; positivity
  obtain ⟨N, -, net⟩ := b.elim_nhds_subcover (fun b => {a | g.1 *ᵥ (a - b) ∈ D ∧ Λ * (2 * (W⁻¹ * (α - α.about (shift (a - b))).mass)) ≤ α.mass}) fun b _ =>
    Eventually.and (Continuous.tendsto' (f := fun a => g.1 *ᵥ (a - b)) (by fun_prop) b 0 (by simp) (mem_interior_iff_mem_nhds.1 (sub (mem_insert ..))))
      ((((α.tendsto_mass_about.comp (Continuous.tendsto' (f := fun a => shift (a - b)) (by fun_prop) b 1 (by rw [sub_self]; rfl))).const_mul W⁻¹).const_mul 2).const_mul Λ
        |>.eventually_le_const (by simpa))
  have k₁ := (le_div_iff₀ (by positivity)).1 (Nat.floor_le (a := W / (2 * α.mass)) (by positivity))
  have k₂ := (div_lt_iff₀ (by positivity)).1 (Nat.lt_floor_add_one (W / (2 * α.mass)))
  have k₃ : (1 : ℝ) ≤ ⌊W / (2 * α.mass)⌋₊ := mod_cast (Nat.one_le_floor_iff _).2 ((one_le_div (by positivity)).2 wide)
  generalize ⌊W / (2 * α.mass)⌋₊ = k at *
  filter_upwards [h.frame, (N.powerset.filter fun A : Finset (V n) => (A : Set (V n)).PairwiseDisjoint α.about ∧ A.card = k).eventually_all.2 fun A m =>
    sum α _ e' A (Finset.mem_filter.1 m).2.1 (by rw [(Finset.mem_filter.1 m).2.2]; linarith) Λ q] with T ⟨_, w, top⟩ sum
  have unit : T.unit = W⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [top, w, W0.le] using (T.rk_K 0).symm)
  obtain ⟨A, card, cover⟩ := exists_cover α.about {b ∈ N | c * α.mass ≤ tiltHt Λ (s.emb (T.K (α.about b)))} k fun A sub d card => by
    have := (Finset.card_nsmul_le_sum _ _ _ fun a m => (Finset.mem_filter.1 (sub m)).2).trans
      (sum A (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (sub.trans (Finset.filter_subset ..)), d, card⟩))
    rw [wiener_act, card, nsmul_eq_mul] at this
    linarith [mul_le_mul_of_nonneg_left (show W ≤ 4 * (k * α.mass) by nlinarith) c0.le]
  refine le_trans (b := volume (⋃ b ∈ A, (· + -b) ⁻¹' ((g.1 *ᵥ ·) ⁻¹' (D + D : Set (V n))))) (measure_mono ?_) ((measure_biUnion_finset_le ..).trans ?_)
  · intro a ⟨m, bad⟩
    obtain ⟨b, m, near, small⟩ := mem_iUnion₂.1 (net m)
    have d : dist (T.K (α.about a)) (T.K (α.about b)) ≤ 2 * (W⁻¹ * (α - α.about (shift (a - b))).mass) := by
      have := Frames.excess_kernel_about_le T (α.about (shift (a - b))) α b
      rw [Divisor.about_about, shift_smul, sub_add_cancel] at this
      simpa [dist_eq_two_mul_excess, T.rk_K, unit] using this
    have t := tiltHt_le_add q.le (s.emb (T.K (α.about a))) (s.emb (T.K (α.about b)))
    grw [Emb.dist_eq, d, small] at t
    obtain ⟨x, i, meet⟩ := cover b (Finset.mem_filter.2 ⟨m, by linarith [show 0 ≤ W / α₀.mass * volume.real (D + D) * α.mass by positivity]⟩)
    refine mem_iUnion₂.2 ⟨x, i, _, near, g.1 *ᵥ (b - x), interior_subset (sub (meet.imp (by simp +contextual) fun meet => ?_)), by
      dsimp only; rw [← mulVec_add]; congr 1; abel⟩
    simp only [Divisor.disjoint_def, about_shift, e, eχ, not_forall, not_or] at meet
    obtain ⟨y, h₁, h₂⟩ := meet
    exact ⟨_, subset_tsupport _ h₂, _, neg_mem_neg.2 (subset_tsupport _ h₁), by simp only [mulVec_sub]; abel⟩
  simp only [measure_preimage_add_right, Finset.sum_const, nsmul_eq_mul]
  rw [← Measure.map_apply (Continuous.measurable (by fun_prop)) (compact.add compact).measurableSet, map_mulVec_volume, Measure.smul_apply, smul_eq_mul,
    ← ofReal_measureReal (compact.add compact).measure_ne_top, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_add_of_nonneg_of_le (by positivity) ?_)
  rw [← mul_assoc]; gcongr
  grw [le_div_iff₀ pos, mul_assoc, ← mass, card]; linarith

theorem far_le : ∃ C > 0, ∀ ε > 0, ∃ B, IsCompact B ∧ ∀ δ ν, Curves.Far B δ ν → ∀ α, Fits W α₀ α → ∀ Λ > 0,
    ∀ᶠ T in l, ν.real {a | C * α.mass < tiltHt Λ (s.emb (T.K (α.about a)))} ≤ δ + ε := by
  obtain ⟨C, C0, vol⟩ := h.volume_le line smooth pos
  refine ⟨C, C0, fun ε p => ?_⟩
  obtain ⟨B, -, b, big⟩ := MeasurableSet.exists_lt_isCompact (μ := (volume : Measure (V n))) (r := .ofReal (C / (ε / 2))) .univ (by simp)
  replace big : C / (ε / 2) < volume.real B := (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) b.measure_ne_top).1 big
  refine ⟨B, b, fun δ ν far α fits Λ q => ?_⟩
  have := far.prob
  obtain ⟨K, -, k, tight⟩ := MeasurableSet.exists_isCompact_sdiff_lt (μ := ν) .univ (by simp) (ε := .ofReal (ε / 2)) (by simpa)
  filter_upwards [vol α fits K k Λ q] with T vol
  have c : Continuous fun a => tiltHt Λ (s.emb (T.K (α.about a))) := (LipschitzWith.of_le_add_mul' Λ (tiltHt_le_add q.le)).continuous.comp <|
    s.emb.continuous.comp (by simpa [comp_def] using (T.continuous_K α 0).comp shift.continuous)
  have few := Curves.TranslateVolumeLe.far (S := {a ∈ K | C * α.mass < tiltHt Λ (s.emb (T.K (α.about a)))})
    (fun w => (measure_mono fun _ => And.right).trans ((measure_preimage_add _ w _).trans_le vol)) far b
    (k.measurableSet.inter (measurableSet_lt measurable_const c.measurable)) C0.le
  have := le_of_mul_le_mul_right (few.trans ((div_lt_iff₀' (half_pos p)).1 big).le) (big.trans' (by positivity))
  refine ((measureReal_mono (s₂ := {a ∈ K | C * α.mass < tiltHt Λ (s.emb (T.K (α.about a)))} ∪ univ \ K) (by grind)).trans (measureReal_union_le ..)).trans ?_
  linarith [show ν.real (univ \ K) < _ from ENNReal.toReal_lt_of_lt_ofReal tight]

theorem mean_le : ∃ C > 0, ∀ Λ > 0, ∃ δ > 0, ∃ B, IsCompact B ∧ ∀ ν, Curves.Far B δ ν → ∀ α, Fits W α₀ α →
    ∀ᶠ T in l, Integrable (fun a => tiltHt Λ (s.emb (T.K (α.about a)))) ν ∧ ∫ a, tiltHt Λ (s.emb (T.K (α.about a))) ∂ν ≤ C * α.mass := by
  obtain ⟨C, C0, bound⟩ := h.far_le line smooth pos
  have W0 := h.pos
  refine ⟨C + 2, by positivity, fun Λ q => ⟨W / Λ, by positivity, (bound (W / Λ) (by positivity)).imp fun B => .imp_right fun bound ν far α fits => ?_⟩⟩
  have := far.prob; have m0 := α.mass_nonneg
  filter_upwards [bound _ ν far α fits Λ q, h.frame] with T bad ⟨_, w, top⟩
  have unit : T.unit = W⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [top, w, W0.le] using (T.rk_K 0).symm)
  have c : Continuous fun a => tiltHt Λ (s.emb (T.K (α.about a))) := (LipschitzWith.of_le_add_mul' Λ (tiltHt_le_add q.le)).continuous.comp <|
    s.emb.continuous.comp (by simpa [comp_def] using (T.continuous_K α 0).comp shift.continuous)
  have le a : tiltHt Λ (s.emb (T.K (α.about a))) ≤ Λ / W * α.mass := (Base.tiltHt_le_target q.le _).trans_eq <| by
    rw [Emb.rk_eq, T.rk_K_of_le (by rw [Divisor.mass_about, w]; linarith [fits.1]), unit, w, Divisor.mass_about]; field
  have m := measurableSet_lt (measurable_const (a := C * α.mass)) c.measurable
  have i : Integrable (fun a => tiltHt Λ (s.emb (T.K (α.about a)))) ν := .of_mem_Icc 0 _ c.aemeasurable (.of_forall fun a => ⟨tiltHt_nonneg q.le _, le a⟩)
  have j := (integrable_const (μ := ν) (Λ / W * α.mass)).indicator m
  refine ⟨i, (integral_mono i ((integrable_const (C * α.mass)).add j) fun a => ?_).trans ?_⟩
  · simp only [Pi.add_apply, indicator_apply, mem_ofPred_eq]; split <;> linarith [le a, mul_nonneg C0.le m0]
  grw [integral_add' (integrable_const _) j, integral_indicator_const _ m, smul_eq_mul, bad]
  simp only [integral_const, probReal_univ, one_smul]; exact le_of_eq (by field)

end IsThinBase
end FormsAsCovers.Blur.Thin
