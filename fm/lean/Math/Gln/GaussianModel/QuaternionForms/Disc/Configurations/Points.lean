import Gln.GaussianModel.QuaternionForms.Disc.Defs

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {F E D R R' ι κ : Type} [VField F] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing R] [NRing R']
  {c : Const F →ᵣ R} {e : Const F →ᵣ 𝒪 E} (S : Scaling F D) {σ : D} {s s' : ℝ} {p : Pt R}

namespace Point

variable (x y : Point c)

@[simp] theorem depthAt_pt (φ : R →ᵣ 𝒪 E) : x.depthAt φ.pt = (x.map φ).depth :=
  (NHom.pt_eq_iff_depth _ _).1 (Pt.comap_eq x.hom φ.pt).symm

@[simp] theorem depthAt_comap (φ : R →ᵣ R') (p : Pt R') : x.depthAt (p.comap φ) = (x.map φ).depthAt p := by
  rw [Pt.comap_eq, depthAt_pt]; rfl

theorem depthAt_scale (h : 0 < s) : x.depthAt (p.scale s) = .ofReal s * x.depthAt p := by
  obtain ⟨a, l, u, -⟩ := Valued.Depth.exists_len_one F
  have k (q : Pt R) : x.depthAt q = q.len (x a) := by simpa [l] using! ((q.hom.comp x.hom).len_depth (.inr u)).symm
  rw [k, k, Pt.len_scale h]

@[fun_prop] theorem continuous_depthAt : Continuous x.depthAt := by
  refine continuous_iff_lower_upperSemicontinuous.2 ⟨?_, fun p T l => ?_⟩
  · obtain ⟨a, l, u, -⟩ := Valued.Depth.exists_len_one F
    convert Pt.lowerSemicontinuous_len (x a) with q
    simpa [l] using! ((q.hom.comp x.hom).len_depth (.inr u)).symm
  obtain ⟨t', -, l, m'⟩ := ENNReal.lt_iff_exists_real_btwn.1 l
  obtain ⟨t, -, l, m⟩ := ENNReal.lt_iff_exists_real_btwn.1 l
  have t0 : 0 < t := ENNReal.ofReal_pos.1 (zero_le.trans_lt l)
  have tt : t < t' := (ENNReal.ofReal_lt_ofReal_iff'.1 m).1
  have t1 := t0.trans tt
  obtain ⟨a, w⟩ := Valued.Depth.exists_int F (inv_pos.2 t1).le ((inv_lt_inv₀ t1 t0).2 tt)
  have d : (p.hom.comp x.hom).depth = .ofReal (x.depthAt p).toReal := (ENNReal.ofReal_toReal l.ne_top).symm
  have k : v (p (x a)) < (1 : ℝ) := (NHom.within_depth _ d (by simp) w).v_le.trans_lt <|
    EReal.coe_lt_coe_iff.2 ((mul_inv_lt_iff₀ t0).2 (by simpa using ENNReal.toReal_lt_of_lt_ofReal l))
  filter_upwards [Pt.upperSemicontinuous_v (x a) p _ k] with q k
  refine lt_of_not_ge fun n => k.not_ge ?_
  simpa only [mul_inv_cancel₀ t1.ne'] using! (q.hom.comp x.hom).le_v_depth (m'.le.trans n) t1.le w.le

theorem anchored (h : 0 < s) : Pt.Anchored {p | x.depthAt p = .ofReal s} := fun r r' n l => by
  obtain ⟨a, w⟩ := Valued.Depth.exists_int F (div_nonneg n h.le) (div_lt_div_of_pos_right l h)
  exact ⟨x a, fun p d => by simpa [mul_div_cancel₀, h.ne'] using (p.hom.comp x.hom).within_depth d h.le w⟩

private theorem eqAt_iff : x.EqAt y p ↔ ∀ a, p.hom (x a) = p.hom (y a) := Point.ext_iff

@[simp] theorem eqAt_pt (φ : R →ᵣ 𝒪 E) : x.EqAt y φ.pt ↔ x.map φ = y.map φ := by simp [eqAt_iff, Point.ext_iff]
@[simp] theorem eqAt_comap (φ : R →ᵣ R') (p : Pt R') : x.EqAt y (p.comap φ) ↔ (x.map φ).EqAt (y.map φ) p := by simp [eqAt_iff]

theorem eqAt_scale (h : 0 < s) : x.EqAt y (p.scale s) ↔ x.EqAt y p := by
  have k {s : ℝ} (h : 0 < s) (p : Pt R) (e : x.EqAt y p) : x.EqAt y (p.scale s) := by
    rw [Pt.scale_eq_pt h, eqAt_pt]
    exact Point.ext fun a => congrArg (Rescale.int _ s) ((eqAt_iff x y).1 e a)
  refine ⟨fun e => ?_, k h p⟩
  simpa [Pt.scale_scale (inv_pos.2 h) h, h.ne'] using k (inv_pos.2 h) _ e

theorem isClosed_eqAt : IsClosed {p | x.EqAt y p} := by
  simp only [eqAt_iff, ofPred_forall]
  exact isClosed_iInter fun a => Pt.isClosed_hom_eq _ _

end Point

namespace Scaling

theorem rks_apply (a : F) : rks s (S σ a) = rks (s / expo σ) a := by
  rw [← Valued.Depth.rks_of_le_v (S σ) (expPosition_pos σ) (fun s a h => ?_) (s / expo σ), mul_div_cancel₀ _ (discExp_ne_zero σ)]
  rw [S.v_apply, EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left h (by simp)

theorem within_apply {a : F} (h : Within s s' a) : Within (expo σ * s) (expo σ * s') (S σ a) := by
  rw [within_iff_rks] at h ⊢
  rw [S.v_apply, EReal.coe_mul, rks_apply]
  exact ⟨mul_le_mul_of_nonneg_left h.1 (by simp), by simpa using h.2⟩

theorem len_apply (a : F) : len (S σ a) = .ofReal (expo σ) * len a := by
  have k := setLIntegral_map (μ := volume) (s := Ioi (0 : ℝ)) (f := fun s => .ofReal (1 - rks s a)) (g := (· * (expo σ)⁻¹)) measurableSet_Ioi
    (by fun_prop) (by fun_prop)
  rw [Real.map_volume_mul_right (by simp)] at k
  simpa [len, rks_apply, abs_of_pos, div_eq_mul_inv, preimage_mul_const_Ioi₀] using k.symm

@[simp] theorem depth_int : (S.int σ).depth = .ofReal (expo σ) := Valued.Depth.depth_eq _ fun _ _ _ => S.len_apply _

theorem continuous_int : Continuous fun q : D × 𝒪 F => S.int q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨σ, a⟩ => 𝒪.tendsto_iff.2 fun s => ?_
  have h := ((S.continuous a σ).comp (continuousAt_fst (p := (σ, a)))) s
  have k := 𝒪.tendsto_iff.1 (continuousAt_snd (p := (σ, a))) (s / expo σ + 1)
  have c : Continuous fun q : D × 𝒪 F => s / expo q.1 := by fun_prop (disch := simp)
  refine squeeze_zero' (by simp) ?_ (by simpa only [add_zero] using k.add h)
  filter_upwards [(c.tendsto (σ, a)).eventually_le_const (lt_add_one _)] with q l
  refine le_trans ?_ (add_le_add_left (rks_mono _ l) _)
  simpa [← S.rks_apply] using rks_add_le s (S q.1 (q.2 - a)) (S q.1 a - S σ a)

@[simp] theorem depth_move (x : Point e) : (S.move σ x).depth = .ofReal (expo σ) * x.depth :=
  ((S.int σ).depth_comp x.hom (by simp)).trans (by simp [mul_comm])

@[simp] theorem depthAt_move (x : Point c) : (S.move σ x).depthAt p = .ofReal (expo σ) * x.depthAt p := S.depth_move (x.map p.hom)

theorem move_injective {x : Point e} (h : x.depth ≠ ∞) : Injective (S.move · x) := fun σ τ k => by
  have : S σ = S τ := 𝒪.opHom_ext fun a => congrArg 𝒪.val (x.hom.depth_ne_top_iff.1 h (Point.ext_iff.1 k a))
  exact mul_inv_eq_one.1 (S.faithful _ fun a => by simp [S.mul_apply, this])

end Scaling

namespace ConstResidue

variable (h : ConstResidue F)

private theorem exists_red (h : ConstResidue F) : ∃ r : 𝒪 F →ᵣ Const F, ∀ a d, r a = d ↔ rks 0 ((a : F) - d) = 0 := by
  let j : Const F →ᵣ Res F := QuaternionForms.red.comp (𝒪.ofConst F)
  have b : Bijective j := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun a e => ?_, red_surjective.forall.2 fun a => ?_⟩
    · simpa [j, red_eq_zero, rks_const] using e
    · obtain ⟨c, m, e⟩ := h a
      exact ⟨.mk c m, (red_eq_red.2 e).symm⟩
  let J := RingEquiv.ofBijective j b
  have k (x) : j (J.symm x) = x := J.apply_symm_apply x
  refine ⟨⟨J.symm.toRingHom.comp QuaternionForms.red.toRingHom, fun g a => b.1 (by simp [k])⟩, fun a d => ?_⟩
  exact J.symm_apply_eq.trans red_eq_red

@[irreducible] def red (h : ConstResidue F) : 𝒪 F →ᵣ Const F := h.exists_red.choose

theorem red_eq_iff {a : 𝒪 F} {d : Const F} : h.red a = d ↔ rks 0 ((a : F) - d) = 0 := by unfold red; exact h.exists_red.choose_spec a d
@[simp] theorem red_const (a : Const F) : h.red (𝒪.ofConst F a) = a := by simp [red_eq_iff]

@[simp] theorem rank_red (a : 𝒪 F) : ‖h.red a‖ = rks 0 (a : F) := by
  simpa [rks_const] using (rks_add_of_rks_eq_zero (h.red_eq_iff.1 (rfl : h.red a = _)) (h.red a : F)).symm

variable (c) in
@[simps] def origin : Point c := ⟨c.comp h.red, by simp⟩

@[simp] theorem map_origin (φ : R →ᵣ R') : (h.origin c).map φ = h.origin _ := rfl

@[simp] theorem move_origin : S.move σ (h.origin c) = h.origin c := Point.ext fun a => congrArg c <| h.red_eq_iff.2 <| by
  simpa [h.red_eq_iff.1 rfl] using S.rks_apply (σ := σ) (s := 0) ((a : F) - h.red a)

@[simp] theorem depth_origin : (h.origin e).depth = ∞ := (NHom.depth_eq_top_iff _).2 fun a k => by
  simp [(h.red_eq_iff (a := a) (d := 0)).2 (by simpa)]

@[simp] theorem depthAt_origin : (h.origin c).depthAt p = ∞ := h.depth_origin (e := p.hom.comp c)

theorem depth_eq_top_iff {x : Point e} : x.depth = ∞ ↔ x = h.origin e := by
  refine ⟨fun k => Point.ext fun a => ?_, fun k => k ▸ h.depth_origin⟩
  simpa [sub_eq_zero] using x.hom.depth_eq_top_iff.1 k (a - 𝒪.ofConst F (h.red a)) (h.red_eq_iff.1 rfl)

end ConstResidue
end QuaternionForms
