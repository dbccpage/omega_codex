import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Scaling.ScalingExtension

noncomputable section
namespace RankTwoForms.Same.Cuts.Dilation
open GaussianFoundations GaussianFoundations.Galois Maass Descent Surf Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {A B : Coeff S} {t Λ : ℝ} {d : Dilation A B t} {X Y : Sys (Fun A.k)}

variable (d) in
def Scales : Prop := ∀ ⦃X : Sys (Fun A.k)⦄ ⦃a Λ⦄, X.Over A.surf.V.const A.surf.V.field → (∀ i, 0 < a i) → 0 ≤ Λ →
  B.surf.V.hull (d.sys X) (fun i => t * a i) (t * t * Λ) = t * t * A.surf.V.hull X a Λ

namespace Scales
variable (h : d.Scales)
include h

theorem tiltHt_eq {K : (Fun A.k).Sub Unit} (k : A.surf.V.field K) (i) (l : 0 < Λ) :
    tiltHt (t * Λ) ((B.surf.V.height i).emb (d.map K)) = t * tiltHt Λ ((A.surf.V.height i).emb K) := by
  have p := d.pos
  simp only [← Norms.skewHt_self]
  refine tendsto_nhds_unique_of_eventuallyEq ((B.surf.V.tendsto_hull i (d.field k) (mul_pos p l) (mul_pos p l).le).comp (tendsto_id.const_mul_atTop p))
    ((A.surf.V.tendsto_hull i k l l.le).const_mul t) ((eventually_gt_atTop 0).mono fun b z => ?_)
  dsimp only [Function.comp, id]; rw [d.map.rk_eq k]
  obtain r | r := (exc_nonneg ⊤ K).eq_or_lt
  · simp [top_unique (excess_eq_zero₂.1 r.symm)]
  have e := h (a := Function.update (fun _ => b) i Λ) (Λ := (Λ + Λ) * b) (Sys.over_sys.2 ⟨A.surf.V.const.top, k, r⟩)
    (fun j => by rw [Function.update_apply]; positivity) (by positivity)
  rw [show d.sys (Maass.sys ⊤ K) = Maass.sys ⊤ (d.map K) by simp [Sys.map_sys _ A.surf.V.field.top k]] at e
  rw [show Function.update (fun _ => t * b) i (t * Λ) = fun j => t * Function.update (fun _ => b) i Λ j by ext; simp [Function.update_apply],
    show (t * Λ + t * Λ) * (t * b) = t * t * ((Λ + Λ) * b) by ring, e]
  field_simp

theorem tilt (x : X.Over A.surf.V.const A.surf.V.field) (i) (l : 0 < Λ) : (B.surf.V.height i).tilt (d.sys X) (t * Λ) = t * (A.surf.V.height i).tilt X Λ := by
  have n := A.surf.V.le x.source
  have a := x.kernel
  refine (Height.tilt_sys _ (d.field n) (d.field a) _).trans ((congrArg₂ _ ?_ (d.map.exc_apply_apply n a)).trans (mul_div_assoc ..))
  rw [← PHom.map_inf _ (d.field n) (d.field a), ← PHom.map_inf _ n a, h.tiltHt_eq (Class.inf _ n a) i l]

theorem fixed (x : A.surf.Fixed X) : B.surf.Fixed (d.sys X) ∧ (B.surf.cls (d.sys X)).1 = t • (A.surf.cls X).1 := by
  have p := d.pos
  have o : B.surf.V.family.Over fun _ => d.sys X := .of_forall fun _ => d.over_sys x.isOver
  have e (i) {Λ} (l : 0 < Λ) : B.surf.V.family.tilt (fun _ => d.sys X) i (t * Λ) = t * A.surf.V.family.tilt (fun _ => X) i Λ := by
    simp only [Change.tilt_family, h.tilt x.isOver i l]
  obtain ⟨y, le⟩ := o.rational (a := fun i => t * A.surf.V.family.deg (fun _ => X) i) fun i Λ =>
    (o.tilt_mono i Λ.cast_nonneg (show _ ≤ t * ((Λ + 1) / t) by rw [mul_div_cancel₀ _ p.ne']; simp)).trans <| by
      rw [e i (by positivity)]; gcongr; exact x.over.tilt_le_of_nat (Varieties.Rational.tilt_le x i) (by positivity)
  refine ⟨y, funext fun i => ?_⟩
  rw [Pi.smul_apply, Fixed.cls_fst y, x.cls_fst]
  refine (le i).antisymm ((le_div_iff₀' p).1 (ciSup_le fun Λ => (x.over.tilt_mono i Λ.cast_nonneg (le_add_of_nonneg_right zero_le_one)).trans ?_))
  rw [le_div_iff₀' p, ← e i (by positivity)]
  exact o.tilt_le_of_nat (y.tilt_le i) (by positivity)

theorem sq (x : A.surf.Fixed X) : dot (B.surf.cls (d.sys X)) (B.surf.cls (d.sys X)) = t * t * dot (A.surf.cls X) (A.surf.cls X) := by
  have p := d.pos
  have : B.surf.V.family.vol (B.surf.V.family.cls fun _ => d.sys X) = t * t * A.surf.V.family.vol (A.surf.V.family.cls fun _ => X) :=
    Cycles.volume_unique (B.surf.V.family.isInter.volume (h.fixed x).1) fun Λ l ε z => by
      have v : A.surf.V.family.HasVolume _ (A.surf.V.family.vol _) := A.surf.V.family.isInter.volume x
      have lim : Tendsto (· / t) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
        ⟨((continuous_id.div_const t).tendsto' _ _ (by simp)).mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun _ q => div_pos q p⟩
      filter_upwards [lim.eventually (v (Λ / (t * t)) (by positivity) (ε / (t * t)) (by positivity)), self_mem_nhdsWithin] with η v (q : 0 < η)
      filter_upwards [v, eventually_gt_atTop 0] with m v r
      have e := h (a := fun _ => η / t * m) (Λ := Λ / (t * t) * m ^ 2) (x.isOver.pow m) (fun _ => by positivity) (by positivity)
      simp only [← mul_assoc, mul_div_cancel₀ _ p.ne', mul_div_cancel₀ _ (mul_pos p p).ne', Sys.map_pow _ A.surf.V.le x.isOver] at e
      simp only [Pi.pow_def, Variety.hullAt_family, Fintype.card_fin] at v ⊢
      rw [le_div_iff₀' (mul_pos p p)] at v
      refine le_of_eq_of_le ?_ v
      nth_rw 2 [← abs_of_pos (mul_pos p p)]
      rw [← abs_mul, e, mul_sub, mul_min_of_nonneg _ _ (mul_pos p p).le, mul_div_cancel₀ _ (mul_pos p p).ne', mul_div_assoc]
  simp only [Varieties.vol_eq_dot, Varieties.dot_apply, ← dot_cls] at this
  linarith

theorem inner (x : A.surf.Fixed X) (y : A.surf.Fixed Y) :
    inner ℝ (t⁻¹ • (B.surf.cls (d.sys X)).2) (t⁻¹ • (B.surf.cls (d.sys Y)).2) = inner ℝ (A.surf.cls X).2 (A.surf.cls Y).2 := by
  have p := d.pos
  have s := h.sq (x.mul y)
  simp only [Sys.map_mul _ A.surf.V.le x.isOver y.isOver, cls_mul x y, cls_mul (h.fixed x).1 (h.fixed y).1, dot_add_left, dot_add_right, h.sq x, h.sq y,
    dot_comm (B.surf.cls (d.sys Y)) (B.surf.cls (d.sys X)), dot_comm (A.surf.cls Y) (A.surf.cls X)] at s
  replace s : dot (B.surf.cls (d.sys X)) (B.surf.cls (d.sys Y)) = t * t * dot (A.surf.cls X) (A.surf.cls Y) := by linarith
  simp only [dot, (h.fixed x).2, (h.fixed y).2, Pi.smul_apply, smul_eq_mul] at s
  rw [real_inner_smul_left, real_inner_smul_right]; field_simp; linarith

theorem exists_acts : ∃ g, d.Acts g := by
  have i (X Y : {X // A.surf.Fixed X}) := h.inner X.2 Y.2
  let u (X : {X // A.surf.Fixed X}) := t⁻¹ • (B.surf.cls (d.sys X)).2
  let p := Finsupp.linearCombination ℝ fun X : {X // A.surf.Fixed X} => (A.surf.cls X).2
  let q := Finsupp.linearCombination ℝ u
  change ∀ X Y, Inner.inner ℝ (u X) (u Y) = _ at i
  have dense : DenseRange p := Prim.induction (P := (· ∈ (LinearMap.range p).topologicalClosure)) isClosed_closure (fun X => subset_closure <| by
    obtain ⟨Y, y, e⟩ := range_cls.subset (Set.mem_range_self (f := A.surf.cls) X)
    exact ⟨.single ⟨Y, y⟩ 1, by simp [p, e]⟩) (fun _ _ => add_mem) fun t _ => Submodule.smul_mem _ t
  have norm v : ‖q v‖ = ‖p v‖ := by
    simp only [norm_eq_sqrt_real_inner, p, q, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left, inner_smul_right, i]
  refine ⟨q.extendOfIsometry dense norm, fun X x => ⟨(h.fixed x).1, Prod.ext (h.fixed x).2 ((inv_smul_eq_iff₀ d.pos.ne').1 ?_)⟩⟩
  simpa only [p, q, Finsupp.linearCombination_single, one_smul] using (q.extendOfIsometry_eq dense norm (.single ⟨X, x⟩ 1)).symm

end Scales
end RankTwoForms.Same.Cuts.Dilation
