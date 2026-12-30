import Gln.GaussianModel.Foundations.CurveSquare.Composition.Intersections
import Gln.GaussianModel.Foundations.CurveSquare.Volume

noncomputable section
namespace GaussianFoundations.Rules.Compose
open Filter Topology MeasureTheory
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {S S' : Set Site} {x y : Factor C} {G : Family L} {A B B' K₀ K K' : L.Sub Unit}
  {R R' : Z → ℝ} {u v w : ℝ}

variable (C) in
structure Cell (S : Set Site) (G : Family L) (B B' : L.Sub Unit) (R : Z → ℝ) : Prop where
  countable : S.Countable
  good : Good C S G
  core : Core C S B
  core' : Core C S B'
  le : B ≤ B'
  fin : C.Fin R
  lies (x : Factor C) : Disjoint S x.sites → meet x.Γ id G ≤ B'
  vanishes (x : Factor C) : Disjoint S x.sites → meet x.Γ id G ≤ B ⊔ x.K R

theorem Cell.isSubbundlePair_of_cell (c : Cell C S G B B' R) : IsSubbundlePair B B' := ⟨Core.bundle_of_core c.core, Core.bundle_of_core c.core', c.le⟩

theorem integral_le_h0 (q : IsSubbundlePair B B') {f : ℝ → ℝ} (c d w : ℝ) (p : 0 ≤ f) (h : ∀ t, f t ≤ c + d * max (t + w) 0) :
    ∫ t, f t ∂slopes B B' ≤ (rk B' - rk B) * c + d * h0 B B' w := by
  have i : Integrable (fun t => d * max (t + w) 0) (slopes B B') := (((integrable_slopes q).add (integrable_const w)).pos_part).const_mul d
  refine (integral_mono_of_nonneg (.of_forall p) ((integrable_const c).add i) (.of_forall h)).trans_eq ?_
  rw [integral_add' (integrable_const c) i, integral_const, integral_const_mul, slopes_univ q, h0_eq_integral q, smul_eq_mul]

variable [C.Wide]

namespace Cell

theorem empty : Cell C ∅ ∅ ⊥ ⊤ 0 := ⟨by simp, by simp [Good], by simp, by simp, le_top, .zero, by simp, by simp⟩

theorem cons [C.Subadditive] (c : Cell C S G B B' R) (k : Cell C S' (two A K') K K' R') (d : Disjoint S S') (a : Core C S' A) (k₀ : Core C S' K₀) (l : K₀ ≤ K) :
    Cell C (S ∪ S') (G ⊻ two A K₀ ∪ {(⊥, B)} ⊻ two A K') (B ⊔ K) (B' ⊓ K' ⊔ (B ⊔ K)) (R + R') := by
  have g := (c.good.sups (.two a k₀) d).union ((Good.right c.core).sups k.good d)
  have b := Class.sup _ (Core.inl c.core S') (Core.inr k.core S)
  have s := c.countable.union k.countable; have f := (Square.Subadditive.out c.fin k.fin).1
  refine ⟨s, g, b, Class.sup _ (Class.inf _ (Core.inl c.core' _) (Core.inr k.core' _)) b, le_sup_right, f, fun x e => ?_, (g.len_iff s b f.profile).2 ?_⟩
  · rw [Set.disjoint_union_left] at e
    rw [← corner_eq c.le k.le, meet_union]
    refine inf_le_inf (le_trans ?_ (sup_le_sup (c.lies x e.1) l)) (by simp [meet, two])
    erw [meet_sups, meet, finsetInf_sup fun p m =>
      Core.indep (Class.sup _ (Core.Γ (c.good p m).1 x) (Core.inl (c.good p m).2.1 _)) k₀ (d.union_left e.2.symm)]
    exact Finset.inf_mono_fun fun p _ => by simp [two, sup_assoc]
  · filter_upwards [(c.good.len_iff c.countable c.core c.fin.profile).1 c.vanishes, (k.good.len_iff k.countable k.core k.fin.profile).1 k.vanishes,
      c.good.core_frozen, k.good.core_frozen, (Good.two a k₀).core_frozen, Core.val c.core, Core.val k.core, Core.val k.core', Core.val k₀,
      c.good.frozen_sups (.two a k₀) d, (Good.right c.core).frozen_sups k.good d] with z h h' g₁ g₂ g₃ v₁ v₂ v₃ v₄ e₁ e₂
    rw [frozen_union, e₁, e₂, frozen_singleton, bot_sup_eq, (C.val z).map_sup v₁.1 v₂.1, C.graph_add z c.fin.profile k.fin.profile]
    refine len_corner c.countable k.countable d g₁ g₂ g₃ (C.const_val v₁.1) (Core.on v₁.2) (C.const_val v₂.1) (Core.on v₂.2) ?_ ?_ h h' <;>
      simp only [frozen_two]
    exacts [inf_le_inf_left _ ((C.val z).mono v₄.1 v₃.1 (l.trans k.le)), inf_le_of_right_le ((C.val z).mono v₄.1 v₂.1 l)]

variable (c : Cell C S G B B' R)
include c

theorem h0_le (dy : Disjoint S y.sites) (p : 0 ≤ u) :
    y.width * h0 (meet id y.Γ G ⊓ y.Γ B) (meet id y.Γ G) u ≤ ∫ t, C.V R u (t + y.width) ∂slopes B B' := by
  obtain ⟨x, t, d⟩ := exists_wider C (c.countable.union y.countable)
  have m := c.good.core_right y; have n := Core.Γ c.core y
  have z := (((tendsto_h1 (isSubbundlePair_bot (Core.bundle_of_core (Class.inf _ m n)))).comp t).const_mul y.width).const_add (∫ t, C.V R u (t + y.width) ∂slopes B B')
  rw [mul_zero, add_zero] at z
  refine ge_of_tendsto z ((t.eventually_ge_atTop u).mono fun i l => ?_)
  specialize d i; dsimp; generalize x i = x at d l
  have ⟨dx, dxy⟩ := Set.disjoint_union_left.1 d
  have b := Core.off c.core dx; have b' := Core.off c.core' dx; have := Core.off c.core dy; have := Core.off c.core' dy; have := x.bundle_kernel_of_finite c.fin
  have a := (adds_layer (isSubbundlePair_bot (Y := x.K R ⊓ x.T u) (by member)) c.isSubbundlePair_of_cell
    (On.indep_compl (S := x.sites) (Class.prod _ (by member) (by member)) (Class.prod _ b.2 b'.2))).symm
  simp only [Lin.Sub.pow_unit, bot_inf_eq, sup_bot_eq] at a
  have k : (x.Γ (meet id y.Γ G) ⊔ y.Γ B) ⊓ (x.T u ⊔ y.Γ B) ≤ y.Γ (B ⊔ x.K R ⊓ x.T u ⊓ B') := by
    rw [← sup_inf_assoc_of_le _ c.le, sup_comm B, inf_sup x.indep x.indep, inf_right_comm, y.Γ_inf,
      y.Γ_sup_const (X := x.T u) x.indep, c.good.Γ_right dx dy dxy.symm, ← c.good.Γ_left dx dy dxy.symm]
    exact inf_le_inf_right _ (sup_le (y.Γ_mono (le_inf (sup_comm B _ ▸ c.vanishes x dx) (c.lies x dx))) (y.Γ_mono (le_inf le_sup_right c.le)))
  have h₁ := mul_le_mul_of_nonneg_left (excess_mono₃ k (le_refl (y.Γ B))) y.width_pos.le
  rw [excess_of_ge₂ (y.Γ_mono le_sup_left), mul_sub, y.rk_Γ (B ⊔ _), y.rk_Γ B] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (h₁.trans (sub_le_iff_le_add'.2 (h0_subadd (isSubbundlePair_bot c.isSubbundlePair_of_cell.1) a.isSubbundlePair_tensor y.width))) x.width_pos.le
  simp only [a.h0_eq, ← integral_const_mul, x.h0_K_T c.fin.1 l] at h₂
  linarith [mul_le_mul_of_nonneg_left (h0_quot_le x (Core.off m d) (Core.bundle_of_core m) (y.const_Γ B) (Core.off n d).2 p l) y.width_pos.le]

theorem excess_term_upper_bound (k : Core C S' A) (s : Disjoint S S') (dx : Disjoint (S ∪ S') x.sites) (dy : Disjoint (S ∪ S') y.sites) (d : Disjoint x.sites y.sites)
    {a a' : ℝ} (p : 0 ≤ x.width + a) (p' : 0 ≤ y.width + a') :
    x.width * y.width * exc (meet x.Γ y.Γ (G ⊻ {(A, ⊥)})) (meet x.Γ y.Γ ({(⊥, B)} ⊻ {(A, ⊥)})) ≤
      (1 - rk A) * ((rk B' - rk B) * C.V R (x.width + a) (y.width + a') + (x.width + a) * h0 B B' (-a')) +
        ((rk B' - rk B) * (y.width + a') + h0 B B' (-a')) * h0 A ⊤ (-a) := by
  have ⟨dx₁, dx₂⟩ := Set.disjoint_union_left.1 dx; have ⟨dy₁, dy₂⟩ := Set.disjoint_union_left.1 dy
  have s' := s.union_left dy₂.symm; have o := c.fin.1
  have e {G} (g : Good C S G) : meet x.Γ y.Γ (G ⊻ {(A, ⊥)}) = x.Γ (meet id y.Γ G ⊔ A) := by
    erw [← (g.sups (.left k) s).Γ_right dx dy d, meet_sups, meet,
      finsetInf_sup fun p m => Core.indep (Class.sup _ (Core.inl (g p m).1 _) (Core.Γ (g p m).2.1 y)) k s']
    simp [sup_right_comm]
  have m := c.good.core_right y; have n := Class.inf _ m (Core.Γ c.core y); have h u := c.h0_le (u := u) dy₁
  rw [e c.good, e (.right c.core), meet_singleton, id, bot_sup_eq]
  generalize meet id y.Γ G = M at *
  have q : IsSubbundlePair (M ⊓ y.Γ B) M := ⟨Core.bundle_of_core n, Core.bundle_of_core m, inf_le_left⟩
  have t := (adds_sup_pow q (Core.bundle_of_core k) (On.indep (Class.prod _ (Core.on n) (Core.on m)) (Core.on k) s')).symm
  simp only [Lin.Sub.pow_unit] at t
  have := Core.off m (dx₁.union_left d.symm); have := Core.off k dx₂; have := Core.off c.core dx₁
  have h₁ := mul_le_mul_of_nonneg_left (excess_mono₃ (le_refl (x.Γ (M ⊔ A))) (x.Γ_mono (sup_le_sup_right (inf_le_right : M ⊓ y.Γ B ≤ _) A))) x.width_pos.le
  rw [excess_of_ge₂ (x.Γ_mono t.isSubbundlePair_tensor.le), mul_sub, x.rk_Γ (M ⊔ A), x.rk_Γ (_ ⊔ A)] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (h₁.trans (sub_le_iff_le_add'.2 (h0_subadd (isSubbundlePair_bot t.isSubbundlePair_tensor.1) t.isSubbundlePair_tensor x.width))) y.width_pos.le
  rw [t.h0_eq, ← integral_const_mul, mul_left_comm, ← mul_assoc] at h₂
  rw [show (1 : ℝ) = rk (⊤ : L.Sub Unit) by simp]
  refine h₂.trans (integral_le_h0 t.left _ _ _ (fun _ => mul_nonneg y.width_pos.le (h0_nonneg q _)) fun r => ?_)
  have r₀ := le_max_right (r + -a) 0; have r₁ := le_max_left (r + -a) 0
  generalize max (r + -a) 0 = u at r₀ r₁ ⊢
  have h₃ : C.V R (x.width + a + u) (y.width + a') ≤ C.V R (x.width + a) (y.width + a') + (y.width + a') * u := by
    have := C.V_le_add o.adj (y.width + a') (le_add_of_nonneg_right r₀ : x.width + a ≤ _)
    rw [C.V_adj o, C.V_adj o, add_sub_cancel_left] at this
    exact this.trans (by gcongr; simp [p', comass_nonneg o.profile])
  have h₄ := integral_le_h0 c.isSubbundlePair_of_cell (f := fun t => C.V R (x.width + a + u) (t + y.width)) (C.V R (x.width + a + u) (y.width + a')) (x.width + a + u) (-a')
    (fun _ => C.V_nonneg o ..) fun t => by
      refine (C.V_mono o o le_rfl le_rfl (w' := y.width + a' + max (t + -a') 0) (by grind)).trans ((C.V_le_add o _ (v' := y.width + a') (by simp)).trans ?_)
      rw [add_sub_cancel_left]; gcongr; simp [add_nonneg p r₀, mass_nonneg o.profile]
  linarith [h _ (add_nonneg p r₀), mul_le_mul_of_nonneg_left (h0_mono q (by linarith : r + x.width ≤ x.width + a + u)) y.width_pos.le,
    mul_le_mul_of_nonneg_left h₃ (sub_nonneg.2 (rk_mono c.le))]

end Cell
end GaussianFoundations.Rules.Compose
