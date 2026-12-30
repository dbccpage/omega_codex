import Gln.GaussianModel.QuaternionForms.Position.Gradient.FibreProduct

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Walls
open scoped ENNReal ContDiff Quaternion RightActions
set_option linter.unusedSectionVars false

def part (s : Fin 4) : ℍ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  ⟨⟨fun q => ![q.re, q.imI, q.imJ, q.imK] s, fun _ _ => by fin_cases s <;> rfl⟩, fun _ _ => by fin_cases s <;> rfl⟩

def unit : Fin 4 → ℍ := ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

theorem part_apply (s) (q : ℍ) : part s q = ![q.re, q.imI, q.imJ, q.imK] s := rfl
theorem sum_part (q : ℍ) : ∑ s, part s q • unit s = q := by ext <;> simp [Fin.sum_univ_four, part_apply] <;> simp [unit]

variable {D C X X' : Type} [TopologicalSpace C] [MeasurableSpace C] [Layered C] [SecondCountableTopology C]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X] {H : Set (X → ℝ≥0∞)} [Boxed H] {V : Set X} {Y : Cut H V}
  [TopologicalSpace X'] [MeasurableSpace X'] [BorelSpace X'] [T2Space X'] [SigmaCompactSpace X'] {H' : Set (X' → ℝ≥0∞)} [Boxed H'] {p q : X' → X}
  {W : Cut H' (p ⁻¹' V ∩ q ⁻¹' V)} {G : Y.Gradient} {π : X → C} {G' : W.Gradient}
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Cylinder D C] {P : Profile D} {K K' : Set ℝ} {φ χ : C → ℝ} {α : ℝ → ℝ}

variable (G π) in
def slope (φ : C → ℝ) (x : X) : ℍ := Real.exp (level (π x)) • herm (eta G π x) (G.d (fun x => φ (π x)) x)

theorem Covers.integrableOn_slope (c : Covers G π) (k : IsCompact K) (f : Sm H V π φ) : IntegrableOn (slope G π φ) (shell V π K) G.μ :=
  (integrableOn_herm G (c.isCompact k) (fun _ => And.left) (fun _ m => smoothAt_log (c.affine m.1)) fun x m => f.2 x m.1).continuousOn_smul
    (fun _ m => (c.affine m.1).smoothAt.continuousAt.continuousWithinAt) (c.isCompact k)

namespace Couples
variable (c : Couples D G π G') (k : IsCompact K) (f : Sm H V π φ) (s : Supp K φ)
include c k f s

theorem affineAt_U {x} (m : x ∈ V) (o : level (π x) ∈ clear P K) : AffineAt H (fun x => Real.exp (level (π x) / 2) * U P φ (π x)) x := by
  obtain ⟨A, i, e⟩ := c.U_eq (P := P) k f.1 s
  exact (c.affineAt k i m o).congr (((c.tendsto m).eventually ((isOpen_clear k).mem_nhds o)).mono fun x n => by simp [e _ n])

theorem smoothAt_U {x} (m : x ∈ V) (o : level (π x) ∈ clear P K) : SmoothAt H (fun x => U P φ (π x)) x := by
  simpa [Real.exp_neg] using ((c.rad (α := fun τ => Real.exp (-(τ / 2))) (by fun_prop)).smooth x m).mul (c.affineAt_U k f s m o).smoothAt

theorem orthogonal (k' : IsCompact K') (o : K' ⊆ clear P K) (g : Sm H V π χ) (t : Supp K' χ) {h : X → ℝ} (a : ∀ x ∈ shell V π K', AffineAt H h x) :
    Null (G.μ.restrict (shell V π K')) fun x => χ (π x) • herm (G.d (fun x => U P φ (π x)) x - eta G π x <• pot G π P K (slope G π φ) (π x)) (G.d h x) := by
  have sf : SmoothOn H (fun x => φ (π x)) (shell V π K) := fun x m => f.2 x m.1
  have sg : SmoothOn H (fun x => χ (π x)) (shell V π K') := fun x m => g.2 x m.1
  have sh : SmoothOn H h (shell V π K') := fun x m => (a x m).smoothAt
  have su : SmoothOn H (fun x => U P φ (π x)) (shell V π K') := fun x m => c.smoothAt_U k f s m.1 (o m.2)
  have bf : SmoothOn H' (fun x => φ (π (p x))) (box V p q π (K ×ˢ K')) := fun x m => c.smooth_left (f.2 _ m.1.1)
  have bg : SmoothOn H' (fun x => χ (π (q x))) (box V p q π (K ×ˢ K')) := fun x m => c.smooth_right (g.2 _ m.1.2)
  have bh (x) (m : x ∈ box V p q π (K ×ˢ K')) : AffineAt H' (fun x => h (q x)) x := c.fibre.pulls'.affineAt (a _ ⟨m.1.2, m.2.2⟩)
  have bk : SmoothOn H' (fun x => ker P (π (p x)) (π (q x))) (box V p q π (K ×ˢ K')) := fun x m => c.smooth_ker m.1 (o m.2.2 _ m.2.1)
  have ck : ContinuousOn (fun z : C × C => ker P z.1 z.2) ((level ⁻¹' K) ×ˢ (level ⁻¹' K')) := fun z m => (Cylinder.continuousAt_ker (o m.2 _ m.1)).continuousWithinAt
  have cf := f.1
  have cg := g.1
  have cu : ContinuousOn (uncurry fun a b : C => Real.exp (level a) * (ker P a b * φ a)) _ := .mul (by fun_prop) (ck.mul (by fun_prop))
  have cv : ContinuousOn (uncurry fun a b : C => χ b * (ker P a b * Real.exp (level a))) _ := .mul (by fun_prop) (ck.mul (by fun_prop))
  obtain ⟨iu, eu⟩ := (c.transfer k k' cu sf sg sh).1
  obtain ⟨iv, ev⟩ := (c.transfer k k' cv sf sg sh).2
  have one : Null (G.μ.restrict (shell V π K')) _ := ⟨iu.fun_add iv, by
    rw [integral_add iu iv, ← eu, ← ev, ← integral_add (c.integrableOn_box k k' cu bg fun x m => (bh x m).smoothAt)
      (c.integrableOn_box k k' cv bf fun x m => (bh x m).smoothAt), ← (c.null (k.prod k') (fun x m => (bk x m).mul ((bf x m).mul (bg x m))) bh
        fun x n => by rcases not_and_or.1 n with n | n; exacts [by simp [s _ n], by simp [t _ n]]).2]
    refine setIntegral_congr_ae (c.isCompact_box (k.prod k')).measurableSet ?_
    filter_upwards [c.rigid k k' o, G'.mul (fun x => ker P (π (p x)) (π (q x))) fun x => φ (π (p x)) * χ (π (q x)),
      G'.mul (fun x => φ (π (p x))) fun x => χ (π (q x))] with x r u v m
    simp only [Pi.mul_def] at u v
    rw [(u (bk x m) ((bf x m).mul (bg x m))).1, (v (bf x m) (bg x m)).1, r m]
    simp only [add_herm, smul_herm, zero_herm]; module⟩
  have two : Null (G.μ.restrict (shell V π K')) fun x => herm (G.d ((fun x => χ (π x)) * fun x => U P φ (π x)) x) (G.d h x) := by
    obtain ⟨i, -, e⟩ := G.green (f := (fun x => χ (π x)) * fun x => U P φ (π x)) c.curve (c.isCompact k') (fun _ => And.left) (fun x m => (sg x m).mul (su x m)) sh
      (G.ae_mem.mono fun x m n => by simp [t _ fun k => n ⟨m, k⟩])
    refine Null.restrict ⟨i, e.trans ?_⟩ ?_
    · rw [integral_eq_zero_of_ae]; · simp
      filter_upwards [G.ae_mem, G.Δ_affine h] with x m z
      by_cases n : level (π x) ∈ K'
      exacts [by simp [z (a x ⟨m, n⟩)], by simp [t _ n]]
    filter_upwards [G.ae_mem, c.d_supp (f := fun a => χ a * U P φ a) k'.isClosed fun a n => by simp [t a n]] with x m z n
    simp [Pi.mul_def, z fun k => n ⟨m, k⟩]
  refine (two.sub one).congr ((ae_restrict_iff' (c.isCompact k').measurableSet).2 ?_)
  filter_upwards [G.mul (fun x => χ (π x)) fun x => U P φ (π x)] with y e m
  have : ∫ x in shell V π K, (χ (π y) * (ker P (π x) (π y) * Real.exp (level (π x)))) • herm (G.d (fun x => φ (π x)) x) (eta G π x) ∂G.μ =
      χ (π y) • star (pot G π P K (slope G π φ) (π y)) := by
    let L : ℍ →L[ℝ] ℍ := LinearMap.toContinuousLinearMap ⟨⟨star, star_add⟩, Quaternion.star_smul⟩
    refine .trans ?_ ((χ (π y) • L).integral_comp_comm (c.integrableOn_ker_smul_shell k (c.integrableOn_slope k f) (o m.2)))
    congr 1; funext x; simp [L, slope, mul_smul]; module
  rw [(e (sg y m) (su y m)).1, this, c.integral_shell (w := fun a => ker P a (π y) * φ a) ((((continuousOn_ker (o m.2)).mul cf.continuousOn).integrableOn_compact
    (isCompact_level k)).integrable_of_forall_notMem_eq_zero fun a n => by simp [s a n]).1 fun a n => by simp [s a n]]
  simp only [add_herm, sub_herm, smul_herm, op_smul_herm, smul_mul_assoc, one_mul, U]; module

theorem d_U (k' : IsCompact K') (o : K' ⊆ clear P K) :
    ∀ᵐ x ∂G.μ, level (π x) ∈ K' → G.d (fun x => U P φ (π x)) x = eta G π x <• pot G π P K (slope G π φ) (π x) := by
  obtain ⟨β, b, t, b0, bk⟩ := exists_cutoff_pos k' (isOpen_clear k) o
  have b' := b.mul (α := fun τ => Real.exp (-τ)) (by fun_prop)
  have t' : (tsupport fun τ => β τ * Real.exp (-τ)) ⊆ _ := tsupport_mul_subset_left.trans t
  have z {a : C} (n : level a ∉ tsupport β) := image_eq_zero_of_notMem_tsupport n
  have i := c.integrableOn_slope k f
  have one := c.orthogonal k f s b.compact t (c.rad (b.mul (α := fun τ => Real.exp (-(τ / 2))) (by fun_prop)).smooth).1 (fun _ n => by simp [z n])
    fun x m => c.affineAt_U k f s m.1 (t m.2)
  have two := c.orthogonal k f s b.compact t ((Sm.const 2⁻¹).mul (c.smooth_U₂ k f.1 s b'.smooth t')) (fun _ n => by simp [z n]) fun x m => c.affine m.1
  have three (j) := c.orthogonal k f s b.compact t (c.sm k ((part j).integrable_comp i) b'.smooth t' fun b o => c.map_potential_clm k i o (part j))
    (fun _ n => by simp [z n]) fun x m => c.affine m.1
  have mb := (c.isCompact b.compact).measurableSet
  have := ((one.sub two).sub (Null.sum fun j => (three j).mul (unit j))).ae
    (r := fun x => β (level (π x)) * ‖G.d (fun x => U P φ (π x)) x - eta G π x <• pot G π P K (slope G π φ) (π x)‖ ^ 2)
    (fun x => mul_nonneg (b0 _) (sq_nonneg _)) ((ae_restrict_iff' mb).2 ?_)
  · filter_upwards [(ae_restrict_iff' mb).1 this, G.ae_mem] with x e m n
    simpa [bk _ n, sub_eq_zero] using e ⟨m, subset_closure (bk _ n)⟩
  have half := c.rad (α := fun τ => Real.exp (τ / 2)) (by fun_prop)
  filter_upwards [G.mul (fun x => Real.exp (level (π x) / 2)) fun x => U P φ (π x), half.eq, (c.rad Real.contDiff_exp).eq] with x u v w m
  simp only [Pi.mul_def] at u
  rw [(u (half.smooth x m.1) (c.smoothAt_U k f s m.1 (t m.2))).1, v, w, ((hasDerivAt_id' _).div_const 2).exp.deriv, Real.deriv_exp]
  generalize pot G π P K (slope G π φ) (π x) = g
  generalize G.d (fun x => U P φ (π x)) x = d
  obtain ⟨θ, rfl⟩ : ∃ θ, d = θ + eta G π x <• g := ⟨_, (sub_add_cancel ..).symm⟩
  have := congr((herm θ (eta G π x) * $(sum_part g)).re)
  simp only [add_sub_cancel_right, Vec.op_smul_coe, herm_add, herm_smul, herm_op_smul, Fin.sum_univ_four, mul_add, mul_smul_comm, smul_mul_assoc,
    Quaternion.re_sub, Quaternion.re_add, Quaternion.re_smul, smul_eq_mul, Real.exp_neg, re_herm, real_inner_self_eq_norm_sq] at this ⊢
  rw [← this]; field_simp; ring

theorem has (a : ContDiff ℝ ∞ α) (t : tsupport α ⊆ clear P K) : Has G π (fun b => α (level b) * U P φ b)
    fun b => (deriv α (level b) * U P φ b) • 1 + α (level b) • pot G π P K (slope G π φ) b := by
  refine ⟨c.smooth_U₂ k f.1 s a t, ((c.smooth_U₂ k f.1 s (smooth_deriv a) (tsupport_deriv_subset.trans t)).1.smul continuous_const).add
    (continuous_level_smul a.continuous fun _ m => c.continuousAt_potential_of_integrableOn k (c.integrableOn_slope k f) (t m)), ?_⟩
  filter_upwards [G.ae_mem, c.d_supp isClosed_closure (supp_level_mul α (U P φ)), (c.rad a).eq, G.mul (fun x => α (level (π x))) fun x => U P φ (π x),
    ae_all_iff.2 fun n : ℕ => c.d_U k f s ((isCompact_closedBall 0 n).inter_right isClosed_closure) (inter_subset_right.trans t)] with x m z r u d
  by_cases n : level (π x) ∈ tsupport α
  · refine (u ((c.rad a).smooth x m) (c.smoothAt_U k f s m (t n))).1.trans ?_
    rw [r, d _ ⟨Nat.le_ceil (dist _ _), n⟩]; simp [add_smul, smul_smul, add_comm, mul_comm]
  · simp [z n, image_eq_zero_of_notMem_tsupport n, deriv_of_notMem_tsupport n]

end Couples
end QuaternionForms.Position
