import Gln.GaussianModel.QuaternionForms.Position.Gradient.AffinePotential

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Walls
open scoped ENNReal ContDiff Quaternion
set_option linter.unusedSectionVars false

structure Null {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℍ) : Prop where
  integrable : Integrable f μ
  eq : ∫ x, f x ∂μ = 0

namespace Null
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℍ}

theorem congr (a : Null μ f) (e : f =ᵐ[μ] g) : Null μ g := ⟨a.1.congr e, integral_congr_ae e ▸ a.2⟩
theorem sub (a : Null μ f) (b : Null μ g) : Null μ fun x => f x - g x := ⟨a.1.sub b.1, by simp [integral_sub a.1 b.1, a.2, b.2]⟩
theorem mul (a : Null μ f) (c : ℍ) : Null μ fun x => f x * c := ⟨a.1.mul_const c, by simp [integral_mul_const_of_integrable a.1, a.2]⟩

theorem sum {ι : Type} [Fintype ι] {f : ι → X → ℍ} (a : ∀ i, Null μ (f i)) : Null μ fun x => ∑ i, f i x :=
  ⟨integrable_finsetSum _ fun i _ => (a i).1, by simp [integral_finsetSum _ fun i _ => (a i).1, fun i => (a i).2]⟩

theorem restrict (a : Null μ f) {K : Set X} (z : ∀ᵐ x ∂μ, x ∉ K → f x = 0) : Null (μ.restrict K) f :=
  ⟨a.1.restrict, (setIntegral_eq_integral_of_ae_compl_eq_zero z).trans a.2⟩

theorem ae (a : Null μ f) {r : X → ℝ} (n : 0 ≤ r) (e : ∀ᵐ x ∂μ, (f x).re = r x) : r =ᵐ[μ] 0 := by
  let Λ : ℍ →L[ℝ] ℝ := ⟨QuaternionAlgebra.reₗ _ _ _, Quaternion.continuous_re⟩
  refine (integral_eq_zero_iff_of_nonneg n ((Λ.integrable_comp a.1).congr e)).1 ?_
  rw [← integral_congr_ae e]; exact (Λ.integral_comp_comm a.1).trans (by simp [a.2])

end Null

theorem exists_cutoff_pos {K N : Set ℝ} (k : IsCompact K) (o : IsOpen N) (s : K ⊆ N) :
    ∃ χ, Cutoff χ ∧ tsupport χ ⊆ N ∧ (∀ x, 0 ≤ χ x) ∧ ∀ x ∈ K, χ x ≠ 0 := by
  obtain ⟨V, o, s, t, c⟩ := exists_open_between_and_isCompact_closure k o s
  obtain ⟨χ, rfl, d, r⟩ := o.exists_contDiff_support_eq (n := ⊤)
  exact ⟨χ, ⟨d, c⟩, t, fun x => (r ⟨x, rfl⟩).1, s⟩

variable {D C X X' : Type} [TopologicalSpace C] [MeasurableSpace C] [Layered C]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X] {H : Set (X → ℝ≥0∞)} [Boxed H] {V : Set X} {Y : Cut H V}
  [TopologicalSpace X'] [MeasurableSpace X'] [BorelSpace X'] [T2Space X'] [SigmaCompactSpace X'] {H' : Set (X' → ℝ≥0∞)} [Boxed H'] {p q : X' → X}
  {W : Cut H' (p ⁻¹' V ∩ q ⁻¹' V)} (G : Y.Gradient) (π : X → C) (G' : W.Gradient)

theorem integrableOn_herm {K : Set X} {f g : X → ℝ} (k : IsCompact K) (s : K ⊆ V) (a : SmoothOn H f K) (b : SmoothOn H g K) :
    IntegrableOn (fun x => herm (G.d f x) (G.d g x)) K G.μ :=
  ((G.memLp_d k s a).norm.integrable_mul (G.memLp_d k s b).norm).mono'
    (Continuous.comp_aestronglyMeasurable₂ (g := herm) continuous_herm (G.measurable_d f).aestronglyMeasurable (G.measurable_d g).aestronglyMeasurable)
    (.of_forall fun x => norm_herm_le (α := G.d f x) (β := G.d g x))

variable [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Cylinder D C]

variable (D) in
structure Couples (_ : W.Gradient) : Prop extends Linear D G π where
  fibre : W.IsFibreProduct Y Y p q (fun x => level (π x)) fun x => level (π x)
  weighted {φ f h} : Carries H' φ f → tsupport φ ⊆ p ⁻¹' V ∩ q ⁻¹' V → (∀ x ∈ tsupport φ, AffineAt H' h x) →
    W.Ω (φ * fun x => Real.exp (2 * level (π (p x)) - level (π (q x)))) f h = 0
  affine₂ {P : Profile D} {x} : p x ∈ V → q x ∈ V → Off P (level (π (p x)) - level (π (q x))) →
    AffineAt H' (fun x => Real.exp ((level (π (p x)) + level (π (q x))) / 2) * ker P (π (p x)) (π (q x))) x
  scale {P : Profile D} {χ β : ℝ → ℝ} : Cutoff χ → Cutoff β → (∀ d ∈ tsupport β, Off P d) → ∫ τ, χ τ = 0 →
    ∫ z, χ (level z.1) * (β (level z.1 - level z.2) * ker P z.1 z.2 ^ 2) ∂(vol C).prod (vol C) = 0

variable (V p q) in
def box (S : Set (ℝ × ℝ)) : Set X' := {x | (p x ∈ V ∧ q x ∈ V) ∧ (level (π (p x)), level (π (q x))) ∈ S}

variable {G π G'} {P : Profile D} {S : Set (ℝ × ℝ)} {K K' : Set ℝ} {x : X'} {α : ℝ → ℝ}

theorem continuous_ratio_mul {β : ℝ → ℝ} (c : Continuous β) (o : ∀ d ∈ tsupport β, Off P d) :
    Continuous fun z : C × C => β (level z.1 - level z.2) * ker P z.1 z.2 ^ 2 :=
  continuous_of_tsupport fun z m => .mul (by fun_prop) <| .pow (Cylinder.continuousAt_ker (o _ <|
    (show Continuous fun z : C × C => level z.1 - level z.2 by fun_prop).closure_preimage_subset (support β) (tsupport_mul_subset_left m))) 2

theorem herm_self_smul (v : Vec) : herm v v = ‖v‖ ^ 2 • 1 := by rw [herm_self, ← Quaternion.coe_mul_eq_smul, mul_one]

theorem Covers.integral_shell (c : Covers G π) {w : C → ℝ} (m : AEStronglyMeasurable w (vol C)) (s : Supp K w) :
    ∫ x in shell V π K, (Real.exp (level (π x)) * w (π x)) • ‖eta G π x‖ ^ 2 • (1 : ℍ) ∂G.μ = (∫ a, w a ∂vol C) • 1 := by
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero (G.ae_mem.mono fun x m n => by simp [s (π x) fun k => n ⟨m, k⟩]), ← c.integral m, ← integral_smul_const]
  congr 1; funext x; simp only [smul_eq_mul]; module

namespace Couples
variable (c : Couples D G π G')
include c

theorem smooth_left {f : X → ℝ} (a : SmoothAt H f (p x)) : SmoothAt H' (fun x => f (p x)) x := c.fibre.pulls.smoothAt a
theorem smooth_right {f : X → ℝ} (a : SmoothAt H f (q x)) : SmoothAt H' (fun x => f (q x)) x := c.fibre.pulls'.smoothAt a
theorem level_left (m : p x ∈ V) : SmoothAt H' (fun x => level (π (p x))) x := c.smooth_left (smoothAt_log (c.affine m))
theorem level_right (m : q x ∈ V) : SmoothAt H' (fun x => level (π (q x))) x := c.smooth_right (smoothAt_log (c.affine m))

theorem tendsto_levels (m : p x ∈ V ∧ q x ∈ V) :
    Tendsto (fun x => (level (π (p x)), level (π (q x)))) (boxes H' x) (𝓝 (level (π (p x)), level (π (q x)))) :=
  ((c.tendsto m.1).comp (c.fibre.pulls.tendsto x)).prodMk_nhds ((c.tendsto m.2).comp (c.fibre.pulls'.tendsto x))

theorem isCompact_box (k : IsCompact S) : IsCompact (box V p q π S) := by
  have l := c.fibre.proper.isCompact_preimage ((c.compact (k.image continuous_fst)).prod (c.compact (k.image continuous_snd)))
  convert l.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed
    (fun x m => ((c.level_left m.1.1).prodMk (c.level_right m.2.1)).continuousAt.continuousWithinAt) l.isClosed k.isClosed) inter_subset_left using 1
  exact Set.ext fun x => ⟨fun m => ⟨⟨⟨m.1.1, _, m.2, rfl⟩, m.1.2, _, m.2, rfl⟩, m.2⟩, fun m => ⟨⟨m.1.1.1, m.1.2.1⟩, m.2⟩⟩

theorem d_ratio (a : ContDiff ℝ ∞ α) (f : X' → ℝ) : ∀ᵐ x ∂G'.μ, SmoothAt H' f x →
    G'.d (fun x => α (level (π (p x)) - level (π (q x))) * f x) x = α (level (π (p x)) - level (π (q x))) • G'.d f x := by
  filter_upwards [G'.ae_mem, c.fibre.d_eq G', G'.sub (fun x => level (π (p x))) fun x => level (π (q x)),
    G'.comp (fun x => level (π (p x)) - level (π (q x))) isOpen_univ a.contDiffOn, G'.mul (fun x => α (level (π (p x)) - level (π (q x)))) f] with x m e s k l b
  have r := (c.level_left m.1).sub (c.level_right m.2)
  simp only [comp_def, Pi.sub_def, Pi.mul_def] at e s k l
  simp [l (r.comp a) b, k r (by simp), s (c.level_left m.1) (c.level_right m.2), e m.1 m.2]

theorem null (k : IsCompact S) {f h : X' → ℝ} (a : SmoothOn H' f (box V p q π S)) (b : ∀ x ∈ box V p q π S, AffineAt H' h x)
    (z : ∀ x, (level (π (p x)), level (π (q x))) ∉ S → f x = 0) :
    Null (G'.μ.restrict (box V p q π S)) fun x => Real.exp (level (π (p x))) • herm (G'.d f x) (G'.d h x) := by
  have ex : ContDiff ℝ ∞ fun τ => Real.exp (-τ) := by fun_prop
  let g (x) := Real.exp (-(level (π (p x)) - level (π (q x)))) * f x
  let F := (p ⁻¹' V ∩ q ⁻¹' V).indicator g
  have e {x} (m : p x ∈ V ∧ q x ∈ V) : F =ᶠ[boxes H' x] g := mem_of_superset (W.isRegion x m) fun _ m => indicator_of_mem m g
  have t : tsupport F ⊆ box V p q π S := closure_minimal (fun x n => (indicator_apply_ne_zero.1 n).imp_right fun n =>
    by_contra fun k => n (by simp [g, z x k])) (c.isCompact_box k).isClosed
  obtain ⟨φ, bump, car⟩ := exists_carries (H := H') (f := F) ((c.isCompact_box k).of_isClosed_subset isClosed_closure t)
    (fun x m => ((((c.level_left (t m).1.1).sub (c.level_right (t m).1.2)).comp ex).mul (a x (t m))).congr (e (t m).1))
    fun x m => W.isRegion.inter isRegion_affineAt x ⟨(t m).1, b x (t m)⟩
  have u := bump.tsupport_subset
  refine ⟨(integrableOn_herm G' (c.isCompact_box k) (fun _ => And.left) a fun x m => (b x m).smoothAt).continuousOn_smul
    (fun x m => (c.level_left m.1.1).exp.continuousAt.continuousWithinAt) (c.isCompact_box k), ?_⟩
  rw [← c.weighted car (fun _ m => (u m).1) fun _ m => (u m).2, G'.Ω_eq ⟨car.toIsTest.mul_smoothOn (H := H') fun x m => ?_, fun _ m => (u (tsupport_mul_subset_left m)).1⟩
    (fun x m => car.smooth x (tsupport_mul_subset_left m)) fun x m => AffineAt.smoothAt (u (tsupport_mul_subset_left m)).2,
    ← integral_indicator (c.isCompact_box k).measurableSet]
  swap; · have := c.level_left (u m).1.1; have := c.level_right (u m).1.2; fun_prop
  refine integral_congr_ae ?_
  filter_upwards [G'.ae_mem, G'.congr F g, G'.congr F fun _ => 0, G'.const 0, c.d_ratio ex f] with x m r s o d
  by_cases n : x ∈ box V p q π S
  · have : Real.exp (level (π (p x))) • G'.d f x = Real.exp (2 * level (π (p x)) - level (π (q x))) • G'.d F x := by
      rw [(r (e m)).1, d (a x n), smul_smul, ← Real.exp_add]; ring_nf
    rw [indicator_of_mem n, ← smul_herm, this]
    by_cases y : φ x = 1
    exacts [by simp [y], by simp [s (car.zero y), o]]
  · simp [n, o, s ((e m).trans (mem_of_superset (c.tendsto_levels m (k.isClosed.compl_mem_nhds fun k => n ⟨m, k⟩)) fun x k => by simp [g, z x k]))]

variable [SecondCountableTopology C]

theorem integrableOn_box (k : IsCompact K) (k' : IsCompact K') {u : C → C → ℝ} (cu : ContinuousOn (uncurry u) ((level ⁻¹' K) ×ˢ (level ⁻¹' K'))) {f g : X' → ℝ}
    (a : SmoothOn H' f (box V p q π (K ×ˢ K'))) (b : SmoothOn H' g (box V p q π (K ×ˢ K'))) :
    IntegrableOn (fun x => u (π (p x)) (π (q x)) • herm (G'.d f x) (G'.d g x)) (box V p q π (K ×ˢ K')) G'.μ :=
  (integrableOn_herm G' (c.isCompact_box (k.prod k')) (fun _ => And.left) a b).continuousOn_smul (cu.comp (f := fun x => (π (p x), π (q x)))
    ((c.continuousOn.comp c.fibre.pulls.continuous.continuousOn fun _ m => m.1.1).prodMk
      (c.continuousOn.comp c.fibre.pulls'.continuous.continuousOn fun _ m => m.1.2)) fun _ m => m.2) (c.isCompact_box (k.prod k'))

theorem transfer (k : IsCompact K) (k' : IsCompact K') {u : C → C → ℝ} (cu : ContinuousOn (uncurry u) ((level ⁻¹' K) ×ˢ (level ⁻¹' K'))) {f g h : X → ℝ}
    (a : SmoothOn H f (shell V π K)) (b : SmoothOn H g (shell V π K')) (d : SmoothOn H h (shell V π K')) :
    let T (f : X' → ℝ) (A B : X → ℍ) := IntegrableOn (fun y => (∫ x in shell V π K, u (π x) (π y) • A x ∂G.μ) * B y) (shell V π K') G.μ ∧
      ∫ x in box V p q π (K ×ˢ K'), u (π (p x)) (π (q x)) • herm (G'.d f x) (G'.d (fun x => h (q x)) x) ∂G'.μ =
        ∫ y in shell V π K', (∫ x in shell V π K, u (π x) (π y) • A x ∂G.μ) * B y ∂G.μ
    T (fun x => g (q x)) (fun x => ‖eta G π x‖ ^ 2 • 1) (fun y => herm (G.d g y) (G.d h y)) ∧
      T (fun x => f (p x)) (fun x => herm (G.d f x) (eta G π x)) fun y => herm (eta G π y) (G.d h y) := by
  classical
  intro T
  have s := c.isCompact k
  have s' := c.isCompact k'
  have cv : ContinuousOn (fun z : X × X => u (π z.1) (π z.2)) (shell V π K ×ˢ shell V π K') :=
    cu.comp (f := Prod.map π π) ((c.continuousOn.mono fun _ => And.left).prodMap (c.continuousOn.mono fun _ => And.left)) fun _ m => ⟨m.1.2, m.2.2⟩
  let v := (shell V π K ×ˢ shell V π K').indicator fun z => u (π z.1) (π z.2)
  have mv : Measurable v := by
    convert ((cu.measurable_piecewise (g := 0) continuousOn_const ((isCompact_level k).measurableSet.prod (isCompact_level k').measurableSet)).comp
      (c.measurable.prodMap c.measurable)).indicator (s.measurableSet.prod s'.measurableSet) using 1
    exact indicator_congr fun z m => (piecewise_eq_of_mem ((level ⁻¹' K) ×ˢ (level ⁻¹' K')) (uncurry u) 0 (i := (π z.1, π z.2)) ⟨m.1.2, m.2.2⟩).symm
  obtain ⟨r, pos, bd⟩ := ((s.prod s').image_of_continuousOn cv).isBounded.exists_pos_norm_le
  have bv (z) : |v z| ≤ r := by
    simp only [v, indicator_apply]; split_ifs with m; exacts [bd _ ⟨z, m, rfl⟩, by simpa using pos.le]
  have pre : (fun x => (p x, q x)) ⁻¹' (shell V π K ×ˢ shell V π K') = box V p q π (K ×ˢ K') := Set.ext fun _ => and_and_and_comm
  have kb := c.isCompact_box (k.prod k')
  have t : (tsupport fun x => v (p x, q x)) ⊆ box V p q π (K ×ˢ K') := closure_minimal (fun x n => pre ▸ (indicator_apply_ne_zero.1 n).1) kb.isClosed
  have key {f A B} (a : SmoothOn H' f (box V p q π (K ×ˢ K'))) (i : IntegrableOn A (shell V π K) G.μ) (j : IntegrableOn B (shell V π K') G.μ)
      (e : W.Ω (fun x => v (p x, q x)) f (h ∘ q) = ∫ z, v z • (A z.1 * B z.2) ∂G.μ.prod G.μ) : T f A B := by
    have int : IntegrableOn (fun z : X × X => u (π z.1) (π z.2) • (A z.1 * B z.2)) (shell V π K ×ˢ shell V π K') (G.μ.prod G.μ) :=
      IntegrableOn.congr_fun (f := fun z => v z • (A z.1 * B z.2)) (Integrable.bdd_smul (f := fun z : X × X => A z.1 * B z.2)
        (by rw [← Measure.prod_restrict]; exact i.mul_prod j) r mv.aestronglyMeasurable (.of_forall bv)) (fun z m => by simp only [v, indicator_of_mem m])
        (s.measurableSet.prod s'.measurableSet)
    have z : EqOn (fun y => ∫ x in shell V π K, u (π x) (π y) • (A x * B y) ∂G.μ) (fun y => (∫ x in shell V π K, u (π x) (π y) • A x ∂G.μ) * B y) (shell V π K') :=
      fun y m => .trans (by simp) (integral_mul_const_of_integrable (i.continuousOn_smul (cv.comp (f := (·, y)) (by fun_prop) fun _ n => ⟨n, m⟩) s))
    rw [IntegrableOn, ← Measure.prod_restrict] at int
    refine ⟨IntegrableOn.congr_fun int.integral_prod_right z s'.measurableSet, ?_⟩
    rw [G'.Ω_eq (φ := fun x => v (p x, q x)) ⟨⟨mv.comp (c.fibre.pulls.continuous.measurable.prodMk c.fibre.pulls'.continuous.measurable), ⟨r, fun _ => bv _⟩, kb.of_isClosed_subset isClosed_closure t⟩, fun _ m => (t m).1⟩
      (fun x m => a x (t m)) fun x m => c.fibre.pulls'.smoothAt (d _ (pre.ge (t m)).2)] at e
    rw [← setIntegral_congr_fun s'.measurableSet z, ← integral_prod_symm _ int, Measure.prod_restrict, ← integral_indicator kb.measurableSet,
      ← integral_indicator (s.measurableSet.prod s'.measurableSet), ← pre]
    simpa [v, indicator_apply, comp_def] using e
  obtain ⟨-, e, e'⟩ := c.fibre.integral G G s s' (fun _ => And.left) (fun _ => And.left) mv bv support_indicator_subset ⟨a, a⟩ ⟨b, d⟩
  have l {K} : SmoothOn H (fun x => level (π x)) (shell V π K) := fun _ m => smoothAt_log (c.affine m.1)
  refine ⟨key (fun x m => c.smooth_right (b _ (pre.ge m).2)) ?_ (integrableOn_herm G s' (fun _ => And.left) b d) (e.trans (by simp [mul_smul, eta])),
    key (fun x m => c.smooth_left (a _ (pre.ge m).1)) (integrableOn_herm G s (fun _ => And.left) a l) (integrableOn_herm G s' (fun _ => And.left) l d) e'⟩
  simpa only [herm_self_smul, eta] using integrableOn_herm G s (fun _ => And.left) l l

theorem null_scale {χ β : ℝ → ℝ} (a : Cutoff χ) (b : Cutoff β) (o : ∀ d ∈ tsupport β, Off P d) (z : ∫ τ, χ τ = 0) : Null G'.μ fun x =>
    (Real.exp (level (π (p x))) ^ 2 * χ (level (π (p x))) * (β (level (π (p x)) - level (π (q x))) * ker P (π (p x)) (π (q x)) ^ 2)) •
      herm (G'.d (fun x => level (π (q x))) x) (G'.d (fun x => level (π (q x))) x) := by
  obtain ⟨K', k', out⟩ : ∃ K', IsCompact K' ∧ ∀ x y, x ∉ tsupport χ ∨ y ∉ K' → χ x = 0 ∨ β (x - y) = 0 :=
    ⟨_, (a.compact.isCompact.prod b.compact).image continuous_sub, fun x y n => by
      by_contra! z; exact n.elim (· (subset_closure z.1)) (· ⟨(x, x - y), ⟨subset_closure z.1, subset_closure z.2⟩, by simp⟩)⟩
  have ca := a.continuous
  let u (a b : C) := Real.exp (level a) ^ 2 * χ (level a) * (β (level a - level b) * ker P a b ^ 2)
  have cu : Continuous (uncurry u) := .mul (by fun_prop) (continuous_ratio_mul b.continuous o)
  have l {K} : SmoothOn H (fun x => level (π x)) (shell V π K) := fun _ m => smoothAt_log (c.affine m.1)
  have b' := b.mul Real.contDiff_exp
  have o' (d) (m : d ∈ tsupport fun d => β d * Real.exp d) := o d (tsupport_mul_subset_left m)
  let w (z : C × C) := χ (level z.1) * (β (level z.1 - level z.2) * Real.exp (level z.1 - level z.2) * ker P z.1 z.2 ^ 2)
  have cw : Continuous w := .mul (by fun_prop) (continuous_ratio_mul b'.continuous o')
  have zw (a b) (n : level a ∉ tsupport χ ∨ level b ∉ K') : w (a, b) = 0 := by rcases out _ _ n with n | n <;> simp [w, n]
  have iw : Integrable w ((vol C).prod (vol C)) := cw.integrable_of_hasCompactSupport <|
    .intro ((isCompact_level a.compact).prod (isCompact_level k')) fun z n => zw _ _ (not_and_or.1 n)
  have e (a b) : u a b = Real.exp (level a) * (Real.exp (level b) * w (a, b)) := by simp only [u, w, Real.exp_sub]; field_simp
  have ae : ∀ᵐ x ∂G'.μ, x ∉ box V p q π (tsupport χ ×ˢ K') → u (π (p x)) (π (q x)) • herm (G'.d (fun x => level (π (q x))) x) (G'.d (fun x => level (π (q x))) x) = 0 :=
    G'.ae_mem.mono fun x m n => by simp [e, zw _ _ (not_and_or.1 fun k => n ⟨m, k⟩)]
  refine ⟨(c.integrableOn_box a.compact k' cu.continuousOn (fun _ m => c.level_right m.1.2) fun _ m => c.level_right m.1.2).integrable_of_ae_notMem_eq_zero ae,
    (setIntegral_eq_integral_of_ae_compl_eq_zero ae).symm.trans ((c.transfer a.compact k' cu.continuousOn l l l).1.2.trans ?_)⟩
  have i (b) := c.integral_shell (w := fun a => Real.exp (level b) * w (a, b)) (K := tsupport χ) (by fun_prop) fun a n => by simp [zw a b (.inl n)]
  simp only [e, i, integral_const_mul, smul_mul_assoc, one_mul, herm_self_smul]
  refine (c.integral_shell iw.integral_prod_right.1 fun b n => by simp [zw _ b (.inr n)]).trans ?_
  rw [← integral_prod_symm _ iw, c.scale a b' o' z, zero_smul]

theorem smooth_ker (m : p x ∈ V ∧ q x ∈ V) (o : Off P (level (π (p x)) - level (π (q x)))) : SmoothAt H' (fun x => ker P (π (p x)) (π (q x))) x := by
  simpa [Real.exp_neg] using (((c.level_left m.1).add (c.level_right m.2)).div_const (r := 2)).neg.exp.mul (c.affine₂ m.1 m.2 o).smoothAt

theorem rigid (k : IsCompact K) (k' : IsCompact K') (s : K' ⊆ clear P K) :
    ∀ᵐ x ∂G'.μ, x ∈ box V p q π (K ×ˢ K') → G'.d (fun x => ker P (π (p x)) (π (q x))) x = 0 := by
  obtain ⟨χ, a, -, a0, ak⟩ := exists_cutoff_pos k isOpen_univ (subset_univ _)
  obtain ⟨β, b, o, b0, bk⟩ := exists_cutoff_pos ((k.prod k').image continuous_sub) (isOpen_off P) (image_subset_iff.2 fun z m => s m.2 _ m.1)
  let S := {z : ℝ × ℝ | z.1 ∈ tsupport χ ∧ z.1 - z.2 ∈ tsupport β}
  have ks : IsCompact S := by
    convert (a.compact.isCompact.prod b.compact).image (f := fun z => (z.1, z.1 - z.2)) (by fun_prop)
    exact Set.ext fun z => ⟨fun m => ⟨(z.1, z.1 - z.2), m, by simp⟩, by rintro ⟨z, m, rfl⟩; simpa [S] using m⟩
  have out {x y} (n : (x, y) ∉ S) : (χ x = 0 ∧ deriv χ x = 0 ∧ deriv (deriv χ) x = 0) ∨ β (x - y) = 0 :=
    (not_and_or.1 n).imp (fun n => ⟨image_eq_zero_of_notMem_tsupport n, deriv_of_notMem_tsupport n,
      deriv_of_notMem_tsupport fun m => n (tsupport_deriv_subset m)⟩) image_eq_zero_of_notMem_tsupport
  let M (x) := ker P (π (p x)) (π (q x))
  let l (x) := level (π (p x))
  have sp : ContDiff ℝ ∞ fun τ => χ τ + deriv χ τ := a.smooth.add a.deriv.smooth
  have sb := (b.mul (α := fun d => 2 * Real.exp (d / 2)) (by fun_prop)).smooth
  have sm {x} (m : x ∈ box V p q π S) : SmoothAt H' M x := c.smooth_ker m.1 (o m.2.2)
  have sl {x} (m : x ∈ box V p q π S) : SmoothAt H' l x := c.level_left m.1.1
  have sr {x} (m : x ∈ box V p q π S) := (sl m).sub (c.level_right m.1.2)
  have one := c.null ks (f := fun x => β (l x - level (π (q x))) * (2 * Real.exp ((l x - level (π (q x))) / 2)) * (χ (l x) * M x))
    (h := fun x => Real.exp (-((l x - level (π (q x))) / 2)) * (Real.exp (l x) * M x)) (fun x m => ((sr m).comp sb).mul (((sl m).comp a.smooth).mul (sm m)))
    (fun x m => by convert c.affine₂ m.1.1 m.1.2 (o m.2.2) using 2; simp only [← mul_assoc, ← Real.exp_add, l, M]; ring_nf)
    fun x n => by rcases out n with n | n <;> simp [l, n]
  have two := c.null ks (f := fun x => β (l x - level (π (q x))) * ((χ (l x) + deriv χ (l x)) * (M x * M x))) (h := fun x => Real.exp (l x))
    (fun x m => ((sr m).comp b.smooth).mul (((sl m).comp sp).mul ((sm m).mul (sm m)))) (fun x m => c.fibre.pulls.affineAt (c.affine m.1.1))
    fun x n => by rcases out n with n | n <;> simp [l, n]
  have int {χ} (a : Cutoff χ) : ∫ τ, deriv χ τ = 0 := integral_eq_zero_of_hasDerivAt_of_integrable (smooth_hasDerivAt a.smooth) a.deriv.integrable a.integrable
  have three := (c.null_scale (χ := fun τ => deriv χ τ - deriv (deriv χ) τ) ⟨a.deriv.smooth.sub a.deriv.deriv.smooth, a.deriv.compact.sub a.deriv.deriv.compact⟩ b o
    (by simp [integral_sub a.deriv.integrable a.deriv.deriv.integrable, int a, int a.deriv])).restrict (K := box V p q π S)
    (G'.ae_mem.mono fun x m n => by rcases out fun k => n ⟨m, k⟩ with n | n <;> simp [n])
  have rule {α} (s : ContDiff ℝ ∞ α) (f) : ∀ᵐ x ∂G'.μ, x ∈ box V p q π S → SmoothAt H' f x →
      G'.d (fun x => α (l x) * f x) x = α (l x) • G'.d f x + f x • deriv α (l x) • G'.d l x := by
    filter_upwards [G'.comp l isOpen_univ s.contDiffOn, G'.mul (α ∘ l) f] with x h k m a
    exact (h (sl m) (by simp)).1 ▸ (k ((sl m).comp s) a).1
  have mb := (c.isCompact_box ks).measurableSet
  have := ((one.sub two).sub three).ae (r := fun x => 2 * Real.exp (l x) ^ 2 * χ (l x) * β (l x - level (π (q x))) * ‖G'.d M x‖ ^ 2)
    (fun x => by have := a0 (l x); have := b0 (l x - level (π (q x))); dsimp only [Pi.zero_apply]; positivity) ((ae_restrict_iff' mb).2 ?_)
  · filter_upwards [(ae_restrict_iff' mb).1 this] with x z m
    have u := ak _ m.2.1
    have v := bk _ ⟨_, m.2, rfl⟩
    simpa [l, u, v] using z ⟨m.1, subset_closure u, subset_closure v⟩
  filter_upwards [c.d_ratio sb fun x => χ (l x) * M x, c.d_ratio (α := fun d => Real.exp (-(d / 2))) (by fun_prop) fun x => Real.exp (l x) * M x,
    c.d_ratio b.smooth fun x => (χ (l x) + deriv χ (l x)) * (M x * M x), rule a.smooth M, rule Real.contDiff_exp M, rule sp fun x => M x * M x, G'.mul M M,
    G'.comp l isOpen_univ Real.contDiff_exp.contDiffOn, c.fibre.d_eq G'] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ m
  rw [h₁ (((sl m).comp a.smooth).mul (sm m)), h₂ ((sl m).exp.mul (sm m)), h₃ (((sl m).comp sp).mul ((sm m).mul (sm m))), h₄ m (sm m), h₅ m (sm m),
    h₆ m ((sm m).mul (sm m)), show G'.d (fun x => M x * M x) x = _ from (h₇ (sm m) (sm m)).1, show G'.d (fun x => Real.exp (l x)) x = _ from (h₈ (sl m) (by simp)).1,
    show G'.d (fun x => level (π (q x))) x = G'.d l x from (h₉ m.1.1 m.1.2).symm, ((smooth_hasDerivAt a.smooth _).fun_add (smooth_hasDerivAt a.deriv.smooth _)).deriv]
  simp only [Quaternion.re_sub, Quaternion.re_smul, re_herm, smul_eq_mul, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    Real.deriv_exp, ← real_inner_self_eq_norm_sq, real_inner_comm (G'.d M x) (G'.d l x), Real.exp_neg]
  simp only [l, M]; field_simp; ring

end Couples
end QuaternionForms.Position
