import Gln.GaussianModel.QuaternionForms.Threefold.Curve.Basic

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff Quaternion RightActions
set_option linter.unusedSectionVars false
open Grad

variable {X κ : Type} [Fintype κ] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X]
  {H : Set (X → ℝ≥0∞)} [Boxed H] {U K : Set X} {Y : Cut H U} {φ ψ f g w : X → ℝ} {r : ℝ}

namespace Grad
variable (G : Y.Gradient)

theorem dens_Ω (k : IsCompact K) (s : K ⊆ U) (a : SmoothOn H f K) (b : SmoothOn H g K) : Dens G.μ K (Y.Ω · f g) fun x => herm (G.d f x) (G.d g x) :=
  ⟨k, integrable_herm (G.memLp_d k s a) (G.memLp_d k s b), fun t u => G.Ω_eq ⟨t, u.trans s⟩ (fun x m => a x (u m)) fun x m => b x (u m)⟩

theorem dens_Δ (k : IsCompact K) (s : K ⊆ U) (a : SmoothOn H f K) : Dens G.μ K (Y.Δ · f) (G.Δ f) :=
  ⟨k, G.integrableOn_Δ k s a, fun t u => G.Δ_eq ⟨t, u.trans s⟩ fun x m => a x (u m)⟩

theorem chain_global [DecidableEq κ] (f) (h : κ → X → ℝ) {Φ : (κ → ℝ) → ℝ} (p : ContDiff ℝ ∞ Φ) : ∀ᵐ x ∂G.μ,
    (∀ a, SmoothAt H (h a) x) → (f =ᶠ[boxes H x] fun y => Φ (h · y)) → G.d f x = ∑ a, pd a Φ (h · x) • G.d (h a) x ∧
      G.Δ f x = ∑ a, pd a Φ (h · x) * G.Δ (h a) x + ∑ a, ∑ b, pd a (pd b Φ) (h · x) * inner ℝ (G.d (h a) x) (G.d (h b) x) := by
  refine (G.ae_mem.and (ae_of_compact ((isRegion_family Y h).inter (isRegion_interior (K := {y | f y = Φ (h · y)}))).isOpen fun K s k => ?_)).mono
    fun x m a e => m.2 ⟨⟨m.1, a⟩, e⟩
  have a (i) : SmoothOn H (h i) K := fun _ m => (s m).1.2 i
  have b : SmoothOn H f K := fun x m => ((smoothAt_pi.2 (a · x m)).comp p).congr (s m).2
  have u : K ⊆ U := fun _ m => (s m).1.1
  have C {φ} (t : IsTest φ) (l : tsupport φ ⊆ K) := Y.chain (f := f) ⟨t, l.trans u⟩ (fun i x m => a i x (l m)) p fun x m => (s (l m)).2
  have c (i) := continuousOn_expr (contDiff_partialDeriv₂ p i) a
  have D {g} (e : SmoothOn H g K) := (dens_Ω G k u b e).unique <| (Dens.sum k fun i => (dens_Ω G k u (a i) e).mul (c i)).of_eq
    fun φ t l => (C t l).1 g fun x m => e x (l m)
  filter_upwards [D b, ae_all_iff.2 fun i => D (a i), (dens_Δ G k u b).unique <| ((Dens.sum k fun i => (dens_Δ G k u (a i)).mul (c i)).add <|
    .sum k fun i => .sum k fun j => ((dens_Ω G k u (a i) (a j)).clm reL).mul (continuousOn_expr (contDiff_partialDeriv₂ (contDiff_partialDeriv₂ p j) i) a)).of_eq
    fun φ t l => (C t l).2] with x e e' d
  refine ⟨?_, by simpa using d⟩
  simp only [← smul_herm, ← sum_herm, ← sub_eq_zero (a := herm _ _) (b := herm _ _), ← sub_herm] at e e'
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), ← re_herm, herm_sub, e, herm_sum]
  simp [-sub_herm, e']

theorem chain_linear (f) (h : κ → X → ℝ) (r : κ → ℝ) : ∀ᵐ x ∂G.μ, (∀ a, SmoothAt H (h a) x) → (∀ᶠ y in boxes H x, f y = ∑ a, r a * h a y) →
    G.d f x = ∑ a, r a • G.d (h a) x ∧ G.Δ f x = ∑ a, r a * G.Δ (h a) x := by
  classical
  have := chain_global G f h (Φ := fun y => ∑ a, r a * y a) (by fun_prop)
  simp only [partialDeriv_linear] at this
  simpa [pd, EventuallyEq] using this

theorem exists_extension {Φ : (κ → ℝ) → ℝ} {O C} (o : IsOpen O) (p : ContDiffOn ℝ ∞ Φ O) (k : IsClosed C) (s : C ⊆ O) :
    ∃ Ψ, ContDiff ℝ ∞ Ψ ∧ ∀ y ∈ C, Φ =ᶠ[𝓝 y] Ψ := by
  obtain ⟨χ, z, e, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (modelWithCornersSelf ℝ (κ → ℝ)) (n := ⊤) o.isClosed_compl k
    (disjoint_compl_left_iff.2 s)
  refine ⟨fun y => χ y * Φ y, contDiff_iff_contDiffAt.2 fun y => ?_, fun y m => (e.filter_mono (nhds_le_nhdsSet m)).mono (by simp +contextual)⟩
  by_cases m : y ∈ O
  · exact χ.contMDiff.contDiff.contDiffAt.mul (p.contDiffAt (o.mem_nhds m))
  · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((z.filter_mono (nhds_le_nhdsSet m)).mono (by simp +contextual))

theorem partialDeriv_congr [DecidableEq κ] {Φ Ψ : (κ → ℝ) → ℝ} {y} (e : Φ =ᶠ[𝓝 y] Ψ) (a) : pd a Φ =ᶠ[𝓝 y] pd a Ψ :=
  (e.fderiv (𝕜 := ℝ)).mono fun _ e => by simp only [pd, e]

theorem partialDeriv_unit (Φ : ℝ → ℝ) (a : Unit) : pd a (fun y => Φ (y ())) = fun y => deriv Φ (y ()) := funext fun y =>
  congr($((ContinuousLinearEquiv.funUnique Unit ℝ ℝ).comp_right_fderiv (f := Φ) (x := y)) (Pi.single a 1))

end Grad

namespace Cut.Gradient
variable (G : Y.Gradient)

theorem congr (f g) : ∀ᵐ x ∂G.μ, f =ᶠ[boxes H x] g → G.d f x = G.d g x ∧ G.Δ f x = G.Δ g x := by
  filter_upwards [chain_linear (κ := Unit) G f (fun _ => g) 1] with x h e
  by_cases a : SmoothAt H g x
  · simpa using h (fun _ => a) (by simpa [EventuallyEq] using e)
  · simp [G.junk (not_and_of_not_right _ a), G.junk (f := f) (x := x) fun b => a (b.2.congr e.symm)]

theorem Δ_affine (f) : ∀ᵐ x ∂G.μ, AffineAt H f x → G.Δ f x = 0 := by
  refine (G.ae_mem.and (ae_of_compact (Y.isRegion.inter (isRegion_affineAt (f := f))).isOpen fun K s k => ?_)).mono fun x m a => m.2 ⟨m.1, a⟩
  exact (dens_Δ G k (fun _ m => (s m).1) fun _ m => AffineAt.smoothAt (s m).2).unique ⟨k, integrableOn_zero, fun t u => by
    simpa using Y.Δ_affine ⟨t, fun _ m => (s (u m)).1⟩ fun _ m => (s (u m)).2⟩

theorem const (r : ℝ) : ∀ᵐ x ∂G.μ, G.d (fun _ => r) x = 0 ∧ G.Δ (fun _ => r) x = 0 := by
  simpa [-eventually_and] using chain_global (κ := Empty) G (fun _ => r) 0 (contDiff_const (c := r))

theorem chain [DecidableEq κ] (h : κ → X → ℝ) {Φ : (κ → ℝ) → ℝ} {O} (o : IsOpen O) (p : ContDiffOn ℝ ∞ Φ O) : ∀ᵐ x ∂G.μ,
    (∀ a, SmoothAt H (h a) x) → (∀ᶠ y in boxes H x, (h · y) ∈ O) → G.d (fun y => Φ (h · y)) x = ∑ a, pd a Φ (h · x) • G.d (h a) x ∧
      G.Δ (fun y => Φ (h · y)) x = ∑ a, pd a Φ (h · x) * G.Δ (h a) x + ∑ a, ∑ b, pd a (pd b Φ) (h · x) * inner ℝ (G.d (h a) x) (G.d (h b) x) := by
  refine ae_of_local fun x n => ?_
  simp only [Classical.not_imp] at n
  obtain ⟨K, b, s, k, -⟩ := exists_box (n.2.1.and (isRegion_smoothAt x (smoothAt_pi.2 n.1) : ∀ᶠ y in boxes H x, SmoothAt H (fun y a => h a y) y))
  obtain ⟨Ψ, q, e⟩ := exists_extension o p (k.image_of_continuousOn fun y m => (s m).2.continuousAt.continuousWithinAt).isClosed
    (image_subset_iff.2 fun y m => (s m).1)
  refine ⟨_, nhds_le_boxes (isRegion_interior x b), (chain_global G (fun y => Φ (h · y)) h q).mono fun y c m a _ => ?_⟩
  have d := partialDeriv_congr (e _ ⟨y, mem_of_mem_boxes m, rfl⟩)
  simpa only [(d _).eq_of_nhds, (partialDeriv_congr (d _) _).eq_of_nhds] using c a (mem_of_superset m fun z m => (e _ ⟨z, m, rfl⟩).eq_of_nhds)

theorem comp (f) {Φ : ℝ → ℝ} {O} (o : IsOpen O) (p : ContDiffOn ℝ ∞ Φ O) : ∀ᵐ x ∂G.μ, SmoothAt H f x → (∀ᶠ y in boxes H x, f y ∈ O) →
    G.d (Φ ∘ f) x = deriv Φ (f x) • G.d f x ∧ G.Δ (Φ ∘ f) x = deriv Φ (f x) * G.Δ f x + deriv (deriv Φ) (f x) * ‖G.d f x‖ ^ 2 := by
  simpa [partialDeriv_unit, Function.comp_def] using G.chain (fun _ : Unit => f) (o.preimage (continuous_apply ()))
    (p.comp (contDiff_apply ℝ ℝ ()).contDiffOn (mapsTo_preimage _ _))

theorem add (f g) : ∀ᵐ x ∂G.μ, SmoothAt H f x → SmoothAt H g x → G.d (f + g) x = G.d f x + G.d g x ∧ G.Δ (f + g) x = G.Δ f x + G.Δ g x := by
  simpa using chain_linear G (f + g) ![f, g] 1

theorem sub (f g) : ∀ᵐ x ∂G.μ, SmoothAt H f x → SmoothAt H g x → G.d (f - g) x = G.d f x - G.d g x ∧ G.Δ (f - g) x = G.Δ f x - G.Δ g x := by
  simpa [sub_eq_add_neg] using chain_linear G (f - g) ![f, g] ![1, -1]

theorem smul (r : ℝ) (f) : ∀ᵐ x ∂G.μ, G.d (r • f) x = r • G.d f x ∧ G.Δ (r • f) x = r * G.Δ f x := by
  obtain rfl | n := eq_or_ne r 0
  · simpa [Pi.zero_def] using G.const 0
  filter_upwards [chain_linear (κ := Unit) G (r • f) (fun _ => f) fun _ => r] with x h
  by_cases a : SmoothAt H f x
  · simpa [a] using h
  · simp [G.junk (not_and_of_not_right _ a), G.junk (f := r • f) (x := x) fun b => a (by simpa [n] using b.2.div_const (r := r))]

theorem sum {ι : Type} (s : Finset ι) (f : ι → X → ℝ) : ∀ᵐ x ∂G.μ, (∀ i ∈ s, SmoothAt H (f i) x) →
    G.d (∑ i ∈ s, f i) x = ∑ i ∈ s, G.d (f i) x ∧ G.Δ (∑ i ∈ s, f i) x = ∑ i ∈ s, G.Δ (f i) x := by
  simpa [← Finset.sum_attach s] using chain_linear G (∑ i ∈ s, f i) (fun i : s => f i) 1

theorem mul (f g) : ∀ᵐ x ∂G.μ, SmoothAt H f x → SmoothAt H g x → G.d (f * g) x = f x • G.d g x + g x • G.d f x ∧
    G.Δ (f * g) x = f x * G.Δ g x + g x * G.Δ f x + 2 * inner ℝ (G.d f x) (G.d g x) := by
  filter_upwards [chain_global G (f * g) ![f, g] (Φ := fun y => y 0 * y 1) (by fun_prop)] with x h a b
  simpa [partialDeriv_mul_fin_two, partialDeriv_coord₂, add_comm, two_mul, real_inner_comm] using h (Fin.forall_fin_two.2 ⟨a, b⟩) .rfl

theorem exists_weighted {Y₁ : Cut H U} (k : SmoothOn H w U) (p : ∀ x ∈ U, 0 ≤ w x ∧ w x ≤ r) (e : ∀ φ f g, Y₁.Ω φ f g = Y.Ω (φ * w) f g)
    (e' : ∀ φ f, Y₁.Δ φ f = Y.Δ (φ * w) f) : ∃ G₁ : Y₁.Gradient, G₁.μ = G.μ.withDensity (fun x => .ofReal (w x)) ∧ G₁.d = G.d ∧ G₁.Δ = G.Δ := by
  let μ := G.μ.withDensity fun x => .ofReal (w x)
  have c : μ ≪ G.μ := withDensity_absolutelyContinuous _ _
  have l : μ ≤ ENNReal.ofReal r • G.μ :=
    (withDensity_mono (G.ae_mem.mono fun x m => ENNReal.ofReal_le_ofReal (p x m).2)).trans_eq (withDensity_const _)
  have L (K) := (Measure.restrict_mono (subset_refl K) l).trans_eq (Measure.restrict_smul _ _ _)
  have := G.μ.smul_finite (ENNReal.ofReal_ne_top (r := r))
  have := isFiniteMeasure_of_le _ l
  have : μ.InnerRegular := ⟨fun S m r l => by
    obtain ⟨K, k, e⟩ := exists_compacts G.μ m
    obtain ⟨n, l⟩ := lt_iSup_iff.1 ((l.trans_le (measure_mono_ae (c.ae_le (e.mono fun _ e m => mem_iUnion.2 (e m))))).trans_eq
      measure_iUnion_eq_iSup_accumulate)
    exact ⟨_, iUnion₂_subset fun n _ => (k n).2, isCompact_accumulate (fun n => (k n).1) n, l⟩⟩
  have I {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : X → ℝ) (u : X → E) : ∫ x, (φ * w) x • u x ∂G.μ = ∫ x, φ x • u x ∂μ := by
    have := (continuousOn_smooth k).aemeasurable (μ := G.μ) Y.isRegion.isOpen.measurableSet
    rw [Measure.restrict_eq_self_of_ae_mem G.ae_mem] at this
    rw [integral_withDensity_eq_integral_toReal_smul₀ this.ennreal_ofReal (by simp)]
    exact integral_congr_ae (G.ae_mem.mono fun x m => by simp [(p x m).1, smul_smul, mul_comm])
  exact ⟨{
    μ, d := G.d, Δ := G.Δ, ae_mem := c.ae_le G.ae_mem, minimal := c.ae_le G.minimal, measurable_d := G.measurable_d, measurable_Δ := G.measurable_Δ
    junk := G.junk
    memLp_d k s a := (G.memLp_d k s a).of_measure_le_smul (by simp) (L _)
    integrableOn_Δ k s a := Integrable.of_measure_le_smul (by simp) (L _) (G.integrableOn_Δ k s a)
    Ω_eq t a b := by rw [e, G.Ω_eq (test_mul t fun x m => k x (t.2 m)) (smoothOn_mul a) (smoothOn_mul b), I]
    Δ_eq t a := (e' _ _).trans ((G.Δ_eq (test_mul t fun x m => k x (t.2 m)) (smoothOn_mul a)).trans (I _ _)) }, rfl, rfl, rfl⟩

end Cut.Gradient
end QuaternionForms.Walls
