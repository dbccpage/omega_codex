import Gln.GaussianModel.QuaternionForms.Threefold.Curve.Density

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff Quaternion RightActions
set_option linter.unusedSectionVars false
open Grad

variable {X X' X'' κ κ' : Type} [Fintype κ] [Fintype κ'] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X]
  {H : Set (X → ℝ≥0∞)} [Boxed H] {U K : Set X} [TopologicalSpace X'] [MeasurableSpace X'] [BorelSpace X'] [T2Space X'] [SigmaCompactSpace X']
  {H' : Set (X' → ℝ≥0∞)} [Boxed H'] {U' : Set X'} [TopologicalSpace X''] [MeasurableSpace X''] [BorelSpace X''] [T2Space X''] [SigmaCompactSpace X'']
  {H'' : Set (X'' → ℝ≥0∞)} [Boxed H''] {U'' : Set X''} {Y : Cut H U} {Y' : Cut H' U'} {W : Cut H'' U''} {φ ψ f g w : X → ℝ} {r : ℝ}

namespace Grad

theorem test_mul (t : TestOn φ U) (a : SmoothOn H f (tsupport φ)) : TestOn (φ * f) U := ⟨t.1.mul_smoothOn a, tsupport_mul_subset_left.trans t.2⟩
theorem smoothOn_mul (a : SmoothOn H f (tsupport φ)) : SmoothOn H f (tsupport (φ * g)) := fun x m => a x (tsupport_mul_subset_left m)

theorem test_indicator {S} (k : IsCompact K) (m : MeasurableSet S) (l : S ⊆ K) (s : K ⊆ U) : TestOn (S.indicator 1) U :=
  ⟨isTest_indicator m l k, (tsupport_indicator k.isClosed l).trans s⟩

theorem test_comp {π : X' → X} (t : TestOn φ U) (k : IsProperMap π) (s : π ⁻¹' U ⊆ U') : TestOn (φ ∘ π) U' :=
  ⟨t.1.comp k, fun _ m => s (t.2 (tsupport_comp_subset_preimage φ k.continuous m))⟩

theorem smoothOn_comp {π : X' → X} (p : Pulls π H' H) (a : SmoothOn H f (tsupport φ)) : SmoothOn H' (f ∘ π) (tsupport (φ ∘ π)) :=
  fun _ m => p.smoothAt (a _ (tsupport_comp_subset_preimage φ p.continuous m))

theorem partialDeriv_linear [DecidableEq κ] (r : κ → ℝ) (a) : pd a (fun y => ∑ i, r i * y i) = fun _ => r a := funext fun y => by
  rw [pd, (HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply (𝕜 := ℝ) i y).const_mul (r i)).fderiv]
  simp [Pi.single_apply]

theorem partialDeriv_coord₂ [DecidableEq κ] (i a : κ) : pd a (fun y => y i) = fun _ => if i = a then 1 else 0 := funext fun y => by
  simp [pd, (hasFDerivAt_apply (𝕜 := ℝ) i y).fderiv, Pi.single_apply]

theorem partialDeriv_mul_fin_two (a : Fin 2) : pd a (fun y => y 0 * y 1) = fun y => y (1 - a) := funext fun y => by
  rw [pd, ((hasFDerivAt_apply (𝕜 := ℝ) 0 y).fun_mul (hasFDerivAt_apply 1 y)).fderiv]
  fin_cases a <;> simp

theorem contDiff_partialDeriv₂ [DecidableEq κ] {Φ : (κ → ℝ) → ℝ} (p : ContDiff ℝ ∞ Φ) (a) : ContDiff ℝ ∞ (pd a Φ) :=
  (p.fderiv_right (by simp)).clm_apply contDiff_const

theorem continuousOn_smooth (a : SmoothOn H f K) : ContinuousOn f K := fun x m => (a x m).continuousAt.continuousWithinAt

theorem continuousOn_expr {Φ : (κ → ℝ) → ℝ} {h : κ → X → ℝ} (p : ContDiff ℝ ∞ Φ) (a : ∀ a, SmoothOn H (h a) K) : ContinuousOn (fun x => Φ (h · x)) K :=
  p.continuous.comp_continuousOn (continuousOn_pi.2 fun i => continuousOn_smooth (a i))

theorem isRegion_smooth (Y : Cut H U) (f : X → ℝ) : IsRegion H {x ∈ U | SmoothAt H f x} := Y.isRegion.inter isRegion_smoothAt

theorem isRegion_pair (Y : Cut H U) (f g : X → ℝ) : IsRegion H {x ∈ U | SmoothAt H f x ∧ SmoothAt H g x} :=
  Y.isRegion.inter (isRegion_smoothAt.inter isRegion_smoothAt)

theorem isRegion_family (Y : Cut H U) (f : κ → X → ℝ) : IsRegion H {x ∈ U | ∀ a, SmoothAt H (f a) x} :=
  Y.isRegion.inter fun x m => eventually_all.2 fun a => isRegion_smoothAt x (m a)

theorem Ω_linear (Y : Cut H U) (t : TestOn φ U) {h : κ → X → ℝ} (r : κ → ℝ) (a : ∀ i, SmoothOn H (h i) (tsupport φ)) (b : SmoothOn H w (tsupport φ))
    (e : ∀ x ∈ tsupport φ, f =ᶠ[boxes H x] fun y => ∑ i, r i * h i y) : Y.Ω φ f w = ∑ i, r i • Y.Ω φ (h i) w := by
  classical
  rw [(Y.chain (Φ := fun y => ∑ i, r i * y i) t a (by fun_prop) e).1 w b]
  simp only [partialDeriv_linear, mul_comm (φ _)]
  exact Finset.sum_congr rfl fun i _ => (Y.measure_Ω (h i) w).apply_smul t.1 fun x m => ⟨t.2 m, a i x m, b x m⟩

end Grad

namespace Cut

theorem exists_map (Y' : Cut H' U') {π : X' → X} (p : Pulls π H' H) (k : IsProperMap π) (o : IsRegion H U) (s : π ⁻¹' U ⊆ U') :
    ∃ Y : Cut H U, Y'.Enlarges Y π .refl ∧ (∀ φ f g, Y.Ω φ f g = Y'.Ω (φ ∘ π) (f ∘ π) (g ∘ π)) ∧ ∀ φ f, Y.Δ φ f = Y'.Δ (φ ∘ π) (f ∘ π) := by
  have T {φ : X → ℝ} := tsupport_comp_subset_preimage φ k.continuous
  exact ⟨{
    Ω φ f g := Y'.Ω (φ ∘ π) (f ∘ π) (g ∘ π)
    Δ φ f := Y'.Δ (φ ∘ π) (f ∘ π)
    isRegion := o
    measure_Ω f g := IsMeasureOn.map_proper (L := (Y'.Ω · _ _)) ((Y'.measure_Ω _ _).mono fun y m => ⟨s m.1, p.smoothAt m.2.1, p.smoothAt m.2.2⟩) k
    measure_Δ f := IsMeasureOn.map_proper (L := (Y'.Δ · _)) ((Y'.measure_Δ _).mono fun y m => ⟨s m.1, p.smoothAt m.2⟩) k
    star_Ω t a b := Y'.star_Ω (test_comp t k s) (smoothOn_comp p a) (smoothOn_comp p b)
    nonneg c t n a := Y'.nonneg c (test_comp t k s) (fun _ => n _) fun i => smoothOn_comp p (a i)
    Δ_affine t a := Y'.Δ_affine (test_comp t k s) fun y m => p.affineAt (a _ (T m))
    chain t a d e :=
      have := Y'.chain (test_comp t k s) (fun i => smoothOn_comp p (a i)) d fun y m => (e _ (T m)).comp_tendsto (p.tendsto y)
      ⟨fun g b => this.1 _ (smoothOn_comp p b), this.2⟩
    energy_le t b := (Y'.energy_le (test_comp t k s) fun y m => mem_map.1 (p.tendsto y (b _ (T m)))).imp fun C c h ε a l =>
      c _ ε (p.affineOn a) fun _ => l _ }, ⟨p, k, s, fun _ _ _ => rfl, fun _ _ => rfl⟩, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem Enlarges.isCurve {π θ} (e : Y'.Enlarges Y π θ) (c : Y'.IsCurve) : Y.IsCurve := fun φ f g k s b => θ.injective <| by
  have t := test_comp ⟨k.1, s⟩ e.proper e.subset
  rw [← e.Ω_eq ⟨k.1, s⟩ k.smooth b, c ⟨t.1, smoothOn_comp e.pulls k.smooth, fun n => (k.zero n).comp_tendsto (e.pulls.tendsto _)⟩ t.2
    (smoothOn_comp e.pulls b), e.Δ_eq ⟨k.isTest_right, k.tsupport_subset.trans s⟩ fun x m => b x (k.tsupport_subset m)]
  exact (θ.commutes _).symm

theorem Enlarges.trans {π τ θ θ'} (e' : W.Enlarges Y' τ θ') (e : Y'.Enlarges Y π θ) : W.Enlarges Y (π ∘ τ) (θ.trans θ') where
  pulls := e.pulls.comp e'.pulls
  proper := e.proper.comp e'.proper
  subset _ m := e'.subset (e.subset m)
  Ω_eq t a b := (e'.Ω_eq (test_comp t e.proper e.subset) (smoothOn_comp e.pulls a) (smoothOn_comp e.pulls b)).trans (congrArg θ' (e.Ω_eq t a b))
  Δ_eq t a := (e'.Δ_eq (test_comp t e.proper e.subset) (smoothOn_comp e.pulls a)).trans (e.Δ_eq t a)

section
variable (Y) (t : TestOn φ U)
include t

theorem Ω_congr (a : SmoothOn H g (tsupport φ)) (b : SmoothOn H w (tsupport φ)) (e : ∀ x ∈ tsupport φ, f =ᶠ[boxes H x] g) : Y.Ω φ f w = Y.Ω φ g w := by
  simpa using Ω_linear (κ := Unit) (f := f) Y t 1 (fun _ => a) b (by simpa using e)

theorem Ω_sum {f : κ → X → ℝ} (r : κ → ℝ) (a : ∀ i, SmoothOn H (f i) (tsupport φ)) (b : SmoothOn H w (tsupport φ)) :
    Y.Ω φ (∑ i, r i • f i) w = ∑ i, r i • Y.Ω φ (f i) w := Ω_linear Y t r a b fun _ _ => .of_forall (by simp)

theorem Ω_mul (a : SmoothOn H f (tsupport φ)) (b : SmoothOn H g (tsupport φ)) (c : SmoothOn H w (tsupport φ)) :
    Y.Ω φ (f * g) w = Y.Ω (φ * f) g w + Y.Ω (φ * g) f w := by
  rw [(Y.chain (f := f * g) (h := ![f, g]) (Φ := fun y => y 0 * y 1) t (Fin.forall_fin_two.2 ⟨a, b⟩) (by fun_prop) fun _ _ => .rfl).1 w c]
  simp [partialDeriv_mul_fin_two, add_comm, Pi.mul_def]

theorem cauchy (p : 0 ≤ φ) (a : SmoothOn H f (tsupport φ)) (b : SmoothOn H g (tsupport φ)) : ‖Y.Ω φ f g‖ ^ 2 ≤ (Y.Ω φ f f).re * (Y.Ω φ g g).re := by
  have h (c d) := Y.nonneg (f := ![f, g]) ![c, d] t p (Fin.forall_fin_two.2 ⟨a, b⟩)
  have q : 0 ≤ (Y.Ω φ f f).re * (Y.Ω φ g g).re := by simpa using mul_nonneg (h 1 0) (h 0 1)
  have := discrim_le_zero (a := (Y.Ω φ f f).re * ‖Y.Ω φ f g‖ ^ 2) (b := 2 * ‖Y.Ω φ f g‖ ^ 2) (c := (Y.Ω φ g g).re) fun r =>
    (h (r • Y.Ω φ f g) 1).trans_eq <| by
      simp [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', ← Y.star_Ω t a b]
      ring
  rw [discrim] at this
  nlinarith

end

theorem Ω_eq_zero (Y : Cut H U) (a : SmoothOn H f U) (e : ∀ ψ, TestOn ψ U → Continuous ψ → 0 ≤ ψ → (Y.Ω ψ f f).re = 0) (t : TestOn φ U)
    (b : SmoothOn H g (tsupport φ)) : Y.Ω φ f g = 0 := by
  have := Boxed.locallyCompact H
  have o := (isRegion_pair Y f g).isOpen
  have s (x) (m : x ∈ tsupport φ) := And.intro (t.2 m) (And.intro (a x (t.2 m)) (b x m))
  refine (Y.measure_Ω f g).ext .zero o t.1 s fun x m => ⟨_, o.mem_nhds (s x m), fun ψ c k p s => ?_⟩
  have t : TestOn ψ U := ⟨.of_continuous c k, fun x m => (s m).1⟩
  simpa [e ψ t c p] using Y.cauchy t p (fun x m => (s m).2.1) fun x m => (s m).2.2

theorem exists_weighted (Y : Cut H U) (k : SmoothOn H w U) (p : ∀ x ∈ U, 0 ≤ w x) : ∃ Y₁ : Cut H U, (∀ φ f g, Y₁.Ω φ f g = Y.Ω (φ * w) f g) ∧
    (∀ φ f, Y₁.Δ φ f = Y.Δ (φ * w) f) ∧ (Y.IsCurve → (∀ φ, TestOn φ U → Y.Ω φ w w = 0) → Y₁.IsCurve) := by
  have T {φ} (t : TestOn φ U) := test_mul t fun x m => k x (t.2 m)
  have S {φ : X → ℝ} : tsupport (φ * w) ⊆ tsupport φ := tsupport_mul_subset_left
  refine ⟨{
    Ω φ := Y.Ω (φ * w)
    Δ φ := Y.Δ (φ * w)
    isRegion := Y.isRegion
    measure_Ω f g := (Y.measure_Ω f g).mul_continuousOn ((continuousOn_smooth k).mono fun _ m => m.1)
    measure_Δ f := (Y.measure_Δ f).mul_continuousOn ((continuousOn_smooth k).mono fun _ m => m.1)
    star_Ω t a b := Y.star_Ω (T t) (smoothOn_mul a) (smoothOn_mul b)
    nonneg {_ _ φ _} c t n a := Y.nonneg c (T t) (fun x => (eq_or_ne (φ x) 0).elim (fun e => by simp [e]) fun e =>
      mul_nonneg (n x) (p x (t.2 (subset_closure e)))) fun i => smoothOn_mul (a i)
    Δ_affine t a := Y.Δ_affine (T t) fun x m => a x (S m)
    chain t a d e := by
      have := Y.chain (T t) (fun i => smoothOn_mul (a i)) d fun x m => e x (S m)
      simpa only [Pi.mul_def, mul_right_comm _ (w _)] using And.intro (fun g b => this.1 g (smoothOn_mul b)) this.2
    energy_le t b := Y.energy_le (T t) fun x m => b x (S m) }, fun _ _ _ => rfl, fun _ _ => rfl, fun c z φ f g a s b => ?_⟩
  have t : TestOn φ U := ⟨a.1, s⟩
  have := c (f := f * w) ⟨a.1, fun x m => (a.smooth x m).mul (k x (s m)), fun n => (a.zero n).mono (by simp +contextual)⟩ s b
  rwa [Y.Ω_mul t a.smooth (fun x m => k x (s m)) b, Y.Ω_eq_zero k (fun ψ t _ _ => by simp [z ψ t]) (test_mul t a.smooth) (smoothOn_mul b),
    zero_add] at this

end Cut
end QuaternionForms.Walls
