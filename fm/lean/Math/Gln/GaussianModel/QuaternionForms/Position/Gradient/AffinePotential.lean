import Gln.GaussianModel.QuaternionForms.Position.Gradient.Cone
import Gln.GaussianModel.QuaternionForms.Position.Nahm.Eigenfunctions

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Walls
open scoped ENNReal ContDiff Quaternion
set_option linter.unusedSectionVars false

variable {D C X E : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] {H : Set (X → ℝ≥0∞)} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem affineOn_integral {S K : Set X} (s : IsCompact S) (k : IsCompact K) {F : X → X → ℝ} (c : ContinuousOn (uncurry F) (S ×ˢ K))
    (a : ∀ x ∈ S, AffineOn H (F x) K) {μ : Measure X} {p : X → ℝ} (i : IntegrableOn p S μ) : AffineOn H (fun y => ∫ x in S, p x * F x y ∂μ) K := by
  classical
  have := isCompact_iff_compactSpace.1 k
  let W : Submodule ℝ C(K, ℝ) := ((linearOn H K).map (.funLeft ℝ ℝ Subtype.val)).comap (ContinuousMap.coeFnLinearMap ℝ)
  let f : C(S, C(K, ℝ)) := ContinuousMap.curry ⟨fun z => F z.1 z.2, c.comp_continuous (f := fun z : S × K => (z.1.1, z.2.1)) (by fun_prop) fun z => ⟨z.1.2, z.2.2⟩⟩
  let v (x) : C(K, ℝ) := if h : x ∈ S then f ⟨x, h⟩ else 0
  have val {x} (m : x ∈ S) (y) : v x y = F x y := by simp only [v, m, dite_true]; rfl
  have cv : ContinuousOn v S := continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr fun x => by simp [v])
  have := integral_mem_submodule W.isClosed_topologicalClosure (f := fun x => p x • v x) (fun x => Submodule.smul_mem _ _ <| by
    by_cases m : x ∈ S; swap; · simp [v, m]
    refine Metric.mem_closure_iff.2 fun ε e => ?_
    obtain ⟨l, n, d⟩ := a x m _ (half_pos e)
    refine ⟨⟨_, (affineOn_linear n).concOn.continuousOn.domRestrict⟩, ⟨l, n, rfl⟩, (ContinuousMap.dist_lt_iff e).2 fun y => ?_⟩
    rw [val m]; exact (d y y.2).trans_lt (half_lt_self e)) (μ.restrict S)
  intro ε e
  obtain ⟨g, ⟨l, n, q⟩, d⟩ := Metric.mem_closure_iff.1 this ε e
  refine ⟨l, n, fun y m => le_of_lt ?_⟩
  have := (ContinuousMap.dist_lt_iff e).1 d ⟨y, m⟩
  rwa [ContinuousMap.integral_apply ?_, setIntegral_congr_fun s.measurableSet (g := fun x => p x * F x y) fun x m => by simp [val m],
    show g ⟨y, m⟩ = l y from (congrFun q _).symm] at this
  obtain ⟨B, b⟩ := s.exists_bound_of_continuousOn cv
  exact i.smul_bdd B (cv.aestronglyMeasurable_of_isCompact s s.measurableSet) (ae_restrict_of_forall_mem s.measurableSet b)

variable [TopologicalSpace C] [MeasurableSpace C] [Layered C] [SigmaCompactSpace X] [Boxed H] {V : Set X} {Y : Cut H V} (G : Y.Gradient) (π : X → C)
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Cylinder D C]

variable (V) in
def shell (K : Set ℝ) : Set X := {x ∈ V | level (π x) ∈ K}

def clear (P : Profile D) (K : Set ℝ) : Set ℝ := {y | ∀ x ∈ K, Off P (x - y)}

def pot (P : Profile D) (K : Set ℝ) (A : X → E) (b : C) : E := ∫ x in shell V π K, ker P (π x) b • A x ∂G.μ

variable (D) in
structure Linear : Prop extends Covers G π where
  affineOn {P : Profile D} {a : C} {K : Set ℝ} : IsCompact K → (∀ y ∈ K, Off P (level a - y)) →
    AffineOn H (fun x => Real.exp (level (π x) / 2) * ker P a (π x)) (shell V π K)

variable {G π} {P : Profile D} {K : Set ℝ} {α : ℝ → ℝ} {b : C} {x : X}

theorem isOpen_clear (k : IsCompact K) : IsOpen (clear P K) := isOpen_forall_compact k ((isOpen_off P).preimage (f := fun z : ℝ × ℝ => z.2 - z.1) (by fun_prop))

namespace Covers
variable (c : Covers G π) (k : IsCompact K)
include c

theorem shell_mem (m : x ∈ V) (n : K ∈ 𝓝 (level (π x))) : shell V π K ∈ boxes H x := inter_mem (Y.isRegion x m) (c.tendsto m n)
theorem continuousAt (m : x ∈ V) : ContinuousAt π x := c.continuousOn.continuousAt (Y.isRegion.isOpen.mem_nhds m)

include k

theorem isCompact : IsCompact (shell V π K) := c.compact k

theorem integrableOn_ker_smul_shell {A : X → E} (i : IntegrableOn A (shell V π K) G.μ) (o : level b ∈ clear P K) :
    IntegrableOn (fun x => ker P (π x) b • A x) (shell V π K) G.μ :=
  i.continuousOn_smul ((continuousOn_ker o).comp (c.continuousOn.mono fun _ => And.left) fun _ => And.right) (c.compact k)

theorem map_potential_clm {A : X → ℍ} (i : IntegrableOn A (shell V π K) G.μ) (o : level b ∈ clear P K) (Λ : ℍ →L[ℝ] ℝ) :
    Λ (pot G π P K A b) = pot G π P K (fun x => Λ (A x)) b := by simp [pot, ← Λ.integral_comp_comm (c.integrableOn_ker_smul_shell k i o)]

theorem continuousAt_potential_of_integrableOn [FirstCountableTopology C] {A : X → E} (i : IntegrableOn A (shell V π K) G.μ) (o : level b ∈ clear P K) :
    ContinuousAt (pot G π P K A) b := by
  obtain ⟨N, n, s, l⟩ := local_compact_nhds (((isOpen_clear k).preimage continuous_level).mem_nhds o)
  obtain ⟨B, bd⟩ := ((isCompact_level k).prod l).exists_bound_of_continuousOn (f := uncurry (ker P))
    fun z m => (Cylinder.continuousAt_ker (s m.2 _ m.1)).continuousWithinAt
  refine continuousAt_of_dominated (bound := fun x => B * ‖A x‖) (mem_of_superset n fun _ m => (c.integrableOn_ker_smul_shell k i (s m)).1)
    (mem_of_superset n fun b n => ae_restrict_of_forall_mem (c.compact k).measurableSet fun x m => ?_) (i.norm.const_mul B)
    (ae_restrict_of_forall_mem (c.compact k).measurableSet fun x m => ?_)
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_right (bd (π x, b) ⟨m.2, n⟩) (norm_nonneg _)
  · exact ((Cylinder.continuousAt_ker (o _ m.2)).comp (f := (π x, ·)) (by fun_prop)).smul continuousAt_const

theorem U_eq {φ : C → ℝ} (f : Continuous φ) (s : Supp K φ) : ∃ A, IntegrableOn A (shell V π K) G.μ ∧ ∀ b, level b ∈ clear P K → U P φ b = pot G π P K A b := by
  refine ⟨_, (c.integrable (f.integrable_of_hasCompactSupport (s.compact k))).integrableOn, fun b o => ?_⟩
  have := (((continuousOn_ker o).mul f.continuousOn).integrableOn_compact (μ := vol C) (isCompact_level k)).integrable_of_forall_notMem_eq_zero
    fun a n => by simp [s a n]
  rw [pot, setIntegral_eq_integral_of_ae_compl_eq_zero (G.ae_mem.mono fun x m n => by simp [s (π x) fun k => n ⟨m, k⟩])]
  exact (c.integral this.1).symm.trans (by simp [mul_left_comm])

end Covers

theorem Linear.affineAt (c : Linear D G π) (k : IsCompact K) {A : X → ℝ} (i : IntegrableOn A (shell V π K) G.μ) (m : x ∈ V)
    (o : level (π x) ∈ clear P K) : AffineAt H (fun x => Real.exp (level (π x) / 2) * pot G π P K A (π x)) x := by
  obtain ⟨N, n, s, l⟩ := local_compact_nhds ((isOpen_clear k).mem_nhds o)
  refine ⟨_, c.shell_mem m n, (affineOn_integral (c.isCompact k) (c.isCompact l) (F := fun y x => Real.exp (level (π x) / 2) * ker P (π y) (π x))
    (fun z m => ?_) (fun y m => c.affineOn l fun _ n => s n _ m.2) i).congr fun x _ => ?_⟩
  · have p : ContinuousAt (fun z : X × X => (π z.1, π z.2)) z := (c.continuousAt m.1.1).prodMap' (c.continuousAt m.2.1)
    exact (ContinuousAt.comp (f := fun z : X × X => (π z.1, π z.2)) (g := fun z : C × C => Real.exp (level z.2 / 2) * ker P z.1 z.2)
      (.mul (by fun_prop) (Cylinder.continuousAt_ker (s m.2.2 _ m.1.2))) p).continuousWithinAt
  · simp only [pot, ← integral_const_mul, smul_eq_mul]; congr with y; ring

theorem Linear.smoothAt (c : Linear D G π) (k : IsCompact K) {A : X → ℝ} (i : IntegrableOn A (shell V π K) G.μ) (m : x ∈ V)
    (o : level (π x) ∈ clear P K) : SmoothAt H (fun x => pot G π P K A (π x)) x := by
  simpa [Real.exp_neg] using ((c.rad (α := fun τ => Real.exp (-(τ / 2))) (by fun_prop)).smooth x m).mul (c.affineAt k i m o).smoothAt

theorem continuous_level_smul {f : C → E} (c : Continuous α) (h : ∀ a, level a ∈ tsupport α → ContinuousAt f a) : Continuous fun a => α (level a) • f a :=
  continuous_of_tsupport fun a m => (c.comp continuous_level).continuousAt.smul
    (h a (continuous_level.closure_preimage_subset (support α) (tsupport_smul_subset_left _ _ m)))

theorem Linear.sm [FirstCountableTopology C] (c : Linear D G π) (k : IsCompact K) {A : X → ℝ} (i : IntegrableOn A (shell V π K) G.μ)
    (a : ContDiff ℝ ∞ α) (t : tsupport α ⊆ clear P K) {f : C → ℝ} (e : ∀ b, level b ∈ clear P K → f b = pot G π P K A b) :
    Sm H V π fun b => α (level b) * f b := by
  have e (b) : α (level b) * f b = α (level b) * pot G π P K A b := by by_cases z : α (level b) = 0; exacts [by simp [z], by rw [e b (t (subset_closure z))]]
  simp only [e]
  refine ⟨continuous_level_smul a.continuous fun _ m => c.continuousAt_potential_of_integrableOn k i (t m), fun x m => ?_⟩
  by_cases n : level (π x) ∈ tsupport α
  · exact ((c.rad a).smooth x m).mul (c.smoothAt k i m (t n))
  · exact (smoothAt_const (a := (0 : ℝ))).congr (((c.tendsto m).eventually (notMem_tsupport_iff_eventuallyEq.1 n)).mono (by simp +contextual))

theorem Linear.smooth_U₂ [FirstCountableTopology C] (c : Linear D G π) (k : IsCompact K) {φ : C → ℝ} (f : Continuous φ) (s : Supp K φ)
    (a : ContDiff ℝ ∞ α) (t : tsupport α ⊆ clear P K) : Sm H V π fun b => α (level b) * U P φ b :=
  let ⟨_, i, e⟩ := c.U_eq (P := P) k f s; c.sm k i a t e

end QuaternionForms.Position
