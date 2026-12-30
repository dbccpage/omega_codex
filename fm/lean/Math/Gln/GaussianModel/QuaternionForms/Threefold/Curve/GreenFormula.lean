import Gln.GaussianModel.QuaternionForms.Threefold.Curve.ChainRule

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff Quaternion RightActions
set_option linter.unusedSectionVars false
open Grad

variable {X κ : Type} [Fintype κ] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X]
  {H : Set (X → ℝ≥0∞)} [Boxed H] {U K : Set X} {Y : Cut H U} {φ ψ f g w : X → ℝ} {r : ℝ}

namespace Grad

structure Inside (H : Set (X → ℝ≥0∞)) (f : X → ℝ) (U : Set X) : Prop where
  smooth (x) : SmoothAt H f x
  compact : HasCompactSupport f
  subset : tsupport f ⊆ U

theorem Inside.of_bump (b : IsBump H f U) : Inside H f U := ⟨b.smooth, b.isTest.compact, b.tsupport_subset⟩
theorem Inside.mono (a : Inside H f K) (s : K ⊆ U) : Inside H f U := ⟨a.1, a.2, a.3.trans s⟩
theorem Inside.continuous (a : Inside H f U) : Continuous f := continuous_iff_continuousAt.2 fun x => (a.1 x).continuousAt
theorem Inside.test (a : Inside H f U) : TestOn f U := ⟨.of_continuous a.continuous a.2, a.3⟩

theorem Inside.mul (a : Inside H f U) (b : SmoothOn H g U) : Inside H (f * g) U :=
  ⟨(smoothOn_mul fun x m => (a.1 x).mul (b x (a.3 m))).smoothAt a.2.mul_right, a.2.mul_right, tsupport_mul_subset_left.trans a.3⟩

variable (G : Y.Gradient) (c : Y.IsCurve)
include c

theorem green_inside (a : Inside H f U) (b : SmoothOn H g (tsupport f)) :
    Integrable (fun x => herm (G.d f x) (G.d g x)) G.μ ∧ Integrable (fun x => f x * G.Δ g x) G.μ ∧
      ∫ x, herm (G.d f x) (G.d g x) ∂G.μ = (-∫ x, f x * G.Δ g x ∂G.μ : ℝ) := by
  obtain ⟨φ, p, k⟩ := exists_carries a.2 (fun x _ => a.1 x) fun x m => isRegion_smooth Y g x ⟨a.3 m, b x m⟩
  have s : tsupport φ ⊆ U := fun _ m => (p.tsupport_subset m).1
  have t : SmoothOn H g (tsupport φ) := fun _ m => (p.tsupport_subset m).2
  have d := dens_Ω G k.compact s k.smooth t
  have e : ∀ᵐ x ∂G.μ, φ x • herm (G.d f x) (G.d g x) = herm (G.d f x) (G.d g x) := by
    filter_upwards [G.congr f fun _ => 0, G.const 0] with x e z
    by_cases n : φ x = 1
    exacts [by simp [n], by simp [e (k.zero n), z]]
  refine ⟨(integrable_test k.1 subset_rfl d.integrable).congr e, integrable_test a.test.1 subset_rfl (G.integrableOn_Δ a.2 a.3 b), ?_⟩
  rw [← integral_congr_ae e, ← d.eq k.1 subset_rfl, c k s t, G.Δ_eq a.test b]

theorem green_real (a : Inside H f U) (b : SmoothOn H g (tsupport f)) :
    Integrable (fun x => inner ℝ (G.d f x) (G.d g x)) G.μ ∧ ∫ x, inner ℝ (G.d f x) (G.d g x) ∂G.μ = -∫ x, f x * G.Δ g x ∂G.μ := by
  obtain ⟨i, -, e⟩ := green_inside G c a b
  simpa [e] using And.intro (reL.integrable_comp i) (reL.integral_comp_comm i)

theorem d_eq_zero_inside (a : Inside H f U) : ∀ᵐ x ∂G.μ, f x = 0 → G.d f x = 0 := by
  have i := (green_real G c a fun x _ => a.1 x).1
  have m : MeasurableSet {x | f x = 0} := a.continuous.measurable (.singleton 0)
  have key (n : ℕ) : n * ∫ x in {x | f x = 0}, inner ℝ (G.d f x) (G.d f x) ∂G.μ ≤ ∫ x in tsupport f, Real.pi / 2 * |G.Δ f x| ∂G.μ := by
    let Φ (t : ℝ) := (n * t).arctan
    have p : ContDiff ℝ ∞ Φ := Real.contDiff_arctan.comp (by fun_prop)
    have d (t) : deriv Φ t = _ := ((hasDerivAt_id' t).const_mul (n : ℝ)).arctan.deriv
    have z : Φ 0 = 0 := by simp [Φ]
    obtain ⟨j, e⟩ := green_real (f := Φ ∘ f) G c ⟨fun x => (a.1 x).comp p, a.2.comp_left z, (tsupport_comp_subset z f).trans a.3⟩ fun x _ => a.1 x
    rw [← integral_indicator m, ← integral_const_mul]
    refine (integral_mono_ae ((i.indicator m).const_mul _) j ?_).trans (e.trans_le ((neg_le_abs _).trans ?_))
    · filter_upwards [G.comp f isOpen_univ p.contDiffOn] with x e
      rw [(e (a.1 x) (by simp)).1, real_inner_smul_left, d]
      by_cases z : f x = 0 <;> simp [z]
      positivity
    · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x => (Φ ∘ f) x * _) (smul_test_eq_zero (tsupport_comp_subset z f)),
        ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((G.integrableOn_Δ a.2 a.3 fun x _ => a.1 x).abs.const_mul _) (.of_forall fun x => ?_)
      exact norm_mul_le_of_le (abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩) le_rfl
  have := (integral_eq_zero_iff_of_nonneg (fun _ => real_inner_self_nonneg) (i.restrict (s := {x | f x = 0}))).1 <|
    (integral_nonneg fun _ => real_inner_self_nonneg).antisymm' <| not_lt.1 fun p =>
      (exists_lt_nsmul p _).elim fun n l => (key n).not_gt (l.trans_eq (nsmul_eq_mul _ _))
  simpa using ae_imp_of_ae_restrict this

theorem d_eq_zero (f) : ∀ᵐ x ∂G.μ, f x = 0 → G.d f x = 0 := ae_of_local fun x n => by
  obtain ⟨ψ, b, e⟩ := exists_bump (isCompact_singleton (x := x))
    (forall_eq.2 (isRegion_smooth Y f x (by_contra fun h => n fun _ => (G.junk h).1)))
  refine ⟨_, nhds_le_boxes (isRegion_interior x (e x rfl)), ?_⟩
  filter_upwards [d_eq_zero_inside G c (((Inside.of_bump b).mul (g := f) fun _ m => m.2).mono fun _ m => m.1), G.congr (ψ * f) f] with y z e m n
  rw [← (e (mem_of_superset m (by simp +contextual))).1, z (by simp [n])]

end Grad

namespace Cut.Gradient
variable (G : Y.Gradient)

theorem d_eq_of_eq (c : Y.IsCurve) (f g) : ∀ᵐ x ∂G.μ, SmoothAt H f x → SmoothAt H g x → f x = g x → G.d f x = G.d g x := by
  filter_upwards [d_eq_zero G c (f - g), G.sub f g] with x z s a b e
  rw [← sub_eq_zero, ← (s a b).1, z (sub_eq_zero.2 e)]

theorem green (c : Y.IsCurve) (k : IsCompact K) (s : K ⊆ U) (a : SmoothOn H f K) (b : SmoothOn H g K) (z : ∀ᵐ x ∂G.μ, x ∉ K → f x = 0) :
    Integrable (fun x => herm (G.d f x) (G.d g x)) G.μ ∧ Integrable (fun x => f x * G.Δ g x) G.μ ∧
      ∫ x, herm (G.d f x) (G.d g x) ∂G.μ = (-∫ x, f x * G.Δ g x ∂G.μ : ℝ) := by
  obtain ⟨ψ, p, e⟩ := exists_bump k fun x m => isRegion_pair Y f g x ⟨s m, a x m, b x m⟩
  have i := (Inside.of_bump p).mul (g := f) fun _ m => m.2.1
  have E : ∀ᵐ x ∂G.μ, herm (G.d (ψ * f) x) (G.d g x) = herm (G.d f x) (G.d g x) ∧ (ψ * f) x * G.Δ g x = f x * G.Δ g x := by
    filter_upwards [z, d_eq_zero G c f, d_eq_zero G c (ψ * f), G.d_eq_of_eq c (ψ * f) f] with x z u v d
    by_cases m : x ∈ K
    · have : ψ x = 1 := ((e x m).filter_mono nhds_le_boxes).eq_of_nhds
      simp [d (i.1 x) (a x m), this]
    · simp [u, v, z m]
  obtain ⟨E, E'⟩ := eventually_and.1 E
  rw [← integrable_congr E, ← integrable_congr E', ← integral_congr_ae E, ← integral_congr_ae E']
  exact green_inside G c (i.mono fun _ m => m.1) fun _ m => (i.3 m).2.2

theorem green' (c : Y.IsCurve) (k : IsCompact K) (o : IsRegion H Kᶜ) (s : K ⊆ U) (a : SmoothOn H f K) (b : SmoothOn H g K)
    (z : ∀ᵐ x ∂G.μ, x ∉ K → f x = 0) : ∫ x, herm (G.d f x) (G.d g x) ∂G.μ = (-∫ x in K, g x * G.Δ f x ∂G.μ : ℝ) := by
  obtain ⟨ψ, p, e⟩ := exists_bump k fun x m => isRegion_pair Y f g x ⟨s m, a x m, b x m⟩
  have i := (Inside.of_bump p).mul (g := g) fun _ m => m.2.2
  obtain ⟨-, j, h⟩ := green_inside (g := f) G c (i.mono fun _ m => m.1) fun _ m => (i.3 m).2.1
  have one (x) (m : x ∈ K) : (ψ * g) x = g x := by simp [((e x m).filter_mono nhds_le_boxes).eq_of_nhds]
  have E : ∀ᵐ x ∂G.μ, starL (herm (G.d f x) (G.d g x)) = herm (G.d (ψ * g) x) (G.d f x) := by
    filter_upwards [z, d_eq_zero G c f, G.d_eq_of_eq c (ψ * g) g] with x z u d
    by_cases m : x ∈ K
    exacts [by simp [d (i.1 x) (b x m) (one x m)], by simp [u (z m)]]
  suffices ∫ x in Kᶜ, (ψ * g) x * G.Δ f x ∂G.μ = 0 by
    refine star_injective ((starL.integral_comp_comm (G.green c k s a b z).1).symm.trans ?_)
    rw [integral_congr_ae E, h, ← integral_add_compl k.measurableSet j, this, add_zero, Quaternion.star_coe,
      setIntegral_congr_fun k.measurableSet fun x m => congrArg (· * _) (one x m)]
  obtain ⟨L, l, cover⟩ := exists_compacts G.μ k.measurableSet.compl
  choose χ q e using fun n => exists_bump (isCompact_accumulate (fun n => (l n).1) n) fun x m => o x (iUnion₂_subset (fun n _ => (l n).2) m)
  have Z (n x) (m : x ∈ K) : χ n x = 0 := image_eq_zero_of_notMem_tsupport fun h => (q n).tsupport_subset h m
  rw [← integral_indicator k.measurableSet.compl]
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (F := fun n x => χ n x * ((ψ * g) x * G.Δ f x)) _
    (fun n => (q n).isTest.measurable.aestronglyMeasurable.mul j.1) (j.norm.const_mul 1)
    (fun n => .of_forall fun x => norm_mul_le_of_le ((abs_of_nonneg ((q n).mem x).1).trans_le ((q n).mem x).2) le_rfl)
    (cover.mono fun x h => tendsto_nhds_of_eventually_eq ?_)) (tendsto_const_nhds.congr fun n => ?_)
  · by_cases m : x ∈ K
    · simp [m, Z]
    obtain ⟨N, h⟩ := h m
    filter_upwards [eventually_ge_atTop N] with n l
    simp [m, ((e n x (mem_accumulate.2 ⟨N, l, h⟩)).filter_mono nhds_le_boxes).eq_of_nhds]
  · have i := i.mul fun x _ => (q n).smooth x
    have := (green_real (g := f) G c (i.mono fun _ m => m.1) fun _ m => (i.3 m).2.1).2
    rw [integral_eq_zero_of_ae] at this
    · simpa only [Pi.mul_apply, mul_comm _ (χ n _), mul_assoc] using (zero_eq_neg.1 this).symm
    filter_upwards [z, d_eq_zero G c f, d_eq_zero G c (ψ * g * χ n)] with x z u v
    by_cases m : x ∈ K
    exacts [by simp [v, Z n x m], by simp [u (z m)]]

end Cut.Gradient
end QuaternionForms.Walls
