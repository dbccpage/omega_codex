import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.SiegelFamily
open ShtukaTheory.Abelian Complex Filter Topology Metric
open AppellHumbert₂ (E lat)
open scoped ContDiff

namespace Lift
variable {g n d : ℕ}

theorem same_symm {ι : Type} {P Q : ι → ℂ} (h : Same P Q) : Same Q P := by
  obtain ⟨hP, c, rfl⟩ := h
  have hc : c ≠ 0 := left_ne_zero_of_smul hP
  exact ⟨right_ne_zero_of_smul hP, c⁻¹, (inv_smul_smul₀ hc Q).symm⟩

theorem same_trans {ι : Type} {P Q R : ι → ℂ} (h : Same P Q) (h' : Same Q R) : Same P R := by
  obtain ⟨hP, c, hc⟩ := h
  obtain ⟨-, e, he⟩ := h'
  exact ⟨hP, c * e, by rw [hc, he, smul_smul]⟩

theorem exists_leftInverse {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {f : V → W} {a : V} (hf : AnalyticAt ℂ f a)
    (hi : ∀ v, fderiv ℂ f a v = 0 → v = 0) : ∃ r : W → V, AnalyticAt ℂ r (f a) ∧ ∀ᶠ x in 𝓝 a, r (f x) = x := by
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  obtain ⟨l, hl⟩ := (fderiv ℂ f a).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 hi)
  set Λ : W →L[ℂ] V := LinearMap.toContinuousLinearMap l with hΛ
  have h1 : ContDiffAt ℂ ω (Λ ∘ f) a := ((Λ.analyticAt _).comp hf).contDiffAt
  have h2 : HasFDerivAt (Λ ∘ f) (ContinuousLinearEquiv.refl ℂ V : V →L[ℂ] V) a := by
    have h := Λ.hasFDerivAt.comp a hf.differentiableAt.hasFDerivAt
    have e : Λ.comp (fderiv ℂ f a) = (ContinuousLinearEquiv.refl ℂ V : V →L[ℂ] V) :=
      ContinuousLinearMap.ext fun v => LinearMap.congr_fun hl v
    rwa [e] at h
  have h3 : (ω : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨h1.localInverse h2 h3 ∘ Λ, ?_, (h1.hasStrictFDerivAt' h2 h3).eventually_left_inverse⟩
  exact AnalyticAt.comp (h1.to_localInverse h2 h3).analyticAt (Λ.analyticAt _)

variable (F : Frame g n d)

def Per (w : E g) : Prop := ∀ i, ∃ k : ℤ, F.Ω.symm w i = k

theorem same_iff (v w : E g) : Same (F.θ v) (F.θ w) ↔ Per F (v - w) := by
  constructor
  · intro h i
    have := F.inj (F.Ω.symm v) (F.Ω.symm w) (by simpa using h) i
    simpa using this
  · intro h
    choose k hk using h
    have e : v = w + lat F.Ω k := by
      rw [lat, ← funext hk]
      simp
    refine ⟨F.ne v, F.χ k * AppellHumbert₂.fac ((d : ℂ) • 1) (lat F.Ω k) w, funext fun i => ?_⟩
    rw [e]
    exact (F.theta i).shift k w

theorem Per.eq_zero {w : E g} (h : Per F w) (hw : ‖F.Ω.symm w‖ < 1) : w = 0 := by
  rw [← F.Ω.symm.map_eq_zero_iff]
  funext i
  obtain ⟨k, hk⟩ := h i
  have h1 := (norm_le_pi_norm (F.Ω.symm w) i).trans_lt hw
  rw [hk, Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h1
  simp [hk, h1]

theorem Per.sub {v w : E g} (h : Per F v) (h' : Per F w) : Per F (v - w) := fun i => by
  obtain ⟨k, hk⟩ := h i
  obtain ⟨l, hl⟩ := h' i
  exact ⟨k - l, by simp [hk, hl]⟩

theorem eventually_const {X : Type} [TopologicalSpace X] {x : X} {ψ : X → E g} (hc : ContinuousAt ψ x)
    (h : ∀ᶠ y in 𝓝 x, Per F (ψ y)) : ∀ᶠ y in 𝓝 x, ψ y = ψ x := by
  have hΩ : Continuous fun w : E g => F.Ω.symm w := F.Ω.symm.toLinearMap.continuous_of_finiteDimensional
  have h1 : ContinuousAt (fun y => ‖F.Ω.symm (ψ y - ψ x)‖) x :=
    (hΩ.continuousAt.comp (hc.sub continuousAt_const)).norm
  filter_upwards [h, h1.eventually_lt (g := fun _ => 1) continuousAt_const (by simp)] with y hy hy'
  exact sub_eq_zero.1 ((hy.sub F h.self_of_nhds).eq_zero F hy')

theorem diff : Differentiable ℂ F.θ := differentiable_pi.2 fun i => (F.theta i).diff

theorem near (p : ℂ × E g) (hp : p.1 ≠ 0) {U : Set (ℂ × E g)} (hU : U ∈ 𝓝 p) :
    ∀ᶠ Q in 𝓝 (p.1 • F.θ p.2), (∃ w, Same Q (F.θ w)) → ∃ q ∈ U, Q = q.1 • F.θ q.2 := by
  have hΩ : Continuous fun x : HomologyBasisIndex g → ℝ => F.Ω x := F.Ω.toLinearMap.continuous_of_finiteDimensional
  have hθ := (diff F).continuous
  set K : Set (E g) := (fun x => p.2 + F.Ω x) '' closedBall 0 (1 / 2) with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).image (continuous_const.add hΩ)
  have hKn : K.Nonempty := ⟨_, 0, mem_closedBall_self (by norm_num), rfl⟩
  obtain ⟨w₁, -, hw₁⟩ := hKc.exists_isMinOn hKn hθ.norm.continuousOn
  have hδ : 0 < ‖F.θ w₁‖ := norm_pos_iff.2 (F.ne w₁)
  set R : ℝ := (‖p.1 • F.θ p.2‖ + 1) / ‖F.θ w₁‖ with hR
  have hS : IsCompact ((fun q : ℂ × E g => q.1 • F.θ q.2) '' (closedBall 0 R ×ˢ K \ interior U)) :=
    (((isCompact_closedBall _ _).prod hKc).diff isOpen_interior).image (continuous_fst.smul (hθ.comp continuous_snd))
  have hn : p.1 • F.θ p.2 ∈ ((fun q : ℂ × E g => q.1 • F.θ q.2) '' (closedBall 0 R ×ˢ K \ interior U))ᶜ := by
    rintro ⟨⟨c, w⟩, ⟨⟨-, x, hx, hw⟩, hq⟩, he⟩
    replace hw : p.2 + F.Ω x = w := hw
    replace he : c • F.θ w = p.1 • F.θ p.2 := he
    have hs : Same (F.θ p.2) (F.θ w) := ⟨F.ne _, p.1⁻¹ * c, by rw [mul_smul, he, inv_smul_smul₀ hp]⟩
    have h0 : w - p.2 = 0 := by
      refine ((same_iff F _ _).1 (same_symm hs)).eq_zero F ?_
      rw [← hw, add_sub_cancel_left, LinearEquiv.symm_apply_apply]
      exact (mem_closedBall_zero_iff.1 hx).trans_lt (by norm_num)
    rw [sub_eq_zero] at h0
    rw [h0] at he hq
    rw [smul_left_injective ℂ (F.ne p.2) he] at hq
    exact hq (mem_interior_iff_mem_nhds.2 hU)
  filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hn,
    continuous_norm.continuousAt.eventually_lt (g := fun _ => ‖p.1 • F.θ p.2‖ + 1) continuousAt_const (lt_add_one _)]
    with Q hQ hQ'
  rintro ⟨w, hw⟩
  set a := F.Ω.symm (w - p.2) with ha
  set w' := p.2 + F.Ω fun i => a i - round (a i) with hw'
  have hm : w' ∈ K := by
    refine ⟨_, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_), rfl⟩
    exact abs_sub_round (a i)
  have hs : Same (F.θ w) (F.θ w') := by
    refine (same_iff F _ _).2 fun i => ⟨round (a i), ?_⟩
    rw [hw', ← sub_sub, map_sub, LinearEquiv.symm_apply_apply, ← ha]
    simp
  obtain ⟨-, c, hc⟩ := same_trans hw hs
  refine ⟨(c, w'), interior_subset ?_, hc⟩
  by_contra hu
  refine hQ ⟨(c, w'), ⟨⟨mem_closedBall_zero_iff.2 ?_, hm⟩, hu⟩, hc.symm⟩
  have h1 : ‖F.θ w₁‖ ≤ ‖F.θ w'‖ := hw₁ hm
  rw [hc, norm_smul] at hQ'
  rw [hR, le_div_iff₀ hδ]
  exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg c)).trans hQ'.le

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (P : V → Fin (n + 1) → ℂ)

def IsLift (φ : V → E g) (z : V) : Prop := AnalyticAt ℂ φ z ∧ ∀ᶠ y in 𝓝 z, Same (P y) (F.θ (φ y))

variable {F P}

theorem exists_isLift (hO : AppellHumbert₂.StOsgood) {z : V} (hP : AnalyticAt ℂ P z) (h : ∀ y, ∃ w, Same (P y) (F.θ w)) :
    ∃ φ, IsLift F P φ z := by
  obtain ⟨w, h0, c, hc⟩ := h z
  have hc0 : c ≠ 0 := left_ne_zero_of_smul (hc ▸ h0)
  have hθ : AnalyticAt ℂ F.θ w :=
    AnalyticAt.pi fun i => hO g Set.univ _ isOpen_univ (F.theta i).diff.differentiableOn w trivial
  have h2 : AnalyticAt ℂ (fun q : ℂ × E g => F.θ q.2) (c, w) := AnalyticAt.comp (f := Prod.snd) hθ analyticAt_snd
  have hΘ : AnalyticAt ℂ (fun q : ℂ × E g => q.1 • F.θ q.2) (c, w) := analyticAt_fst.smul h2
  have h3 : HasFDerivAt (fun q : ℂ × E g => F.θ q.2) ((fderiv ℂ F.θ w).comp (ContinuousLinearMap.snd ℂ ℂ (E g))) (c, w) :=
    HasFDerivAt.comp (f := Prod.snd) (c, w) (diff F w).hasFDerivAt hasFDerivAt_snd
  have h4 := (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, w))).fun_smul h3
  obtain ⟨r, hr, hl⟩ := exists_leftInverse hΘ fun v hv => by
    rw [h4.fderiv] at hv
    replace hv : c • fderiv ℂ F.θ w v.2 + v.1 • F.θ w = 0 := by simpa using hv
    have h5 : v.2 = 0 := F.projectiveImmersion₂ w v.2 (c⁻¹ * -v.1) (by
      rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left hv, inv_smul_smul₀ hc0])
    rw [h5, map_zero, smul_zero, zero_add] at hv
    exact Prod.ext ((smul_eq_zero.1 hv).resolve_right (F.ne w)) h5
  have hn := near F (c, w) hc0 hl
  replace hr : AnalyticAt ℂ r (P z) := hc ▸ hr
  refine ⟨fun y => (r (P y)).2, analyticAt_snd.comp (hr.comp hP), ?_⟩
  have ht : Tendsto P (𝓝 z) (𝓝 (c • F.θ w)) := hc ▸ hP.continuousAt
  filter_upwards [ht.eventually hn] with y hy
  obtain ⟨q, hq, e⟩ := hy (h y)
  replace hq : r (q.1 • F.θ q.2) = q := hq
  obtain ⟨_, h6, -⟩ := h y
  exact ⟨h6, q.1, by rw [e, hq]⟩

theorem IsLift.eventually {φ : V → E g} {z : V} (h : IsLift F P φ z) : ∀ᶠ y in 𝓝 z, IsLift F P φ y :=
  h.1.eventually_analyticAt.and h.2.eventually_nhds

theorem IsLift.fderiv_eq {φ ψ : V → E g} {z : V} (h : IsLift F P φ z) (h' : IsLift F P ψ z) :
    fderiv ℂ φ z = fderiv ℂ ψ z := by
  have h1 := eventually_const F (ψ := fun y => φ y - ψ y) (h.1.continuousAt.sub h'.1.continuousAt) (by
    filter_upwards [h.2, h'.2] with y hy hy'
    exact (same_iff F _ _).1 (same_trans (same_symm hy) hy'))
  have h2 : φ =ᶠ[𝓝 z] fun y => ψ y + (φ z - ψ z) := by
    filter_upwards [h1] with y hy
    rw [← hy, add_sub_cancel]
  rw [h2.fderiv_eq, fderiv_add_const]

theorem IsLift.translate {φ : V → E g} {z u : V} (h : IsLift F P φ (z + u)) (hu : ∀ y, Same (P (y + u)) (P y)) :
    IsLift F P (fun y => φ (y + u)) z := by
  have h1 : AnalyticAt ℂ (fun y : V => y + u) z := analyticAt_id.add analyticAt_const
  refine ⟨AnalyticAt.comp (f := fun y => y + u) h.1 h1, ?_⟩
  filter_upwards [h1.continuousAt.eventually h.2] with y hy
  exact same_trans (same_symm (hu y)) hy

theorem same_of_fderiv (L : V →L[ℂ] E g) (h : ∀ z, ∃ φ, IsLift F P φ z) (hL : ∀ z φ, IsLift F P φ z → fderiv ℂ φ z = L)
    (h0 : Same (P 0) (F.θ 0)) (z : V) : Same (P z) (F.θ (L z)) := by
  let _ : NormedSpace ℝ V := .restrictScalars ℝ ℂ V
  have hc : IsLocallyConstant fun z => Same (P z) (F.θ (L z)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    obtain ⟨φ, hφ⟩ := h x
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hφ.eventually
    have key (y : V) (hy : y ∈ ball x ε) : Same (P y) (F.θ (L y)) ↔ Per F (φ y - L y) := by
      have h1 := (hb y hy).2.self_of_nhds
      rw [← same_iff]
      exact ⟨same_trans (same_symm h1), same_trans h1⟩
    filter_upwards [ball_mem_nhds x hε] with y hy
    have h2 : φ y - L y = φ x - L x :=
      isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (f := fun y => φ y - L y) (convex_ball x ε).isPreconnected
        (fun u hu => ((hb u hu).1.differentiableAt.sub L.differentiableAt).differentiableWithinAt)
        (fun u hu => by
          rw [fderiv_fun_sub (hb u hu).1.differentiableAt L.differentiableAt, hL u φ (hb u hu), L.fderiv, sub_self]
          rfl) hy (mem_ball_self hε)
    rw [key y hy, key x (mem_ball_self hε), h2]
  rw [hc.apply_eq_of_preconnectedSpace z 0, map_zero]
  exact h0

theorem pos_add (τ : sym g) (a b : HomologyBasisIndex g → ℝ) : pos τ (a + b) = pos τ a + pos τ b := by
  funext i
  simp only [pos, Pi.add_apply, ofReal_add, mul_add, Finset.sum_add_distrib]
  ring

end Lift

open Lift in
theorem lift (hA : AppellHumbertInputs) : StLift := by
  intro g n d F τ P hτ hP hper h h0
  have hPa (z) : AnalyticAt ℂ P z := by
    let e := EuclideanSpace.equiv (Fin g) ℂ
    refine AnalyticAt.pi fun i => ?_
    have h1 := hA.1 g Set.univ (fun v => P (e v) i) isOpen_univ
      ((differentiable_pi.1 hP i).comp e.differentiable).differentiableOn (e.symm z) trivial
    exact h1.comp (e.symm.analyticAt z)
  have hex (z) := exists_isLift hA.1 (hPa z) h
  choose φ hφ using hex
  set D := fun z => fderiv ℂ (φ z) z with hD
  have hDd : Differentiable ℂ D := fun z => by
    have h1 : D =ᶠ[𝓝 z] fderiv ℂ (φ z) := by
      filter_upwards [(hφ z).eventually] with y hy
      exact (hφ y).fderiv_eq hy
    exact (hφ z).1.fderiv.differentiableAt.congr_of_eventuallyEq h1
  have hDp (a : HomologyBasisIndex g → ℤ) (z) : D (z + pos τ fun i => a i) = D z := by
    have h1 := ((hφ _).translate (hper a)).fderiv_eq (hφ z)
    rwa [fderiv_comp_add_right] at h1
  have hc : Continuous (pos τ) := continuous_pi fun i => by
    simp only [pos]
    fun_prop
  have hb : Bornology.IsBounded (Set.range D) := by
    refine ((isCompact_Icc (a := (0 : HomologyBasisIndex g → ℝ)) (b := 1)).image (hDd.continuous.comp hc)).isBounded.subset ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := hτ.2 z
    refine ⟨fun i => Int.fract (x i), ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩, ?_⟩
    rw [Function.comp_apply, ← hDp fun i => ⌊x i⌋, ← pos_add]
    congr 2
    funext i
    simp
  exact ⟨D 0, same_of_fderiv (D 0) (fun z => ⟨_, hφ z⟩)
    (fun z ψ hψ => (hψ.fderiv_eq (hφ z)).trans (hDd.apply_eq_apply_of_bounded hb z 0)) h0⟩

end AbelianMotives.ClassicalResults₂.SiegelFamily
