import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Filter Topology MvPolynomial Pre
open AppellHumbert₂ (E Period)
open scoped ContDiff

variable {R : Type} [CommRing R] {g n : ℕ} {M : Pre R n} {φ : R →+* ℂ} {Ω : Period g}

namespace Diff

theorem hasDerivAt_eval₂ {p : ℂ → V n ℂ} {v : V n ℂ} {t : ℂ} (h : ∀ i, HasDerivAt (p · i) (v i) t)
    (G : MvPolynomial (Fin (n + 1)) R) :
    HasDerivAt (fun t => eval₂ φ (p t) G) (∑ i, eval₂ φ (p t) (pderiv i G) * v i) t := by
  induction G using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t (φ a)
  | add F G hF hG => simpa [add_mul, Finset.sum_add_distrib] using hF.fun_add hG
  | mul_X F k hF =>
    have e (i) : eval₂ φ (p t) (pderiv i (F * X k)) * v i =
        eval₂ φ (p t) (pderiv i F) * v i * p t k + if i = k then eval₂ φ (p t) F * v k else 0 := by
      rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X]
      split_ifs with hi
      · subst hi; rw [pderiv_X_self, eval₂_one]; ring
      · rw [pderiv_X_of_ne (Ne.symm hi), eval₂_zero]; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, eval₂_mul, eval₂_X]
    exact hF.fun_mul (h k)

theorem hasDerivAt_lin {p : ℂ → V n ℂ} {v : V n ℂ} {t : ℂ} (h : ∀ i, HasDerivAt (p · i) (v i) t) (l : V n R) :
    HasDerivAt (fun t => lin φ l (p t)) (lin φ l v) t :=
  HasDerivAt.fun_sum fun i _ => (h i).const_mul (φ (l i))

theorem mem_tangent_of {p : ℂ → V n ℂ} {v : V n ℂ} {t : ℂ} (h : ∀ i, HasDerivAt (p · i) (v i) t)
    (hp : ∀ t, M.IsOnCone φ (p t)) : v ∈ M.tangent φ (p t) := mem_tangent.2 fun a => by
  have := hasDerivAt_eval₂ (φ := φ) h (M.G a)
  simp only [hp _ a] at this
  exact this.unique (hasDerivAt_const t 0)

variable (u : M.Unif φ Ω) (l : V n R)

def sec (z : E g) : ℂ := lin φ l (u.θ · z)

def aff (z : E g) : V n ℂ := fun i => u.θ i z / sec u l z

def wronskian (f h : E g → ℂ) (v z : E g) : ℂ := fderiv ℂ f z v * h z - f z * fderiv ℂ h z v

def affineCoordDeriv (z v : E g) : V n ℂ := fun i => wronskian (u.θ i) (sec u l) v z / sec u l z ^ 2

theorem isTheta_sec : IsTheta Ω 1 1 (sec u l) where
  differentiable := Differentiable.fun_sum (u := Finset.univ) fun i _ => (u.spans.1 i).differentiable.const_mul (φ (l i))
  shift a z := by
    intro w
    simp only [sec, lin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(u.spans.1 i).shift a z]
    ring

theorem aff_eq (z : E g) : aff u l z = (sec u l z)⁻¹ • (u.θ · z) := funext fun i => by
  simp [aff, div_eq_inv_mul]

theorem lin_aff (m : V n R) (z : E g) : lin φ m (aff u l z) = sec u m z / sec u l z := by
  rw [aff_eq, lin_smul, div_eq_inv_mul]; rfl

theorem on_aff (hM : M.IsModel g) (z : E g) : M.IsOnCone φ (aff u l z) := by
  rw [aff_eq]; exact hM.on_smul _ (hM.has_on (u.has z)).2

variable {u l}

theorem hasDerivAt_aff {γ : ℂ → E g} {v : E g} {t : ℂ} (h : HasDerivAt γ v t) (h0 : sec u l (γ t) ≠ 0) (i) :
    HasDerivAt (fun t => aff u l (γ t) i) (affineCoordDeriv u l (γ t) v i) t :=
  (((u.spans.1 i).differentiable (γ t)).hasFDerivAt.comp_hasDerivAt t h).fun_div
    (((isTheta_sec u l).differentiable (γ t)).hasFDerivAt.comp_hasDerivAt t h) h0

theorem affineCoordDeriv_tangent (hM : M.IsModel g) {γ : ℂ → E g} {v : E g} {t : ℂ} (h : HasDerivAt γ v t) (h0 : sec u l (γ t) ≠ 0) :
    affineCoordDeriv u l (γ t) v ∈ M.tangent φ (aff u l (γ t)) ∧ lin φ l (affineCoordDeriv u l (γ t) v) = 0 := by
  refine ⟨mem_tangent_of (p := fun t => aff u l (γ t)) (hasDerivAt_aff h h0) fun t => on_aff u l hM _, ?_⟩
  refine (hasDerivAt_lin (φ := φ) (p := fun t => aff u l (γ t)) (hasDerivAt_aff h h0) l).unique
    ((hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq ?_)
  filter_upwards [(((isTheta_sec u l).differentiable (γ t)).continuousAt.comp h.continuousAt).eventually_ne h0] with t' ht'
  rw [lin_aff]
  exact div_self ht'

theorem eq_zero_of_affineCoordDeriv (hI : KImmersion) {z v : E g} (h0 : sec u l z ≠ 0) (h : affineCoordDeriv u l z v = 0) : v = 0 := by
  refine hI g Ω _ u.θ u.principal u.spans ?_ z v (fderiv ℂ (sec u l) z v / sec u l z) fun i => ?_
  · by_contra H
    push Not at H
    exact h0 (by simp [sec, lin, H])
  · have := congrFun h i
    simp only [affineCoordDeriv, wronskian, Pi.zero_apply, div_eq_zero_iff, pow_eq_zero_iff two_ne_zero, h0, or_false] at this
    field_simp
    linear_combination this

theorem exists_inverse {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {Φ : E g → F} {a : E g}
    (h : AnalyticAt ℂ Φ a) (hi : ∀ v, fderiv ℂ Φ a v = 0 → v = 0) (hd : Module.finrank ℂ (E g) = Module.finrank ℂ F) :
    ∃ Ψ : F → E g, AnalyticAt ℂ Ψ (Φ a) ∧ Ψ (Φ a) = a ∧ ∀ᶠ y in 𝓝 (Φ a), Φ (Ψ y) = y := by
  have := FiniteDimensional.complete ℂ F
  let e : E g ≃L[ℂ] F :=
    ((fderiv ℂ Φ a).toLinearMap.linearEquivOfInjective ((injective_iff_map_eq_zero _).2 hi) hd).toContinuousLinearEquiv
  have he : HasFDerivAt Φ (e : E g →L[ℂ] F) a := h.differentiableAt.hasFDerivAt
  have hc : ContDiffAt ℂ ω Φ a := h.contDiffAt
  exact ⟨hc.localInverse he (by simp), (hc.to_localInverse he (by simp)).analyticAt, hc.localInverse_apply_image he (by simp),
    (hc.hasStrictFDerivAt' he (by simp)).eventually_right_inverse⟩

end Diff
open Diff

theorem hasInverse_of (hM : M.IsModel g) (hO : AppellHumbert₂.StOsgood) (hI : KImmersion) : HasInverse M g := by
  intro s φ Ω u hu
  have ho : (u.θ · 0) = φ ∘ s.o := funext hu
  obtain ⟨⟨-, h1, h2⟩, h3⟩ := hM.origin_fits s φ
  have s1 : sec u s.σ 0 = 1 := by rw [sec, ho, h1]
  have s0 : sec u s.σ 0 ≠ 0 := s1 ▸ one_ne_zero
  have a0 : aff u s.σ 0 = φ ∘ s.o := by rw [aff_eq, s1, ho]; simp
  have han (l) : AnalyticAt ℂ (sec u l) 0 :=
    hO g Set.univ _ isOpen_univ (isTheta_sec u l).differentiable.differentiableOn 0 trivial
  let Φ : E g → Option (Fin (g - 1)) → ℂ := fun z k => sec u (k.elim s.τ s.υ) z / sec u s.σ z
  have hΦ : AnalyticAt ℂ Φ 0 := analyticAt_pi_iff.2 fun k => (han _).fun_div (han _) s0
  have Φ0 : Φ 0 = 0 := funext fun k => by
    cases k <;> simp [Φ, sec, ho, h2, h3]
  have hU : M.Unram φ s.σ s.τ s.υ (φ ∘ s.o) :=
    (s.pencil ℂ φ _ (fun h => by rw [h] at h1; simp [lin] at h1) (a0 ▸ on_aff u s.σ hM 0) h2).2.2 (by rw [h3, mul_zero])
  obtain ⟨Ψ, hΨ, Ψ0, hr⟩ := exists_inverse hΦ (fun v hv => by
    have hγ : HasDerivAt (fun t : ℂ => t • v) v 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
    have s0' : sec u s.σ ((fun t : ℂ => t • v) 0) ≠ 0 := by simpa using s0
    have hd : HasDerivAt (fun t : ℂ => Φ (t • v)) 0 0 :=
      hv ▸ hΦ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)
    have hk (k : Option (Fin (g - 1))) : lin φ (k.elim s.τ s.υ) (affineCoordDeriv u s.σ 0 v) = 0 := by
      have := hasDerivAt_lin (φ := φ) (p := fun t : ℂ => aff u s.σ (t • v)) (hasDerivAt_aff hγ s0') (k.elim s.τ s.υ)
      simp only [lin_aff, zero_smul] at this
      exact this.unique (hasDerivAt_pi.1 hd k)
    have ht := affineCoordDeriv_tangent hM hγ s0'
    simp only [zero_smul, a0] at ht
    exact eq_zero_of_affineCoordDeriv hI s0 (hU _ ht.1 ht.2 (hk none) fun k => hk (some k))) (by
    have := hM.pos
    simp
    omega)
  rw [Φ0] at hΨ Ψ0 hr
  let j : ℂ →L[ℂ] Option (Fin (g - 1)) → ℂ := ContinuousLinearMap.single ℂ (fun _ => ℂ) none
  have hγ : AnalyticAt ℂ (fun t => Ψ (j t)) 0 := hΨ.comp_of_eq (j.analyticAt 0) (map_zero j)
  have γ0 : Ψ (j 0) = 0 := by rw [map_zero, Ψ0]
  refine ⟨fun t => Ψ (j t), γ0, hγ, ?_⟩
  have hj : Tendsto j (𝓝 0) (𝓝 0) := by simpa using j.continuous.tendsto 0
  filter_upwards [hj.eventually hr, (((isTheta_sec u s.σ).differentiable.continuous.continuousAt).comp
    hγ.continuousAt).eventually_ne (y := 0) (by simpa [Ψ0] using s0)] with t ht hne
  have hne' : sec u s.σ (Ψ (j t)) ≠ 0 := hne
  refine ⟨⟨hne', fun k => ?_⟩, ?_⟩
  · have : sec u (s.υ k) (Ψ (j t)) / sec u s.σ (Ψ (j t)) = 0 := (congrFun ht (some k)).trans (by simp [j])
    exact (div_eq_zero_iff.1 this).resolve_right hne'
  · have : sec u s.τ (Ψ (j t)) / sec u s.σ (Ψ (j t)) = t := (congrFun ht none).trans (by simp [j])
    exact (div_eq_iff hne').1 this

end AbelianMotives.ClassicalResults₂.Cv
