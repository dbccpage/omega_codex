import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.ParameterInverse

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Matrix Filter Topology MvPolynomial Pre
open AppellHumbert₂ (E Period)
open scoped Real

variable {R : Type} [CommRing R] {g n : ℕ} {M : Pre R n} {φ : R →+* ℂ} {Ω : Period g}

namespace Diff

theorem eval_smul_of_homog {σ : Type} [Fintype σ] {F : MvPolynomial σ ℂ} {e : ℕ} (he : F.IsHomogeneous e) (c : ℂ) (p : σ → ℂ) :
    eval (c • p) F = c ^ e * eval p F := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : ∑ i, d i = e := by
    rw [← he (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd']
  ring

theorem exists_leftInverse {σ ι κ : Type} [Finite σ] [Fintype ι] [Fintype κ] [DecidableEq κ] (S : Set (MvPolynomial σ ℂ))
    (A : Matrix ι κ (MvPolynomial σ ℂ)) (hA : ∀ p : σ → ℂ, (∀ G ∈ S, eval p G = 0) → ∀ v, A.map (eval p) *ᵥ v = 0 → v = 0) :
    ∃ B : Matrix κ ι (MvPolynomial σ ℂ), ∀ p : σ → ℂ, (∀ G ∈ S, eval p G = 0) → B.map (eval p) * A.map (eval p) = 1 := by
  classical
  let J : Ideal (MvPolynomial σ ℂ) :=
    { carrier := {h | ∃ B : Matrix κ ι (MvPolynomial σ ℂ), ∀ p : σ → ℂ, (∀ G ∈ S, eval p G = 0) →
        B.map (eval p) * A.map (eval p) = eval p h • 1}
      add_mem' := by
        rintro a b ⟨B, hB⟩ ⟨B', hB'⟩
        refine ⟨B + B', fun p hp => ?_⟩
        rw [Matrix.map_add _ (map_add _), Matrix.add_mul, hB p hp, hB' p hp, map_add, add_smul]
      zero_mem' := ⟨0, fun p _ => by simp⟩
      smul_mem' := by
        rintro c a ⟨B, hB⟩
        refine ⟨c • B, fun p hp => ?_⟩
        have : (c • B).map (eval p) = eval p c • B.map (eval p) := by ext; simp
        rw [this, Matrix.smul_mul, hB p hp, smul_eq_mul, map_mul, mul_smul] }
  have hJ : J = ⊤ := by
    by_contra hJ
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal J hJ
    obtain ⟨x, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hm
    have hx (h) (hh : h ∈ J) : eval x h = 0 := by
      simpa [aeval_eq_eval] using (mem_vanishingIdeal_singleton_iff x h).1 (hle hh)
    have hS : ∀ G ∈ S, eval x G = 0 := fun G hG => hx G ⟨0, fun p hp => by simp [hp G hG]⟩
    obtain ⟨L, hL⟩ := (Matrix.toLin' (A.map (eval x))).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.2 fun v hv => hA x hS v hv)
    have hL' : LinearMap.toMatrix' L * A.map (eval x) = 1 := by
      simpa [LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' hL
    let L' : Matrix κ ι (MvPolynomial σ ℂ) := (LinearMap.toMatrix' L).map C
    have h1 : eval x (L' * A).det = 1 := by
      have : L'.map (eval x) = LinearMap.toMatrix' L := by ext; simp [L']
      rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, this, hL', det_one]
    refine one_ne_zero (h1.symm.trans (hx _ ⟨(L' * A).adjugate * L', fun p _ => ?_⟩))
    rw [← Matrix.map_mul, Matrix.mul_assoc, adjugate_mul]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  obtain ⟨B, hB⟩ : (1 : MvPolynomial σ ℂ) ∈ J := hJ ▸ Submodule.mem_top
  exact ⟨B, fun p hp => by simpa using hB p hp⟩

theorem fderiv_shift {f e : E g → ℂ} {w : E g} (hf : Differentiable ℂ f) (he : Differentiable ℂ e)
    (h : ∀ z, f (z + w) = e z * f z) (z v : E g) : fderiv ℂ f (z + w) v = e z * fderiv ℂ f z v + f z * fderiv ℂ e z v := by
  rw [← fderiv_comp_add_right, funext h, fderiv_fun_mul (he z) (hf z)]
  simp

theorem isTheta_wronskian (hO : AppellHumbert₂.StOsgood) {f h : E g → ℂ} (hf : IsTheta Ω 1 1 f) (hh : IsTheta Ω 1 1 h) (v : E g) :
    IsTheta Ω 1 2 (wronskian f h v) where
  differentiable := by
    have d {f : E g → ℂ} (hf : Differentiable ℂ f) : Differentiable ℂ fun z => fderiv ℂ f z v := fun z =>
      (hO g Set.univ f isOpen_univ hf.differentiableOn z trivial).fderiv.differentiableAt.clm_apply (differentiableAt_const v)
    exact ((d hf.differentiable).mul hh.differentiable).sub (hf.differentiable.mul (d hh.differentiable))
  shift a z := by
    intro w
    let e : E g → ℂ := fun z => Complex.exp ((1 : ℕ) * (6 * π * inner ℂ w z + 3 * π * ‖w‖ ^ 2))
    have he : Differentiable ℂ e :=
      ((((innerSL ℂ w).differentiable.const_mul (6 * π : ℂ)).add_const (3 * π * ‖w‖ ^ 2 : ℂ)).const_mul ((1 : ℕ) : ℂ)).cexp
    have hf' : ∀ z, f (z + w) = e z * f z := hf.shift a
    have hh' : ∀ z, h (z + w) = e z * h z := hh.shift a
    have h2 : Complex.exp ((2 : ℕ) * (6 * π * inner ℂ w z + 3 * π * ‖w‖ ^ 2)) = e z ^ 2 := by
      simp only [e, Complex.exp_nat_mul, pow_one]
    rw [h2, wronskian, wronskian, fderiv_shift hf.differentiable he hf', fderiv_shift hh.differentiable he hh', hf', hh']
    ring

theorem wronskian_eq_sum (f h : E g → ℂ) (v z : E g) :
    wronskian f h v z = ∑ k, wronskian f h (EuclideanSpace.single k 1) z * v k := by
  have e (L : E g →L[ℂ] ℂ) : L v = ∑ k, L (EuclideanSpace.single k 1) * v k := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin g) ℂ).sum_repr v]
    simp [mul_comm]
  simp only [wronskian]
  rw [e (fderiv ℂ f z), e (fderiv ℂ h z), Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem exists_matrix (hO : AppellHumbert₂.StOsgood) (hN : KNormal) (u : M.Unif φ Ω) (l : V n R) :
    ∃ A : Matrix (Fin (n + 1)) (Fin g) (MvPolynomial (Fin (n + 1)) ℂ), ∀ z v : E g,
      affineCoordDeriv u l z v = A.map (eval (aff u l z)) *ᵥ v.ofLp := by
  choose A hA hA' using fun i k => hN g Ω _ u.θ u.principal u.spans 2 _ two_pos
    (isTheta_wronskian hO (u.spans.1 i) (isTheta_sec u l) (EuclideanSpace.single k 1))
  refine ⟨Matrix.of A, fun z v => funext fun i => ?_⟩
  rw [affineCoordDeriv, wronskian_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ = eval (aff u l z) (A i k) * v.ofLp k
  rw [aff_eq, eval_smul_of_homog (hA i k), hA']
  ring

theorem exists_aff (hM : M.IsModel g) (u : M.Unif φ Ω) {l : V n R} {p : V n ℂ} (hp : M.IsOnCone φ p) (h1 : lin φ l p = 1) :
    ∃ z, sec u l z ≠ 0 ∧ aff u l z = p := by
  obtain ⟨P, hP⟩ := hM.exists_has φ (span_of_lin (l := l) (φ := φ) (h1 ▸ isUnit_one)) hp
  obtain ⟨z, rfl⟩ := u.surj P
  obtain ⟨c, hc⟩ := (hM.has_iff hP (u.has z)).1 rfl
  have hs : sec u l z = c := by rw [sec, hc, Units.smul_def, lin_smul, h1, mul_one]
  refine ⟨z, hs ▸ c.ne_zero, ?_⟩
  rw [aff_eq, hs, hc, Units.smul_def, inv_smul_smul₀ c.ne_zero]

end Diff
open Diff

theorem differential_of (hM : M.IsModel g) (hO : AppellHumbert₂.StOsgood) (hN : KNormal) (hI : KImmersion) : Differential M g := by
  rintro s φ Ω u δ γ ⟨-, -, hδ⟩ ⟨-, hγ, hinv⟩
  choose F hF using hδ
  obtain ⟨A, hA⟩ := exists_matrix hO hN u s.σ
  let S : Set (MvPolynomial (Fin (n + 1)) ℂ) := MvPolynomial.map φ '' insert (linearFormPolynomial₂ s.σ - 1) (Set.range M.G)
  have hS (p : V n ℂ) : (∀ G ∈ S, eval p G = 0) ↔ lin φ s.σ p = 1 ∧ M.IsOnCone φ p := by
    simp only [S, Set.forall_mem_image, Set.forall_mem_insert, Set.forall_mem_range, eval_map, eval₂_sub, eval₂_one,
      eval_linearFormPolynomial₂, sub_eq_zero, IsOnCone]
  obtain ⟨B, hB⟩ := exists_leftInverse S A fun p hp v hv => by
    obtain ⟨z, hz, rfl⟩ := exists_aff hM u ((hS p).1 hp).2 ((hS p).1 hp).1
    simpa using eq_zero_of_affineCoordDeriv hI hz ((hA z (WithLp.toLp 2 v)).trans hv)
  refine ⟨B *ᵥ fun i => MvPolynomial.map φ (F i), ?_⟩
  filter_upwards [hγ.eventually_analyticAt, hinv.eventually_nhds] with t ht hev k
  have hd := ht.differentiableAt.hasDerivAt
  have h0 : sec u s.σ (γ t) ≠ 0 := hev.self_of_nhds.1.1
  have hl (l) := hasDerivAt_lin (φ := φ) (p := fun t => aff u s.σ (γ t)) (hasDerivAt_aff hd h0) l
  have hτ : ∀ᶠ t' in 𝓝 t, lin φ s.τ (aff u s.σ (γ t')) = t' := hev.mono fun t' h => by
    rw [lin_aff]; exact (div_eq_iff h.1.1).2 h.2
  have hυ (k) : ∀ᶠ t' in 𝓝 t, lin φ (s.υ k) (aff u s.σ (γ t')) = 0 := hev.mono fun t' h => by
    rw [lin_aff, div_eq_zero_iff]; exact .inl (h.1.2 k)
  have h1 : lin φ s.σ (aff u s.σ (γ t)) = 1 := by rw [lin_aff, div_self h0]
  obtain ⟨t1, t2⟩ := affineCoordDeriv_tangent hM hd h0
  have key (i) := hF i ℂ φ _ _ ⟨on_aff u s.σ hM (γ t), h1, fun k => (hυ k).self_of_nhds⟩ t1 t2
    fun k => (hl _).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq (hυ k))
  have t3 : lin φ s.τ (affineCoordDeriv u s.σ (γ t) (deriv γ t)) = 1 := (hl _).unique ((hasDerivAt_id t).congr_of_eventuallyEq hτ)
  simp only [t3, hτ.self_of_nhds, mul_one] at key
  have hv : (deriv γ t).ofLp = B.map (eval (aff u s.σ (γ t))) *ᵥ affineCoordDeriv u s.σ (γ t) (deriv γ t) := by
    rw [hA, mulVec_mulVec, hB _ ((hS _).2 ⟨h1, on_aff u s.σ hM _⟩), one_mulVec]
  change _ = eval (aff u s.σ (γ t)) _
  rw [congrFun hv k]
  simp only [mulVec, dotProduct, Finset.mul_sum, map_sum, map_mul, eval_map, Matrix.map_apply, ← key]
  exact Finset.sum_congr rfl fun i _ => by ring

end AbelianMotives.ClassicalResults₂.Cv
