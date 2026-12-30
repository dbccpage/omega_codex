import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.HermitianDomain.ClassicalThetaSeries

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open ShtukaTheory.Abelian Matrix Complex Filter Topology
open SiegelFamily (sym siegel classicalThetaSeries pos Par Pt)
open scoped Real

namespace ImmAux
variable {g : ℕ} {τ : ℂ → sym g} {l : ℂ}

def Log (τ : ℂ → sym g) (l : ℂ) (a : HomologyBasisIndex g → ℝ) : Prop := HasDerivAt (fun t => th (τ t) a) (l * th (τ 0) a) 0

theorem two_vec (j : ℕ) (a : HomologyBasisIndex g → ℤ) (η : HomologyBasisIndex g → Fin 2) :
    2 • vec ℝ (j, a) + half η = vec ℝ (j + 1, fun i => 4 * a i + 2 ^ j * (η i : ℕ)) := by
  ext i
  simp only [vec, half, two_nsmul, Pi.add_apply]
  push_cast
  field_simp
  ring

theorem two_vec' (j : ℕ) (a : HomologyBasisIndex g → ℤ) (η : HomologyBasisIndex g → Fin 2) :
    2 • vec ℝ (j + 1 + 1, a) + half η = vec ℝ (j + 1, fun i => a i + 2 ^ j * (η i : ℕ)) := by
  ext i
  simp only [vec, half, two_nsmul, Pi.add_apply]
  push_cast
  field_simp
  ring

theorem log_vec (hQ : StQuasi) (hF : StFour) (hτ : ∀ᶠ t in 𝓝 0, τ t ∈ siegel g) (hd : DifferentiableAt ℂ τ 0)
    (hgen : ∀ a : DyadicVector g, th (τ 0) (vec ℝ a) = 0 → ∀ᶠ t in 𝓝 0, th (τ t) (vec ℝ a) = 0) (h : ∀ η, Log τ l (half η))
    (j : ℕ) (a : HomologyBasisIndex g → ℤ) : Log τ l (vec ℝ (j + 1, a)) := by
  induction j generalizing a with
  | zero =>
    obtain ⟨η, n, e⟩ : ∃ (η : HomologyBasisIndex g → Fin 2) (n : HomologyBasisIndex g → ℤ), vec ℝ (0 + 1, a) = half η + fun i => (n i : ℝ) := by
      have e (i) : ∃ (η : Fin 2) (n : ℤ), a i = (η : ℕ) + 2 * n := by
        obtain ⟨n, hn | hn⟩ := Int.even_or_odd' (a i)
        · exact ⟨0, n, by simp [hn]⟩
        · exact ⟨1, n, by simp [hn, add_comm]⟩
      choose η n e using e
      refine ⟨η, n, funext fun i => ?_⟩
      simp only [vec, half, Pi.add_apply, e]
      push_cast
      ring
    rw [e, Log, (hQ g _).2 _ hτ.self_of_nhds, mul_left_comm]
    exact ((h η).const_mul _).congr_of_eventuallyEq (hτ.mono fun t ht => (hQ g _).2 _ ht n)
  | succ j ih =>
    by_cases h0 : th (τ 0) (vec ℝ (j + 1 + 1, a)) = 0
    · rw [Log, h0, mul_zero]
      exact (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (hgen _ h0)
    obtain ⟨k, hk⟩ := hF g (vec ℝ (j + 1 + 1, a))
    have ih' (η) : Log τ l (2 • vec ℝ (j + 1 + 1, a) + half η) := two_vec' j a η ▸ ih _
    generalize vec ℝ (j + 1 + 1, a) = b at h0 hk ih' ⊢
    have d1 : HasDerivAt (fun t => th (τ t) b) (deriv (fun t => th (τ t) b) 0) 0 :=
      (DifferentiableAt.comp 0 (g := (th · b)) ((hQ g b).1 _ hτ.self_of_nhds).differentiableAt hd).hasDerivAt
    have d2 : HasDerivAt (fun t => th (τ t) b ^ 4) (4 * l * th (τ 0) b ^ 4) 0 := by
      rw [hk _ hτ.self_of_nhds, Finset.mul_sum]
      refine HasDerivAt.congr_of_eventuallyEq ?_ (hτ.mono fun t ht => hk _ ht)
      refine HasDerivAt.fun_sum fun η _ => ?_
      refine (((((ih' (η 0)).fun_mul (h (η 1))).fun_mul (h (η 2))).fun_mul (h (η 3))).const_mul (k η)).congr_deriv ?_
      ring
    refine d1.congr_deriv (mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (pow_ne_zero 3 h0)) ?_)
    have e := (d1.fun_pow 4).unique d2
    push_cast at e
    linear_combination e

theorem diff_quad (a : HomologyBasisIndex g → ℝ) : Differentiable ℂ fun σ : sym g => quad σ a :=
  Differentiable.fun_sum fun i _ => (differentiable_pi.1 (SiegelFamily.TangentVectorRigidity.diff_pos a) i).const_mul _

theorem diff_Pt {n : ℕ} {m : Par g n 4} (hm : m.1 ∈ siegel g) (b : HomologyBasisIndex g → ℝ) :
    DifferentiableAt ℂ (fun μ : Par g n 4 => Pt μ b) m := by
  have hp : Differentiable ℂ fun μ : Par g n 4 => pos μ.1 b := (SiegelFamily.TangentVectorRigidity.diff_pos b).comp differentiable_fst
  have := DifferentiableAt.comp m (g := SiegelFamily.TangentVectorRigidity.G) (f := fun μ : Par g n 4 => (μ, pos μ.1 b))
    (SiegelFamily.TangentVectorRigidity.analytic_G Move1.series (by norm_num) hm _).differentiableAt (differentiableAt_id.prodMk (hp m))
  simpa only [Function.comp_def, SiegelFamily.TangentVectorRigidity.G, Pt] using this

theorem deriv_P (hC : StComb) (hτ : ∀ᶠ t in 𝓝 0, τ t ∈ siegel g) {b : HomologyBasisIndex g → ℝ} (h : ∀ η, Log τ l (2 • b + half η))
    (c : Fin g → Fin 4) : HasDerivAt (fun t => P (τ t) b c) (l * P (τ 0) b c) 0 := by
  obtain ⟨k, hk⟩ := (hC g).1 b c
  rw [hk _ hτ.self_of_nhds, Finset.mul_sum]
  refine HasDerivAt.congr_of_eventuallyEq ?_ (hτ.mono fun t ht => hk _ ht)
  exact HasDerivAt.fun_sum fun η _ => ((h η).const_mul (k η)).congr_deriv (mul_left_comm _ _ _)

theorem deriv_factor {ι : Type} [Fintype ι] {F : ℂ → ι → ℂ} {F' : ι → ℂ} {q : ℂ → ℂ} (hF : HasDerivAt F F' 0)
    (hq : DifferentiableAt ℂ q 0) (h : ∀ i, HasDerivAt (fun t => exp (q t) * F t i) (l * (exp (q 0) * F 0 i)) 0) :
    ∃ c : ℂ, F' = c • F 0 := by
  refine ⟨l - deriv q 0, funext fun i => mul_left_cancel₀ (exp_ne_zero (q 0)) ?_⟩
  have e := (hq.hasDerivAt.cexp.fun_mul (hasDerivAt_pi.1 hF i)).unique (h i)
  rw [Pi.smul_apply, smul_eq_mul]
  linear_combination e

theorem still (hC : StComb) (hτ : ∀ᶠ t in 𝓝 0, τ t ∈ siegel g) {v : sym g} (hd : HasDerivAt τ v 0)
    (h : ∀ j a, Log τ l (vec ℝ (j + 1, a))) : v = 0 := by
  obtain ⟨n, e, γ, hn, hγ, hP⟩ := Move1.frame (d := 4) g (by norm_num)
  have h0 := hτ.self_of_nhds
  have d2 : HasDerivAt (fun t => ((τ t, 0, γ) : Par g n 4)) (v, 0, 0) 0 := hd.prodMk (hasDerivAt_const _ _)
  have key (b : HomologyBasisIndex g → ℝ) (h' : ∀ η, Log τ l (2 • b + half η)) : ∃ c : ℂ,
      fderiv ℂ (fun μ : Par g n 4 => Pt μ b) (τ 0, 0, γ) (v, 0, 0) = c • Pt ((τ 0, 0, γ) : Par g n 4) b := by
    have d3 := (diff_Pt (m := (τ 0, 0, γ)) h0 b).hasFDerivAt.comp_hasDerivAt (f := fun t => ((τ t, 0, γ) : Par g n 4)) 0 d2
    have d4 := ((diff_quad b (τ 0)).comp 0 hd.differentiableAt).const_mul (4 * π * I)
    simp only [Function.comp_def] at d3 d4
    refine deriv_factor (l := l) d3 d4 fun i => ?_
    simpa only [P, Pt, hP] using deriv_P hC hτ h' (e i)
  obtain ⟨c, hc⟩ := Move1.rigid g n 4 2 (τ 0, 0, γ) (v, 0, 0) (by norm_num) le_rfl hn ⟨h0, hγ⟩ fun j a => key _ fun η => by
    rw [show (fun i => (a i : ℝ) / ((2 : ℕ) : ℝ) ^ j) = vec ℝ (j, a) from funext fun i => by simp [vec], two_vec]
    exact h _ _
  exact congrArg Prod.fst hc

end ImmAux
open ImmAux

theorem stImm (hG : StGeneral) (hQ : StQuasi) (hC : StComb) (hF : StFour) (hS : StStable) : ThetaNullImmersion := by
  intro g D C
  constructor
  · intro τ hτ
    by_contra! H
    obtain ⟨c, hc⟩ := Move1.exists_ne (d := 4) (by norm_num) hτ (pos τ 0)
    obtain ⟨k, hk⟩ := (hC g).1 0 c
    refine mul_ne_zero (exp_ne_zero _) hc ((hk τ hτ).trans ?_)
    simp only [smul_zero, zero_add, H, mul_zero, Finset.sum_const_zero]
  have hB (x) (hx : x ∈ C.B) : C.κ x ∈ siegel g := (C.bij.mapsTo hx).1
  have an (a : HomologyBasisIndex g → ℝ) : AnalyticOnNhd ℂ (fun x => th (C.κ x) a) C.B := fun x hx =>
    AnalyticAt.comp (g := (th · a)) ((hQ g a).1 _ (hB x hx)) (C.analytic x hx)
  obtain ⟨x₀, hx₀, -⟩ := C.bij.surjOn (hS g D).1
  obtain ⟨x, hx, hgen⟩ := hG C.n C.B (DyadicVector g) (fun a x => th (C.κ x) (vec ℝ a)) C.isOpen C.convex.isPreconnected ⟨x₀, hx₀⟩
    fun a => an _
  refine ⟨x, hx, fun v l h => ?_⟩
  have e0 : x + (0 : ℂ) • v = x := by rw [zero_smul, add_zero]
  have hev : ∀ᶠ t : ℂ in 𝓝 0, x + t • v ∈ C.B :=
    (show ContinuousAt (fun t : ℂ => x + t • v) 0 by fun_prop).eventually (C.isOpen.mem_nhds (by simpa using hx))
  have hτ := hev.mono fun t ht => hB _ ht
  have hd := SiegelFamily.TangentVectorRigidity.line (C.analytic x hx).differentiableAt v
  have hv := still (l := l) hC hτ hd (log_vec hQ hF hτ hd.differentiableAt
    (fun a ha => hev.mono fun t ht => hgen a (by rwa [e0] at ha) _ ht) fun η => by
      rw [Log, e0, ← h η]
      exact SiegelFamily.TangentVectorRigidity.line (an _ x hx).differentiableAt v)
  have d1 : HasFDerivAt C.κ' (fderiv ℂ C.κ' (C.κ x)) (C.κ (x + (0 : ℂ) • v)) := by
    rw [e0]
    exact (C.analytic' _ (hB x hx)).differentiableAt.hasFDerivAt
  have d2 := d1.comp_hasDerivAt (f := fun t : ℂ => C.κ (x + t • v)) 0 hd
  rw [hv, map_zero] at d2
  have d3 : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x
  exact d3.unique (d2.congr_of_eventuallyEq (hev.mono fun t ht => (C.left ht).symm))

end AbelianMotives.ClassicalResults₂.HalfTwist₂
