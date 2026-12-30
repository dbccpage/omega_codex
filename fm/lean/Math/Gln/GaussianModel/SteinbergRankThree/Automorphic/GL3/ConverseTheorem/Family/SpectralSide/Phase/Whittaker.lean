import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Phase.LinearAlgebra
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.PoincareSeries
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.CuspidalSpace

noncomputable section
namespace AutomorphicGLn.Family.Spectral.Phase
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] {n p₀ q : ℕ} {ψ : AddChar (Adele k) Circle}
  {φ φ' f : G k n → ℂ} {a : G k n}

def eqv (ψ : AddChar (Adele k) Circle) (p₀ q : ℕ) (S : Set (Option (Place k))) : Submodule ℂ (G k n → ℂ) where
  carrier := {φ | ∀ a ∈ iwahori k n p₀ q, a ∈ SubgroupAtPlaces k n S → ∀ g, φ (g * a) = affine ψ p₀ a * φ g}
  zero_mem' := by simp
  add_mem' h h' a ha hS g := by simp [h a ha hS, h' a ha hS, mul_add]
  smul_mem' c _ h a ha hS g := by simp [h a ha hS, mul_left_comm]

theorem mem_At_univ (a : G k n) : a ∈ SubgroupAtPlaces k n .univ := fun _ h => (h trivial).elim

theorem whittaker_smul (c : ℂ) : whittaker ψ (c • φ) = c • whittaker ψ φ := by
  ext g
  simp [whittaker, mul_assoc, integral_const_mul]

@[simp] theorem whittaker_zero : whittaker ψ (0 : G k n → ℂ) = 0 := by simpa using whittaker_smul (ψ := ψ) (φ := (0 : G k n → ℂ)) 0

theorem whittaker_right (a : G k n) : whittaker ψ (right a φ) = right a (whittaker ψ φ) := by
  ext g
  simp [whittaker, right, mul_assoc]

theorem whittaker_mem_eqv {S} (h : φ ∈ eqv ψ p₀ q S) : whittaker ψ φ ∈ eqv ψ p₀ q S := fun a ha hS g => by
  have : right a φ = affine ψ p₀ a • φ := funext (h a ha hS)
  exact congrFun (show right a (whittaker ψ φ) = affine ψ p₀ a • whittaker ψ φ by rw [← whittaker_right, this, whittaker_smul]) g

variable [IsImaginaryQuadratic k]

omit [IsImaginaryQuadratic k] in
theorem leftInv_integrand (hψ : IsChar p₀ ψ) (h : φ ∈ cusp k n) (g : G k n) :
    ∀ γ ∈ (global k n ∩ unipotent k n : Set _), ∀ u ∈ Uni k n,
      φ (γ * u * g) * conj (generic ψ (γ * u)) = φ (u * g) * conj (generic ψ u) := fun γ hγ u hu => by
  rw [mul_assoc, h.1.automorphic γ hγ.1, generic_mul hγ.2 hu, generic_of_global hψ hγ.1, one_mul]

theorem integrable_integrand (hψ : IsChar p₀ ψ) (h : φ ∈ cusp k n) (g : G k n) :
    Integrable (fun u => φ (u * g) * conj (generic ψ u)) (quot (global k n ∩ unipotent k n) (unipotent k n)) := by
  obtain ⟨C, -, hC, cover⟩ := exists_compact_Uni (k := k) (n := n)
  have : IsFiniteMeasure (quot (global k n ∩ unipotent k n) (unipotent k n)) :=
    ⟨(unimodular_unipotent k n).isQuot_global.measure_lt_top hC fun u _ hu => cover u hu⟩
  obtain ⟨A, hA⟩ := h.1.bounded []
  have c : Continuous φ := h.1.continuous []
  have c' := continuous_generic (n := n) hψ.continuous
  exact .of_bound (Continuous.aestronglyMeasurable (by fun_prop)) A (.of_forall fun u => by simpa [derivs] using hA (u * g))

theorem whittaker_add (hψ : IsChar p₀ ψ) (h : φ ∈ cusp k n) (h' : φ' ∈ cusp k n) :
    whittaker ψ (φ + φ') = whittaker ψ φ + whittaker ψ φ' := by
  ext g
  simpa [whittaker, add_mul] using integral_add (integrable_integrand hψ h g) (integrable_integrand hψ h' g)

theorem isWhittaker_whittaker (hψ : IsChar p₀ ψ) (h : φ ∈ cusp k n) : IsWhittaker ψ (whittaker ψ φ) := fun a ha g => by
  have Q := (unimodular_unipotent k n).isQuot_global
  have c : Continuous φ := h.1.continuous []
  have c' := continuous_generic (n := n) hψ.continuous
  let Φ := (Uni k n : Set (G k n)).indicator fun u => φ (u * g) * conj (generic ψ u)
  have key := Q.integral_mul_right (unimodular_unipotent k n) ha (F := Φ)
    ((Continuous.measurable (by fun_prop)).indicator isClosed_Uni.measurableSet) fun γ hγ u => by
      have : γ * u ∈ Uni k n ↔ u ∈ Uni k n := Subgroup.mul_mem_cancel_left _ hγ.2
      by_cases hu : u ∈ Uni k n
      · simpa [Φ, this, hu] using leftInv_integrand hψ h g γ hγ u hu
      · simp [Φ, this, hu]
  have e : whittaker ψ φ g = ∫ u, Φ u ∂quot (global k n ∩ unipotent k n) (unipotent k n) :=
    integral_congr_ae (Q.ae_mem.mono fun u (hu : u ∈ Uni k n) => by simp [Φ, hu])
  rw [e, ← key, ← integral_const_mul]
  refine integral_congr_ae (Q.ae_mem.mono fun u (hu : u ∈ Uni k n) => ?_)
  have one : generic ψ a * conj (generic ψ a) = 1 := by simp [Complex.mul_conj']
  simp only [Φ, Set.indicator_of_mem (SetLike.mem_coe.2 (mul_mem hu ha)), generic_mul hu ha, map_mul, mul_assoc]
  linear_combination -(φ (u * (a * g)) * conj (generic ψ u)) * one

theorem exists_functional (hψ : IsChar p₀ ψ) (h₀ : Splits k p₀) (hn : 3 ≤ n) (hq : ¬p₀ ∣ q) (hf : IsArch ψ f) :
    ∃ Λ : (G k n → ℂ) →ₗ[ℂ] ℂ, ∀ φ ∈ cusp k n, φ ∈ eqv ψ p₀ q .univ →
      petersson φ (poincare (f * simple ψ p₀ q)) = Λ fun g => whittaker ψ φ (part {none} g) := by
  have hP := hf.poincare_mem_cusp hψ h₀ hn hq
  let M := cuspSpace k n ⊓ eqv ψ p₀ q .univ
  let w : M →ₗ[ℂ] G k n → ℂ :=
    { toFun φ g := whittaker ψ φ.1 (part {none} g)
      map_add' φ φ' := funext fun g => congrFun (whittaker_add hψ φ.2.1 φ'.2.1) _
      map_smul' c φ := funext fun g => congrFun (whittaker_smul (φ := φ.1) c) _ }
  let l : M →ₗ[ℂ] ℂ :=
    { toFun φ := petersson φ.1 (poincare (f * simple ψ p₀ q))
      map_add' φ φ' := petersson_add_left φ.2.1 φ'.2.1 hP
      map_smul' c φ := petersson_smul_left c _ _ }
  suffices ∀ φ, w φ = 0 → l φ = 0 from (exists_factor w l this).imp fun Λ h φ hφ he => h ⟨φ, hφ, he⟩
  intro φ zero
  refine (conj_petersson _ _).symm.trans ?_
  rw [petersson_poincare_eq_zero hψ hn (hf.isSeed (q := q) hψ hn fun e => hq (e ▸ dvd_zero _)) φ.2.1, map_zero]
  intro g hg
  have := right_ne_zero_of_mul hg
  obtain ⟨⟨u, a⟩, hu, ha, e⟩ := not_not.1 fun h => this (dite_eq_right h)
  have iu : infPart u = 1 := by simpa [ha.1.1] using congrArg infPart e
  have z : whittaker ψ φ.1 (atInfinity (infPart g)) = 0 := part_none g ▸ congrFun zero g
  rw [e, ← mul_assoc, whittaker_mem_eqv φ.2.2 a ha (mem_At_univ a), (commute_atInfinity _ iu).eq,
    isWhittaker_whittaker hψ φ.2.1 u hu, z, mul_zero, mul_zero]

end AutomorphicGLn.Family.Spectral.Phase
