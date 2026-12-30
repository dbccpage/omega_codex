import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Gap.Basic
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Gap.GaussianIntegrals
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.Recording
open Finset MeasureTheory ProbabilityTheory Equiv
variable {R : ℕ} {φ : ℝ → ℝ}

def rounded (φ : ℝ → ℝ) (s : Finset (Fin R)) (ξ : Bool × Fin R → ℝ) (π : Perm (Fin R)) : ℝ := (∑ i ∈ s, φ (ξ (false, i)) * ξ (true, π i)) / √R

theorem measurable_rounded (m : Measurable φ) (s : Finset (Fin R)) : Measurable (rounded φ s) := by unfold rounded; fun_prop

namespace Summands
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (H : Summands α (Perm (Fin R))) (m : MemLp φ 2 (gaussianReal 0 1))
include m

theorem integral_size {I : Type} [Fintype I] (e : Perm (Fin R) → Perm I) (s : Finset I) {f : (Bool × I → ℝ) → Perm (Fin R) → ℝ}
    (h : ∀ ξ π, f ξ π = (∑ i ∈ s, φ (ξ (false, i)) * ξ (true, e π i)) / √R) :
    Integrable (fun ξ => H.size (f ξ)) (gauss _) ∧ ∫ ξ, H.size (f ξ) ∂gauss _ = rk (⊤ : α) * (#s / R * ∫ x, φ x ^ 2 ∂gaussianReal 0 1) := by
  have k (π) := integral_matched m (e π).injective s
  have i (π) (_ : π ∈ univ) := ((k π).1.div_const R).const_mul (rk (H π))
  simp only [size, h, div_pow, Real.sq_sqrt R.cast_nonneg]
  refine ⟨integrable_finsetSum _ i, ?_⟩
  rw [integral_finsetSum _ i]; simp only [integral_const_mul, integral_div, (k _).2, ← sum_mul, H.sum_rk]; ring

theorem integral_rounded (s : Finset (Fin R)) : Integrable (fun ξ => H.size (rounded φ s ξ)) (gauss _) ∧
    ∫ ξ, H.size (rounded φ s ξ) ∂gauss _ = rk (⊤ : α) * (#s / R * ∫ x, φ x ^ 2 ∂gaussianReal 0 1) := H.integral_size m id s fun _ _ => rfl

theorem integrable_gap (me : Measurable φ) (F : Flag α) (s : Finset (Fin R)) : Integrable (fun ξ => H.gap F (rounded φ s ξ)) (gauss _) := by
  have c := ((H.continuous_gap F).measurable.comp (measurable_rounded me s)).aestronglyMeasurable (μ := gauss _)
  refine ((memLp_two_iff_integrable_sq c).2 ?_).integrable one_le_two
  exact (((H.integral_rounded m s).1.const_mul 4).const_mul (‖F‖ ^ 2)).mono' (c.pow 2) (.of_forall fun ξ => by simpa using H.gap_sub_sq F 0 _)

variable [CompleteSpace α] {W : ℕ → α} {N : ℕ} {p : α → Prop} (w : Flag.Chain p W N) (me : Measurable φ)
include w me

theorem integrable_mismatch (s : Finset (Fin R)) : Integrable (fun ξ => H.mismatch W N (rounded φ s ξ) (-rounded φ univ ξ)) (gauss _) := by
  have c := (H.continuous_mismatch w).measurable.comp ((measurable_rounded me s).prodMk (measurable_rounded me univ).neg)
  refine (((H.integral_rounded m s).1.add (H.integral_rounded m univ).1).const_mul 3).mono' c.aestronglyMeasurable (.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (H.mismatch_nonneg ..)]
  exact (H.mismatch_le _ _ 0 0 w).trans (by simp [mismatch])

theorem integral_mismatch_le (pos : 0 < R) (s : Finset (Fin R)) : ∫ ξ, H.mismatch W N (rounded φ univ ξ) (-rounded φ univ ξ) ∂gauss _ ≤
    3 * ∫ ξ, H.mismatch W N (reading s ξ) (-reading univ ξ) ∂gauss _ + 9 * (rk (⊤ : α) * ∫ x, (x - φ x) ^ 2 ∂gaussianReal 0 1) +
      6 * (rk (⊤ : α) * (#sᶜ / R)) := by
  obtain ⟨i, e⟩ := H.integral_rounded (φ := fun x => x - φ x) ((memLp_normal 2).sub m) univ
  obtain ⟨j, e'⟩ := H.integral_rounded (memLp_normal 2) sᶜ
  have k : Integrable (fun ξ => H.mismatch W N (reading s ξ) (-reading univ ξ)) _ := H.integrable_mismatch (memLp_normal 2) w measurable_id s
  have k' := (k.const_mul 3).add (i.const_mul 9)
  refine (integral_mono (H.integrable_mismatch m w me univ) (k'.add (j.const_mul 6)) fun ξ => ?_).trans ?_
  · have a : rounded (fun x => x - φ x) univ ξ = reading univ ξ - rounded φ univ ξ := by ext; simp [rounded, reading, sub_mul, sub_div]
    have b : rounded (fun x => x) sᶜ ξ = reading univ ξ - reading s ξ := by ext; simp [rounded, reading, ← sum_add_sum_compl s, add_div]
    have l := H.mismatch_le (rounded φ univ ξ) (-rounded φ univ ξ) (reading s ξ) (-reading univ ξ) w
    have t := H.size_add_le (-(reading univ ξ - rounded φ univ ξ)) (reading univ ξ - reading s ξ)
    rw [size_neg, neg_sub, sub_add_sub_cancel] at t; rw [neg_sub_neg] at l
    simp only [Pi.add_apply, a, b]; linarith
  · rw [integral_add' k' (j.const_mul 6), integral_add' (k.const_mul 3) (i.const_mul 9)]
    simp [integral_const_mul, e, e', integral_normal_sq, pos.ne']

end Summands

variable {L : Lin} [World L] {C η θ : ℝ} {n : ℕ} (h : HardFlag L C n)

theorem gap_large {Γ : (Perm (Fin h.R) → ℝ) → ℝ} (pos : 0 < n) (t : 0 < θ) (c : C⁻¹ = 8 * θ) (m : MemLp φ 2 (gaussianReal 0 1))
    (int : Integrable (fun ξ => Γ (rounded φ univ ξ)) (gauss _)) (zero : Γ 0 ≤ 0) (sub : ∀ f g, Γ (f + g) ≤ Γ f + Γ g)
    (bound : ∀ f u, u * Γ f ≤ u ^ 2 + 4 * (parts Unit h.partition).size f)
    (near : ∀ f, ∀ u ≥ 0, u * (parts Unit h.partition).gap h.F f ≤ u * Γ f + 2 * (u ^ 2 + η * (parts Unit h.partition).size f)) :
    5 * θ ^ 2 - 2 * η - 4 * ∫ x, (x - φ x) ^ 2 ∂gaussianReal 0 1 ≤ θ * √n * ∫ ξ, Γ (rounded φ univ ξ) ∂gauss _ := by
  have R : h.R ≠ 0 := (pos.trans_le h.le).ne'
  let H := parts Unit h.partition
  let f (φ : ℝ → ℝ) (ξ : Bool × Fin h.R × Fin n → ℝ) (π : Perm (Fin h.R)) := (∑ i, ∑ a, φ (ξ (false, i, a)) * ξ (true, π i, a)) / √h.R
  have g : √n / C ≤ ∫ ξ, H.gap h.F (f (fun x => x) ξ) ∂gauss _ :=
    h.gap H.label fun f u => (H.label_apply f u).trans (sup_congr rfl fun _ _ => by simp [H])
  rw [div_eq_mul_inv, c] at g
  have ig := Integrable.of_integral_ne_zero (lt_of_lt_of_le (by positivity) g).ne'
  have size (φ) (m : MemLp φ 2 (gaussianReal 0 1)) :=
    H.integral_size (f := f φ) m (fun π => π.prodCongr (.refl _)) univ (by simp [f, Fintype.sum_prod_type])
  obtain ⟨i, e⟩ := size _ (memLp_normal 2)
  obtain ⟨j, e'⟩ := size (fun x => x - φ x) ((memLp_normal 2).sub m)
  have p (a : Fin n) := preserves_gauss (e := fun v : Bool × Fin h.R => (v.1, v.2, a)) fun _ _ => by simp [Prod.ext_iff]
  have k (a : Fin n) (_ : a ∈ univ) := (p a).integrable_comp_of_integrable int
  have k₁ := (integrable_finsetSum _ k).const_mul (θ * √n)
  have k₂ := k₁.add (integrable_const (3 * (θ * √n) ^ 2))
  have k₃ := k₂.add (i.const_mul (2 * η))
  have l := integral_mono (ig.const_mul (θ * √n)) (k₃.add (j.const_mul 4)) fun ξ => by
    have : f (fun x => x) ξ = (∑ a, rounded φ univ fun v => ξ (v.1, v.2, a)) + f (fun x => x - φ x) ξ := by
      ext π; simp only [f, rounded, Pi.add_apply, Finset.sum_apply, ← sum_div, sub_mul, sum_sub_distrib]
      rw [sum_comm (s := (univ : Finset (Fin n)))]; ring
    have s := (congrArg Γ this).trans_le ((sub ..).trans (add_le_add_left (le_sum_of_subadditive Γ zero sub ..) _))
    simp only [Pi.add_apply, Function.comp_apply]
    linarith [mul_le_mul_of_nonneg_left s (show 0 ≤ θ * √n by positivity), near (f (fun x => x) ξ) (θ * √n) (by positivity),
      bound (f (fun x => x - φ x) ξ) (θ * √n)]
  rw [integral_add' k₃ (j.const_mul 4), integral_add' k₂ (i.const_mul _), integral_add' k₁ (integrable_const _)] at l
  have same (a) := integral_map (p a).aemeasurable ((p a).map_eq ▸ int.aestronglyMeasurable)
  simp only [(p _).map_eq] at same
  simp only [integral_const_mul, integral_finsetSum _ k, e, e'] at l
  simp [← same, R, integral_normal_sq, mul_pow] at l
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < n by positivity)
  linarith [mul_le_mul_of_nonneg_left g (show 0 ≤ θ * √n by positivity), congr(θ ^ 2 * $(Real.sq_sqrt n.cast_nonneg))]

end GaussianFoundations.Points.Construction.Recording
