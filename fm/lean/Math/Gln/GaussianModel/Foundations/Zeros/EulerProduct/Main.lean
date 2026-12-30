import Gln.GaussianModel.Foundations.Zeros.EulerProduct.LocalCoefficients
import Gln.GaussianModel.Foundations.Zeros.EulerProduct.Laplace
import Gln.GaussianModel.Foundations.Zeros.EulerProduct.LFunction
import Gln.GaussianModel.Foundations.Zeros.EulerProduct.UnitaryEulerFactor
import Gln.GaussianModel.Foundations.Zeros.EulerProduct.Chebotarev

noncomputable section
namespace GaussianFoundations.Zeros
open Filter Topology Set MeasureTheory Zeta Statement
open Complex (I)
variable [Riemann] {Z : Flow} {𝓔 : Energy Z} {κ : Measure Z} {S : Spectrum Z} {N n : ℕ} {θ : ℕ → Z}
  (h : 𝓔.Crosses κ) (G : S.Gives 𝓔) (int : S.Integral) (frob : Frobenius κ N θ)
include h G int frob

theorem exists_lFunction (π : Z.ker →ₜ* Matrix (Fin n) (Fin n) ℂ) {ι : Type} [Fintype ι] {χ : ι → Z → ℂ} (irr : ∀ i, χ i ∈ Irr Z)
    (sum : ∀ z, (π (toKer Z z)).trace = ∑ i, χ i z) :
    ∃ F, IsLFunction (fun p => π (toKer Z (θ p))) N (Module.finrank ℂ ↥(⨅ x, LinearMap.ker (π x - 1).toLin')) F ∧
      ∀ t : ℝ, analyticOrderNatAt F (1 / 2 - t * I) = ∑ i, S.m (χ i) t := by
  obtain ⟨σ, dim, char, det⟩ := exists_unitaryRep_trace_det_eq π
  obtain ⟨a, m, obeys, zeros, terms⟩ := exists_obeys h G int frob σ irr (by ext; simp [char, sum])
  simp only [dim, char, toKer_coe, integral_trace_eq_finrank, Fintype.card_fin] at obeys
  obtain ⟨F, L, order⟩ := obeys.formula.isLFunction (U := fun p => π (toKer Z (θ p))) fun p hp l s pos =>
    det _ _ ▸ factorAt_unitary (σ.mem_unitary (θ p)) hp (by simpa only [URep.char, map_pow] using terms p hp l) pos
  refine ⟨F, L, fun t => ?_⟩
  rw [sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_neg, analyticOrderNatAt, order]; simp [zeros]

theorem order_eq_m (π : Z.ker →ₜ* Matrix (Fin n) (Fin n) ℂ) (irr : (fun z => (π (toKer Z z)).trace) ∈ Irr Z) :
    ∃ F, IsLFunction (fun p => π (toKer Z (θ p))) N (Module.finrank ℂ ↥(⨅ x, LinearMap.ker (π x - 1).toLin')) F ∧
      ∀ t : ℝ, analyticOrderNatAt F (1 / 2 - t * I) = S.m (fun z => (π (toKer Z z)).trace) t := by
  simpa only [Fintype.sum_unique] using exists_lFunction h G int frob π (ι := Unit) (fun _ => irr) (by simp)

theorem counts (σ : URep Z) : Counts θ σ.char := fun f d c => by
  obtain ⟨ι, _, ρ, irr, sum⟩ := σ.char_eq_sum
  obtain ⟨a, m, obeys, -, terms⟩ := exists_obeys h G int frob σ (fun i => ⟨_, irr i, rfl⟩) sum
  obtain ⟨L, l⟩ := exists_width c
  refine (obeys.primes d c).congr' ?_ .rfl
  filter_upwards [(finite_Iio N).eventually_all.2 fun p _ => eventually_gt_atTop (Real.log p + L)] with x far
  congr 2; ext p
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun z => congrArg _ ?_)
  simpa using terms p p.2 (not_lt.1 fun k => by linarith [far p k, (l _ (Complex.ofReal_ne_zero.1 z)).1]) 1 one_pos

omit h G int frob in
instance : GivesEulerProducts := ⟨fun h G int frob => ⟨fun n π => by
  obtain ⟨σ, -, char, -⟩ := exists_unitaryRep_trace_det_eq π
  obtain ⟨ι, _, ρ, irr, sum⟩ := σ.char_eq_sum
  exact (exists_lFunction h G int frob π (fun i => ⟨_, irr i, rfl⟩) (by simp [← char, sum])).imp fun _ => And.left,
  chebotarev (fun p hp l => (frob p hp l).1) (forall_mem_image.2 fun σ _ => counts h G int frob σ)⟩⟩

end GaussianFoundations.Zeros
