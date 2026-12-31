import Gln.GaussianModel.Foundations.Motives.Boxes.ThinMarks
import Gln.GaussianModel.Foundations.Motives.Readings.DisjointRegisters
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.LipschitzAverages
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Symmetry

noncomputable section
namespace GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory ProbabilityTheory Set Filter Real Motives.Boxes
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] {R : Readings L ℓ Boxes.Digit} {M : Lead R} {S : System ℓ r}

theorem Boxes.isLocallyConstant_act (m : Marking L) : IsLocallyConstant m.act := (IsLocallyConstant.iff_exists_open _).2 fun g =>
  ⟨_, m.field.fixingSubgroup_isOpen.preimage (continuous_const_mul g⁻¹), by simp, fun σ h => by
    symm; simpa [inv_mul_eq_one] using m.act_eq_one _ h⟩

theorem Box.isLocallyConstant_gal (B : Box M S) (j) : IsLocallyConstant (B.gal j) := isLocallyConstant_act (B.marking j)

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (B : Box M S) (F : Frobenii D) (ι t : ℝ) (j n : ℕ) (ξ : ℝ) (A A' : Style D) (g : GalQ)

theorem Boxes.isMarks_act (m : Marking L) : IsMarks D fun ω => m.act (F ω) := .of_frobenius F fun _ => isLocallyConstant_act m

theorem Boxes.isMarks_value {N j} {e : S.Coef N} (h : e ∈ S.V N j) : IsMarks D fun ω => value (F ω) e :=
  .of_frobenius F fun _ => S.isLocallyConstant_value h

@[simps] def Style.push {N j} (A : Style D) (F : Frobenii D) (e : S.V N j) : Style D :=
  { A with shift ω := A.shift ω + value (F ω) e.1, marks_shift := A.marks_shift.map₂ (isMarks_value F e.2) (· + ·) }

theorem Style.norm_le (ω σ δ) : ‖A.strength ω • B.mark j σ δ‖ ≤ 1 := by
  rw [Flag.norm_smul _ (A.strength_mem ω).1]; exact (mul_le_of_le_one_left (by simp) (A.strength_mem ω).2).trans (B.norm_mark_le ..)

namespace Box

theorem isMarks_mark {δ : PrimePlace L → UnitAddCircle} (h : IsMarks D δ) : IsMarks D fun ω => B.mark j (F ω) (δ ω) := by
  simpa [← map_inv, gal_mark] using (isMarks_act F (B.marking j)).map₂ h fun τ δ => τ⁻¹ • B.mark j 1 δ

theorem avg_thin : Avg D (windowLoads ι ξ) (exp (ξ - t)) fun ω => A.strength ω • B.mark j (F ω) (A.shift ω) :=
  avg_windowLoads (A.marks_strength.map₂ (B.isMarks_mark F j A.marks_shift) (· • ·)) ..

@[simp] theorem avg_marking : (B.marking j).avg F ι t ξ = B.box F ι t j ξ := by simp [Marking.avg, thin, ← map_inv, gal_mark]
@[simp] theorem upper_marking (ω k) : (B.marking j).upper F ι t ξ ω k = B.upper F ι t j ξ ω k := by simp [Marking.upper, upper]

variable [Averages L]

@[simp] theorem mean_thin : (B.thin F ι t j ξ A).mean = 0 := by
  simp [thin, mean_average (B.avg_thin F ι t j ξ A), mean_smul _ (A.strength_mem _).1]

theorem norm_thin_le : ‖B.thin F ι t j ξ A‖ ≤ 1 :=
  have h := B.avg_thin F ι t j ξ A
  h.norm_le.trans <| (h.integral_le (by simp) (.of_forall fun _ => A.norm_le B j ..)).trans (by simpa using degree_windowLoads_le ι ξ)

theorem height_thin_le : (B.thin F ι t j ξ A).height ≤ .ofReal (exp (ξ - t)) :=
  (B.avg_thin F ι t j ξ A).height_le_scale (degree_windowLoads_le ι ξ) (.of_forall fun _ => A.norm_le B j ..)

theorem from_thin : R.From (B.digits j) (B.thin F ι t j ξ A) :=
  R.from_average (B.avg_thin F ι t j ξ A) fun _ => In.smul (B.from_mark j _ _) (R.isLat_isMadeWithAuxDigits _) _

theorem moment_thin {φ} (Y : IsYoung φ) : ∫⁻ x, .ofReal (φ x) ∂(B.thin F ι t j ξ A).law ≤ ∫⁻ x, .ofReal (φ x) ∂gaussianReal 0 1 := by
  refine (B.avg_thin F ι t j ξ A).lintegral_le Y (degree_windowLoads_le ι ξ) (.of_forall fun ω => le_trans ?_ (B.moment_mark j (F ω) (A.shift ω) Y))
  obtain ⟨a, b⟩ := A.strength_mem ω
  have := continuousOn_univ.1 (Y.convex.continuousOn isOpen_univ)
  rw [smul_eq _ a, law_comp, lintegral_map (by fun_prop) (by fun_prop)]
  gcongr with x
  have := Y.convex.2 (mem_univ x) (mem_univ 0) a (sub_nonneg.2 b) (by simp)
  simp only [smul_eq_mul, mul_zero, add_zero, Y.zero] at this
  exact this.trans (mul_le_of_le_one_left (Y.nonneg x) b)

theorem momentLE_thin : (B.thin F ι t j ξ A).MomentLE gauss4 := (B.moment_thin F ι t j ξ A isYoung_four).trans (by simp [lintegral_gauss4])

theorem d2_thin_le : d2 (B.thin F ι t j ξ A) (B.thin F ι t j ξ A') ≤
    ∫ ω, |A.strength ω - A'.strength ω| + 2 * B.U ^ 2 * dist (A.shift ω) (A'.shift ω) ∂loads D (windowLoads ι ξ) := by
  refine ((B.avg_thin F ι t j ξ A).d2_le (B.avg_thin F ι t j ξ A').marks).trans (integral_mono_of_nonneg (.of_forall (by simp))
    (((A.marks_strength.prod A'.marks_strength).prod (A.marks_shift.prod A'.marks_shift)).integrable
      fun x => |x.1.1 - x.1.2| + 2 * B.U ^ 2 * dist x.2.1 x.2.2) (.of_forall fun ω => ?_))
  obtain ⟨a, b⟩ := A'.strength_mem ω
  refine (d2_triangle _ (A'.strength ω • B.mark j (F ω) (A.shift ω)) _).trans (add_le_add ?_ ?_)
  · rw [d2_smul_smul _ (A.strength_mem ω).1 a]; exact mul_le_of_le_one_right (abs_nonneg _) (B.norm_mark_le ..)
  · rw [d2_smul _ _ a]; exact (mul_le_of_le_one_left (by simp) b).trans (B.d2_mark_le ..)

variable {A A'} in
theorem d2_thin_le_sum {c : Nat.Primes → ℝ} (e : A.strength = A'.strength)
    (h : ∀ p ∈ Integers.primesIn ι ξ, ∀ᵐ v ∂placesOver D p, dist (A.shift (p, v)) (A'.shift (p, v)) ≤ c p) :
    d2 (B.thin F ι t j ξ A) (B.thin F ι t j ξ A') ≤ 2 * B.U ^ 2 * ∑ p ∈ Integers.primesIn ι ξ, windowLoads ι ξ p * c p := by
  refine (B.d2_thin_le F ι t j ξ A A').trans ?_
  simp only [e, sub_self, abs_zero, zero_add, integral_const_mul]
  rw [integral_loads (windowLoads_nonneg ι ξ) support_windowLoads.subset ((A.marks_shift.prod A'.marks_shift).integrable fun x => dist x.1 x.2)]
  gcongr with p m
  · exact windowLoads_nonneg ..
  · simpa using integral_mono_of_nonneg (.of_forall (by simp)) (integrable_const _) (h p m)

variable {A A'} in
theorem d2_thin_le_of_le {c : ℝ} (e : A.strength = A'.strength) (l : 0 ≤ c)
    (h : ∀ p ∈ Integers.primesIn ι ξ, ∀ᵐ v ∂placesOver D p, dist (A.shift (p, v)) (A'.shift (p, v)) ≤ c) :
    d2 (B.thin F ι t j ξ A) (B.thin F ι t j ξ A') ≤ 2 * B.U ^ 2 * c := (B.d2_thin_le_sum F ι t j ξ e h).trans <| by
  rw [← Finset.sum_mul, ← Marks.degree_eq support_windowLoads.subset]; gcongr; exact mul_le_of_le_one_left l (degree_windowLoads_le ι ξ)

variable {A A'} in
theorem thin_congr (e : A.strength = A'.strength) (h : ∀ p ∈ Integers.primesIn ι ξ, ∀ᵐ v ∂placesOver D p, A.shift (p, v) = A'.shift (p, v)) :
    B.thin F ι t j ξ A = B.thin F ι t j ξ A' :=
  d2_eq_zero.1 (le_antisymm (by simpa using B.d2_thin_le_of_le F ι t j ξ e le_rfl (by simpa using h)) (by simp))

variable (M S) {ι} in
theorem lipschitz_thin [PrimeWeights] (i : ι ∈ Ioc 0 (1 / 2)) : ∃ C, ∀ (B : Box M S) (t j ξ ξ' A), ξ ≤ ξ' →
    d2 (B.thin F ι t j ξ' A) (B.thin F ι t j ξ A) ≤ 3 / ι * (ξ' - ξ) + C * exp (-ξ / 4) :=
  (lipschitz_windowLoads (D := D) i).imp fun _ h B t j ξ ξ' A l =>
    (h _ 1 t ξ ξ' (B.avg_thin F ι t j ξ A).marks zero_le_one (fun _ => A.norm_le B j ..) l).trans_eq (mul_one _)

theorem avg_gal_thin : Avg D (windowLoads ι ξ) (exp (ξ - t)) fun ω => A.strength ω • B.mark j (F ω * g⁻¹) (A.shift ω) := by
  simpa only [aut_smul, gal_mark] using (B.avg_thin F ι t j ξ A).map (B.gal j g • ·)

theorem gal_thin : B.gal j g • B.thin F ι t j ξ A =
    average D (windowLoads ι ξ) (exp (ξ - t)) fun ω => A.strength ω • B.mark j (F ω * g⁻¹) (A.shift ω) := by
  simp only [thin, ← average_aut (B.avg_thin F ι t j ξ A), aut_smul, gal_mark]

theorem from_gal_thin : R.From (B.digits j) (B.gal j g • B.thin F ι t j ξ A) :=
  B.gal_thin F ι t j ξ A g ▸ R.from_average (B.avg_gal_thin F ι t j ξ A g) fun _ => In.smul (B.from_mark j _ _) (R.isLat_isMadeWithAuxDigits _) _

theorem push_thin (e : S.V B.N j) : B.push j e • B.thin F ι t j ξ A = B.thin F ι t j ξ (A.push F e) := by
  simp only [thin, ← average_aut (B.avg_thin F ι t j ξ A), aut_smul, push_mark, Style.push]

theorem push_gal_thin (e : S.V B.N j) : B.push j e • B.gal j g • B.thin F ι t j ξ A = B.gal j g • B.thin F ι t j ξ (A.push F (g⁻¹ • e)) := by
  rw [← push_thin, smul_smul, smul_smul, gal_mul_push, smul_inv_smul]

variable {j n} in
theorem pair_thin_low (h : j ≠ 0) (l : j ≤ n) : 0 ≤ pair (B.gal n g • B.thin F ι t n ξ A) (B.low j n) := by
  rw [gal_thin]
  simpa using (B.avg_gal_thin F ι t n ξ A g).le_pair (C := 0) (B.neutral_low j n) (.of_forall fun ω => by
    rw [pair_smul_left _ _ (A.strength_mem ω).1]; exact mul_nonneg (A.strength_mem ω).1 (B.pair_mark_low _ _ h l))

end Box
end GaussianFoundations.Motives
