import Gln.GaussianModel.Ramanujan.Stability.AngleDistribution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits Real Set MeasureTheory Slicing Filter Topology

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {θ a b w t : ℝ} {A B C E : D}

theorem Slicing.exists_defect (σ : Slicing D) (t : IsExt A B C) (θ : ℝ) : ∃ I P Q, σ.Between (θ - π) θ I ∧
    IsExt (σ.lo θ A) (σ.lo θ B) P ∧ IsExt P (σ.lo θ C) I ∧ IsExt (σ.hi θ A) Q I ∧ IsExt Q (σ.hi θ B) (σ.hi θ C) := by
  obtain ⟨W, p, q⟩ := (σ.isExt θ A).assoc t
  obtain ⟨l, ⟨e⟩⟩ := p.lo_of_below (σ.below_lo θ A)
  obtain ⟨V, r, s⟩ := ((σ.isExt θ W).iso₃ e.symm).assoc q.rot
  obtain ⟨m, ⟨e'⟩⟩ := r.lo_of_below (σ.below_lo θ W)
  obtain ⟨Q, u, v⟩ := s.of_rot.assoc' ((σ.isExt θ V).iso₃ e'.symm)
  exact ⟨_, _, Q, (s.of_rot.above₃ (θ := θ - π) (σ.above_hi θ A) (σ.above_hi θ B).mono).between_lo θ, l, m, u, v⟩

namespace Stability

def arch (t : ℝ) : ℝ := cos (min |t| (π / 2))

@[fun_prop] theorem continuous_arch : Continuous arch := by unfold arch; fun_prop

theorem arch_of_le (h : |t| ≤ π / 2) : arch t = cos t := by simp [arch, h]

theorem arch_of_ge (h : π / 2 ≤ |t|) : arch t = 0 := by simp [arch, h]

@[simp] theorem arch_nonneg (t : ℝ) : 0 ≤ arch t := cos_nonneg_of_mem_Icc ⟨le_trans (b := 0) (by angles) (by positivity), min_le_right ..⟩

theorem arch_le_one (t : ℝ) : arch t ≤ 1 := cos_le_one _

theorem arch_sub_comm (a b : ℝ) : arch (a - b) = arch (b - a) := by rw [arch, abs_sub_comm, arch]

theorem support_arch : Function.support arch ⊆ Ioo (-(π / 2)) (π / 2) := fun _ h => abs_lt.1 (not_le.1 (mt arch_of_ge h))

theorem integrable_arch : Integrable arch :=
  continuous_arch.integrable_of_hasCompactSupport (.of_support_subset_isCompact isCompact_Icc (support_arch.trans Ioo_subset_Icc_self))

theorem intervalIntegral_arch (p : -(π / 2) ≤ a) (l : a ≤ b) (q : b ≤ π / 2) : ∫ t in a..b, arch t = sin b - sin a :=
  integral_cos ▸ intervalIntegral.integral_congr fun _ h => arch_of_le (abs_le.2 (Icc_subset_Icc p q (uIcc_of_le l ▸ h)))

theorem integral_arch : ∫ t, arch t = 2 := by
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (support_arch.trans Ioo_subset_Ioc_self), intervalIntegral_arch le_rfl (by angles) le_rfl]
  norm_num

variable (σ : Stability D)

def rk (θ : ℝ) (E : D) : ℝ := ∫ t, arch (t - θ) ∂σ.meas E

@[simp] theorem rk_nonneg (θ : ℝ) (E : D) : 0 ≤ σ.rk θ E := integral_nonneg fun _ => arch_nonneg _

theorem rk_le_mass (θ : ℝ) (E : D) : σ.rk θ E ≤ σ.mass E :=
  (integral_mono (σ.integrable (by fun_prop) E) (integrable_const 1) fun _ => arch_le_one _).trans (by simp)

theorem rk_iso (e : A ≅ B) : σ.rk θ A = σ.rk θ B := by rw [rk, σ.meas_iso e, rk]

theorem rk_cuts (t : σ.Cuts a A E B) : σ.rk θ E = σ.rk θ A + σ.rk θ B := σ.integral_cuts t (by fun_prop)

theorem rk_lo_le (θ a : ℝ) (E : D) : σ.rk θ (σ.lo a E) ≤ σ.rk θ E := by simp [σ.rk_cuts (σ.cuts a E)]

theorem rk_hi_le (θ a : ℝ) (E : D) : σ.rk θ (σ.hi a E) ≤ σ.rk θ E := by simp [σ.rk_cuts (σ.cuts a E)]

theorem rk_shift (θ : ℝ) (E : D) (n : ℤ) : σ.rk θ (E⟦n⟧) = σ.rk (θ + n * π) E := by
  rw [rk, meas_shift, integral_map (by fun_prop) (by fun_prop)]; simp only [rk, sub_sub, add_comm]

theorem rk_eq_proj (h : σ.Between (θ - π / 2) (θ + π / 2) E) : σ.rk θ E = σ.proj θ E :=
  σ.proj_eq_integral θ E ▸ integral_congr_ae ((σ.ae_abs_le h).mono fun _ => arch_of_le)

theorem rk_of_below (h : σ.below a E) (l : a + π / 2 ≤ θ := by angles) : σ.rk θ E = 0 :=
  integral_eq_zero_of_ae ((σ.ae_of_below h).mono fun _ _ => arch_of_ge (le_abs.2 (.inr (by linarith))))

theorem rk_of_above (h : σ.above a E) (l : θ + π / 2 ≤ a := by angles) : σ.rk θ E = 0 :=
  integral_eq_zero_of_ae ((σ.ae_of_above h).mono fun _ _ => arch_of_ge (le_abs.2 (.inl (by linarith))))

theorem rk_lo (E : D) (l : θ + π / 2 ≤ a := by angles) : σ.rk θ (σ.lo a E) = σ.rk θ E := by
  rw [σ.rk_cuts (σ.cuts a E), σ.rk_of_above (σ.above_hi a E) l, add_zero]

theorem rk_hi (E : D) (l : a + π / 2 ≤ θ := by angles) : σ.rk θ (σ.hi a E) = σ.rk θ E := by
  rw [σ.rk_cuts (σ.cuts a E), σ.rk_of_below (σ.below_lo a E) l, zero_add]

theorem rk_eq_slice (θ : ℝ) (E : D) : σ.rk θ E = σ.proj θ (σ.slice (θ - π / 2) (θ + π / 2) E) := by
  rw [← σ.rk_eq_proj (σ.between_slice ..), σ.rk_hi _ (by angles), σ.rk_lo _ le_rfl]

theorem rk_eq_sub (θ : ℝ) (E : D) : σ.rk θ E = σ.proj θ (σ.lo (θ + π / 2) E) - σ.proj θ (σ.lo (θ - π / 2) E) := by
  simp [rk_eq_slice, σ.proj_additive θ (σ.cuts_lo (show θ - π / 2 ≤ θ + π / 2 by angles) E).1]

@[fun_prop] theorem continuous_rk (E : D) : Continuous (σ.rk · E) :=
  continuous_of_dominated (bound := fun _ => 1) (fun _ => by fun_prop) (fun _ => .of_forall fun _ => by simp [abs_of_nonneg, arch_le_one])
    (integrable_const _) (.of_forall fun _ => by fun_prop)

private theorem integrable_prod (E : D) (S : Set ℝ) : Integrable (Function.uncurry fun t θ => arch (t - θ)) ((σ.meas E).prod (volume.restrict S)) := by
  refine Integrable.mono_measure ?_ (Measure.prod_mono le_rfl Measure.restrict_le_self)
  refine (integrable_prod_iff (by fun_prop)).2 ⟨.of_forall integrable_arch.comp_sub_left, ?_⟩
  simp [abs_of_nonneg, integral_sub_left_eq_self arch]

theorem integrable_rk (E : D) : Integrable (σ.rk · E) := by simpa [rk] using (integrable_prod σ E univ).integral_prod_right

theorem setIntegral_rk (E : D) (S : Set ℝ) : ∫ θ in S, σ.rk θ E = ∫ t, (∫ θ in S, arch (t - θ)) ∂σ.meas E :=
  (integral_integral_swap (integrable_prod σ E S)).symm

theorem integral_rk (E : D) : ∫ θ, σ.rk θ E = 2 * σ.mass E := by
  simpa [integral_sub_left_eq_self arch, integral_arch, mul_comm] using σ.setIntegral_rk E univ

theorem le_setIntegral_rk {S : Set ℝ} (p : -(π / 2) ≤ a) (l : a ≤ b) (q : b ≤ π / 2) (h : ∀ᵐ t ∂σ.meas E, Ioc (t - b) (t - a) ⊆ S) :
    σ.mass E * (sin b - sin a) ≤ ∫ θ in S, σ.rk θ E := by
  rw [setIntegral_rk]
  refine σ.mass_mul_le_integral (integrable_prod σ E S).integral_prod_left (h.mono fun t h => ?_)
  refine le_trans ?_ (setIntegral_mono_set (s := Ioc (t - b) (t - a)) (integrable_arch.comp_sub_left t).integrableOn (.of_forall (by simp)) h.eventuallyLE)
  rw [← intervalIntegral.integral_of_le (by linarith)]
  simp [intervalIntegral_arch p l q]

private theorem exists_connecting (t : IsExt A B C) : ∃ I : ℝ → D, ∀ θ,
    σ.rk θ A + σ.rk θ C = σ.rk θ B + σ.rk θ (I θ) + σ.rk (θ - π) (I (θ - π)) ∧ ∃ P Q, σ.below (θ + π / 2) P ∧ σ.above (θ + π / 2) Q ∧
      IsExt P (σ.lo (θ + π / 2) C) (I θ) ∧ IsExt (σ.hi (θ + π / 2) A) Q (I θ) := by
  choose I P Q h p p' q q' using fun θ => σ.exists_defect t (θ + π / 2)
  refine ⟨I, fun θ => ⟨?_, _, _, (p θ).below₃ (σ.below_lo ..) (σ.below_lo ..), (q' θ).above₁ (σ.above_hi ..) (σ.above_hi ..), p' θ, q θ⟩⟩
  have e (θ) : σ.rk θ (I θ) = σ.proj θ (I θ) := σ.rk_eq_proj (h θ).mono
  have u := σ.proj_additive θ (p (θ - π))
  have v := σ.proj_additive θ (p' (θ - π))
  rw [show θ - π + π / 2 = θ - π / 2 by ring] at u v
  rw [e, e, proj_sub_pi]; simp only [rk_eq_sub]
  linarith [σ.proj_additive θ (p θ), σ.proj_additive θ (p' θ)]

theorem rk_le₂ (t : IsExt A B C) (θ : ℝ) : σ.rk θ B ≤ σ.rk θ A + σ.rk θ C := by
  obtain ⟨I, h⟩ := exists_connecting σ t
  simp [(h θ).1, add_assoc, add_nonneg]

theorem rk_le₁ (t : IsExt A B C) (θ : ℝ) : σ.rk θ A ≤ σ.rk θ B + σ.rk (θ - π) C := by
  simpa [rk_shift, add_comm, sub_eq_add_neg] using σ.rk_le₂ t.inv θ

theorem rk_le₃ (t : IsExt A B C) (θ : ℝ) : σ.rk θ C ≤ σ.rk (θ + π) A + σ.rk θ B := by simpa [rk_shift, add_comm] using σ.rk_le₂ t.rot θ

theorem rk_exact (t : IsExt A B C) : ∃ r : ℝ → ℝ, ∀ θ, 0 ≤ r θ ∧ r θ ≤ σ.rk θ C ∧ r θ ≤ σ.rk (θ + π) A ∧
    σ.rk θ A + σ.rk θ C = σ.rk θ B + r θ + r (θ - π) := by
  obtain ⟨I, h⟩ := exists_connecting σ t
  refine ⟨fun θ => σ.rk θ (I θ), fun θ => ?_⟩
  obtain ⟨e, P, Q, p, q, u, v⟩ := h θ
  refine ⟨by simp, (σ.rk_le₃ u θ).trans ?_, (σ.rk_le₃ v θ).trans ?_, e⟩
  · rw [σ.rk_of_below p (by angles), zero_add]; exact σ.rk_lo_le ..
  · rw [σ.rk_of_above q le_rfl, add_zero]; exact σ.rk_hi_le ..

theorem rk_add (t : IsExt A B C) (h : σ.rk θ C = 0 ∨ σ.rk (θ + π) A = 0) (h' : σ.rk (θ - π) C = 0 ∨ σ.rk θ A = 0) :
    σ.rk θ B = σ.rk θ A + σ.rk θ C := by
  obtain ⟨r, k⟩ := σ.rk_exact t
  obtain ⟨_, _, _, _⟩ := k θ
  obtain ⟨_, _, l, -⟩ := k (θ - π)
  rw [sub_add_cancel] at l
  rcases h with h | h <;> rcases h' with h' | h' <;> linarith

theorem isNorm : IsNorm σ.mass where
  le_add {A B C} t := by
    have := integral_mono (σ.integrable_rk B) ((σ.integrable_rk A).add (σ.integrable_rk C)) (σ.rk_le₂ t)
    rw [integral_add' (σ.integrable_rk A) (σ.integrable_rk C)] at this
    simp only [integral_rk] at this; linarith
  shift_one A := σ.mass_shift A 1
  eq_zero := σ.mass_eq_zero

end Stability
end RamanujanBound
