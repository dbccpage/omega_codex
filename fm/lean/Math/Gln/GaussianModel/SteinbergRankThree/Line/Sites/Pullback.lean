import Gln.GaussianModel.SteinbergRankThree.Line.Addresses
import Gln.GaussianModel.MaassForms.Curve.Divisor

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations.Ideles (Place)
open Maass Filter Topology
variable {K : Type} [Field K] [NumberField K] {v : Place K} (g h : (Away v)ˣ) (A B : Div v) (α β : Profile (Shift v)) (u : Away v)

@[simp] theorem pull_one : pull 1 A = A := Divisor.ext (by simp)
theorem pull_mul : pull (g * h) A = pull h (pull g A) := Divisor.ext (by simp [mul_smul])
@[simp] theorem pull_inv_pull : pull g⁻¹ (pull g A) = A := by simp [← pull_mul]
@[simp] theorem pull_pull_inv : pull g (pull g⁻¹ A) = A := by simp [← pull_mul]
theorem pull_injective : Function.Injective (pull g) := Function.LeftInverse.injective (pull_inv_pull g)
theorem pull_surjective : Function.Surjective (pull g) := Function.RightInverse.surjective (pull_pull_inv g)
@[simp] theorem pull_zero : pull g 0 = 0 := rfl
@[simp] theorem pull_add : pull g (A + B) = pull g A + pull g B := rfl
@[simp] theorem pull_sub : pull g (A - B) = pull g A - pull g B := rfl
@[simp] theorem pull_sup : pull g (A ⊔ B) = pull g A ⊔ pull g B := rfl
@[simp] theorem pull_inf : pull g (A ⊓ B) = pull g A ⊓ pull g B := rfl
@[simp] theorem pull_smul (c : ℝ) : pull g (c • A) = c • pull g A := rfl
@[simp] theorem pull_lower (δ) : pull g (A.lower δ) = (pull g A).lower δ := rfl
@[simp] theorem pull_sum {I : Type*} (s : Finset I) (A : I → Div v) : pull g (∑ i ∈ s, A i) = ∑ i ∈ s, pull g (A i) := Divisor.ext (by simp)
theorem pull_shift : pull g (shift u • A) = shift (g⁻¹ • u) • pull g A := Divisor.ext (by simp)
theorem pull_about : pull g (α.about u) = (pullProfile g α).about (g⁻¹ • u) := Divisor.ext (by simp [smul_sub])

@[simp] theorem pullProfile_one : pullProfile 1 α = α := pull_one α
theorem pullProfile_mul : pullProfile (g * h) α = pullProfile h (pullProfile g α) := pull_mul g h α
@[simp] theorem pullProfile_inv_pull : pullProfile g⁻¹ (pullProfile g α) = α := pull_inv_pull g α
@[simp] theorem pullProfile_pull_inv : pullProfile g (pullProfile g⁻¹ α) = α := pull_pull_inv g α
@[simp] theorem pullProfile_zero : pullProfile g 0 = 0 := rfl
@[simp] theorem pullProfile_add : pullProfile g (α + β) = pullProfile g α + pullProfile g β := rfl
@[simp] theorem pullProfile_smul (c : ℝ) : pullProfile g (c • α) = c • pullProfile g α := rfl
@[simp] theorem pullProfile_star : pullProfile g α.star = (pullProfile g α).star := Divisor.ext (shift.surjective.forall.2 (by simp))

theorem map_smul_cocompact : map (g • ·) (cocompact (Away v)) = cocompact _ := (Homeomorph.smul g).map_cocompact
theorem map_smul_far : map (g • ·) (far (Shift v) (Away v)) = far (Shift v) _ := by rw [far_plane, map_smul_cocompact]

theorem tendsto_pullProfile : Tendsto (pullProfile g) (thin _) (thin _) := fun s m => by
  obtain ⟨V, n, δ, d, k⟩ := eventually_thin.1 m
  have t := (shift.continuous.comp ((continuous_const_smul g⁻¹).comp (shift (v := v)).symm.continuous)).tendsto (shift 0)
  simp only [Function.comp_def, Homeomorph.symm_apply_apply, smul_zero] at t
  rw [shift_zero] at t
  refine eventually_thin.2 ⟨_, mem_map.1 (t n), δ, d, fun α z a b => k (pullProfile g α) (fun e => z ?_) ?_ ?_⟩
  · rw [← pullProfile_inv_pull g α, e, pullProfile_zero]
  · intro u'; obtain ⟨u', rfl⟩ := shift.surjective u'; simpa using @a (shift (g • u'))
  · intro u'; obtain ⟨u', rfl⟩ := shift.surjective u'; rw [pullProfile_apply]; exact b _

theorem map_pullProfile_thin : map (pullProfile g) (thin _) = thin _ :=
  map_eq_of_inverse _ (funext (pullProfile_pull_inv g)) (tendsto_pullProfile g) (tendsto_pullProfile g⁻¹)

variable {g A B α}

@[simp] theorem pull_le_pull : pull g A ≤ pull g B ↔ A ≤ B := ((MulAction.surjective g).forall (p := fun u => A u ≤ B u)).symm
@[gcongr] theorem pull_mono (h : A ≤ B) : pull g A ≤ pull g B := pull_le_pull.2 h
@[simp] theorem pull_eq_zero : pull g A = 0 ↔ A = 0 := (pull_injective g).eq_iff' rfl
@[simp] theorem disjoint_pull : Disjoint (pull g A) (pull g B) ↔ Disjoint A B := by simp only [disjoint_iff, ← pull_inf, Divisor.bot_eq_zero, pull_eq_zero]

theorem margin_pull (m : Margin α A B) : Margin (pullProfile g α) (pull g A) (pull g B) :=
  shift.surjective.forall.2 fun u' u => by simpa using m (shift (g • u')) (g • u)

theorem isBox_pull (m : IsBox α A B) : IsBox (pullProfile g α) (pull g A) (pull g B) := fun u' u => by simpa [smul_sub] using m (g • u') (g • u)

end SteinbergRankThree.Line
