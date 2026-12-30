import Gln.Reciprocity.FontaineMazur.Ground.Depth

noncomputable section

namespace FontaineMazurTheory.Model

variable (ι : Type)

def Masses := ι → ℝ

namespace Masses

instance instAddCommGroup : AddCommGroup (Masses ι) := inferInstanceAs (AddCommGroup (ι → ℝ))

instance : Module ℝ (Masses ι) := inferInstanceAs (Module ℝ (ι → ℝ))

instance : Lattice (Masses ι) := inferInstanceAs (Lattice (ι → ℝ))

instance : IsOrderedAddMonoid (Masses ι) := inferInstanceAs (IsOrderedAddMonoid (ι → ℝ))

instance : IsOrderedModule ℝ (Masses ι) := .of_smul_nonneg fun _ ha _ hδ i => mul_nonneg ha (hδ i)

instance [Nonempty ι] : Nontrivial (Masses ι) := inferInstanceAs (Nontrivial (ι → ℝ))

def equiv : Masses ι ≃ₗ[ℝ] (ι → ℝ) := .refl ℝ (ι → ℝ)

def toLp : Masses ι ≃ₗ[ℝ] PiLp 1 fun _ : ι => ℝ := (equiv ι).trans (WithLp.linearEquiv 1 ℝ _).symm

variable [Fintype ι]

instance : NormedAddCommGroup (Masses ι) := .induced _ _ (toLp ι) (toLp ι).injective

instance : NormedSpace ℝ (Masses ι) := .induced ℝ _ _ (toLp ι)

instance instCompleteSpace : CompleteSpace (Masses ι) :=
  have := (equiv ι).symm.finiteDimensional
  FiniteDimensional.complete ℝ _

def depthSpace [Nonempty ι] : DepthSpace where
  carrier := Masses ι
  size' :=
    { toFun δ := ∑ i, equiv ι δ i
      map_add' _ _ := by simp [Finset.sum_add_distrib]
      map_smul' _ _ := by simp [Finset.mul_sum] }
  norm_eq' δ := PiLp.norm_eq_of_L1 (toLp ι δ)

end Masses

variable {ι} in
theorem exists_finite_depthSpace {s : Finset ι} (nonempty : s.Nonempty) {w : ι → ℝ} (pos : ∀ i, 0 < w i) :
    ∃ (Λ : DepthSpace) (f : (ι → ℝ) →ₗ[ℝ] Λ), Function.Surjective f ∧
      (∀ a b, f (a ⊓ b) = f a ⊓ f b) ∧ ∀ a, size (f a) = ∑ i ∈ s, w i * a i := by
  classical
  have := nonempty.to_subtype
  let f : (ι → ℝ) →ₗ[ℝ] s → ℝ := .pi fun i => w i • .proj i.1
  have onto : Function.Surjective f := fun δ =>
    ⟨fun i => if h : i ∈ s then δ ⟨i, h⟩ / w i else 0, funext fun i => by
      simp [f, mul_div_cancel₀ _ (pos i).ne']⟩
  have inf (a b) : f (a ⊓ b) = f a ⊓ f b := funext fun i => mul_min_of_nonneg _ _ (pos i).le
  exact ⟨Masses.depthSpace s, f, onto, inf, fun a => Finset.sum_coe_sort s fun i => w i * a i⟩

end FontaineMazurTheory.Model
