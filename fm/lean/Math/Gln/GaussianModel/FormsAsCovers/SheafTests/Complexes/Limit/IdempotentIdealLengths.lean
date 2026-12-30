import Gln.GaussianModel.Ramanujan.LengthCategory.LargeCoefficients.Main
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Projective

noncomputable section
namespace FormsAsCovers.Tests.Limit
open CategoryTheory Limits RamanujanBound RamanujanBound.Enlarge
open scoped ENNReal
variable {S R : Type} [Ring S] [Ring R] (ρ : S →+* R) {M N : Type} [AddCommGroup M] [Module S M] [AddCommGroup N]

structure IsThickening : Prop where
  onto : Function.Surjective ρ
  idem (j) : ρ j = 0 → ∃ a : Fin 4 → S, (∀ n, ρ (a n) = 0) ∧ a 0 * a 1 + a 2 * a 3 = j

variable (M) in
def Descends : Prop := ∀ j, ρ j = 0 → ∀ m : M, j • m = 0

variable (M) in
def thickLength [ELength (ModuleCat.{0} R)] : ℝ≥0∞ := ⨅ (N : ModuleCat.{0} R) (e : M ≃+ N) (_ : ∀ a m, e (a • m) = ρ a • e m), ℓ N

variable {ρ}

theorem thickLength_top [ELength (ModuleCat.{0} R)] (h : ¬Descends ρ M) : thickLength ρ M = ∞ := by
  simp only [thickLength, iInf_eq_top]
  exact fun N e s => (h fun j z m => e.injective (by simp [s, z])).elim

namespace IsThickening
variable (h : IsThickening ρ)
include h

theorem exists_module (d : Descends ρ M) : ∃ _ : Module R M, ∀ a (m : M), a • m = ρ a • m :=
  let g : {g : S →+* AddMonoid.End M // RingHom.ker ρ ≤ RingHom.ker g} := ⟨Module.toAddMonoidEnd S M, fun j z => AddMonoidHom.ext (d j z)⟩
  ⟨.compHom M (RingHom.liftOfSurjective ρ h.onto g), fun a m => (DFunLike.congr_fun (RingHom.liftOfRightInverse_comp_apply ρ _ (Function.rightInverse_surjInv h.onto) g a) m).symm⟩

def lin [Module R M] [Module S N] [Module R N] (c : ∀ a (m : M), a • m = ρ a • m) (d : ∀ a (m : N), a • m = ρ a • m) (f : M →ₗ[S] N) : M →ₗ[R] N :=
  ⟨f.toAddHom, h.onto.forall.2 fun a m => by simp [← c, ← d]⟩

variable [ELength (ModuleCat.{0} R)]

theorem len_eq [Module R N] (e : M ≃+ N) (s : ∀ a m, e (a • m) = ρ a • e m) : thickLength ρ M = ℓ (ModuleCat.of R N) :=
  le_antisymm (iInf₂_le_of_le (.of R N) e (iInf_le _ s)) <| le_iInf₂ fun K f => le_iInf fun t =>
    le_of_epi ((e.symm.trans f).toLinearEquiv (R := R) (h.onto.forall.2 fun a => e.surjective.forall.2 fun m => by simp [← s, t])).toModuleIso.inv

abbrev length : ELength (ModuleCat.{0} S) where
  ℓ M := thickLength ρ M
  ℓ_zero {M} z := by
    have := ModuleCat.subsingleton_of_isZero z
    obtain ⟨_, c⟩ := h.exists_module (M := M) fun _ _ _ => Subsingleton.elim ..
    exact (h.len_eq (.refl M) c).trans (ℓ_zero (ModuleCat.isZero_of_subsingleton _))
  ℓ_add {T} e := by
    have ex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 e.exact
    by_cases d : Descends ρ T.X₂
    · obtain ⟨_, a⟩ := h.exists_module (M := T.X₁) fun j z m => e.moduleCat_injective_f (by simp [d j z])
      obtain ⟨_, b⟩ := h.exists_module d
      obtain ⟨_, c⟩ := h.exists_module (M := T.X₃) fun j z => e.moduleCat_surjective_g.forall.2 fun m => by rw [← map_smul, d j z, map_zero]
      rw [h.len_eq (.refl _) a, h.len_eq (.refl _) b, h.len_eq (.refl _) c]
      exact ℓ_add (ModuleCat.shortComplex_shortExact (.moduleCatMk (h.lin a b T.f.hom) (h.lin b c T.g.hom) (LinearMap.ext ex.apply_apply_eq_zero)) ex
        e.moduleCat_injective_f e.moduleCat_surjective_g)
    rw [thickLength_top d]
    by_cases a : Descends ρ T.X₁
    swap; · simp [thickLength_top a]
    rw [thickLength_top (M := T.X₃) fun c => d fun j o m => ?_, add_top]
    obtain ⟨u, z, rfl⟩ := h.idem j o
    choose x t using fun k => (ex (u k • m)).1 (by simp [c _ (z k)])
    rw [add_smul, mul_smul, mul_smul, ← t, ← t, ← map_smul, ← map_smul, a _ (z 0), a _ (z 2)]; simp

theorem exists_length : ∃ _ : ELength (ModuleCat.{0} S), ∀ M : ModuleCat.{0} R, ℓ ((ModuleCat.restrictScalars ρ).obj M) = ℓ M :=
  ⟨h.length, fun M => h.len_eq (M := (ModuleCat.restrictScalars ρ).obj M) (N := M) (.refl M) fun _ _ => rfl⟩

end IsThickening

open scoped ModuleCat.Algebra in
theorem exists_complete [Algebra ℚ S] [ELength (ModuleCat.{0} S)] {κ : Type} [Nonempty κ] (X : κ → ModuleCat.{0} S) :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R) (H : ModuleCat.{0} S ⥤ ModuleCat.{0} R) (_ : H.Additive),
      H.PreservesHomology ∧ ∀ k, elen (H.obj (X k)) = ℓ (X k) := by
  obtain ⟨ι, j, closed, cov⟩ := exists_closed (P := fun M : ModuleCat.{0} S => Projective.over M)
    (fun M => ⟨M, Projective.π M, ℓ_zero (isZero_cokernel_of_epi _)⟩) X
  have : Nonempty ι := (cov (Classical.arbitrary κ)).nonempty
  obtain ⟨R, _, _, _, H, _, -, l, e⟩ := exists_homs ℚ closed
  exact ⟨R, ‹_›, ‹_›, ‹_›, H, ‹_›, H.preservesHomology_of_map_exact fun T t => e T fun _ x z => ⟨_, t.liftFromProjective_comp x z⟩, fun k => l _ (cov k)⟩

end FormsAsCovers.Tests.Limit
