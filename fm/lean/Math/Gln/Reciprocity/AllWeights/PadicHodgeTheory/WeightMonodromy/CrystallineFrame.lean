import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.Defs
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Frame

noncomputable section

open PeriodRingTheory Matrix Filter Topology FontaineMazurTheory.Local.Parameters.AtEll

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace Join

open TensorProduct

variable {ℓ : ℕ} [Fact ℓ.Prime]

variable (ℓ) in
def toSemistable : PadicAlgCl ℓ ⊗[ℤ_[ℓ]] PadicHodge.Bcris ℓ →ₐ[PadicAlgCl ℓ] ReciprocityAllWeights.LocalGlobalCompatibility.FontaineRing ℓ :=
  Algebra.TensorProduct.map (AlgHom.id _ _) (IsScalarTower.toAlgHom ℤ_[ℓ] (PadicHodge.Bcris ℓ) (PadicHodge.Bst ℓ))

theorem σS_C (g : PadicHodge.Γ ℓ) (b : PadicHodge.Bcris ℓ) : PadicHodge.σS g (Polynomial.C b) = Polynomial.C (PadicHodge.σB g b) := Polynomial.eval₂_C _ _

theorem toSemistable_galois_equivariant (g : PadicHodge.Γ ℓ) (x) : toSemistable ℓ (PadicHodge.algClosureTensorMap (PadicHodge.σB g) x) = PadicHodge.algClosureTensorMap (PadicHodge.σS g) (toSemistable ℓ x) := by
  induction x with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => exact congrArg (a ⊗ₜ[ℤ_[ℓ]] ·) (σS_C g b).symm

end Join

theorem nonempty_frame_of_crys {ℓ r : ℕ} [Fact ℓ.Prime] {β} (hβ : ReciprocityAllWeights.LocalGlobalCompatibility.IsFromFontaine (ℓ := ℓ) β) {H : Subgroup (PadicHodge.Γ ℓ)} {R : PadicHodge.LRep ℓ r}
    (crys : PadicHodge.Crys H R) {M : GalK ℚ_[ℓ] → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} (P : GL (Fin r) (PadicAlgCl ℓ))
    (conj : ∀ g ∈ H, M g = (P * R g * P⁻¹).val) : Nonempty (Frame M) := by
  obtain ⟨⟨isOpen, -⟩, W, fixed⟩ := crys
  obtain ⟨γ, comm⟩ : ∃ γ : TensorProduct ℤ_[ℓ] (PadicAlgCl ℓ) (PadicHodge.Bcris ℓ) →ₐ[PadicAlgCl ℓ] PeriodRing ℓ,
      ∀ g x, γ (PadicHodge.algClosureTensorMap (PadicHodge.σB g) x) = act g (γ x) :=
    ⟨β.comp (Join.toSemistable ℓ), fun g x => (congrArg β (Join.toSemistable_galois_equivariant g x)).trans (hβ.act g _)⟩
  have fixes (g) (m : g ∈ H) : Fixes (fun g => (R g).val) g (W.val.map γ) := by
    refine Eq.trans ?_ (congrArg (Matrix.map · γ) (fixed g m))
    refine Eq.trans ?_ (Matrix.map_mul (f := γ.toRingHom)).symm
    exact congrArg₂ (· * ·) (Matrix.ext fun a b => (γ.commutes _).symm) (Matrix.ext fun a b => (comm g _).symm)
  refine ⟨.ofUnit (up P.val * W.val.map γ) ((isUnit_iff_isUnit_det _).1 (.mul ?_ (W.isUnit.map γ.toRingHom.mapMatrix))) ?_⟩
  · exact P.isUnit.map (algebraMap (PadicAlgCl ℓ) (PeriodRing ℓ)).mapMatrix
  · filter_upwards [isOpen.mem_nhds H.one_mem] with g m
    refine (fixes g m).mul_left ?_
    rw [conj g m, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
