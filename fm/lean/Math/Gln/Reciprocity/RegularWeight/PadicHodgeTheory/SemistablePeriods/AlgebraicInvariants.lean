import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.RamifiedTowerTraces

open scoped TensorProduct
open PadicHodge PadicHodge.W PadicHodge.Z Polynomial

namespace SemistableCompatibility.BstInvariantsAlgebraic
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem int_T {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) (x : TT p)
    (h : ∀ g ∈ H, algClosureTensorMap (σT _ g) x = x) : IsIntegral (Qp p) x := by
  obtain ⟨κ, h1, h2, -⟩ := PeriodModulesAndTowers.PeriodRingRegularity.ex_κM (p := p)
  exact (isIntegral_algHom_iff (coeffTensorMap _ κ) (coeffTensorMap_injective h1)).1
    (inv_int ho _ fun g hg => by rw [← cmap_tmap_eq_tmap_cmap (h2 g)]; exact congrArg (coeffTensorMap (Qp p) κ) (h g hg))

def polynomialToTensorBst : (Qp p ⊗[ℤ_[p]] Bcris p)[X] →+* Qp p ⊗[ℤ_[p]] Bst p :=
  eval₂RingHom (coeffTensorMap (Qp p) (IsScalarTower.toAlgHom ℤ_[p] (Bcris p) (Bst p))).toRingHom (1 ⊗ₜ X)

theorem polynomialToTensorBst_surjective : Function.Surjective (polynomialToTensorBst (p := p)) := by
  intro y
  induction y with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb => obtain ⟨f, rfl⟩ := ha; obtain ⟨g, rfl⟩ := hb; exact ⟨f + g, map_add _ _ _⟩
  | tmul a b =>
    induction b using Polynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨u, hu⟩ := hf; obtain ⟨v, hv⟩ := hg
      exact ⟨u + v, by rw [map_add, hu, hv, TensorProduct.tmul_add]⟩
    | monomial k c =>
      refine ⟨monomial k (a ⊗ₜ c), ?_⟩
      simp [polynomialToTensorBst, coeffTensorMap, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul,
        ← C_mul_X_pow_eq_monomial]

theorem psi_phi (f : (Qp p ⊗[ℤ_[p]] Bcris p)[X]) :
    ΨX (polynomialToTensorBst f) = f.map (coeffTensorMap (Qp p) (βT (p := p) ℤ_[p])).toRingHom := by
  refine RingHom.congr_fun (Polynomial.ringHom_ext (f := ΨX.toRingHom.comp polynomialToTensorBst)
    (g := mapRingHom (coeffTensorMap (Qp p) (βT (p := p) ℤ_[p])).toRingHom) (fun z => ?_) ?_) f
  · simp only [RingHom.comp_apply, polynomialToTensorBst, coe_eval₂RingHom, eval₂_C, coe_mapRingHom, map_C]
    induction z with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp [coeffTensorMap, ΨX_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← C_mul]
  · simp [polynomialToTensorBst, ΨX_one]

theorem psi_inj : Function.Injective (ΨX (p := p)) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨f, rfl⟩ := polynomialToTensorBst_surjective y
  rw [psi_phi] at hy
  have : f = 0 := Polynomial.map_injective _ (coeffTensorMap_injective PeriodModulesAndTowers.PeriodRingRegularity.βT_inj) (by rw [hy, Polynomial.map_zero])
  rw [this, map_zero]

theorem int_S {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) (x : Qp p ⊗[ℤ_[p]] Bst p)
    (h : ∀ g ∈ H, algClosureTensorMap (σS g) x = x) : IsIntegral (Qp p) x := by
  have h1 : ∀ g ∈ H, σX g (ΨX x) = ΨX x := fun g hg => by rw [← ΨX_σ, h g hg]
  have e := X_inv ho h1
  have h2 : ∀ g ∈ H, algClosureTensorMap (σT _ g) ((ΨX x).coeff 0) = (ΨX x).coeff 0 := fun g hg => by
    have := h1 g hg
    rw [e, σX_C] at this
    exact C_injective this
  refine (isIntegral_algHom_iff ΨX psi_inj).1 ?_
  rw [e]
  exact (int_T ho _ h2).map (Polynomial.CAlgHom (R := Qp p) (A := TT p))

end
end SemistableCompatibility.BstInvariantsAlgebraic
