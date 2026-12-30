import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CongruenceSubgroupEntries
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.Statement
open scoped Classical
open NumberField
open AutomorphyLiftingStatement (Ql Ol)
open WeightedShifting.NearIdentityValueClosure (Good good_const good_add good_mul good_sum good_prod good_pow good_inv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace AlgebraicRepEntryContinuity
variable {F : _root_.CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {n : ℕ}
def EmbeddedEntriesCloseToOne (ι : Ql p ≃+* ℂ) (Γ₀ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (k : ℕ) (γ : Γ₀) : Prop :=
  ∀ (σ : F →+* ℂ) (a b : Fin n), ‖ι.symm (σ (γ.1.val a b)) - (1 : Matrix (Fin n) (Fin n) (Ql p)) a b‖ ≤ ‖(p : Ql p)‖ ^ k

variable (ι : Ql p ≃+* ℂ) (Γ₀ : Subgroup (ArithmeticGroupCohomology.GLq F n))

theorem one_ent (σ : F →+* ℂ) (a b : Fin n) :
    ι.symm (σ (((1 : Γ₀) : ArithmeticGroupCohomology.GLq F n).val a b)) = (1 : Matrix (Fin n) (Fin n) (Ql p)) a b := by
  rw [OneMemClass.coe_one, Units.val_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem good_coord (σ : F →+* ℂ) (a b : Fin n) : Good p (EmbeddedEntriesCloseToOne ι Γ₀) (fun γ => ι.symm (σ (γ.1.val a b))) := by
  refine ⟨0, 1, zero_le_one, fun k γ hγ => ?_⟩
  beta_reduce
  rw [one_ent ι Γ₀, one_mul]
  rw [zero_add] at hγ
  exact hγ σ a b

theorem good_poly (τ : F →+* ℂ) (P : MvPolynomial (Fin n × Fin n) ℂ) :
    Good p (EmbeddedEntriesCloseToOne ι Γ₀) (fun γ => ι.symm (MvPolynomial.eval (fun z => τ (γ.1.val z.1 z.2)) P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using good_const (p := p) (EmbeddedEntriesCloseToOne ι Γ₀) (ι.symm a)
  | add P Q hP hQ => simpa only [map_add] using good_add hP hQ
  | mul_X P z hP => simpa only [map_mul, MvPolynomial.eval_X] using good_mul hP (good_coord ι Γ₀ τ z.1 z.2)

theorem det_eval (A : Matrix (Fin n) (Fin n) ℂ) :
    A.det = MvPolynomial.eval (fun z : Fin n × Fin n => A z.1 z.2) (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det := by
  have h := RingHom.map_det (MvPolynomial.eval fun z : Fin n × Fin n => A z.1 z.2)
    (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ)
  rw [h, Matrix.mvPolynomialX_mapMatrix_eval]

theorem good_det (τ : F →+* ℂ) : Good p (EmbeddedEntriesCloseToOne ι Γ₀) (fun γ => ι.symm ((γ.1.val.map τ).det)) := by
  have e : (fun γ : Γ₀ => ι.symm ((γ.1.val.map τ).det)) = fun γ => ι.symm (MvPolynomial.eval
      (fun z => τ (γ.1.val z.1 z.2)) (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det) := by
    funext γ; rw [det_eval]; rfl
  rw [e]; exact good_poly ι Γ₀ τ _

theorem good_inv_det (τ : F →+* ℂ) : Good p (EmbeddedEntriesCloseToOne ι Γ₀) (fun γ => (ι.symm ((γ.1.val.map τ).det))⁻¹) :=
  good_inv (good_det ι Γ₀ τ) (by simp [Matrix.map_one])

theorem good_xi (τ : F →+* ℂ) {d : ℕ} (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ) (N : ℕ)
    (P : Fin d → Fin d → MvPolynomial (Fin n × Fin n) ℂ)
    (hP : ∀ g i j, ξ g i j * g.val.det ^ N = MvPolynomial.eval (fun q => g.val q.1 q.2) (P i j)) (i j : Fin d) :
    Good p (EmbeddedEntriesCloseToOne ι Γ₀) (fun γ => ι.symm (ξ (Matrix.GeneralLinearGroup.map τ γ.1) i j)) := by
  have e : (fun γ : Γ₀ => ι.symm (ξ (Matrix.GeneralLinearGroup.map τ γ.1) i j)) = fun γ =>
      ι.symm (MvPolynomial.eval (fun z => τ (γ.1.val z.1 z.2)) (P i j)) *
        ((ι.symm ((γ.1.val.map τ).det))⁻¹) ^ N := by
    funext γ
    have h := hP (Matrix.GeneralLinearGroup.map τ γ.1) i j
    have hv : (Matrix.GeneralLinearGroup.map τ γ.1).val = γ.1.val.map τ := rfl
    have hd : (γ.1.val.map τ).det ≠ 0 := by
      rw [← hv]; exact ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero
    rw [hv] at h
    simp only [Matrix.map_apply] at h
    have h2 : ξ (Matrix.GeneralLinearGroup.map τ γ.1) i j =
        MvPolynomial.eval (fun z => τ (γ.1.val z.1 z.2)) (P i j) * ((γ.1.val.map τ).det ^ N)⁻¹ := by
      rw [← h, mul_assoc, mul_inv_cancel₀ (pow_ne_zero N hd), mul_one]
    rw [h2, map_mul, map_inv₀, map_pow, inv_pow]
  rw [e]
  exact good_mul (good_poly ι Γ₀ τ (P i j)) (good_pow (good_inv_det ι Γ₀ τ) N)

theorem map_conj (τ : F →+* ℂ) (g : GL (Fin n) F) :
    Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (Matrix.GeneralLinearGroup.map τ g) =
      Matrix.GeneralLinearGroup.map ((starRingEnd ℂ).comp τ) g := Units.ext rfl

theorem good_ent (l : AutomorphicCohomology.GeneralLinearWeight F n) (a b : l.δ) :
    Good p (EmbeddedEntriesCloseToOne ι Γ₀) (fun γ => ι.symm (l.ent (fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ.1) a b)) := by
  have e : (fun γ : Γ₀ => ι.symm (l.ent (fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ.1) a b)) = fun γ =>
      ∏ i, (ι.symm (l.ξ i (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ.1) (a i).1 (b i).1) *
        ι.symm (l.ξ' i (Matrix.GeneralLinearGroup.map ((starRingEnd ℂ).comp (AutomorphicRepresentationsGL.coE i)) γ.1) (a i).2 (b i).2)) := by
    funext γ
    simp only [AutomorphicCohomology.GeneralLinearWeight.ent, map_prod, map_mul, map_conj]
  rw [e]
  refine good_prod _ fun i _ => good_mul ?_ ?_
  · obtain ⟨N, P, hP⟩ := (l.hw i).1
    exact good_xi ι Γ₀ _ (l.ξ i) N P hP _ _
  · obtain ⟨N, P, hP⟩ := (l.hw' i).1
    exact good_xi ι Γ₀ _ (l.ξ' i) N P hP _ _

theorem good_W {d : ℕ} (lam : (F →+* ℂ) → Fin n → ℤ) (W : Γ₀ →* Matrix (Fin d) (Fin d) (Ol p))
    (hW : IsWtAll ι lam Γ₀ W) (a b : Fin d) : Good p (EmbeddedEntriesCloseToOne ι Γ₀) (fun γ => ((W γ a b : Ol p) : Ql p)) := by
  obtain ⟨V, i1, i2, ρC, e, hwt, hWe⟩ := hW
  obtain ⟨l, e', hl, hρ⟩ := hwt
  let c1 : l.δ → ℂ := fun q => e (e'.symm (fun j => if q = j then 1 else 0)) a
  let c2 : l.δ → ℂ := fun r => e' (e.symm (Pi.single b 1)) r
  have key : ∀ γ : Γ₀, ι ((W γ a b : Ol p) : Ql p) =
      ∑ q, (∑ r, l.ent (fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ.1) q r * c2 r) * c1 q := by
    intro γ
    have h1 := hWe γ (e.symm (Pi.single b 1))
    rw [LinearEquiv.apply_symm_apply] at h1
    have h2 : Matrix.mulVec ((W γ).map (fun o => ι (o : Ql p))) (Pi.single b 1) a = ι ((W γ a b : Ol p) : Ql p) := by
      simp
    rw [← h2, ← h1]
    have h3 : ρC γ (e.symm (Pi.single b 1)) =
        e'.symm (fun q => ∑ r, l.ent (fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ.1) q r * c2 r) := by
      apply e'.injective
      rw [LinearEquiv.apply_symm_apply]
      funext q
      exact hρ _ _ q
    rw [h3]
    let L : (l.δ → ℂ) →ₗ[ℂ] ℂ :=
      (LinearMap.proj a).comp ((e : V →ₗ[ℂ] (Fin d → ℂ)).comp (e'.symm : (l.δ → ℂ) →ₗ[ℂ] V))
    have h4 := L.pi_apply_eq_sum_univ
      (fun q => ∑ r, l.ent (fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ.1) q r * c2 r)
    simpa [L, c1, smul_eq_mul] using h4
  have e2 : (fun γ : Γ₀ => ((W γ a b : Ol p) : Ql p)) = fun γ =>
      ∑ q, (∑ r, ι.symm (l.ent (fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ.1) q r) * ι.symm (c2 r)) *
        ι.symm (c1 q) := by
    funext γ
    rw [← ι.symm_apply_apply ((W γ a b : Ol p) : Ql p), key]
    simp only [map_sum, map_mul]
  rw [e2]
  exact good_sum _ fun q _ => good_mul (good_sum _ fun r _ => good_mul (good_ent ι Γ₀ l q r) (good_const _ _))
    (good_const _ _)

end AlgebraicRepEntryContinuity
end WeightedShifting
