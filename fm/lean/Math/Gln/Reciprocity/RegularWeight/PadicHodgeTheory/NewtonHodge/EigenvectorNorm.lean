import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.NewtonHodge.EigenvalueBound
open scoped TensorProduct Classical
open PadicHodge PadicHodge.Z PadicHodge.W
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.FrobeniusEigenvectorNorm
open NonPolarizableAndCovers.FrobeniusEigenvectorOrder
variable {p : ℕ} [Fact p.Prime]

def σQ (g : Γ p) : TT p →ₐ[ℤ_[p]] TT p :=
  Algebra.TensorProduct.map ((g : Qp p →ₐ[ℚ_[p]] Qp p).restrictScalars ℤ_[p]) (AlgHom.id ℤ_[p] (B1 p))

theorem σQ_tmul (g : Γ p) (a : Qp p) (b : B1 p) : σQ g (a ⊗ₜ b) = g a ⊗ₜ b := rfl

theorem ev_σQ (δ g : Γ p) (x : TT p) : evT δ (σQ g x) = evT (δ * g) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [σQ_tmul, evT, coeffTensorMap, nz_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

theorem φ_σQ (g : Γ p) (x : TT p) : algClosureTensorMap φT (σQ g x) = σQ g (algClosureTensorMap φT x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [σQ_tmul, algClosureTensorMap]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem σQ_alg (g : Γ p) (a : Qp p) (x : TT p) :
    σQ g (algebraMap (Qp p) (TT p) a * x) = algebraMap (Qp p) (TT p) (g a) * σQ g x := by
  rw [map_mul]
  simp [Algebra.TensorProduct.algebraMap_apply, σQ_tmul]

theorem prod_rep {κ : Type} (s : Finset κ) (a : κ → ℤ) (v : κ → BdRPlus p) :
    ∏ k ∈ s, (((tU p ^ a k : (BdR p)ˣ) : BdR p) * dD p (v k)) =
      ((tU p ^ (∑ k ∈ s, a k) : (BdR p)ˣ) : BdR p) * dD p (∏ k ∈ s, v k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, ih, Finset.sum_insert hk, Finset.prod_insert hk, zpow_add, Units.val_mul, map_mul]
    ring

variable (E : IntermediateField ℚ_[p] (Qp p))
def lift (s : E ≃ₐ[ℚ_[p]] E) : Γ p := s.liftNormal (Qp p)
theorem lift_res (s : E ≃ₐ[ℚ_[p]] E) (x : E) : lift E s x = s x :=
  AlgEquiv.liftNormal_commutes s (Qp p) x

variable [FiniteDimensional ℚ_[p] E] [IsGalois ℚ_[p] E]
theorem res_spec (δ : Γ p) (x : E) : ((δ.restrictNormal E x : E) : Qp p) = δ x :=
  AlgEquiv.restrictNormal_commutes δ E x
theorem key {b : Qp p} (hb : b ∈ E) {ι : Type} (y : ι → TT p)
    (hφ : ∀ i, algClosureTensorMap φT (y i) = algebraMap (Qp p) (TT p) b * y i) (c : Γ p → ℤ)
    (hc : ∀ g g' : Γ p, (∀ x ∈ E, g x = g' x) → c g = c g')
    (hord : ∀ i δ, ∃ y' : BdRPlus p, evT δ (y i) = ((tU p ^ c δ : (BdR p)ˣ) : BdR p) * dD p y')
    (hne : ∀ δ, ∃ i, evT δ (y i) ≠ 0) :
    ‖b‖ ^ Module.finrank ℚ_[p] E ≤ ‖((p : ℕ) : Qp p)‖ ^ (∑ s : E ≃ₐ[ℚ_[p]] E, c (lift E s)) := by
  have hp0 : 0 < ‖((p : ℕ) : Qp p)‖ := norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  by_cases hb0 : b = 0
  · rw [hb0, norm_zero, zero_pow Module.finrank_pos.ne']
    exact (zpow_pos hp0 _).le
  choose R hR using hne
  choose Y hY using hord
  set z := ∏ s : E ≃ₐ[ℚ_[p]] E, σQ (lift E s) (y (R (lift E s))) with hzd
  set bE : E := ⟨b, hb⟩
  set l := Algebra.norm ℚ_[p] bE
  have hl : l ≠ 0 := Algebra.norm_ne_zero_iff.2 (fun h => hb0 (congrArg Subtype.val h))
  have hN : algebraMap ℚ_[p] (Qp p) l = ∏ s : E ≃ₐ[ℚ_[p]] E, lift E s b := by
    have e := Algebra.norm_eq_prod_automorphisms ℚ_[p] bE
    have e' := congrArg (fun t : E => (t : Qp p)) e
    simp only [IntermediateField.coe_prod] at e'
    rw [IsScalarTower.algebraMap_apply ℚ_[p] E (Qp p)]
    refine e'.trans (Finset.prod_congr rfl fun s _ => (lift_res E s bE).symm)
  have hzφ : algClosureTensorMap φT z = algebraMap (Qp p) (TT p) (algebraMap ℚ_[p] (Qp p) l) * z := by
    rw [hzd, map_prod, hN, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [φ_σQ, hφ, σQ_alg]
  have hev : ∀ δ, evT δ z = ((tU p ^ (∑ s : E ≃ₐ[ℚ_[p]] E, c (δ * lift E s)) : (BdR p)ˣ) : BdR p) *
      dD p (∏ s : E ≃ₐ[ℚ_[p]] E, Y (R (lift E s)) (δ * lift E s)) := fun δ => by
    rw [hzd, map_prod, ← prod_rep]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [ev_σQ, hY]
  have hsum : ∀ δ : Γ p, ∑ s : E ≃ₐ[ℚ_[p]] E, c (δ * lift E s) = ∑ s : E ≃ₐ[ℚ_[p]] E, c (lift E s) := fun δ => by
    rw [← Fintype.sum_equiv (Equiv.mulLeft (δ.restrictNormal E)) (fun s => c (lift E (δ.restrictNormal E * s)))
      (fun s => c (lift E s)) (fun s => rfl)]
    refine Finset.sum_congr rfl fun s _ => hc _ _ fun x hx => ?_
    change δ (lift E s x) = lift E (δ.restrictNormal E * s) x
    have e1 := lift_res E s ⟨x, hx⟩
    have e2 := lift_res E (δ.restrictNormal E * s) ⟨x, hx⟩
    simp only at e1 e2
    rw [e1, e2, AlgEquiv.mul_apply, res_spec]
  have hz : z ≠ 0 := by
    intro h0
    have e := hev 1
    rw [h0, map_zero] at e
    have hne : (∏ s : E ≃ₐ[ℚ_[p]] E, Y (R (lift E s)) (1 * lift E s)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun s _ h => hR (lift E s) (by
        have := hY (R (lift E s)) (lift E s)
        rw [one_mul] at h
        rw [this, h, map_zero, mul_zero])
    exact hne (dD_injective (by rw [map_zero]; exact ((Units.mul_right_eq_zero _).1 e.symm)))
  have hC : OrdGe z (∑ s : E ≃ₐ[ℚ_[p]] E, c (lift E s)) := fun δ => ⟨_, (hev δ).trans (by rw [hsum])⟩
  have := fin_norm hz hl hzφ hC
  rw [hN, norm_prod] at this
  simp only [norm_gal, Finset.prod_const, Finset.card_univ] at this
  rwa [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]

end NonPolarizableAndCovers.FrobeniusEigenvectorNorm
