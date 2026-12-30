import Gln.Reciprocity.RegularWeight.AutomorphicForms.NonPolarizable.SatakeHeckeRoots
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.ScaledMultisetPolynomials
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace EmbeddingBlockActionMultiplicative
open ParabolicBlockLatticeData IntegerRingLatticeBasis LocallyIntegralElements LeviActionMatrixEntries IdempotentCoordinateMatrices UnipotentLatticeAction LatticeActionReduction PadicCoordinateMultiplication EmbeddingMatrixInverse EmbeddingMatrixRows ChangeOfBasisMatrixInverse EmbeddingBlockLatticeAction
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {b c : ℕ}
theorem cpt_val {n : ℕ} (γ : GLq F n) (τ : F →+* ℂ) (i j : Fin n) : (cpt γ τ).val i j = τ (γ.val i j) := rfl
theorem cpt_inv_val {n : ℕ} (γ : GLq F n) (τ : F →+* ℂ) (i j : Fin n) : ((cpt γ τ)⁻¹).val i j = τ ((γ⁻¹).val i j) := by
  rw [← cpt_val]; unfold cpt; rw [map_inv]
theorem Qm_mul_map_Am_eq_Dm_mul_Qm {S : Finset (Pl F)} {a : Pl F} {o : Pl F → Fin (b + c) → ℕ} {θ : Fin b → Fin c → F}
    {E : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℤ_[p]}
    (ι : Ql p ≃+* ℂ) (hθ : HasPrescribedNorms p a o (fun _ => 0) θ) (hp : UnitaryTraceFormula.ovP F p ⊆ S) (hE : E * E = E)
    (hc : ∀ α : F, E.map (fun x => (x : ℚ_[p])) * (mu F α).map (fun q => (q : ℚ_[p])) =
      (mu F α).map (fun q => (q : ℚ_[p])) * E.map (fun x => (x : ℚ_[p])))
    (hE4 : ∀ (τ : F →+* ℂ) (r : Fin (Module.finrank ℚ F)),
      ∑ s, tp ι τ (bZ F s) * algebraMap ℚ_[p] (Ql p) (E s r) = (if OvB ι a τ then 1 else 0) * tp ι τ (bZ F r))
    (γ : maximalLevel b S a (firstBlockOrders o) × maximalLevel c S a (oR o)) :
    EmbeddingIntertwiner θ * (IdempotentCutRep hθ hp hE hc γ).map (kap ι) = ConjugatePairActionMatrix ι a (cpt γ.1.1, cpt γ.2.1) * EmbeddingIntertwiner θ := by
  ext q s
  rw [Qm_mul_Am_entry ι hθ hp hE hc hE4, dm_mul_qm_apply]
  have hu : q.2 (θ q.1.1 q.1.2) ≠ 0 := (map_ne_zero _).2 (hθ _ _).1
  simp only [ConjugatePairActionMatrix, if_true]
  by_cases hB : OvB ι a q.2
  · simp only [if_pos hB, sub_self, zero_mul, one_mul, ite_self, add_zero, cpt_val, cpt_inv_val, al, map_mul, map_div₀]
    field_simp
  · simp only [if_neg hB, zero_mul, sub_zero, one_mul, zero_add]
    split_ifs with h
    · rw [h]; ring
    · ring
theorem Dm_map_one (ι : Ql p ≃+* ℂ) (a : Pl F) :
    ConjugatePairActionMatrix ι a (1 : ((F →+* ℂ) → GL (Fin b) ℂ) × ((F →+* ℂ) → GL (Fin c) ℂ)) = 1 := by
  ext ⟨⟨i, j⟩, τ⟩ ⟨⟨i', j'⟩, τ'⟩
  simp only [ConjugatePairActionMatrix, Prod.fst_one, Prod.snd_one, Pi.one_apply, inv_one, Units.val_one, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all
theorem Dm_eq_one_of_trivial_over (ι : Ql p ≃+* ℂ) (a : Pl F) (x : ((F →+* ℂ) → GL (Fin b) ℂ) × ((F →+* ℂ) → GL (Fin c) ℂ))
    (hx : ∀ τ, OvB ι a τ → x.1 τ = 1 ∧ x.2 τ = 1) : ConjugatePairActionMatrix ι a x = 1 := by
  rw [← Dm_map_one ι a]
  ext q q'
  simp only [ConjugatePairActionMatrix]
  split_ifs with h2 hB
  · rw [(hx q.2 hB).1, (hx q.2 hB).2]; rfl
  all_goals rfl
theorem Dm_map_mul (ι : Ql p ≃+* ℂ) (a : Pl F) (x y : ((F →+* ℂ) → GL (Fin b) ℂ) × ((F →+* ℂ) → GL (Fin c) ℂ)) :
    ConjugatePairActionMatrix ι a (x * y) = ConjugatePairActionMatrix ι a x * ConjugatePairActionMatrix ι a y := by
  ext q q'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single q.2]
  · simp only [ConjugatePairActionMatrix, if_true]
    by_cases h2 : q.2 = q'.2
    · simp only [if_pos h2]
      by_cases hB : OvB ι a q.2
      · simp only [if_pos hB, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, mul_inv_rev, Units.val_mul, Matrix.mul_apply,
          Fintype.sum_prod_type]
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        ring
      · simp only [if_neg hB]
        rw [Finset.sum_eq_single q'.1]
        · rw [if_pos rfl, mul_one]
        · intro w _ hw; rw [if_neg hw, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [if_neg h2, mul_zero, Finset.sum_const_zero]
  · intro τ _ hτ
    refine Finset.sum_eq_zero fun w _ => ?_
    simp only [ConjugatePairActionMatrix, if_neg (Ne.symm hτ), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
end EmbeddingBlockActionMultiplicative
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace BlockActionPolynomialEntries
open EmbeddingBlockLatticeAction
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {b c : ℕ}
abbrev EmbeddingBlockVariables (F : Fld) (b c : ℕ) : Type := ((F →+* ℂ) × Fin b × Fin b) ⊕ ((F →+* ℂ) × Fin c × Fin c)
def M1 (τ : F →+* ℂ) : Matrix (Fin b) (Fin b) (MvPolynomial (EmbeddingBlockVariables F b c) ℂ) := Matrix.of fun i j => X (Sum.inl (τ, i, j))
def M2 (τ : F →+* ℂ) : Matrix (Fin c) (Fin c) (MvPolynomial (EmbeddingBlockVariables F b c) ℂ) := Matrix.of fun i j => X (Sum.inr (τ, i, j))
def DeterminantProductPoly (F : Fld) [NumberField F] (b c : ℕ) : MvPolynomial (EmbeddingBlockVariables F b c) ℂ :=
  (∏ τ, (M1 (c := c) τ).det) * ∏ τ, (M2 (b := b) τ).det
def BlockFactorEntryPoly (ι : Ql p ≃+* ℂ) (a : Pl F) (q q' : (Fin b × Fin c) × (F →+* ℂ)) : MvPolynomial (EmbeddingBlockVariables F b c) ℂ :=
  if q.2 = q'.2 then (if OvB ι a q.2 then X (Sum.inl (q.2, q.1.1, q'.1.1)) * (M2 q.2).adjugate q'.1.2 q.1.2 *
    (∏ τ, (M1 (c := c) τ).det) * ∏ τ ∈ Finset.univ.erase q.2, (M2 (b := b) τ).det
    else if q.1 = q'.1 then DeterminantProductPoly F b c else 0) else 0
def pt (x : ((F →+* ℂ) → GL (Fin b) ℂ) × ((F →+* ℂ) → GL (Fin c) ℂ)) : EmbeddingBlockVariables F b c → ℂ :=
  Sum.elim (fun z => (x.1 z.1).val z.2.1 z.2.2) fun z => (x.2 z.1).val z.2.1 z.2.2
theorem ev_M1 (x : ((F →+* ℂ) → GL (Fin b) ℂ) × ((F →+* ℂ) → GL (Fin c) ℂ)) (τ : F →+* ℂ) :
    (eval (pt x)).mapMatrix (M1 (c := c) τ) = (x.1 τ).val := by
  ext i j; simp [M1, pt]
theorem ev_M2 (x : ((F →+* ℂ) → GL (Fin b) ℂ) × ((F →+* ℂ) → GL (Fin c) ℂ)) (τ : F →+* ℂ) :
    (eval (pt x)).mapMatrix (M2 (b := b) τ) = (x.2 τ).val := by
  ext i j; simp [M2, pt]
theorem eval_det_M1 (x : ((F →+* ℂ) → GL (Fin b) ℂ) × ((F →+* ℂ) → GL (Fin c) ℂ)) (τ : F →+* ℂ) :
    eval (pt x) (M1 (c := c) τ).det = (x.1 τ).val.det := by rw [RingHom.map_det, ev_M1]
theorem eval_det_M2 (x : ((F →+* ℂ) → GL (Fin b) ℂ) × ((F →+* ℂ) → GL (Fin c) ℂ)) (τ : F →+* ℂ) :
    eval (pt x) (M2 (b := b) τ).det = (x.2 τ).val.det := by rw [RingHom.map_det, ev_M2]
theorem ev_adj (x : ((F →+* ℂ) → GL (Fin b) ℂ) × ((F →+* ℂ) → GL (Fin c) ℂ)) (τ : F →+* ℂ) (i j : Fin c) :
    eval (pt x) ((M2 (b := b) τ).adjugate i j) = (x.2 τ).val.adjugate i j := by
  have := congrFun (congrFun (RingHom.map_adjugate (eval (pt x)) (M2 (b := b) τ)) i) j
  rw [ev_M2] at this
  exact this
theorem inv_det {n : ℕ} (g : GL (Fin n) ℂ) (i j : Fin n) : (g⁻¹).val i j * g.val.det = g.val.adjugate i j := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, mul_comm, ← mul_assoc,
    Ring.mul_inverse_cancel _ (Matrix.isUnits_det_units g), one_mul]
theorem Dm_mul_det_eq_eval_blockFactorEntryPoly (ι : Ql p ≃+* ℂ) (a : Pl F) (x : ((F →+* ℂ) → GL (Fin b) ℂ) × ((F →+* ℂ) → GL (Fin c) ℂ))
    (q q' : (Fin b × Fin c) × (F →+* ℂ)) :
    ConjugatePairActionMatrix ι a x q q' * ((∏ τ, (x.1 τ).val.det) * ∏ τ, (x.2 τ).val.det) = eval (pt x) (BlockFactorEntryPoly ι a q q') := by
  simp only [ConjugatePairActionMatrix, BlockFactorEntryPoly]
  split_ifs with h2 hB h1
  · simp only [map_mul, map_prod, eval_det_M1, eval_det_M2, ev_adj, eval_X]
    rw [show pt x (Sum.inl (q.2, q.1.1, q'.1.1)) = (x.1 q.2).val q.1.1 q'.1.1 from rfl,
      ← Finset.mul_prod_erase Finset.univ (fun τ => (x.2 τ).val.det) (Finset.mem_univ q.2), ← inv_det]
    ring
  · simp only [DeterminantProductPoly, map_mul, map_prod, eval_det_M1, eval_det_M2, one_mul]
  · simp
  · simp
end BlockActionPolynomialEntries
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace LatticeActionAlgebraic
open ParabolicBlockLatticeData IntegerRingLatticeBasis LocallyIntegralElements UnipotentLatticeAction PadicCoordinateMultiplication EmbeddingMatrixInverse EmbeddingMatrixRows ChangeOfBasisMatrixInverse EmbeddingBlockLatticeAction EmbeddingBlockActionMultiplicative BlockActionPolynomialEntries
theorem algebraMap_padicInt_mem_Ol {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) : algebraMap ℚ_[p] (Ql p) (x : ℚ_[p]) ∈ Ol p := by
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one,
    PadicAlgCl.norm_extends]
  exact PadicInt.norm_le_one x
def padicIntToIntegralClosure (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* Ol p :=
  ((algebraMap ℚ_[p] (Ql p)).comp PadicInt.Coe.ringHom).codRestrict (Ol p) fun x => algebraMap_padicInt_mem_Ol x
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {b c : ℕ}
theorem isAlgebraicLatticeProdAt_Am (ι : Ql p ≃+* ℂ) {S : Finset (Pl F)} {a : Pl F} {o : Pl F → Fin (b + c) → ℕ} {θ : Fin b → Fin c → F}
    {E : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℤ_[p]}
    (hθ : HasPrescribedNorms p a o (fun _ => 0) θ) (hp : UnitaryTraceFormula.ovP F p ⊆ S) (hE : E * E = E)
    (hc : ∀ α : F, E.map (fun x => (x : ℚ_[p])) * (mu F α).map (fun q => (q : ℚ_[p])) =
      (mu F α).map (fun q => (q : ℚ_[p])) * E.map (fun x => (x : ℚ_[p])))
    (hE4 : ∀ (τ : F →+* ℂ) (r : Fin (Module.finrank ℚ F)),
      ∑ s, tp ι τ (bZ F s) * algebraMap ℚ_[p] (Ql p) (E s r) = (if OvB ι a τ then 1 else 0) * tp ι τ (bZ F r)) :
    IsAlgebraicLatticeProdAt ι a ((padicIntToIntegralClosure p).mapMatrix.toMonoidHom.comp (IdempotentCutRep hθ hp hE hc)) := by
  obtain ⟨Pinv, h1, h2⟩ := exists_two_sided_inverse_pE F
  have hθ0 : ∀ i j, θ i j ≠ 0 := fun i j => (hθ i j).1
  have hqi := qi_mul_qm_eq_one hθ0 h1
  have hqm := qm_mul_qi_eq_one hθ0 h2
  let R : ((F →+* ℂ) → GL (Fin b) ℂ) × ((F →+* ℂ) → GL (Fin c) ℂ) →*
      Matrix (Fin (b * c * Module.finrank ℚ F)) (Fin (b * c * Module.finrank ℚ F)) ℂ :=
    { toFun := fun x => EmbeddingIntertwinerInv θ Pinv * ConjugatePairActionMatrix ι a x * EmbeddingIntertwiner θ
      map_one' := by
        show EmbeddingIntertwinerInv θ Pinv * ConjugatePairActionMatrix ι a 1 * EmbeddingIntertwiner θ = 1
        rw [Dm_map_one, Matrix.mul_one, hqi]
      map_mul' := fun x y => by
        show EmbeddingIntertwinerInv θ Pinv * ConjugatePairActionMatrix ι a (x * y) * EmbeddingIntertwiner θ = (EmbeddingIntertwinerInv θ Pinv * ConjugatePairActionMatrix ι a x * EmbeddingIntertwiner θ) * (EmbeddingIntertwinerInv θ Pinv * ConjugatePairActionMatrix ι a y * EmbeddingIntertwiner θ)
        rw [Dm_map_mul]
        calc EmbeddingIntertwinerInv θ Pinv * (ConjugatePairActionMatrix ι a x * ConjugatePairActionMatrix ι a y) * EmbeddingIntertwiner θ = EmbeddingIntertwinerInv θ Pinv * ConjugatePairActionMatrix ι a x * (EmbeddingIntertwiner θ * EmbeddingIntertwinerInv θ Pinv) * ConjugatePairActionMatrix ι a y * EmbeddingIntertwiner θ := by
              rw [hqm]; simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc] }
  refine ⟨R, 1, fun i j => ∑ q, ∑ q', C (EmbeddingIntertwinerInv θ Pinv i q) * BlockFactorEntryPoly ι a q q' * C (EmbeddingIntertwiner θ q' j), ?_, ?_, ?_⟩
  · intro x i j
    have hpt : (Sum.elim (fun z => (x.1 z.1).val z.2.1 z.2.2) fun z => (x.2 z.1).val z.2.1 z.2.2 : EmbeddingBlockVariables F b c → ℂ) = pt x := rfl
    rw [hpt, pow_one]
    simp only [R, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mul_apply, Finset.sum_mul, map_sum, map_mul, eval_C]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun q' _ => ?_
    rw [← Dm_mul_det_eq_eval_blockFactorEntryPoly]; ring
  · intro x hx
    show EmbeddingIntertwinerInv θ Pinv * ConjugatePairActionMatrix ι a x * EmbeddingIntertwiner θ = 1
    rw [Dm_eq_one_of_trivial_over ι a x hx, Matrix.mul_one, hqi]
  · intro γ
    have e1 : (((padicIntToIntegralClosure p).mapMatrix.toMonoidHom.comp (IdempotentCutRep hθ hp hE hc)) γ).map (fun o => ι (o : Ql p)) =
        (IdempotentCutRep hθ hp hE hc γ).map (kap ι) := by ext i j; rfl
    rw [e1]
    show _ = EmbeddingIntertwinerInv θ Pinv * ConjugatePairActionMatrix ι a (cpt γ.1.1, cpt γ.2.1) * EmbeddingIntertwiner θ
    rw [Matrix.mul_assoc, ← Qm_mul_map_Am_eq_Dm_mul_Qm ι hθ hp hE hc hE4 γ, ← Matrix.mul_assoc, hqi, Matrix.one_mul]
end LatticeActionAlgebraic
theorem crC_of_idempotent_thEx_latticeBasis : IntegerRingLatticeBasis.ConjugatePairIdempotentExists → IntegerRingLatticeBasis.ThEx → IntegerRingLatticeBasis.IntermediateLatticeBasisImage → ParabolicBlockLatticeData.CrC := by
  intro hI hT hL F _ _ p _ ι S a hS hp ha b c o hb hc
  have hca : cP a ≠ a := (hS a (hp ha)).1
  obtain ⟨E, hE1, hE2, hE3, hE4⟩ := hI F p ι a ha hca
  obtain ⟨θ₀, hθ₀, ht⟩ := hT F p a b c o ha hca
  refine ⟨b * c * Module.finrank ℚ F, UnipotentLatticeAction.IdempotentCutRep hθ₀ hp hE1 hE2,
    ⟨_, LatticeActionAlgebraic.isAlgebraicLatticeProdAt_Am ι hθ₀ hp hE1 hE2 hE4, fun x i j => rfl⟩, fun k m₀ m hk hD => ?_⟩
  obtain ⟨t, htm⟩ := ht m hD.2.1 hD.2.2.1
  have ht0 : t ≠ 0 := left_ne_zero_of_mul (htm ⟨0, hb⟩ ⟨0, hc⟩).1
  exact ⟨IntegerRingLatticeBasis.ccW p k (fun i j => t * θ₀ i j),
    fun X X' hX hX' => PadicCoordinateMultiplication.cc_add htm hD.2.1 hD.2.2.1 hX hX',
    fun x h1 h2 U hU => PadicCoordinateMultiplication.cc_equiv hθ₀ hp hE1 hE2 hE3 hD ht0 htm x h1 h2 U hU,
    fun L s hs h1 h2 => hL F p a b c k o m _ ha hk htm hD.2.1 hD.2.2.1 L s hs h1 h2⟩
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace ParabolicLevelSubgroup
open ParabolicBlockLatticeData ParahoricLevelMembership LeviProjectionSurjective
variable {F : Fld} [NumberField F] [IsCMField F] {b c : ℕ} {S : Finset (Pl F)} {m : Pl F → ℕ} {a : Pl F}
  {o : Pl F → Fin (b + c) → ℕ} {σ : Finset ℕ}

theorem cne (i : Fin b) (j : Fin c) : Fin.castAdd c i ≠ Fin.natAdd b j := fun h => by
  have h1 := congrArg Fin.val h
  have h2 := i.isLt
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
  omega

theorem inv_map (w : Pl F) {n : ℕ} (x : GLq F n) : (x⁻¹).val.map (phi w) = ((localComponentGL w (rationalToAdelicGL₅ F n x))⁻¹).val := by
  rw [cmp_inv]; rfl

theorem intM_of_mem_Km {w : Pl F} {n k : ℕ} {g : GL (Fin n) (Fv F w)} (h : g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n k) :
    SymplecticTransfer.IsIntegralMatrix₃ w g.val ∧ SymplecticTransfer.IsIntegralMatrix₃ w (g⁻¹).val := by
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at h
  exact SymplecticTransfer.mem_integralGLSubgroup.1 (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _ h)

theorem lp_tr (p : ℕ) (hp : UnitaryTraceFormula.ovP F p ⊆ S) (γ : GLq F (b + c)) (hγ : γ ∈ FaceGroup b c S m a o σ) (x₂ : GLq F c)
    (hx : x₂.val = fun i j => γ.val (Fin.natAdd b i) (Fin.natAdd b j)) :
    UpperRightBlockLevel p a o m (AutomorphicCohomology.BlockMatrixDecomposition.tr γ.val * (x₂⁻¹).val) := by
  have ex : x₂ = (pi0 b c S m a o σ ⟨γ, hγ⟩).2.1 := Units.ext hx
  have hy : x₂ ∈ lev c S m a (oR o) := by rw [ex]; exact (mem2 _).1
  rw [lp_iff]
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have hG := (ParahoricLevelNormality.mem_lev.1 hγ.1).1 w (hp hw)
    have hY := intM_of_mem_Km ((ParahoricLevelNormality.mem_lev.1 hy).1 w (hp hw))
    rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at hG
    rw [Matrix.map_mul, inv_map]
    refine norm_mul_entry_le_of_intM_right (pow_nonneg (SymplecticTransfer.inv_residueCard_pos₂ w).le _) _ _ (fun i j => ?_) hY.2
    have := hG.1 (Fin.castAdd c i) (Fin.natAdd b j)
    rw [Matrix.sub_apply, Matrix.one_apply_ne (cne i j), sub_zero] at this
    exact this
  · have hG := (mem_par_iff_isParahoricByNorm _ _).1 ((ParahoricLevelNormality.mem_lev.1 hγ.1).2 w hw)
    have hY := inv_mem ((ParahoricLevelNormality.mem_lev.1 hy).2 w hw)
    rw [Matrix.map_mul, inv_map]
    exact (lo_mulR (firstBlockOrders o w) (oR o w) _ _ (fun i j => (hG.1 _ _).1) (fun i j hl => hG.2 _ _ hl) hY).2

theorem cP_mem_ovP {p : ℕ} {w : Pl F} (h : w ∈ UnitaryTraceFormula.ovP F p) : cP w ∈ UnitaryTraceFormula.ovP F p := (UnitarySimilitudeShimura.E.nat_mem_cPl w p).2 h

theorem lp_mul (p : ℕ) (hp : UnitaryTraceFormula.ovP F p ⊆ S) (ha : a ∈ UnitaryTraceFormula.ovP F p) (x₁ : GLq F b) (hx₁ : x₁ ∈ lev b S m a (firstBlockOrders o))
    (x₂ : GLq F c) (hx₂ : x₂ ∈ lev c S m a (oR o)) (U : Matrix (Fin b) (Fin c) F) (hU : UpperRightBlockLevel p a o m U) :
    UpperRightBlockLevel p a o m (x₁.val * U * (x₂⁻¹).val) := by
  rw [lp_iff] at *
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · have h1 := intM_of_mem_Km ((ParahoricLevelNormality.mem_lev.1 hx₁).1 w (hp hw))
    have h2 := intM_of_mem_Km ((ParahoricLevelNormality.mem_lev.1 hx₂).1 w (hp hw))
    rw [Matrix.map_mul, Matrix.map_mul, inv_map]
    have hr : (0 : ℝ) ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w := pow_nonneg (SymplecticTransfer.inv_residueCard_pos₂ w).le _
    exact norm_mul_entry_le_of_intM_right hr _ _ (norm_mul_entry_le_of_intM_left hr (localComponentGL w (rationalToAdelicGL₅ F b x₁)).val _ h1.1 (hU.1 w hw)) h2.2
  · have hov : w ∈ UnitaryTraceFormula.ovP F p := by rcases hw with rfl | rfl; exacts [ha, cP_mem_ovP ha]
    have hUi : SymplecticTransfer.IsIntegralMatrix₃ w (U.map (phi w)) := fun i j =>
      (hU.1 w hov i j).trans (pow_le_one₀ (SymplecticTransfer.inv_residueCard_pos₂ w).le (SymplecticTransfer.inv_residueCard_lt_one₂ w).le)
    have h1 := (ParahoricLevelNormality.mem_lev.1 hx₁).2 w hw
    have h2 := inv_mem ((ParahoricLevelNormality.mem_lev.1 hx₂).2 w hw)
    rw [Matrix.map_mul, Matrix.map_mul, inv_map]
    have hL := lo_mulL (firstBlockOrders o w) (oR o w) (localComponentGL w (rationalToAdelicGL₅ F b x₁)) _ h1 hUi (hU.2 w hw)
    exact (lo_mulR (firstBlockOrders o w) (oR o w) _ _ hL.1 hL.2 h2).2

end ParabolicLevelSubgroup
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace ParabolicDensity
open ParabolicBlockLatticeData ParahoricLevelMembership
variable {F : Fld} [NumberField F] [IsCMField F] {b c : ℕ} {S : Finset (Pl F)} {m : Pl F → ℕ} {a : Pl F}
  {o : Pl F → Fin (b + c) → ℕ} {σ : Finset ℕ}

def levelRaisedAtConjPair (m : Pl F → ℕ) (a : Pl F) : Pl F → ℕ := fun w => if w = a ∨ w = cP a then max (m w) 1 else m w

theorem mUp_ge (w : Pl F) : m w ≤ levelRaisedAtConjPair m a w := by
  unfold levelRaisedAtConjPair; split_ifs <;> omega

theorem mUp_one {w : Pl F} (hw : w = a ∨ w = cP a) : 1 ≤ levelRaisedAtConjPair m a w := by
  unfold levelRaisedAtConjPair; rw [if_pos hw]; omega

theorem congQ_levelRaisedAtConjPair_le_GF (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (haS : a ∈ S) :
    WeightedShifting.faceCongruenceSubgroup b c S (levelRaisedAtConjPair m a) σ ≤ FaceGroup b c S m a o σ := by
  intro g hg
  refine ⟨⟨ParahoricLevelNormality.cong_anti mUp_ge hg.1, Subgroup.mem_iInf.2 fun w => Subgroup.mem_iInf.2 fun hw =>
    Subgroup.mem_comap.2 ?_⟩, hg.2⟩
  have hwS : w ∈ S := by rcases hw with rfl | rfl; exacts [haS, (hS _ haS).2]
  have h2 : localComponentGL w (rationalToAdelicGL₅ F (b + c) g) ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin (b + c)) (levelRaisedAtConjPair m a w) :=
    SymplecticTransfer.mem_principalCongruenceSubgroupGL.2 ((WeightedShifting.BlockProjectionSurjective.mem_congruenceSubgroup_iff₄ g).1 hg.1 w hwS)
  exact par_of_cong (o w) (SymplecticTransfer.principalCongruenceSubgroupGL_anti (mUp_one hw) h2)

theorem dense' : DenseW := by
  intro F _ _ p _ ι S a hS hp ha b c o m σ pj ιP π hb hc hpj hι hπ g x hx
  have hle := congQ_levelRaisedAtConjPair_le_GF (b := b) (c := c) (m := m) (o := o) (σ := σ) hS (hp ha)
  obtain ⟨γ', hγ', hK⟩ := WeightedShifting.UnipotentDensity.dense_holds F p b c S (levelRaisedAtConjPair m a) σ pj (ιP.comp (Subgroup.inclusion hle))
    (WeightedShifting.BlockProjectionSurjective.piB b c S (levelRaisedAtConjPair m a) σ) hb hc hp hpj (fun γ => hι _) (WeightedShifting.BlockProjectionSurjective.leviProjection_isBlock b c S (levelRaisedAtConjPair m a) σ) g x hx
  refine ⟨Subgroup.inclusion hle γ', ?_, hK⟩
  rw [MonoidHom.mem_ker] at hγ' ⊢
  have h1 := congrArg (fun z => z.1.1.val) hγ'
  have h2 := congrArg (fun z => z.2.1.val) hγ'
  refine Prod.ext (Subtype.ext (Units.ext ?_)) (Subtype.ext (Units.ext ?_))
  · rw [(hπ _).1]; exact h1
  · rw [(hπ _).2]; exact h2

end ParabolicDensity
end NonPolarizableAndCovers.J
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers.J
namespace ParabolicBlockLatticeData

theorem faceGroupLeviProjection_holds : FaceGroupLeviProjection := by
  intro F _ _ p _ ι S a hS hp ha b c o m σ hb hc
  exact ⟨⟨LeviProjectionSurjective.piW b c S m a o σ, LeviProjectionSurjective.isDiagonalBlockPair_piW, LeviProjectionSurjective.piW_surjective⟩,
    fun γ hγ x₂ hx => ParabolicLevelSubgroup.lp_tr p hp γ hγ x₂ hx,
    fun x₁ hx₁ x₂ hx₂ U hU => ParabolicLevelSubgroup.lp_mul p hp ha x₁ hx₁ x₂ hx₂ U hU⟩

theorem denseW_holds : DenseW := ParabolicDensity.dense'

end ParabolicBlockLatticeData
end NonPolarizableAndCovers.J
end
end
