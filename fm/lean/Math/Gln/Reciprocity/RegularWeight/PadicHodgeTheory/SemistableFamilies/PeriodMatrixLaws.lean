import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.PeriodMatrixInvariants
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilGroupDegrees
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.SemistableImpliesDeRham
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilDeligneStructure
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.UnramifiedWeilDeligne
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodRingInjectivity
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Integrality
section

namespace SemistableCompatibility.A

theorem exponentialLaws_holds (p : ℕ) [Fact p.Prime] : T.NilpotentExpLaws p := _root_.SemistableCompatibility.nilpotentExp_laws p
theorem logCocycleLaws_holds (p : ℕ) [Fact p.Prime] : T.LogCocycleLaws p := _root_.SemistableCompatibility.logCocycleLaws_holds₂ p
theorem ivP (p : ℕ) [Fact p.Prime] : T.PeriodInvariants₂ p := _root_.SemistableCompatibility.ivP (exponentialLaws_holds p) (logCocycleLaws_holds p)
theorem sqP (p : ℕ) [Fact p.Prime] : T.SqP p := _root_.SemistableCompatibility.sqP (ivP p)
theorem opsP (p : ℕ) [Fact p.Prime] : T.PeriodFormalOperations p := _root_.SemistableCompatibility.opsP (ivP p) (logCocycleLaws_holds p)
theorem weilDeligneLaws_holds (p : ℕ) [Fact p.Prime] : T.WeilDeligneLaws p where
  ex := _root_.SemistableCompatibility.wd_ex p _root_.SemistableCompatibility.jordan_rkLe_iff_and_rank_map_pow_eq_rkJ
  uq := _root_.SemistableCompatibility.weilDeligne_unique_up_to_conjugacy
  conj := _root_.SemistableCompatibility.wd_conj
  str := _root_.SemistableCompatibility.wd_str
  sst := _root_.SemistableCompatibility.weilDeligne_semistable
  tens := _root_.SemistableCompatibility.wd_tens
  sum := _root_.SemistableCompatibility.wd_sum
  dual := _root_.SemistableCompatibility.wd_dual
  jordanForm := _root_.SemistableCompatibility.jordan_rkLe_iff_and_rank_map_pow_eq_rkJ
theorem lawN (p : ℕ) [Fact p.Prime] : T.SemistableRepLaws p where
  dR := (_root_.SemistableCompatibility.adLaws (exponentialLaws_holds p) (logCocycleLaws_holds p) (ivP p) (sqP p) (opsP p)).2.1
  cris := _root_.SemistableCompatibility.law_cris p
  tens := _root_.SemistableCompatibility.law_tens p
  dual := _root_.SemistableCompatibility.law_dual p
  sum := _root_.SemistableCompatibility.law_sum p
theorem sStMax (p : ℕ) [Fact p.Prime] : T.SStMax p :=
  (_root_.SemistableCompatibility.adLaws (exponentialLaws_holds p) (logCocycleLaws_holds p) (ivP p) (sqP p) (opsP p)).1
theorem realN1 (p : ℕ) [Fact p.Prime] : T.RealN1 p :=
  (_root_.SemistableCompatibility.adLaws (exponentialLaws_holds p) (logCocycleLaws_holds p) (ivP p) (sqP p) (opsP p)).2.2.1
theorem intP1 (p : ℕ) [Fact p.Prime] : T.IntP1 p :=
  (_root_.SemistableCompatibility.adLaws (exponentialLaws_holds p) (logCocycleLaws_holds p) (ivP p) (sqP p) (opsP p)).2.2.2

end SemistableCompatibility.A

end
section

open Polynomial
open scoped TensorProduct Matrix

namespace SemistableCompatibility.WeilDeligneBasisForm
open PadicHodge PadicHodge.W BreuilKisin SemistableCompatibility.AdmissibleOfSemistable
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem bstToPoly_map {A : Type} [CommRing A] [Algebra ℤ_[p] A] (y : Bst p) :
    bstToPoly A y = y.map (βT (p := p) A).toRingHom := by
  induction y using Polynomial.induction_on with
  | C a => simp [bstToPoly_C]
  | add a b h h' => simp only [map_add, Polynomial.map_add, h, h']
  | monomial k a h => simp [bstToPoly_C, bstToPoly_X]

theorem bstToPoly_der {A : Type} [CommRing A] [Algebra ℤ_[p] A] (y : Bst p) :
    bstToPoly A (derivative y) = derivative (bstToPoly A y) := by
  rw [bstToPoly_map, bstToPoly_map, derivative_map]

theorem betaXst_NS_eq_neg_derivative {A : Type} [CommRing A] [Algebra ℤ_[p] A] (y : Bst p) :
    bstToPoly A (BstMonodromy y) = -derivative (bstToPoly A y) := by
  simp [BstMonodromy, bstToPoly_der]

set_option maxHeartbeats 1000000 in
theorem weilDeligne_basis_form {n : ℕ} (E : PadicCoeffField p) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) (OE E)) [FiniteDimensional ℚ_[p] E]
    {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)} {J₀ : Matrix (Fin n) (Fin n) ℤ}
    (hw : IsWeilDeligneRepOf H (toL ρ) r (J₀.map (Int.castRingHom _))) :
    ∃ (E' : PadicCoeffField p) (h : E ≤ E') (H' : Subgroup (Γ p)) (W : GL (Fin n) (BmaxInvertT p (OE E'))[X]),
      FiniteDimensional ℚ_[p] E' ∧ IsOpen (H' : Set (Γ p)) ∧ H' ≤ H ∧
      (∀ g ∈ H', (ρ g).val.map ((C.comp (bT p _)).comp ((rB p _).comp ((aR p _).comp
        (inc h).toRingHom))) * W.val.map (galoisPolyHom _ g) = W.val) ∧
      W.val.map (fun f => derivative f) = -(W.val * J₀.map (Int.castRingHom _)) := by
  obtain ⟨-, H', W, hO, hle, hW, hN, -⟩ := hw
  obtain ⟨E', le, fd, y, hy⟩ := eQ_fin (ι := Bool × Fin n × Fin n)
    (fun i => if i.1 then W.val i.2.1 i.2.2 else W⁻¹.val i.2.1 i.2.2) E
  obtain ⟨j, hj⟩ := exists_extend_integers_of_isUnit_p E' ((bT p _).comp ((rB p _).comp (aR p (OE E'))))
    (by simpa using isUnit_p_bmaxPlusWithCoefficients.map (bT p (OE E')))
  have j1 : ∀ a, j (algebraMap ℤ_[p] E' a) = algebraMap ℤ_[p] (BmaxInvertT p (OE E')) a := fun a =>
    (hj (algebraMap _ _ a)).trans (congrArg (fun z => bT p _ (rB p _ z)) (aR_alg a))
  let ja : E' →ₐ[ℤ_[p]] (BmaxInvertT p (OE E'))[X] := ⟨C.comp j, fun a => by
    rw [Polynomial.algebraMap_apply]; exact congrArg C (j1 a)⟩
  have jσ : ∀ g a, σT _ g (j a) = j a := fun g a => by
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
        (norm_p_lt (p := p))).const_mul ‖(a : Qp p)‖).eventually (ge_mem_nhds (by simp : _ < (1 : ℝ))) |>.exists
    have e := hj ⟨a * p ^ n, mul_mem a.2 (pow_mem (natCast_mem _ _) _), by rwa [norm_mul, norm_pow, npQ]⟩
    have e' := congrArg (σT _ g) e
    simp only [RingHom.comp_apply] at e e'
    rw [σT_b, σ_a, ← e, show (⟨_, _⟩ : E') = a * p ^ n from Subtype.ext (by simp)] at e'
    simp only [map_mul, map_pow, map_natCast] at e'
    exact (IsUnit.pow n (by simpa using isUnit_p_bmaxPlusWithCoefficients.map (bT p (OE E')))).mul_right_cancel e'
  obtain ⟨F, hF, hFa⟩ : ∃ F : E' ⊗[ℤ_[p]] Bst p →+* (BmaxInvertT p (OE E'))[X], (∀ a b, F (a ⊗ₜ b) = C (j a) * bstToPoly _ b) ∧
      ∀ a, F (algebraMap ℤ_[p] _ a) = algebraMap ℤ_[p] _ a :=
    ⟨(Algebra.TensorProduct.productMap ja (bstToPoly _)).toRingHom, fun _ _ => rfl,
      (Algebra.TensorProduct.productMap ja (bstToPoly _)).commutes⟩
  let U : Matrix (Fin n) (Fin n) _ := fun a b => y (true, a, b)
  let V : Matrix (Fin n) (Fin n) _ := fun a b => y (false, a, b)
  have hU : U.map (eQ E') = W.val := by ext a b; exact hy (true, a, b)
  have hV : V.map (eQ E') = W⁻¹.val := by ext a b; exact hy (false, a, b)
  clear_value U V
  have inj := Matrix.map_injective (m := Fin n) (n := Fin n) (eQ_inj (B := Bst p) E')
  have UV : U * V = 1 := inj (by simp [Matrix.map_mul, hU, hV])
  have h1 : U.map F * V.map F = 1 := by rw [← Matrix.map_mul, UV]; simp
  refine ⟨E', le, H', ⟨_, _, h1, mul_eq_one_comm.1 h1⟩, fd, hO, hle, fun g hg => ?_, ?_⟩
  · let s := Algebra.TensorProduct.map (AlgHom.id ℤ_[p] E') (σS g)
    have s1 : ∀ x, eQ E' (s x) = algClosureTensorMap (σS g) (eQ E' x) := fun x => by
      induction x with
      | zero => simp
      | tmul a b => rfl
      | add a b h h' => simp only [map_add, h, h']
    have s2 : ∀ x, F (s x) = galoisPolyHom _ g (F x) := fun x => by
      induction x with
      | zero => simp
      | tmul a b => simp [s, hF, galoisPolyHom_C, jσ, bstToPoly_σ]
      | add a b h h' => rw [map_add, F.map_add, F.map_add, map_add, h, h']
    have : (ρ g).val.map (fun a => (⟨a, le a.2.1⟩ : E') ⊗ₜ[ℤ_[p]] (1 : Bst p)) * U.map s = U := inj (by
      simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, s1]
      rw [hU, ← hW g hg, act, ← hU]; congr 1)
    have := congrArg (·.map F) this
    simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, s2, hF, map_one, mul_one] at this
    refine Eq.trans ?_ this
    congr 2
    exact funext fun a => congrArg C (hj (inc le a)).symm
  · let L : E' ⊗[ℤ_[p]] Bst p →ₗ[ℤ_[p]] E' ⊗[ℤ_[p]] Bst p := LinearMap.lTensor E' BstMonodromy
    have s3 : ∀ x, eQ E' (L x) = BstMonodromy.baseChange (Qp p) (eQ E' x) := fun x => by
      induction x with
      | zero => simp
      | tmul a b => simp [L, eQ]
      | add a b h h' => simp only [map_add, h, h']
    have s4 : ∀ x, F (L x) = -derivative (F x) := fun x => by
      induction x with
      | zero => simp
      | tmul a b => simp [L, hF, betaXst_NS_eq_neg_derivative]
      | add a b h h' => simp only [map_add, F.map_add, h, h', derivative_add, neg_add]
    obtain ⟨J₀p, hJp⟩ : ∃ J₀p : Matrix (Fin n) (Fin n) ℤ_[p], J₀p = J₀.map (Int.castRingHom _) := ⟨_, rfl⟩
    have eJ1 : (J₀p.map (algebraMap ℤ_[p] (E' ⊗[ℤ_[p]] Bst p))).map (eQ E') =
        J₀p.map (algebraMap ℤ_[p] (Qp p ⊗[ℤ_[p]] Bst p)) := by
      ext a b; simp only [Matrix.map_apply]; exact (eQ E').commutes _
    have eJ2 : (J₀.map (Int.castRingHom (Qp p))).map (algebraMap (Qp p) (Qp p ⊗[ℤ_[p]] Bst p)) =
        J₀p.map (algebraMap ℤ_[p] (Qp p ⊗[ℤ_[p]] Bst p)) := by ext; simp [hJp]
    have eF : (J₀p.map (algebraMap ℤ_[p] (E' ⊗[ℤ_[p]] Bst p))).map F =
        J₀.map (Int.castRingHom (BmaxInvertT p (OE E'))[X]) := by ext; simp [hJp, hFa]
    have eL : U.map L = U * J₀p.map (algebraMap ℤ_[p] _) := inj (show (U.map L).map (eQ E') =
        (U * J₀p.map (algebraMap ℤ_[p] _)).map (eQ E') from by
      calc (U.map L).map (eQ E') = (U.map (eQ E')).map (BstMonodromy.baseChange (Qp p)) := by
            ext a b; exact s3 _
        _ = W.val * J₀p.map (algebraMap ℤ_[p] _) := by rw [hU, hN, eJ2]
        _ = (U.map (eQ E')) * (J₀p.map (algebraMap ℤ_[p] _)).map (eQ E') := by rw [hU, eJ1]
        _ = _ := (Matrix.map_mul (f := (eQ E').toRingHom)).symm)
    have e : (U.map L).map F = (U * J₀p.map (algebraMap ℤ_[p] _)).map F := by rw [eL]
    have e2 : (U.map L).map F = (U.map F).map (fun f => -derivative f) :=
      Matrix.ext fun a b => s4 _
    have e3 : (U * J₀p.map (algebraMap ℤ_[p] (E' ⊗[ℤ_[p]] Bst p))).map F =
        (U.map F * J₀.map (Int.castRingHom _) : Matrix (Fin n) (Fin n) (BmaxInvertT p (OE E'))[X]) := by
      rw [← eF]; simp only [Matrix.map_mul]
    rw [e2, e3] at e
    refine Matrix.ext fun a b => ?_
    have := congrArg (fun M => M a b) e
    simp only [Matrix.map_apply] at this
    simp only [Matrix.map_apply, Matrix.neg_apply, Units.val_mk]
    rw [← this, neg_neg]

end
end SemistableCompatibility.WeilDeligneBasisForm
end
section

open Polynomial
open scoped TensorProduct Matrix

namespace SemistableCompatibility.PeriodMatrixLaws
open PadicHodge PadicHodge.W BreuilKisin SemistableCompatibility.AdmissibleOfSemistable
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E E' : PadicCoeffField p} (h : E ≤ E')

def extendToLocalizedPeriods : BmaxPlusWithCoefficients p (OE E) →+* BmaxInvertT p (OE E') := (bT p (OE E')).comp (mx (inc h)).B
def extendToLocalizedPolynomials : SemistablePeriodRing₂ p (OE E) →+* (BmaxInvertT p (OE E'))[X] := mapRingHom (extendToLocalizedPeriods h)

theorem extendToLocalizedPeriods_injective [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] : Function.Injective (extendToLocalizedPeriods h) :=
  (bT_injective (integers_isCoefficientRing E')).comp (SemistableCompatibility.PeriodRingInclusion.periodRing_inclusion_injective h)

theorem extendToLocalizedPolynomials_injective [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] : Function.Injective (extendToLocalizedPolynomials h) :=
  Polynomial.map_injective _ (extendToLocalizedPeriods_injective h)

theorem extendToLocalizedPolynomials_C (y : BmaxPlusWithCoefficients p (OE E)) : extendToLocalizedPolynomials h (C y) = C (extendToLocalizedPeriods h y) := map_C _

theorem extendToLocalizedPolynomials_t : extendToLocalizedPolynomials h (tSp p _) = C (bT p _ (tB p _)) := by
  rw [extendToLocalizedPolynomials_C, extendToLocalizedPeriods, RingHom.comp_apply, coeffMap_period_t]

theorem extendToLocalizedPolynomials_coeff (a : OE E) : extendToLocalizedPolynomials h (coeffToPolynomialPeriods p _ a) = C (bT p _ (rB p _ (aR p _ (inc h a)))) := by
  rw [coeffToPolynomialPeriods, RingHom.comp_apply, extendToLocalizedPolynomials_C, extendToLocalizedPeriods, RingHom.comp_apply, aB, RingHom.comp_apply, Mor.morphism_map_toBmax, Mor.morphism_map_coeff]
  rfl

theorem extendToLocalizedPolynomials_galoisAction (hC : T.LogCocycleLaws p) (g : Γ p) (f : SemistablePeriodRing₂ p (OE E)) : extendToLocalizedPolynomials h (galoisActionPolynomial _ g f) = galoisPolyHom _ g (extendToLocalizedPolynomials h f) := by
  refine RingHom.congr_fun (Polynomial.ringHom_ext' (f := (extendToLocalizedPolynomials h).comp (galoisActionPolynomial _ g))
    (g := (galoisPolyHom _ g).toRingHom.comp (extendToLocalizedPolynomials h)) (RingHom.ext fun b => ?_) ?_) f
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [galoisActionPolynomial, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, extendToLocalizedPolynomials_C, extendToLocalizedPolynomials_C, galoisPolyHom_C, extendToLocalizedPeriods, RingHom.comp_apply,
      RingHom.comp_apply, σT_b, coeffMap_galois_comm]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [galoisActionPolynomial, coe_eval₂RingHom, eval₂_X, map_add, extendToLocalizedPolynomials_C, extendToLocalizedPolynomials, coe_mapRingHom, Polynomial.map_X, galoisPolyHom_X, extendToLocalizedPeriods,
      RingHom.comp_apply, hC.map _ _ (inc h) g]

end
end SemistableCompatibility.PeriodMatrixLaws
end
section

open Polynomial
open scoped TensorProduct Matrix

namespace SemistableCompatibility.PeriodMatrixDerivative
open PadicHodge PadicHodge.W BreuilKisin SemistableCompatibility.AdmissibleOfSemistable SemistableCompatibility.PeriodMatrixLaws
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E E' : PadicCoeffField p} (h : E ≤ E') {n : ℕ}

theorem σ_mul (g : Γ p) (A B : Matrix (Fin n) (Fin n) (BmaxInvertT p (OE E'))[X]) :
    (A * B).map (galoisPolyHom _ g) = A.map (galoisPolyHom _ g) * B.map (galoisPolyHom _ g) :=
  Matrix.map_mul (f := (galoisPolyHom (OE E') g).toRingHom)

theorem inv_M (hC : T.LogCocycleLaws p) {H' : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) (OE E)}
    {P : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E))}
    (hP : ∀ g ∈ H', (ρ g).val.map (coeffToPolynomialPeriods p _) * P.map (galoisActionPolynomial _ g) = P) {W : GL (Fin n) (BmaxInvertT p (OE E'))[X]}
    (hW : ∀ g ∈ H', (ρ g).val.map ((C.comp (bT p _)).comp ((rB p _).comp ((aR p _).comp
        (inc h).toRingHom))) * W.val.map (galoisPolyHom _ g) = W.val) (g : Γ p) (hg : g ∈ H') :
    (W⁻¹.val * P.map (extendToLocalizedPolynomials h)).map (galoisPolyHom _ g) = W⁻¹.val * P.map (extendToLocalizedPolynomials h) := by
  set ρ' := (ρ g).val.map ((C.comp (bT p _)).comp ((rB p _).comp ((aR p _).comp (inc h).toRingHom)))
  have hPκ : ρ' * (P.map (extendToLocalizedPolynomials h)).map (galoisPolyHom _ g) = P.map (extendToLocalizedPolynomials h) := by
    have e := congrArg (·.map (extendToLocalizedPolynomials h)) (hP g hg)
    simp only [Matrix.map_mul] at e
    refine Eq.trans ?_ e
    congr 1
    · exact Matrix.ext fun a b => (extendToLocalizedPolynomials_coeff h _).symm
    · exact Matrix.ext fun a b => (extendToLocalizedPolynomials_galoisAction h hC g _).symm
  have WM : W.val * (W⁻¹.val * P.map (extendToLocalizedPolynomials h)) = P.map (extendToLocalizedPolynomials h) := by
    rw [← Matrix.mul_assoc, W.mul_inv, Matrix.one_mul]
  have e1 : W.val * (W⁻¹.val * P.map (extendToLocalizedPolynomials h)).map (galoisPolyHom _ g) = W.val * (W⁻¹.val * P.map (extendToLocalizedPolynomials h)) := by
    calc W.val * (W⁻¹.val * P.map (extendToLocalizedPolynomials h)).map (galoisPolyHom _ g)
        = ρ' * (W.val.map (galoisPolyHom _ g) * (W⁻¹.val * P.map (extendToLocalizedPolynomials h)).map (galoisPolyHom _ g)) := by
          rw [← Matrix.mul_assoc, hW g hg]
      _ = ρ' * (P.map (extendToLocalizedPolynomials h)).map (galoisPolyHom _ g) := by rw [← σ_mul, WM]
      _ = _ := by rw [hPκ, WM]
  have := congrArg (W⁻¹.val * ·) e1
  simpa only [← Matrix.mul_assoc, W.inv_mul, Matrix.one_mul] using this

theorem const_of_inv (hI : T.PeriodInvariants₂ p) [FiniteDimensional ℚ_[p] E'] {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K]
    (m : (BmaxInvertT p (OE E'))[X]) (hm : ∀ g ∈ K.fixingSubgroup, galoisPolyHom _ g m = m) : ∃ b, m = C b := by
  obtain ⟨d, y, hy⟩ := clearX (fun _ : Unit => m)
  have hinj : Function.Injective (Polynomial.map (bT p (OE E'))) :=
    Polynomial.map_injective _ (bT_injective (integers_isCoefficientRing E'))
  have hg : ∀ g ∈ K.fixingSubgroup, galoisActionPolynomial _ g (y ()) = C (zB p _ (chi g)) ^ d * y () := fun g hg => hinj (by
    rw [map_galoisActionPolynomial_localization, hy, map_mul, map_pow, galoisPolyHom_C, σT_b, W.σ_t, hm g hg, Polynomial.map_mul, Polynomial.map_pow, map_C,
      hy, map_mul, C_mul, mul_pow, mul_assoc])
  obtain ⟨b', -, hb⟩ := hI.inv (OE E') K d (y ()) ⟨inferInstance, inferInstance⟩ inferInstance hg
  refine ⟨bT p _ b', ?_⟩
  have := hy ()
  rw [hb, map_C, map_mul, map_pow, C_mul, C_pow] at this
  exact (((tT_unit (A := OE E')).map C).pow d).mul_left_cancel this |>.symm

theorem exists_fixingSubgroup_le {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) :
    ∃ K : PadicCoeffField p, FiniteDimensional ℚ_[p] K ∧ K.fixingSubgroup ≤ H := by
  obtain ⟨K, hK, h⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (Qp p) (H : Set (Γ p))).1
    (hH.mem_nhds H.one_mem)
  exact ⟨K, hK, fun g hg => h hg⟩

theorem der_mulC {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin n) R[X]) (B : Matrix (Fin n) (Fin n) R) :
    (A * B.map C).map (fun f => derivative f) = A.map (fun f => derivative f) * B.map C := by
  refine Matrix.ext fun a b => ?_
  simp [Matrix.mul_apply, derivative_mul]

theorem der_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix (Fin n) (Fin n) R[X]) :
    (A.map fun x => derivative x).map (mapRingHom f) = (A.map (mapRingHom f)).map fun x => derivative x :=
  Matrix.ext fun a b => by simp [derivative_map]

end
end SemistableCompatibility.PeriodMatrixDerivative
end
section

open Polynomial
open scoped TensorProduct Matrix

namespace SemistableCompatibility.WeilDeligneComparison
open PadicHodge PadicHodge.W BreuilKisin SemistableCompatibility.AdmissibleOfSemistable SemistableCompatibility.PeriodMatrixLaws SemistableCompatibility.PeriodMatrixDerivative
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E E' : PadicCoeffField p} (h : E ≤ E') {n : ℕ}

theorem coord (hC : T.LogCocycleLaws p) (hI : T.PeriodInvariants₂ p) [FiniteDimensional ℚ_[p] E'] {H' : Subgroup (Γ p)}
    (hO : IsOpen (H' : Set (Γ p))) {ρ : Γ p → GL (Fin n) (OE E)} {P : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E))}
    (hP : ∀ g ∈ H', (ρ g).val.map (coeffToPolynomialPeriods p _) * P.map (galoisActionPolynomial _ g) = P) {W : GL (Fin n) (BmaxInvertT p (OE E'))[X]}
    (hW : ∀ g ∈ H', (ρ g).val.map ((C.comp (bT p _)).comp ((rB p _).comp ((aR p _).comp
        (inc h).toRingHom))) * W.val.map (galoisPolyHom _ g) = W.val) :
    ∃ Y : Matrix (Fin n) (Fin n) (BmaxInvertT p (OE E')), P.map (extendToLocalizedPolynomials h) = W.val * Y.map C := by
  obtain ⟨K, hK, hKle⟩ := exists_fixingSubgroup_le hO
  have hc : ∀ a b, ∃ y, (W⁻¹.val * P.map (extendToLocalizedPolynomials h)) a b = C y := fun a b =>
    const_of_inv hI _ (fun g hg => congrArg (fun M => M a b) (inv_M h hC hP hW g (hKle hg)))
  choose Y hY using hc
  refine ⟨Matrix.of Y, ?_⟩
  have e : W⁻¹.val * P.map (extendToLocalizedPolynomials h) = (Matrix.of Y).map C := Matrix.ext fun a b => hY a b
  rw [← e, ← Matrix.mul_assoc, W.mul_inv, Matrix.one_mul]

theorem unit_of {B : Type} [CommRing B] (Y : Matrix (Fin n) (Fin n) B) (R : Matrix (Fin n) (Fin n) B[X])
    {s : B} (hs : IsUnit s) (e : Y.map C * R = C s • (1 : Matrix (Fin n) (Fin n) B[X])) :
    ∃ U : GL (Fin n) B, U.val = Y := by
  have e2 : Y * R.map constantCoeff = s • (1 : Matrix (Fin n) (Fin n) B) := by
    have := congrArg (·.map (constantCoeff : B[X] →+* B)) e
    simp only [Matrix.map_mul] at this
    rw [show (Y.map C).map constantCoeff = Y from Matrix.ext fun a b => by simp [constantCoeff_apply]] at this
    rw [this]
    ext a b
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp [constantCoeff_apply]
  have e3 : Y * (hs.unit⁻¹.val • R.map constantCoeff) = 1 := by
    rw [Matrix.mul_smul, e2, smul_smul, hs.val_inv_mul, one_smul]
  exact ⟨⟨Y, _, e3, mul_eq_one_comm.1 e3⟩, rfl⟩

theorem periodMatrix_eq_weilDeligne_mul_const (hC : T.LogCocycleLaws p) (hI : T.PeriodInvariants₂ p) [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E']
    {H' : Subgroup (Γ p)} (hO : IsOpen (H' : Set (Γ p))) {ρ : Γ p → GL (Fin n) (OE E)}
    {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E))} {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))} {c : ℕ}
    {J₀ : Matrix (Fin n) (Fin n) ℤ}
    (hP : ∀ g ∈ H', (ρ g).val.map (coeffToPolynomialPeriods p _) * P.map (galoisActionPolynomial _ g) = P)
    (hPQ : P * Q = tSp p (OE E) ^ c • (1 : Matrix (Fin n) (Fin n) _))
    (hN : (P.map fun f => derivative f) = -(P * N.map C)) {W : GL (Fin n) (BmaxInvertT p (OE E'))[X]}
    (hW : ∀ g ∈ H', (ρ g).val.map ((C.comp (bT p _)).comp ((rB p _).comp ((aR p _).comp
        (inc h).toRingHom))) * W.val.map (galoisPolyHom _ g) = W.val)
    (hD : W.val.map (fun f => derivative f) = -(W.val * J₀.map (Int.castRingHom _))) :
    ∃ U : GL (Fin n) (BmaxInvertT p (OE E')), P.map (extendToLocalizedPolynomials h) = W.val * U.val.map C ∧
      U.val * N.map (extendToLocalizedPeriods h) = J₀.map (Int.castRingHom _) * U.val := by
  obtain ⟨Y, hY⟩ := coord h hC hI hO hP hW
  have e1 : Y.map C * (Q.map (extendToLocalizedPolynomials h) * W.val) =
      C ((bT p _ (tB p (OE E'))) ^ c) • (1 : Matrix (Fin n) (Fin n) (BmaxInvertT p (OE E'))[X]) := by
    have e0 := congrArg (·.map (extendToLocalizedPolynomials h)) hPQ
    simp only [Matrix.map_mul] at e0
    have e' : (tSp p (OE E) ^ c • (1 : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E)))).map (extendToLocalizedPolynomials h) =
        C ((bT p _ (tB p (OE E'))) ^ c) • (1 : Matrix (Fin n) (Fin n) (BmaxInvertT p (OE E'))[X]) := by
      ext a b
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp [extendToLocalizedPolynomials_t]
    rw [e', hY] at e0
    calc Y.map C * (Q.map (extendToLocalizedPolynomials h) * W.val) = W⁻¹.val * (W.val * Y.map C * Q.map (extendToLocalizedPolynomials h)) * W.val := by
          simp only [← Matrix.mul_assoc, W.inv_mul, Matrix.one_mul]
      _ = _ := by rw [e0, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, W.inv_mul]
  obtain ⟨U, hU⟩ := unit_of Y _ (tT_unit.pow c) e1
  subst hU
  refine ⟨U, hY, ?_⟩
  have d1 : ((P.map fun f => derivative f).map (extendToLocalizedPolynomials h)) = (-(P * N.map C)).map (extendToLocalizedPolynomials h) := by rw [hN]
  rw [extendToLocalizedPolynomials, der_map, ← extendToLocalizedPolynomials, hY, der_mulC, hD, Matrix.map_neg _ (fun a => map_neg (extendToLocalizedPolynomials h) a), Matrix.map_mul, hY] at d1
  have eN : (N.map C).map (extendToLocalizedPolynomials h) = (N.map (extendToLocalizedPeriods h)).map C := Matrix.ext fun a b => extendToLocalizedPolynomials_C h _
  have eJ : (J₀.map (Int.castRingHom (BmaxInvertT p (OE E'))[X])) = (J₀.map (Int.castRingHom _)).map C :=
    Matrix.ext fun a b => by simp
  rw [eN, neg_mul, neg_inj, Matrix.mul_assoc, Matrix.mul_assoc, eJ] at d1
  have d2 := congrArg (W⁻¹.val * ·) d1
  simp only [← Matrix.mul_assoc, W.inv_mul, Matrix.one_mul, ← Matrix.map_mul] at d2
  exact (Matrix.map_injective C_injective d2).symm

end
end SemistableCompatibility.WeilDeligneComparison
end
section

open Polynomial
open scoped TensorProduct Matrix

namespace SemistableCompatibility.MonodromyInWeilDeligneBasis
open PadicHodge PadicHodge.W PadicHodge.G BreuilKisin SemistableCompatibility.AdmissibleOfSemistable SemistableCompatibility.PeriodMatrixLaws SemistableCompatibility.PeriodMatrixDerivative
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E E' : PadicCoeffField p} (h : E ≤ E') {n : ℕ}

theorem nontrivial_periodRing (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : Nontrivial (BmaxPlusWithCoefficients p (OE E)) := by
  refine ⟨⟨0, 1, fun e => ?_⟩⟩
  have := congrArg (fun x => piD (IntermediateField.val E) (io (integers_isCoefficientRing E) x)) e
  simp only [map_zero, map_one] at this
  exact zero_ne_one this

theorem nontrivial_periodRing_inv_t (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : Nontrivial (BmaxInvertT p (OE E)) :=
  have := nontrivial_periodRing E
  (bT_injective (integers_isCoefficientRing E)).nontrivial

def padicToPeriodRingInvT (E : PadicCoeffField p) : ℚ_[p] →+* BmaxInvertT p (OE E) := (bT p (OE E)).comp (BreuilKisin.GaloisInvariantsOfPeriods.qA (OE E))

theorem int_inj (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : Function.Injective (Int.castRingHom (BmaxInvertT p (OE E))) := by
  have := nontrivial_periodRing_inv_t E
  have e : Int.castRingHom (BmaxInvertT p (OE E)) = (padicToPeriodRingInvT E).comp (Int.castRingHom ℚ_[p]) := RingHom.ext_int _ _
  rw [e]
  exact (padicToPeriodRingInvT E).injective.comp (Int.cast_injective (α := ℚ_[p]))

theorem intCast_localizedPeriodPolynomial_injective (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] :
    Function.Injective (Int.castRingHom (BmaxInvertT p (OE E))[X]) := by
  have e : Int.castRingHom (BmaxInvertT p (OE E))[X] = C.comp (Int.castRingHom (BmaxInvertT p (OE E))) := RingHom.ext_int _ _
  rw [e]
  exact C_injective.comp (int_inj E)

theorem derKap (A : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E))) :
    (A.map fun f => derivative f).map (extendToLocalizedPolynomials h) = (A.map (extendToLocalizedPolynomials h)).map fun f => derivative f :=
  SemistableCompatibility.PeriodMatrixDerivative.der_map (extendToLocalizedPeriods h) A

theorem mapQ {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E))} {c : ℕ}
    (hPQ : P * Q = tSp p (OE E) ^ c • (1 : Matrix (Fin n) (Fin n) _)) :
    P.map (extendToLocalizedPolynomials h) * Q.map (extendToLocalizedPolynomials h) =
      C ((bT p _ (tB p (OE E'))) ^ c) • (1 : Matrix (Fin n) (Fin n) (BmaxInvertT p (OE E'))[X]) := by
  rw [← Matrix.map_mul, hPQ]
  ext a b
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp [extendToLocalizedPolynomials_t]

theorem mapN {P : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E))} {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))}
    (hN : (P.map fun f => derivative f) = -(P * N.map C)) :
    (P.map (extendToLocalizedPolynomials h)).map (fun f => derivative f) = -(P.map (extendToLocalizedPolynomials h) * (N.map (extendToLocalizedPeriods h)).map C) := by
  have d1 : ((P.map fun f => derivative f).map (extendToLocalizedPolynomials h)) = (-(P * N.map C)).map (extendToLocalizedPolynomials h) := by rw [hN]
  rw [derKap, Matrix.map_neg _ (fun a => map_neg (extendToLocalizedPolynomials h) a), Matrix.map_mul] at d1
  rw [d1]
  congr 2
  exact Matrix.ext fun a b => extendToLocalizedPolynomials_C h _

theorem theta_eq {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E))} {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))}
    {c : ℕ} {J₀ : Matrix (Fin n) (Fin n) ℤ} {W : GL (Fin n) (BmaxInvertT p (OE E'))[X]} {U : GL (Fin n) (BmaxInvertT p (OE E'))}
    (hPQ : P * Q = tSp p (OE E) ^ c • (1 : Matrix (Fin n) (Fin n) _))
    (hN : (P.map fun f => derivative f) = -(P * N.map C)) (hPU : P.map (extendToLocalizedPolynomials h) = W.val * U.val.map C)
    (hUN : U.val * N.map (extendToLocalizedPeriods h) = J₀.map (Int.castRingHom _) * U.val) :
    ((P.map fun f => derivative f) * Q).map (extendToLocalizedPolynomials h) = (-C ((bT p _ (tB p (OE E'))) ^ c)) •
      (W.val * (J₀.map (Int.castRingHom (BmaxInvertT p (OE E')))).map C * W⁻¹.val) := by
  have hQ := mapQ h hPQ
  have hd := mapN h hN
  rw [← derKap] at hd
  rw [Matrix.map_mul, hd, hPU]
  rw [hPU] at hQ
  have e : U.val.map C * (N.map (extendToLocalizedPeriods h)).map C = (J₀.map (Int.castRingHom (BmaxInvertT p (OE E')))).map C * U.val.map C := by
    rw [← Matrix.map_mul, hUN, Matrix.map_mul]
  have e2 : W.val * U.val.map C * (N.map (extendToLocalizedPeriods h)).map C = W.val * (J₀.map (Int.castRingHom (BmaxInvertT p (OE E')))).map C *
      W⁻¹.val * (W.val * U.val.map C) := by
    rw [Matrix.mul_assoc W.val (U.val.map C), e, Matrix.mul_assoc (W.val * _) W⁻¹.val,
      ← Matrix.mul_assoc W⁻¹.val, W.inv_mul, Matrix.one_mul, ← Matrix.mul_assoc]
  rw [e2, Matrix.neg_mul, Matrix.mul_assoc (W.val * _ * W⁻¹.val) (W.val * U.val.map C) (Q.map (extendToLocalizedPolynomials h)), hQ,
    Matrix.mul_smul, Matrix.mul_one, neg_smul]

end
end SemistableCompatibility.MonodromyInWeilDeligneBasis
end
section

open scoped Matrix Nat
open PadicHodge PadicHodge.Z BreuilKisin Polynomial

namespace SemistableCompatibility
namespace NilpotentExponentialLaws
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_fixingSubgroup_le_of_isOpen {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) :
    ∃ K : PadicCoeffField p, FiniteDimensional ℚ_[p] K ∧ K.fixingSubgroup ≤ H := by
  obtain ⟨K, hK, h⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (Qp p) (H : Set (Γ p))).1
    (hH.mem_nhds H.one_mem)
  exact ⟨K, hK, fun g hg => h hg⟩

theorem rank_conj {F : Type} [Field F] {n : ℕ} {N N' : Matrix (Fin n) (Fin n) F} (Y : GL (Fin n) F)
    (h : N' * Y.val = Y.val * N) (i : ℕ) : (N' ^ i).rank = (N ^ i).rank := by
  have hs : SemiconjBy Y.val (N ^ i) (N' ^ i) := (SemiconjBy.pow_right (show SemiconjBy Y.val N N' from h.symm) i)
  have e : N' ^ i = Y.val * N ^ i * Y⁻¹.val := by
    rw [hs.eq, mul_assoc, Units.mul_inv, mul_one]
  rw [e, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_det_of_left_inverse (Units.mul_inv Y)),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (Matrix.isUnit_det_of_left_inverse (Units.inv_mul Y))]

theorem conj_eq {F : Type} [Field F] {n : ℕ} {N N' : Matrix (Fin n) (Fin n) F} (Y : GL (Fin n) F)
    (h : N' * Y.val = Y.val * N) : N' = Y⁻¹⁻¹.val * N * Y⁻¹.val := by
  rw [inv_inv, ← h, mul_assoc, Units.mul_inv, mul_one]

theorem sq_wd (hI : T.PeriodInvariants₂ p) (hW : T.WeilDeligneOfPeriodMatrix p) {E : PadicCoeffField p} {n h : ℕ} {H : Subgroup (Γ p)}
    {ρ : Γ p → GL (Fin n) (OE E)} (fd : FiniteDimensional ℚ_[p] E) (hρ : IsRepL H (toL ρ))
    {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E))} (hP : HasInvariantPeriodColumns H ρ P)
    (hPQ : P * Q = tSp p (OE E) ^ h • (1 : Matrix (Fin n) (Fin n) _)) :
    ∃ r N₀, IsWeilDeligneRepOf H (toL ρ) r N₀ ∧
      ∀ J, RkLe J ((P.map fun f => derivative f : Matrix (Fin n) (Fin n) _) * Q) ↔ RkLe J N₀ := by
  obtain ⟨K, hK, le⟩ := exists_fixingSubgroup_le_of_isOpen hρ.1
  obtain ⟨a, N, -, hN, -⟩ := hI.phi (OE E) K n h ρ P Q ⟨inferInstance, inferInstance⟩ hK
    (fun g hg => hP g (le hg)) hPQ
  obtain ⟨r, N₀, hw, -, h2, -⟩ := hW E n h H ρ P Q N fd hρ hP hPQ hN
  exact ⟨r, N₀, hw, h2⟩

section dexp
variable (hE : T.NilpotentExpLaws p) {R : Type} [CommRing R] {n : ℕ}
include hE
theorem nilpotentExp_neg_smul_mul (hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) {M : Matrix (Fin n) (Fin n) R} (hM : IsNilpotent M)
    (a : R) : nilpotentExp ((-a) • M) * nilpotentExp (a • M) = 1 := by
  rw [← hE.add R n _ _ hf (hM.smul (-a)) (hM.smul a)
    (((Commute.refl M).smul_left (-a)).smul_right a), ← add_smul, neg_add_cancel, zero_smul, hE.zero]
omit hE

theorem inv_C (hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) (i : ℕ) :
    Ring.inverse ((i ! : ℕ) : R[X]) = C (Ring.inverse ((i ! : ℕ) : R)) := by
  obtain ⟨u, hu⟩ := hf i
  have e : ((i ! : ℕ) : R[X]) = ((Units.map (C : R →+* R[X]).toMonoidHom u : R[X]ˣ) : R[X]) := by
    simp [hu]
  rw [e, Ring.inverse_unit, ← hu, Ring.inverse_unit]; rfl

theorem entPow (N : Matrix (Fin n) (Fin n) R) (i : ℕ) (a b : Fin n) :
    ((-((X : R[X]) • N.map C)) ^ i) a b = C ((-1) ^ i * (N ^ i) a b) * X ^ i := by
  rw [← neg_smul, _root_.smul_pow, show N.map C ^ i = (N ^ i).map C from (map_pow (C : R →+* R[X]).mapMatrix N i).symm,
    Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, neg_pow, map_mul, map_pow, map_neg, map_one]
  ring

theorem coeff_nexp_neg_X_smul (hE : T.NilpotentExpLaws p) (hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) (N : Matrix (Fin n) (Fin n) R)
    (K : ℕ) (hK : N ^ K = 0) (a b : Fin n) (m : ℕ) :
    ((nilpotentExp (-((X : R[X]) • N.map C))) a b).coeff m =
      if m < K then Ring.inverse ((m ! : ℕ) : R) * ((-1) ^ m * (N ^ m) a b) else 0 := by
  have h0 : (-((X : R[X]) • N.map C)) ^ K = 0 := by
    ext a' b'; rw [entPow, hK]; simp
  rw [hE.sum R[X] n K _ h0, Matrix.sum_apply, finsetSum_coeff]
  simp only [Matrix.smul_apply, entPow, inv_C hf, smul_eq_mul, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]; simp only [Finset.mem_range]

theorem derivative_nexp_neg_X_smul (hE : T.NilpotentExpLaws p) (hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) (N : Matrix (Fin n) (Fin n) R)
    (hN : IsNilpotent N) :
    ((nilpotentExp (-((X : R[X]) • N.map C))).map fun f => derivative f) =
      -(nilpotentExp (-((X : R[X]) • N.map C)) * N.map C) := by
  obtain ⟨k, hk⟩ := hN
  have hk1 : N ^ (k + 1) = 0 := by rw [pow_succ, hk, zero_mul]
  have key : ∀ m : ℕ, Ring.inverse (((m + 1) ! : ℕ) : R) * ((m : R) + 1) = Ring.inverse ((m ! : ℕ) : R) :=
    fun m => by
      apply (hf m).mul_right_cancel
      rw [Ring.inverse_mul_cancel _ (hf m), mul_assoc]
      have e : ((m : R) + 1) * ((m ! : ℕ) : R) = (((m + 1) ! : ℕ) : R) := by
        push_cast [Nat.factorial_succ]; ring
      rw [e, Ring.inverse_mul_cancel _ (hf (m + 1))]
  ext a b m
  rw [Matrix.map_apply, coeff_derivative, Matrix.neg_apply, coeff_neg, Matrix.mul_apply, finsetSum_coeff]
  simp only [Matrix.map_apply, coeff_mul_C, coeff_nexp_neg_X_smul hE hf N (k + 1) hk1]
  have es : ∀ c : R, ∑ x, (c * ((-1) ^ m * (N ^ m) a x)) * N x b = c * (-1) ^ m * (N ^ (m + 1)) a b := by
    intro c; rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]; congr 1; ext; ring
  by_cases h1 : m + 1 < k + 1
  · rw [if_pos h1]
    simp only [if_pos (show m < k + 1 by omega)]
    rw [es, ← key m]; ring
  · rw [if_neg h1, zero_mul]
    by_cases h2 : m < k + 1
    · simp only [if_pos h2]
      rw [es, show m = k by omega, hk1]; simp
    · simp only [if_neg h2, zero_mul, Finset.sum_const_zero, neg_zero]
end dexp
end
end NilpotentExponentialLaws

theorem intP_of_weilDeligneLaws {p : ℕ} [Fact p.Prime] (_hE : T.NilpotentExpLaws p) (_hC : T.LogCocycleLaws p) (hI : T.PeriodInvariants₂ p) (h1 : T.IntP1 p)
    (hW : T.WeilDeligneOfPeriodMatrix p) (hL : T.WeilDeligneLaws p) : T.SemistableIntegralPeriods p := by
  intro E n h H ρ fd hρ
  refine ⟨h1 E n h H ρ fd hρ, fun J hS => ?_⟩
  obtain ⟨P, Q, hP, hPQ⟩ := hS
  obtain ⟨r, N₀, hw, hrk⟩ := NilpotentExponentialLaws.sq_wd hI hW fd hρ hP hPQ
  constructor
  · rintro ⟨d, P', Q', hP', hPQ', hJ⟩
    rw [← hI.theta (OE E) H n d h ρ P Q P' Q' ⟨inferInstance, inferInstance⟩ hρ.1 hP hP' hPQ hPQ'] at hJ
    exact ⟨r, N₀, hw, (hrk J).1 hJ⟩
  · rintro ⟨r', N', hw', hJ⟩
    refine ⟨n, P, Q, hP, hPQ, (hrk J).2 ?_⟩
    obtain ⟨Y, hY, -⟩ := hL.uq n H (toL ρ) r' N' r N₀ hw' hw
    obtain ⟨-, -, hj⟩ := hL.jordanForm (Qp p) n N' N₀ (hL.str n H _ r' N' hw').1
    obtain ⟨-, -, hj0⟩ := hL.jordanForm (Qp p) n N₀ N' (hL.str n H _ r N₀ hw).1
    rw [(hj0 J).1]
    rw [(hj J).1] at hJ
    intro i
    rw [NilpotentExponentialLaws.rank_conj Y hY i]
    exact hJ i

theorem realN_of_weilDeligneLaws {p : ℕ} [Fact p.Prime] (hE : T.NilpotentExpLaws p) (_hC : T.LogCocycleLaws p) (hI : T.PeriodInvariants₂ p) (h1 : T.RealN1 p)
    (hW : T.WeilDeligneOfPeriodMatrix p) (hL : T.WeilDeligneLaws p) : T.MonodromyDatumPoints p := by
  intro n E E' _ h lam δ N H ρ hE' hg
  obtain ⟨s, d, w⟩ := h1 n E E' h lam δ N H ρ hE' hg
  refine ⟨s, d, w, fun J => ?_⟩
  have f0 : ∀ i : ℕ, IsUnit ((i ! : ℕ) : BmaxPlusWithCoefficients p (OE E')) := fun i => (hE.facB (OE E') i).1
  have fS : ∀ i : ℕ, IsUnit ((i ! : ℕ) : SemistablePeriodRing₂ p (OE E')) := fun i => by
    simpa using (f0 i).map (C : BmaxPlusWithCoefficients p (OE E') →+* SemistablePeriodRing₂ p (OE E'))
  have nS : IsNilpotent (N.map (C : BmaxPlusWithCoefficients p (OE E') →+* SemistablePeriodRing₂ p (OE E'))) := hg.mon.nil.map C.mapMatrix
  have hP : HasInvariantPeriodColumns H ρ (δ.P.map C * nilpotentExp (-((X : SemistablePeriodRing₂ p (OE E')) • N.map C))) :=
    hI.ofN _ H n n ρ δ.P N hg.mon.nil hg.fixN hg.inv
  have hPQ : δ.P.map C * nilpotentExp (-((X : SemistablePeriodRing₂ p (OE E')) • N.map C)) *
      (nilpotentExp ((X : SemistablePeriodRing₂ p (OE E')) • N.map C) * δ.Q.map C) =
        tSp p (OE E') ^ δ.c • (1 : Matrix (Fin n) (Fin n) _) := by
    rw [mul_assoc, ← mul_assoc (nilpotentExp _), ← neg_smul, NilpotentExponentialLaws.nilpotentExp_neg_smul_mul hE fS nS, one_mul, ← Matrix.map_mul, δ.PQ,
      Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _), map_pow]
  have hD : ((δ.P.map C * nilpotentExp (-((X : SemistablePeriodRing₂ p (OE E')) • N.map C))).map fun f => derivative f) =
      -((δ.P.map C * nilpotentExp (-((X : SemistablePeriodRing₂ p (OE E')) • N.map C))) * N.map C) := by
    have e : ((δ.P.map C * nilpotentExp (-((X : SemistablePeriodRing₂ p (OE E')) • N.map C))).map fun f => derivative f) =
        δ.P.map C * (nilpotentExp (-((X : SemistablePeriodRing₂ p (OE E')) • N.map C))).map fun f => derivative f := by
      ext i j; simp [Matrix.mul_apply, derivative_mul]
    rw [e, NilpotentExponentialLaws.derivative_nexp_neg_X_smul hE f0 N hg.mon.nil, Matrix.mul_neg, mul_assoc]
  obtain ⟨r, N₀, hw, -, -, hty⟩ := hW E' n δ.c H ρ _ _ N hE' s.1 hP hPQ hD
  rw [hty J]
  have hj := hL.jordanForm (Qp p) n N₀ (J.map (Int.castRingHom _)) (hL.str n H _ r N₀ hw).1
  constructor
  · intro hr
    obtain ⟨Y, hY⟩ := hj.2.1 fun i => (hr i).trans ((hj.2.2 J).2 i).symm
    refine ⟨fun g => Y⁻¹⁻¹.val * r g * Y⁻¹.val, ?_⟩
    rw [NilpotentExponentialLaws.conj_eq Y hY]
    exact hL.conj n H (toL ρ) r N₀ Y⁻¹ hw
  · rintro ⟨r', hw'⟩ i
    obtain ⟨Y, hY, -⟩ := hL.uq n H (toL ρ) r' _ r N₀ hw' hw
    rw [NilpotentExponentialLaws.rank_conj Y hY i]
    exact (hj.2.2 J).2 i
end SemistableCompatibility
end
