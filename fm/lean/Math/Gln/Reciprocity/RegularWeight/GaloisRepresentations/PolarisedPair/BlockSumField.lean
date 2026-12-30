import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Reciprocity.RegularWeight.RepresentationTheory.InvariantForms.TruncatedExponential
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace BlockSumAvoidField
open FieldAndWeightBounds
section block
variable {R : Type} [CommRing R] {I : Type} [Fintype I] {d : I → ℕ} {n : ℕ}

def bv (e : (Σ i, Fin (d i)) ≃ Fin n) (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.reindex e e (Matrix.blockDiagonal' A)

lemma blockSumMatrix_mul (e : (Σ i, Fin (d i)) ≃ Fin n) (A B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) R) :
    bv e (fun i => A i * B i) = bv e A * bv e B := by
  simp [bv, Matrix.blockDiagonal'_mul, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

lemma bv_one_eq_one (e : (Σ i, Fin (d i)) ≃ Fin n) : bv e (fun i => (1 : Matrix (Fin (d i)) (Fin (d i)) R)) = 1 := by
  show Matrix.reindex e e (Matrix.blockDiagonal' (1 : ∀ i, Matrix (Fin (d i)) (Fin (d i)) R)) = 1
  rw [Matrix.blockDiagonal'_one]
  simp [Matrix.reindex_apply]

lemma eq_of_bv_eq {e : (Σ i, Fin (d i)) ≃ Fin n} {A B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) R} (h : bv e A = bv e B) :
    A = B := funext fun i => Matrix.ext fun a b => by
  have := congrFun (congrFun h (e ⟨i, a⟩)) (e ⟨i, b⟩)
  simpa [bv, Matrix.reindex_apply, Matrix.blockDiagonal'_apply_eq] using this

def bd (e : (Σ i, Fin (d i)) ≃ Fin n) (A : ∀ i, GL (Fin (d i)) R) : GL (Fin n) R where
  val := bv e fun i => (A i).val
  inv := bv e fun i => (A i)⁻¹.val
  val_inv := by rw [← blockSumMatrix_mul, ← bv_one_eq_one e]; congr 1; funext i; simp
  inv_val := by rw [← blockSumMatrix_mul, ← bv_one_eq_one e]; congr 1; funext i; simp

lemma bd_mul (e : (Σ i, Fin (d i)) ≃ Fin n) (A B : ∀ i, GL (Fin (d i)) R) :
    bd e (fun i => A i * B i) = bd e A * bd e B := Units.ext (blockSumMatrix_mul e _ _)

lemma bd_inj {e : (Σ i, Fin (d i)) ≃ Fin n} {A B : ∀ i, GL (Fin (d i)) R} (h : bd e A = bd e B) : A = B :=
  funext fun i => Units.ext (congrFun (eq_of_bv_eq (congrArg Units.val h)) i)
end block

variable {p : ℕ} [Fact p.Prime]

lemma gen_inj {n : ℕ} {r : Rep n (Ol p)} {a b : G} (h : gen r a = gen r b) : r a = r b :=
  Units.ext (Matrix.ext fun i j => Subtype.ext (by
    have := congrArg (fun x : GL (Fin n) (Ql p) => x.val i j) h
    simpa [gen] using this))

lemma gen_mul {n : ℕ} (r : Rep n (Ol p)) {H : Subgroup G} (h : IsHom H r) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    gen r (a * b) = gen r a * gen r b := by
  simp only [gen, h a ha b hb, map_mul]

lemma mem_of_fixed {T : Fld} {x : Qb} (h : ∀ g ∈ Gal T, g x = x) : x ∈ T := by
  have e := InfiniteGalois.fixedField_fixingSubgroup T
  rw [← e]
  exact (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => h g hg

lemma eps_mul' (a b : G) : eps p (a * b) = eps p a * eps p b := by
  simp only [eps]
  rw [show (a * b).toRingEquiv = a.toRingEquiv * b.toRingEquiv from rfl, map_mul]
  simp

section sum
variable {K T : Fld} {I : Type} [Fintype I] {d : I → ℕ} {n : ℕ}

def blockSumRep (e : (Σ i, Fin (d i)) ≃ Fin n) (ρ : ∀ i, Rep (d i) (Ol p)) : Rep n (Ql p) := fun g => bd e fun i => gen (ρ i) g

lemma isRep_blockSumRep (e : (Σ i, Fin (d i)) ≃ Fin n) {ρ : ∀ i, Rep (d i) (Ol p)} (h : ∀ i, IsRep (Gal T) (ρ i)) :
    DworkFamily.St.IsRep T (blockSumRep e ρ) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · have e1 : (fun i => gen (ρ i) (a * b)) = fun i => gen (ρ i) a * gen (ρ i) b :=
      funext fun i => gen_mul _ (h i).1 ha hb
    show bd e _ = _
    rw [e1, bd_mul]; rfl
  · have c : Continuous fun A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (Ql p) => bv e A :=
      (continuous_id.matrix_blockDiagonal').matrix_reindex e e
    exact c.comp_continuousOn (continuousOn_pi.2 fun i => (h i).2)
end sum

theorem avoidFieldKeepsJointImage_of_frattini (hF : RegularReciprocity.FrattiniAvoidField) : FrattiniAvoidFieldKeepsJointImage := by
  intro p _ K I _ d ρ N hK hρ fN
  have fK := fd_of hK
  obtain ⟨T, fT, hT, -⟩ := closure_ex (K ⊔ N) inferInstance
  have KT : K ≤ T := le_sup_left.trans hT
  have NT : N ≤ T := le_sup_right.trans hT
  have hρT : ∀ i, IsRep (Gal T) (ρ i) := fun i =>
    ⟨fun a ha b hb => (hρ i).1 a (Gal_anti KT ha) b (Gal_anti KT hb), (hρ i).2.mono (Gal_anti KT)⟩
  let e := Fintype.equivFin (Σ i, Fin (d i))
  obtain ⟨Fav, fFav, TF, -, key⟩ := hF p _ T fT (blockSumRep e ρ) (isRep_blockSumRep e hρT)
  obtain ⟨Y, fY, FY, nY⟩ := closure_ex Fav fFav
  have TY : T ≤ Y := TF.trans FY
  refine ⟨Y, isAvoidField_of_normal fY (KT.trans TY) nY, NT.trans TY, fun L KL fL dj g hg => ?_⟩
  obtain ⟨h₀, h₀L, h₀Y⟩ := dj g hg
  have g₁T : h₀⁻¹ * g ∈ Gal T := Gal_anti TY h₀Y
  have inf : (L ⊔ T) ⊓ Fav = T := by
    refine le_antisymm (fun x hx => mem_of_fixed fun s hs => ?_) (le_inf le_sup_right TF)
    obtain ⟨h, hL, hY⟩ := dj s (Gal_anti KT hs)
    have hT' : h⁻¹ * s ∈ Gal T := Gal_anti TY hY
    have hhT : h ∈ Gal T := by simpa using mul_mem hs (inv_mem hT')
    have a : h x = x := mem_Gal.1 (mem_Gal_sup.2 ⟨hL, hhT⟩) x hx.1
    have b : (h⁻¹ * s) x = x := mem_Gal.1 (Gal_anti FY hY) x hx.2
    calc s x = (h * (h⁻¹ * s)) x := by rw [mul_inv_cancel_left]
      _ = h ((h⁻¹ * s) x) := rfl
      _ = x := by rw [b, a]
  obtain ⟨h₁, h₁L, s₁, e₁⟩ := key (L ⊔ T) inferInstance le_sup_right inf (h₀⁻¹ * g) g₁T
  have e₁' : eps p h₁ = eps p (h₀⁻¹ * g) := e₁
  have h₁T : h₁ ∈ Gal T := Gal_sup_le_right h₁L
  have h₀K : h₀ ∈ Gal K := Gal_anti KL h₀L
  have fe : (fun i => gen (ρ i) h₁) = fun i => gen (ρ i) (h₀⁻¹ * g) := bd_inj s₁
  refine ⟨h₀ * h₁, mul_mem h₀L (Gal_sup_le_left h₁L), ?_, ?_, fun i => ?_⟩
  · rw [eps_mul', e₁', ← eps_mul', mul_inv_cancel_left]
  · have : (h₀ * h₁)⁻¹ * g = h₁⁻¹ * (h₀⁻¹ * g) := by group
    rw [this]
    exact Gal_anti NT (mul_mem (inv_mem h₁T) g₁T)
  · have a : ρ i h₁ = ρ i (h₀⁻¹ * g) := gen_inj (congrFun fe i)
    have k := Gal_anti KT g₁T
    rw [(hρ i).1 _ h₀K _ (Gal_anti KT h₁T), a, ← (hρ i).1 _ h₀K _ k, mul_inv_cancel_left]

end BlockSumAvoidField
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

theorem avoidFieldsAndWitnesses_holds : AvoidFieldsAndWitnesses := by
  refine ⟨fun K X hK hX => ?_, fun K L M Y Y' a b h => FieldAndWeightBounds.ext_trans a b h, fun K L Y hK t d => ?_,
    fun K L Y a => FieldAndWeightBounds.chain_le a.chain, fun K L Y Y' d h => FieldAndWeightBounds.disj_mono' d h,
    fun K₀ K L₀ Y a b d => FieldAndWeightBounds.disj_sup a b d, fun p n _ K r Φ Φ' _ a b => FieldAndWeightBounds.hasBoundedValuationWitnesses_and a b,
    fun p n k _ L r Φ J _ ρ w nr h => FieldAndWeightBounds.near_pick w nr h, fun p n _ K r hK hr => FieldAndWeightBounds.red_ker hK hr,
    fun p n _ K _ ι e μ r π h => FieldAndWeightBounds.wt_bound h⟩
  · obtain ⟨Y, a, b, -⟩ := FieldAndWeightBounds.exists_normal_isAvoidField hK hX
    exact ⟨Y, a, b⟩
  · exact ⟨FieldAndWeightBounds.fd_of_tower hK t, FieldAndWeightBounds.chain_of_tower₂ t, d⟩

theorem avoidFieldKeepsJointImage_of_frattiniAvoidField (h : RegularReciprocity.FrattiniAvoidField) : FrattiniAvoidFieldKeepsJointImage := BlockSumAvoidField.avoidFieldKeepsJointImage_of_frattini h

end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.AlgebraicGroupJordan
namespace UnipotentExponentialPolynomial
open DeRhamReciprocity.AlgebraicLieAlgebraParts RightDerivationLinearMap

theorem rightTranslation_eq_exp_log {F ι : Type} [Field F] [CharZero F] [Fintype ι] [DecidableEq ι] (hE : TranslationIsExpOfDerivation)
    (u : Matrix ι ι F) (hu : IsNilpotent (u - 1)) (d : ℕ)
    (hDw : ∀ f ∈ MvPolynomial.restrictTotalDegree (ι × ι) F d, rightDirectionalDerivLinear (AutomorphyLifting.Q.unipotentLog₃ u) f ∈
      MvPolynomial.restrictTotalDegree (ι × ι) F d)
    (hTw : ∀ f ∈ MvPolynomial.restrictTotalDegree (ι × ι) F d, (rT u).toLinearMap f ∈
      MvPolynomial.restrictTotalDegree (ι × ι) F d) :
    ∃ N : ℕ, ((rightDirectionalDerivLinear (AutomorphyLifting.Q.unipotentLog₃ u)).restrict hDw) ^ N = 0 ∧
      (rT u).toLinearMap.restrict hTw =
        ∑ j ∈ Finset.range N, ((j.factorial : F)⁻¹) • ((rightDirectionalDerivLinear (AutomorphyLifting.Q.unipotentLog₃ u)).restrict hDw) ^ j := by
  obtain ⟨N, hN⟩ := hE F ι (AutomorphyLifting.Q.unipotentLog₃ u) (AutomorphyLifting.Q.TruncatedExpLog.isNilpotent_truncated_log hu) d
  have hexp : AutomorphyLifting.Q.expN (AutomorphyLifting.Q.unipotentLog₃ u) = u := AutomorphyLifting.Q.TruncatedExpLog.truncated_exp_truncated_log hu
  refine ⟨N, ?_, ?_⟩
  · refine LinearMap.ext fun g => Subtype.ext ?_
    rw [powR, LinearMap.zero_apply, Submodule.coe_zero, Module.End.pow_apply]
    exact (hN g g.2).1
  · refine LinearMap.ext fun g => Subtype.ext ?_
    rw [LinearMap.restrict_coe_apply, AlgHom.toLinearMap_apply]
    conv_lhs => rw [← hexp]
    rw [(hN g g.2).2]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [powR, Module.End.pow_apply]
    rfl

theorem rightTranslation_unipotent_on_degree {F ι : Type} [Field F] [CharZero F] [Fintype ι] [DecidableEq ι] (hD : TotalDegreeBoundPreserved) (hE : TranslationIsExpOfDerivation)
    (u : Matrix ι ι F) (hu : IsNilpotent (u - 1)) (d : ℕ) :
    ∃ N : ℕ, ∀ f ∈ MvPolynomial.restrictTotalDegree (ι × ι) F d,
      (((rT u).toLinearMap - 1) ^ N) f = 0 := by
  have hTw : ∀ f ∈ MvPolynomial.restrictTotalDegree (ι × ι) F d, (rT u).toLinearMap f ∈
      MvPolynomial.restrictTotalDegree (ι × ι) F d := fun f hf => (hD F ι d u 0 f hf).1
  have hDw : ∀ f ∈ MvPolynomial.restrictTotalDegree (ι × ι) F d, rightDirectionalDerivLinear (AutomorphyLifting.Q.unipotentLog₃ u) f ∈
      MvPolynomial.restrictTotalDegree (ι × ι) F d := fun f hf => (hD F ι d 1 (AutomorphyLifting.Q.unipotentLog₃ u) f hf).2
  obtain ⟨N, hDN, hUw⟩ := rightTranslation_eq_exp_log hE u hu d hDw hTw
  set Dw := (rightDirectionalDerivLinear (AutomorphyLifting.Q.unipotentLog₃ u)).restrict hDw
  have key : ((rT u).toLinearMap.restrict hTw - 1) ^ N = 0 := by
    cases N with
    | zero => rw [pow_zero] at hDN ⊢; exact hDN
    | succ M =>
      rw [hUw, Finset.sum_range_succ']
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
      have hs : ∑ j ∈ Finset.range M, (((j + 1).factorial : F)⁻¹) • Dw ^ (j + 1) =
          Dw * ∑ j ∈ Finset.range M, (((j + 1).factorial : F)⁻¹) • Dw ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_smul_comm, pow_succ']
      have hc : Commute Dw (∑ j ∈ Finset.range M, (((j + 1).factorial : F)⁻¹) • Dw ^ j) :=
        Commute.sum_right _ _ _ fun j _ => ((Commute.refl Dw).pow_right j).smul_right _
      rw [hs]
      calc _ = (Dw * ∑ j ∈ Finset.range M, (((j + 1).factorial : F)⁻¹) • Dw ^ j) ^ (M + 1) := by
            congr 1; abel
        _ = 0 := by rw [hc.mul_pow, hDN, zero_mul]
  have hL : ∀ f ∈ MvPolynomial.restrictTotalDegree (ι × ι) F d, ((rT u).toLinearMap - 1) f ∈
      MvPolynomial.restrictTotalDegree (ι × ι) F d := fun f hf => by
    rw [LinearMap.sub_apply, Module.End.one_apply]
    exact Submodule.sub_mem _ (hTw f hf) hf
  have hres : ((rT u).toLinearMap - 1).restrict hL = (rT u).toLinearMap.restrict hTw - 1 := by
    refine LinearMap.ext fun g => Subtype.ext ?_
    simp
  refine ⟨N, fun f hf => ?_⟩
  have := powR _ hL N ⟨f, hf⟩
  rw [hres, key] at this
  simpa using this.symm

theorem deriv_log_eq_aeval_rightTranslation {F ι : Type} [Field F] [CharZero F] [Fintype ι] [DecidableEq ι] (hD : TotalDegreeBoundPreserved) (hE : TranslationIsExpOfDerivation)
    (hL : LogNilpotentIsPolynomialInExp) (s u : Matrix ι ι F) (hu : IsNilpotent (u - 1)) (d : ℕ)
    (hT : ∃ p : Polynomial F, ∀ f ∈ MvPolynomial.restrictTotalDegree (ι × ι) F d,
      rT u f = Polynomial.aeval (rT (s * u)).toLinearMap p f) :
    ∃ q : Polynomial F, ∀ f ∈ MvPolynomial.restrictTotalDegree (ι × ι) F d,
      rightDirectionalDeriv (AutomorphyLifting.Q.unipotentLog₃ u) f = Polynomial.aeval (rT (s * u)).toLinearMap q f := by
  have hTw : ∀ g : Matrix ι ι F, ∀ f ∈ MvPolynomial.restrictTotalDegree (ι × ι) F d,
      (rT g).toLinearMap f ∈ MvPolynomial.restrictTotalDegree (ι × ι) F d :=
    fun g f hf => (hD F ι d g 0 f hf).1
  have hDw : ∀ f ∈ MvPolynomial.restrictTotalDegree (ι × ι) F d, rightDirectionalDerivLinear (AutomorphyLifting.Q.unipotentLog₃ u) f ∈
      MvPolynomial.restrictTotalDegree (ι × ι) F d := fun f hf => (hD F ι d 1 (AutomorphyLifting.Q.unipotentLog₃ u) f hf).2
  obtain ⟨N, hDN, hUw⟩ := rightTranslation_eq_exp_log hE u hu d hDw (hTw u)
  set Dw := (rightDirectionalDerivLinear (AutomorphyLifting.Q.unipotentLog₃ u)).restrict hDw
  set Hw := (rT (s * u)).toLinearMap.restrict (hTw (s * u))
  have h1 : Dw ∈ Algebra.adjoin F {(rT u).toLinearMap.restrict (hTw u)} := by
    rw [hUw]; exact hL F _ Dw N hDN
  obtain ⟨p, hp⟩ := hT
  have h2 : (rT u).toLinearMap.restrict (hTw u) = Polynomial.aeval Hw p := by
    refine LinearMap.ext fun g => Subtype.ext ?_
    rw [aevalR, LinearMap.restrict_coe_apply]
    exact hp g g.2
  have h3 : Dw ∈ Algebra.adjoin F {Hw} := by
    refine Algebra.adjoin_le ?_ h1
    rw [Set.singleton_subset_iff, h2]
    exact Polynomial.aeval_mem_adjoin_singleton F Hw
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h3
  rcases h3 with ⟨q, hq⟩
  refine ⟨q, fun f hf => ?_⟩
  have key : Polynomial.aeval ((rT (s * u)).toLinearMap.restrict (hTw (s * u))) q = Dw := hq
  have := congrArg (fun L : Module.End F (MvPolynomial.restrictTotalDegree (ι × ι) F d) =>
    ((L ⟨f, hf⟩ : MvPolynomial.restrictTotalDegree (ι × ι) F d) : MvPolynomial (ι × ι) F)) key
  rw [aevalR, LinearMap.restrict_coe_apply] at this
  rw [← rightDirectionalDerivLinear_apply]
  exact this.symm

end UnipotentExponentialPolynomial

open DeRhamReciprocity.AlgebraicLieAlgebraParts RightDerivationLinearMap UnipotentExponentialPolynomial in
theorem unipotentPartLogarithm_of_parts (hJ : JCm) (hD : TotalDegreeBoundPreserved) (hE : TranslationIsExpOfDerivation) (hL : LogNilpotentIsPolynomialInExp) (hT : TrU) : UnipotentPartLogarithm := by
  intro F ι _ _ _ _ _ h hh
  obtain ⟨s, hs, u, hu, hsu, hc, hsU, hun, hdiag, hrk⟩ := hJ F ι h hh
  refine ⟨AutomorphyLifting.Q.unipotentLog₃ u, ?_, ?_, AutomorphyLifting.Q.TruncatedExpLog.isNilpotent_truncated_log hun, fun a v h2 h1 => logUnipotent_mulVec_ne_zero h s u hsu hsU hrk a v h2 h1⟩
  · rw [AutomorphyLifting.Q.TruncatedExpLog.truncated_log_eq_aeval_logPoly]
    have : u - 1 ∈ Algebra.adjoin F {h} := Subalgebra.sub_mem _ hu (Subalgebra.one_mem _)
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr this)
      (Polynomial.aeval_mem_adjoin_singleton F (u - 1))
  · intro f
    obtain ⟨q, hq⟩ := deriv_log_eq_aeval_rightTranslation hD hE hL s u hun f.totalDegree
      (hT F ι s u hsU hc hdiag (fun d => rightTranslation_unipotent_on_degree hD hE u hun d) f.totalDegree)
    refine ⟨q, ?_⟩
    rw [hsu]
    exact hq f ((MvPolynomial.mem_restrictTotalDegree _ _ f).mpr le_rfl)
end DeRhamReciprocity.AlgebraicGroupJordan
end
end
section

open Polynomial

noncomputable section
namespace DeRhamReciprocity.AlgebraicGroupJordan
namespace PolynomialInductionStep

theorem poly_step {F : Type} [Field F] (w : F[X]) (hw0 : w.coeff 0 = 1) :
    ∀ k : ℕ, ∃ a b : F[X], (X : F[X]) = a.comp (X * w) + X ^ (k + 1) * b := by
  intro k
  induction k with
  | zero => exact ⟨0, 1, by simp⟩
  | succ k ih =>
    obtain ⟨a, b, hab⟩ := ih
    have hb := (X_mul_divX_add b).symm
    have hwk : (w ^ (k + 1)).coeff 0 = 1 := by
      rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, hw0, one_pow]
    have hw := (X_mul_divX_add (w ^ (k + 1))).symm
    rw [hwk, C_1] at hw
    refine ⟨a + C (b.coeff 0) * X ^ (k + 1),
      divX b - C (b.coeff 0) * divX (w ^ (k + 1)), ?_⟩
    rw [add_comp, mul_comp, C_comp, X_pow_comp]
    linear_combination hab + X ^ (k + 1) * hb - C (b.coeff 0) * X ^ (k + 1) * hw

end PolynomialInductionStep

open PolynomialInductionStep in
theorem logNilpotentIsPolynomialInExp_holds : LogNilpotentIsPolynomialInExp := by
  intro F A _ _ _ _ D N hN
  match N, hN with
  | 0, hN =>
    have h1 : (1 : A) = 0 := by simpa using hN
    have : D = 0 := by rw [← mul_one D, h1, mul_zero]
    rw [this]; exact Subalgebra.zero_mem _
  | 1, hN =>
    rw [pow_one] at hN
    rw [hN]; exact Subalgebra.zero_mem _
  | n + 2, hN =>
    set E := ∑ j ∈ Finset.range (n + 2), ((j.factorial : F)⁻¹) • D ^ j with hEdef
    let w : F[X] := ∑ j ∈ Finset.range (n + 1), C (((j + 1).factorial : F)⁻¹) * X ^ j
    have hw0 : w.coeff 0 = 1 := by
      simp [w]
    have hE : aeval D (X * w) = E - 1 := by
      rw [hEdef, Finset.sum_range_succ']
      simp only [w, map_mul, aeval_X, map_sum, aeval_C, map_pow, Nat.factorial_zero, Nat.cast_one,
        inv_one, pow_zero, one_smul, add_sub_cancel_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, pow_succ']
    obtain ⟨a, b, hab⟩ := poly_step w hw0 (n + 1)
    have h2 := congrArg (aeval D) hab
    rw [map_add, map_mul, aeval_comp, map_pow, aeval_X, hN, zero_mul, add_zero, hE] at h2
    rw [h2]
    have hm : E - 1 ∈ Algebra.adjoin F {E} :=
      Subalgebra.sub_mem _ (Algebra.subset_adjoin rfl) (Subalgebra.one_mem _)
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hm) (aeval_mem_adjoin_singleton F (E - 1))
end DeRhamReciprocity.AlgebraicGroupJordan
end
end
section

open MvPolynomial

noncomputable section
namespace DeRhamReciprocity.AlgebraicGroupJordan
namespace DerivationDegreeBound
open DeRhamReciprocity.AlgebraicLieAlgebraParts RightDerivationLinearMap

theorem deg_aeval_mono {F σ : Type} [Field F] (L : σ → MvPolynomial σ F) (hL : ∀ q, (L q).totalDegree ≤ 1)
    (s : σ →₀ ℕ) (c : F) : (aeval L (monomial s c)).totalDegree ≤ s.sum fun _ => id := by
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  unfold Finsupp.prod
  refine (totalDegree_finsetProd _ _).trans ?_
  unfold Finsupp.sum
  refine Finset.sum_le_sum fun i _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  have := Nat.mul_le_mul_left (s i) (hL i)
  simpa using this

theorem deg_aeval {F σ : Type} [Field F] (L : σ → MvPolynomial σ F) (hL : ∀ q, (L q).totalDegree ≤ 1)
    (f : MvPolynomial σ F) : (aeval L f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  exact totalDegree_finsetSum_le fun v hv => (deg_aeval_mono L hL v _).trans (le_totalDegree hv)

theorem deg_lin {F ι : Type} [Field F] [Fintype ι] (g : Matrix ι ι F) (q : ι × ι) :
    (∑ k, X (q.1, k) * C (g k q.2) : MvPolynomial (ι × ι) F).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le fun k _ => (totalDegree_mul _ _).trans (by simp [totalDegree_X, totalDegree_C])

theorem deg_der_mono {F ι : Type} [Field F] [Fintype ι] (g : Matrix ι ι F) (s : ι × ι →₀ ℕ) (c : F) :
    (rightDirectionalDeriv g (monomial s c)).totalDegree ≤ s.sum fun _ => id := by
  unfold rightDirectionalDeriv
  refine totalDegree_finsetSum_le fun q _ => ?_
  rw [pderiv_monomial]
  by_cases hq : s q = 0
  · simp [hq]
  · refine (totalDegree_mul _ _).trans ?_
    have h1 := deg_lin g q
    have h2 := totalDegree_monomial_le (s - Finsupp.single q 1) (c * s q)
    have h3 : ((s - Finsupp.single q 1).sum fun _ => id) + 1 = s.sum fun _ => id := by
      conv_rhs => rw [← tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hq))]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      rfl
    omega

theorem deg_der {F ι : Type} [Field F] [Fintype ι] (g : Matrix ι ι F) (f : MvPolynomial (ι × ι) F) :
    (rightDirectionalDeriv g f).totalDegree ≤ f.totalDegree := by
  rw [← rightDirectionalDerivLinear_apply]
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  exact totalDegree_finsetSum_le fun v hv => (deg_der_mono g v _).trans (le_totalDegree hv)

end DerivationDegreeBound

open DerivationDegreeBound in
theorem totalDegreeBoundPreserved_holds : TotalDegreeBoundPreserved := by
  intro F ι _ _ d g X f hf
  rw [mem_restrictTotalDegree] at hf ⊢
  rw [mem_restrictTotalDegree]
  exact ⟨(deg_aeval _ (deg_lin g) f).trans hf, (deg_der X f).trans hf⟩

end DeRhamReciprocity.AlgebraicGroupJordan
end
end
section

open MvPolynomial

noncomputable section
namespace DeRhamReciprocity.AlgebraicGroupJordan
namespace IteratedDerivationLeibniz
open DeRhamReciprocity.AlgebraicLieAlgebraParts RightDerivationLinearMap DerivationBundling

variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

theorem rightDirectionalDerivLinear_mul (X : Matrix ι ι F) (x y : MvPolynomial (ι × ι) F) :
    rightDirectionalDerivLinear X (x * y) = x * rightDirectionalDerivLinear X y + rightDirectionalDerivLinear X x * y := by
  rw [rightDirectionalDerivLinear_apply, rightDirectionalDerivLinear_apply, rightDirectionalDerivLinear_apply, ← rightDirectionalDerivation_apply, ← rightDirectionalDerivation_apply, ← rightDirectionalDerivation_apply, Derivation.leibniz,
    smul_eq_mul, smul_eq_mul]
  ring

theorem iter_eq (X : Matrix ι ι F) (n : ℕ) (f : MvPolynomial (ι × ι) F) :
    (rightDirectionalDeriv X)^[n] f = ((rightDirectionalDerivLinear X) ^ n) f := by
  rw [Module.End.pow_apply]; rfl

theorem iter_zero (X : Matrix ι ι F) (n : ℕ) : (rightDirectionalDeriv X)^[n] 0 = 0 := by
  rw [iter_eq, map_zero]

theorem iter_add (X : Matrix ι ι F) (n : ℕ) (f g : MvPolynomial (ι × ι) F) :
    (rightDirectionalDeriv X)^[n] (f + g) = (rightDirectionalDeriv X)^[n] f + (rightDirectionalDeriv X)^[n] g := by
  rw [iter_eq, iter_eq, iter_eq, map_add]

theorem iter_after (X : Matrix ι ι F) (f : MvPolynomial (ι × ι) F) (a : ℕ) (h : (rightDirectionalDeriv X)^[a] f = 0)
    (b : ℕ) (hb : a ≤ b) : (rightDirectionalDeriv X)^[b] f = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [add_comm, Function.iterate_add_apply, h, iter_zero]

theorem der_C (X : Matrix ι ι F) (c : F) : rightDirectionalDeriv X (C c) = 0 := by
  simp [rightDirectionalDeriv]

theorem der_X (X : Matrix ι ι F) (q : ι × ι) :
    rightDirectionalDeriv X (MvPolynomial.X q) = ∑ k, MvPolynomial.X (q.1, k) * C (X k q.2) := by
  simp [rightDirectionalDeriv, pderiv_X, Pi.single_apply]

theorem iter_X (X : Matrix ι ι F) (j : ℕ) (q : ι × ι) :
    (rightDirectionalDeriv X)^[j] (MvPolynomial.X q) = ∑ k, MvPolynomial.X (q.1, k) * C ((X ^ j) k q.2) := by
  induction j with
  | zero => simp [Matrix.one_apply]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, ← rightDirectionalDerivLinear_apply, map_sum]
    simp only [rightDirectionalDerivLinear_mul]
    simp only [rightDirectionalDerivLinear_apply, der_C, der_X, mul_zero, zero_add, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pow_succ', Matrix.mul_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [C_mul]
    ring

end IteratedDerivationLeibniz
end DeRhamReciprocity.AlgebraicGroupJordan
end
end
section

open MvPolynomial

noncomputable section
namespace DeRhamReciprocity.AlgebraicGroupJordan
namespace TruncatedExponentialVariables
open DeRhamReciprocity.AlgebraicLieAlgebraParts RightDerivationLinearMap DerivationBundling IteratedDerivationLeibniz

def Good {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι] (X : Matrix ι ι F)
    (f : MvPolynomial (ι × ι) F) (A : ℕ) : Prop :=
  ∀ N, A ≤ N → (rightDirectionalDeriv X)^[N] f = 0 ∧
    rT (AutomorphyLifting.Q.expN X) f = ∑ j ∈ Finset.range N, ((j.factorial : F)⁻¹) • (rightDirectionalDeriv X)^[j] f

variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

theorem good_mono {X : Matrix ι ι F} {f : MvPolynomial (ι × ι) F} {A B : ℕ} (h : Good X f A)
    (hAB : A ≤ B) : Good X f B :=
  fun N hN => h N (hAB.trans hN)

theorem good_zero (X : Matrix ι ι F) (A : ℕ) : Good X 0 A :=
  fun N _ => ⟨iter_zero X N, by simp [iter_zero]⟩

theorem good_add {X : Matrix ι ι F} {f g : MvPolynomial (ι × ι) F} {A : ℕ} (hf : Good X f A)
    (hg : Good X g A) : Good X (f + g) A := by
  intro N hN
  obtain ⟨h1, h2⟩ := hf N hN
  obtain ⟨h3, h4⟩ := hg N hN
  refine ⟨by rw [iter_add, h1, h3, add_zero], ?_⟩
  rw [map_add, h2, h4, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iter_add, smul_add]

theorem good_C (X : Matrix ι ι F) (c : F) : Good X (C c) 1 := by
  have hz : ∀ j, (rightDirectionalDeriv X)^[j + 1] (C c) = 0 := fun j => by
    rw [Function.iterate_succ_apply, der_C, iter_zero]
  intro N hN
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  refine ⟨hz M, ?_⟩
  rw [Finset.sum_range_succ']
  simp [hz, rT]

theorem sum_trunc {M : Type} [AddCommMonoid M] (g : ℕ → M) (K N : ℕ) (h : K ≤ N)
    (hz : ∀ j, K ≤ j → g j = 0) : ∑ j ∈ Finset.range N, g j = ∑ j ∈ Finset.range K, g j := by
  symm
  exact Finset.sum_subset (Finset.range_subset.mpr fun x hx => Finset.mem_range.mpr (by omega))
    fun j _ hj => hz j (by simpa using hj)

theorem good_X (X : Matrix ι ι F) (hX : IsNilpotent X) (q : ι × ι) :
    Good X (MvPolynomial.X q) (Fintype.card ι) := by
  have hK : X ^ Fintype.card ι = 0 := AutomorphyLifting.Q.TruncatedExpLog.pow_card_zero hX
  have hz : ∀ j, Fintype.card ι ≤ j → X ^ j = 0 := fun j hj => pow_eq_zero_of_le hj hK
  intro N hN
  refine ⟨by rw [iter_X, hz N hN]; simp, ?_⟩
  rw [sum_trunc _ _ _ hN (fun j hj => by rw [iter_X, hz j hj]; simp)]
  simp only [iter_X, rT, MvPolynomial.aeval_X, AutomorphyLifting.Q.expN, Matrix.sum_apply, Matrix.smul_apply, map_sum,
    Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_C_mul, smul_eq_mul, C_mul]
  ring

end TruncatedExponentialVariables
end DeRhamReciprocity.AlgebraicGroupJordan
end
end
section

open MvPolynomial

noncomputable section
namespace DeRhamReciprocity.AlgebraicGroupJordan
namespace TruncatedExponentialMonomials
open DeRhamReciprocity.AlgebraicLieAlgebraParts RightDerivationLinearMap DerivationBundling IteratedDerivationLeibniz TruncatedExponentialVariables

variable {F ι : Type} [Field F] [CharZero F] [Fintype ι] [DecidableEq ι]

theorem good_mul {X : Matrix ι ι F} {f g : MvPolynomial (ι × ι) F} {A B : ℕ} (hf : Good X f A)
    (hg : Good X g B) : Good X (f * g) (A + B) := by
  intro N hN
  have hfA : ∀ a, A ≤ a → (rightDirectionalDerivation X)^[a] f = 0 := fun a ha => (hf a ha).1
  have hgB : ∀ b, B ≤ b → (rightDirectionalDerivation X)^[b] g = 0 := fun b hb => (hg b hb).1
  have e := DeRhamReciprocity.DerivationExponentialMul.truncatedExp_derivation_mul (rightDirectionalDerivation X) f g A B N hfA hgB hN
  have l := DeRhamReciprocity.DerivationIterateLeibniz.leib (rightDirectionalDerivLinear X) (rightDirectionalDerivLinear_mul X) N f g
  rw [rightDirectionalDerivation_coe] at e
  refine ⟨?_, ?_⟩
  · show (⇑(rightDirectionalDerivLinear X))^[N] (f * g) = 0
    rw [l]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases h : A ≤ ij.1
    · rw [show (⇑(rightDirectionalDerivLinear X))^[ij.1] f = 0 from (hf _ h).1, zero_mul, smul_zero]
    · rw [show (⇑(rightDirectionalDerivLinear X))^[ij.2] g = 0 from (hg _ (by omega)).1, mul_zero, smul_zero]
  · rw [map_mul, (hf N (by omega)).2, (hg N (by omega)).2, e]

theorem good_X_pow_of_isNilpotent (X : Matrix ι ι F) (hX : IsNilpotent X) (q : ι × ι) (b : ℕ) :
    Good X (MvPolynomial.X q ^ (b + 1)) (Fintype.card ι * (b + 1)) := by
  induction b with
  | zero => simpa using good_X X hX q
  | succ b ih =>
    rw [pow_succ]
    exact good_mono (good_mul ih (good_X X hX q)) (le_of_eq (by ring))

theorem good_monomial (X : Matrix ι ι F) (hX : IsNilpotent X) (s : ι × ι →₀ ℕ) :
    ∀ c : F, Good X (monomial s c) (Fintype.card ι * (s.sum fun _ => id) + 1) := by
  induction s using Finsupp.induction with
  | zero =>
    intro c
    rw [← C_apply]
    simpa using good_C X c
  | single_add a b f _ hb ih =>
    intro c
    have e1 : monomial (Finsupp.single a b + f) c = MvPolynomial.X a ^ b * monomial f c := by
      rw [X_pow_eq_monomial, monomial_mul, one_mul]
    have hsum : ((Finsupp.single a b + f).sum fun _ => id) = b + (f.sum fun _ => id) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      rfl
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hb
    rw [e1, hsum]
    exact good_mono (good_mul (good_X_pow_of_isNilpotent X hX a b') (ih c)) (le_of_eq (by ring))

theorem good_of_mem_restrictTotalDegree (X : Matrix ι ι F) (hX : IsNilpotent X) (d : ℕ) (f : MvPolynomial (ι × ι) F)
    (hf : f ∈ MvPolynomial.restrictTotalDegree (ι × ι) F d) : Good X f (Fintype.card ι * d + 1) := by
  rw [mem_restrictTotalDegree] at hf
  rw [f.as_sum]
  refine Finset.sum_induction _ (fun g => Good X g (Fintype.card ι * d + 1))
    (fun a b ha hb => good_add ha hb) (good_zero X _) fun v hv => ?_
  refine good_mono (good_monomial X hX v _) (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) 1)
  exact (le_totalDegree hv).trans hf

end TruncatedExponentialMonomials

open TruncatedExponentialMonomials in
theorem translationIsExpOfDerivation_holds : TranslationIsExpOfDerivation := by
  intro F ι _ _ _ _ X hX d
  exact ⟨Fintype.card ι * d + 1, fun f hf => good_of_mem_restrictTotalDegree X hX d f hf _ le_rfl⟩

end DeRhamReciprocity.AlgebraicGroupJordan
end
end
section

open scoped Matrix
open Polynomial

noncomputable section
namespace DeRhamReciprocity.HermiteInterpolationAction

variable {F : Type} [Field F]

theorem herm (s : Finset F) (g : F → F) (N : ℕ) :
    ∃ p : F[X], ∀ χ ∈ s, (X - C χ) ^ N ∣ p - C (g χ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert ψ s hψ ih =>
    obtain ⟨p, hp⟩ := ih
    have hc : IsCoprime (∏ χ ∈ s, (X - C χ) ^ N) ((X - C ψ) ^ N) := by
      refine IsCoprime.prod_left fun χ hχ => IsCoprime.pow ?_
      refine isCoprime_X_sub_C_of_isUnit_sub ?_
      exact (sub_ne_zero.2 (fun e => hψ (by rw [← e]; exact hχ))).isUnit
    obtain ⟨u, v, huv⟩ := hc
    refine ⟨p + u * (∏ χ ∈ s, (X - C χ) ^ N) * (C (g ψ) - p), fun χ hχ => ?_⟩
    rcases Finset.mem_insert.1 hχ with rfl | hχ
    · exact ⟨(p - C (g χ)) * v, by linear_combination (C (g χ) - p) * huv⟩
    · have d2 : (X - C χ) ^ N ∣ u * (∏ χ ∈ s, (X - C χ) ^ N) * (C (g ψ) - p) :=
        Dvd.dvd.mul_right (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hχ) u) _
      have := dvd_add (hp χ hχ) d2
      convert this using 1
      ring

theorem toLin_pow {ι : Type} [Fintype ι] [DecidableEq ι] (h : Matrix ι ι F) (a : F) (k : ℕ) (v : ι → F) :
    ((Matrix.toLin' h - a • 1) ^ k) v = ((h - a • 1) ^ k) *ᵥ v := by
  have : Matrix.toLinAlgEquiv' ((h - a • 1) ^ k) = (Matrix.toLin' h - a • 1) ^ k := by
    rw [map_pow, map_sub, map_smul, map_one]; rfl
  rw [← this]; rfl

theorem gen_card {ι : Type} [Fintype ι] [DecidableEq ι] (h : Matrix ι ι F) (a : F) (v : ι → F) (K : ℕ)
    (hv : ((h - a • 1) ^ K) *ᵥ v = 0) : ((h - a • 1) ^ Fintype.card ι) *ᵥ v = 0 := by
  have : v ∈ Module.End.maxGenEigenspace (Matrix.toLin' h) a :=
    (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨K, by rw [toLin_pow h a K v]; exact hv⟩
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.mem_genEigenspace_nat,
    LinearMap.mem_ker, Module.finrank_fintype_fun_eq_card, toLin_pow] at this
  exact this

theorem root_of {ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq F] (h : Matrix ι ι F) (a : F) (v : ι → F) (K : ℕ)
    (hv : ((h - a • 1) ^ K) *ᵥ v = 0) (hv0 : v ≠ 0) : a ∈ h.charpoly.roots.toFinset := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic h).ne_zero, Polynomial.IsRoot,
    Matrix.eval_charpoly]
  by_contra hd
  have e : h - a • 1 = -(Matrix.scalar ι a - h) := by
    rw [neg_sub, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have hu : IsUnit ((h - a • 1) ^ K).det := by
    rw [Matrix.det_pow, e, Matrix.det_neg]
    exact ((isUnit_one.neg.pow _).mul (Ne.isUnit hd)).pow _
  apply hv0
  rw [← Matrix.one_mulVec v, ← Matrix.nonsing_inv_mul _ hu, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

theorem exists_act {ι : Type} [Fintype ι] [DecidableEq ι] (h : Matrix ι ι F) (g : F → F) :
    ∃ X ∈ Algebra.adjoin F {h}, ∀ (a : F) (v : ι → F) (K : ℕ), ((h - a • 1) ^ K) *ᵥ v = 0 →
      X *ᵥ v = g a • v := by
  classical
  obtain ⟨p, hp⟩ := herm h.charpoly.roots.toFinset g (Fintype.card ι)
  refine ⟨Polynomial.aeval h p, ?_, ?_⟩
  · rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩
  intro a v K hv
  by_cases hv0 : v = 0
  · simp [hv0]
  obtain ⟨q, hq⟩ := hp a (root_of h a v K hv hv0)
  have e := congrArg (Polynomial.aeval h) (hq.trans (mul_comm _ _))
  rw [map_sub, aeval_C, map_mul, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, sub_eq_iff_eq_add] at e
  rw [e, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, gen_card h a v K hv, Matrix.mulVec_zero, zero_add,
    Matrix.smul_mulVec, Matrix.one_mulVec]

end DeRhamReciprocity.HermiteInterpolationAction
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.LinearFormDerivation
open DeRhamReciprocity.AlgebraicLieAlgebraParts

variable {F ι : Type} [Field F] [Fintype ι]

def lin (i : ι) (c : ι → F) : MvPolynomial (ι × ι) F := ∑ j, c j • MvPolynomial.X (i, j)

theorem lin_add (i : ι) (c d : ι → F) : lin i (c + d) = lin i c + lin i d := by
  simp [lin, add_smul, Finset.sum_add_distrib]

theorem lin_smul (i : ι) (r : F) (c : ι → F) : lin i (r • c) = r • lin i c := by
  simp [lin, Finset.smul_sum, smul_smul]

theorem lin_sub (i : ι) (c d : ι → F) : lin i (c - d) = lin i c - lin i d := by
  simp [lin, sub_smul, Finset.sum_sub_distrib]

theorem lin_zero (i : ι) : lin i (0 : ι → F) = 0 := by simp [lin]

theorem lin_single [DecidableEq ι] (i j : ι) : lin i (Pi.single j (1 : F)) = MvPolynomial.X (i, j) := by
  simp [lin, Pi.single_apply]

theorem rT_lin_eq_lin_mulVec (h : Matrix ι ι F) (i : ι) (c : ι → F) : rT h (lin i c) = lin i (h *ᵥ c) := by
  simp only [lin, rT, map_sum, map_smul, MvPolynomial.aeval_X, Finset.smul_sum, Matrix.mulVec, dotProduct,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [MvPolynomial.smul_eq_C_mul, map_mul]; ring

theorem rightDirectionalDeriv_add (M : Matrix ι ι F) (f g : MvPolynomial (ι × ι) F) : rightDirectionalDeriv M (f + g) = rightDirectionalDeriv M f + rightDirectionalDeriv M g := by
  simp [rightDirectionalDeriv, mul_add, Finset.sum_add_distrib]

theorem rightDirectionalDeriv_smul (M : Matrix ι ι F) (r : F) (f : MvPolynomial (ι × ι) F) : rightDirectionalDeriv M (r • f) = r • rightDirectionalDeriv M f := by
  simp [rightDirectionalDeriv, Finset.smul_sum]

theorem rightDirectionalDeriv_zero (M : Matrix ι ι F) : rightDirectionalDeriv M (0 : MvPolynomial (ι × ι) F) = 0 := by simp [rightDirectionalDeriv]

theorem rightDirectionalDeriv_C (M : Matrix ι ι F) (r : F) : rightDirectionalDeriv M (MvPolynomial.C r : MvPolynomial (ι × ι) F) = 0 := by
  simp [rightDirectionalDeriv]

theorem rightDirectionalDeriv_mul (M : Matrix ι ι F) (f g : MvPolynomial (ι × ι) F) :
    rightDirectionalDeriv M (f * g) = rightDirectionalDeriv M f * g + f * rightDirectionalDeriv M g := by
  unfold rightDirectionalDeriv
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem rightDirectionalDeriv_X [DecidableEq ι] (M : Matrix ι ι F) (p : ι × ι) :
    rightDirectionalDeriv M (MvPolynomial.X p) = ∑ k, MvPolynomial.X (p.1, k) * MvPolynomial.C (M k p.2) := by
  rw [rightDirectionalDeriv, Finset.sum_eq_single p]
  · simp
  · intro q _ hq; rw [MvPolynomial.pderiv_X_of_ne hq.symm, mul_zero]
  · intro hp; exact absurd (Finset.mem_univ p) hp

theorem rightDirectionalDeriv_linearForm [DecidableEq ι] (M : Matrix ι ι F) (i : ι) (c : ι → F) : rightDirectionalDeriv M (lin i c) = lin i (M *ᵥ c) := by
  rw [← rT_lin_eq_lin_mulVec]
  simp only [lin, map_sum, map_smul]
  have hs : ∀ (f : ι → MvPolynomial (ι × ι) F), rightDirectionalDeriv M (∑ j, f j) = ∑ j, rightDirectionalDeriv M (f j) := by
    intro f
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp [rightDirectionalDeriv_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rightDirectionalDeriv_add, ih]
  rw [hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rightDirectionalDeriv_smul, rightDirectionalDeriv_X, rT, MvPolynomial.aeval_X]

end DeRhamReciprocity.LinearFormDerivation
end
end
section

open scoped Matrix
open Polynomial

noncomputable section
namespace DeRhamReciprocity.UnitHomZeroExtension
open DeRhamReciprocity.AlgebraicLieAlgebraParts DeRhamReciprocity.LinearFormDerivation

variable {F : Type} [Field F]

section
variable {A : Type} [CommRing A] [Algebra F A] (φ : A →ₐ[F] A)

theorem gm_step (χ ψ : F) (f g : A) :
    (φ.toLinearMap - (χ * ψ) • 1) (f * g) =
      ((φ.toLinearMap - χ • 1) f) * φ g + χ • (f * (φ.toLinearMap - ψ • 1) g) := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, AlgHom.toLinearMap_apply, map_mul]
  simp only [Algebra.smul_def, map_mul]
  ring

theorem comm_pow (ψ : F) (M : ℕ) (g : A) :
    ((φ.toLinearMap - ψ • 1 : Module.End F A) ^ M) (φ g) = φ (((φ.toLinearMap - ψ • 1 : Module.End F A) ^ M) g) := by
  have hc : Commute φ.toLinearMap ((φ.toLinearMap - ψ • 1) ^ M) :=
    ((Commute.refl _).sub_right ((Commute.one_right _).smul_right ψ)).pow_right M
  have := LinearMap.congr_fun hc g
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply] at this
  exact this.symm

theorem gm (χ ψ : F) : ∀ k N M (f g : A), N + M ≤ k → ((φ.toLinearMap - χ • 1 : Module.End F A) ^ N) f = 0 →
    ((φ.toLinearMap - ψ • 1 : Module.End F A) ^ M) g = 0 →
      ((φ.toLinearMap - (χ * ψ) • 1 : Module.End F A) ^ k) (f * g) = 0 := by
  intro k
  induction k with
  | zero =>
    intro N M f g hk hf _
    obtain rfl : N = 0 := by omega
    rw [pow_zero, Module.End.one_apply] at hf ⊢
    rw [hf, zero_mul]
  | succ k ih =>
    intro N M f g hk hf hg
    rcases N with _ | N
    · rw [pow_zero, Module.End.one_apply] at hf; rw [hf, zero_mul, map_zero]
    rcases M with _ | M
    · rw [pow_zero, Module.End.one_apply] at hg; rw [hg, mul_zero, map_zero]
    rw [pow_succ, Module.End.mul_apply, gm_step, map_add, map_smul]
    have h1 := ih N (M + 1) _ (φ g) (by omega) (by rw [← Module.End.mul_apply, ← pow_succ]; exact hf)
      (by rw [comm_pow, hg, map_zero])
    have h2 := ih (N + 1) M f _ (by omega) hf (by rw [← Module.End.mul_apply, ← pow_succ]; exact hg)
    rw [h1, h2, smul_zero, add_zero]

end

open Classical in
def lx (l : Additive Fˣ →+ F) (a : F) : F := if ha : a = 0 then 0 else l (Additive.ofMul (Units.mk0 a ha))

theorem additiveExtension_mul (l : Additive Fˣ →+ F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : lx l (a * b) = lx l a + lx l b := by
  simp only [lx, ha, hb, mul_ne_zero ha hb, dif_neg, not_false_eq_true]
  rw [← map_add, ← ofMul_mul, Units.mk0_mul]

theorem additiveExtension_one (l : Additive Fˣ →+ F) : lx l 1 = 0 := by
  simp [lx]

theorem lx_coe_units (l : Additive Fˣ →+ F) (a : Fˣ) : lx l a = l (Additive.ofMul a) := by
  simp [lx]

end DeRhamReciprocity.UnitHomZeroExtension
end
end
section

open scoped Matrix
open Polynomial

noncomputable section
namespace DeRhamReciprocity.WeightSpaceProducts
open DeRhamReciprocity.AlgebraicLieAlgebraParts DeRhamReciprocity.LinearFormDerivation DeRhamReciprocity.UnitHomZeroExtension

variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

def IsGenEigenvectorWithDerivWeight (h Y : Matrix ι ι F) (l : Additive Fˣ →+ F) (f : MvPolynomial (ι × ι) F) : Prop :=
  ∃ χ : F, χ ≠ 0 ∧ (∃ N, (((rT h).toLinearMap - χ • 1 : Module.End F _) ^ N) f = 0) ∧ rightDirectionalDeriv Y f = lx l χ • f

theorem wt_mul {h Y : Matrix ι ι F} {l : Additive Fˣ →+ F} {f g : MvPolynomial (ι × ι) F}
    (hf : IsGenEigenvectorWithDerivWeight h Y l f) (hg : IsGenEigenvectorWithDerivWeight h Y l g) : IsGenEigenvectorWithDerivWeight h Y l (f * g) := by
  obtain ⟨χ, hχ, ⟨N, hN⟩, hd⟩ := hf
  obtain ⟨ψ, hψ, ⟨M, hM⟩, he⟩ := hg
  refine ⟨χ * ψ, mul_ne_zero hχ hψ, ⟨N + M, gm (rT h) χ ψ _ N M f g le_rfl hN hM⟩, ?_⟩
  rw [rightDirectionalDeriv_mul, hd, he, additiveExtension_mul l hχ hψ, add_smul, smul_mul_assoc, mul_smul_comm]

theorem wt_C (h Y : Matrix ι ι F) (l : Additive Fˣ →+ F) (r : F) : IsGenEigenvectorWithDerivWeight h Y l (MvPolynomial.C r) := by
  refine ⟨1, one_ne_zero, ⟨1, ?_⟩, ?_⟩
  · simp [rT]
  · rw [rightDirectionalDeriv_C, additiveExtension_one, zero_smul]

theorem tpow_lin_eq_lin (h : Matrix ι ι F) (a : F) (i : ι) : ∀ (K : ℕ) (c : ι → F),
    (((rT h).toLinearMap - a • 1 : Module.End F _) ^ K) (lin i c) = lin i (((h - a • 1) ^ K) *ᵥ c)
  | 0, c => by simp
  | K + 1, c => by
    rw [pow_succ, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      AlgHom.toLinearMap_apply, rT_lin_eq_lin_mulVec, ← lin_smul, ← lin_sub, tpow_lin_eq_lin h a i K, pow_succ, ← Matrix.mulVec_mulVec,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem mul_mem_span_weightVectors {h Y : Matrix ι ι F} {l : Additive Fˣ →+ F} {f g : MvPolynomial (ι × ι) F}
    (hf : f ∈ Submodule.span F {f | IsGenEigenvectorWithDerivWeight h Y l f}) (hg : g ∈ Submodule.span F {f | IsGenEigenvectorWithDerivWeight h Y l f}) :
    f * g ∈ Submodule.span F {f | IsGenEigenvectorWithDerivWeight h Y l f} := by
  have := Submodule.mul_mem_mul hf hg
  rw [Submodule.span_mul_span] at this
  exact Submodule.span_mono (Set.mul_subset_iff.2 fun x hx y hy => wt_mul hx hy) this

theorem unit_ker {h : Matrix ι ι F} (hu : IsUnit h) (K : ℕ) (c : ι → F) (hc : (h ^ K) *ᵥ c = 0) : c = 0 := by
  obtain ⟨u, hu'⟩ := hu.pow K
  rw [← Matrix.one_mulVec c, ← Units.inv_mul u, ← Matrix.mulVec_mulVec, hu', hc, Matrix.mulVec_zero]

end DeRhamReciprocity.WeightSpaceProducts
end
end
section

open scoped Matrix
open Polynomial

noncomputable section
namespace DeRhamReciprocity.SemisimplePartLieAlgebra
open DeRhamReciprocity.AlgebraicLieAlgebraParts DeRhamReciprocity.LinearFormDerivation DeRhamReciprocity.UnitHomZeroExtension DeRhamReciprocity.WeightSpaceProducts

variable {F ι : Type} [Field F] [IsAlgClosed F] [Fintype ι] [DecidableEq ι]

theorem var_mem {h Y : Matrix ι ι F} {l : Additive Fˣ →+ F} (hu : IsUnit h)
    (hY : ∀ (a : F) (v : ι → F) (K : ℕ), ((h - a • 1) ^ K) *ᵥ v = 0 → Y *ᵥ v = lx l a • v) (i j : ι) :
    MvPolynomial.X (i, j) ∈ Submodule.span F {f | IsGenEigenvectorWithDerivWeight h Y l f} := by
  rw [← lin_single]
  have hmem : (Pi.single j 1 : ι → F) ∈ ⨆ μ, Module.End.maxGenEigenspace (Matrix.toLin' h) μ := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]; trivial
  refine Submodule.iSup_induction _ (motive := fun c => lin i c ∈ Submodule.span F {f | IsGenEigenvectorWithDerivWeight h Y l f}) hmem ?_ ?_ ?_
  · intro μ c hc
    obtain ⟨K, hK⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hc
    rw [DeRhamReciprocity.HermiteInterpolationAction.toLin_pow] at hK
    by_cases hμ : μ = 0
    · subst hμ
      rw [unit_ker hu K c (by simpa using hK), lin_zero]; exact zero_mem _
    · refine Submodule.subset_span ⟨μ, hμ, ⟨K, by rw [tpow_lin_eq_lin, hK, lin_zero]⟩, ?_⟩
      rw [rightDirectionalDeriv_linearForm, hY μ c K hK, lin_smul]
  · rw [lin_zero]; exact zero_mem _
  · intro c d hc hd; rw [lin_add]; exact add_mem hc hd

theorem all_mem {h Y : Matrix ι ι F} {l : Additive Fˣ →+ F} (hu : IsUnit h)
    (hY : ∀ (a : F) (v : ι → F) (K : ℕ), ((h - a • 1) ^ K) *ᵥ v = 0 → Y *ᵥ v = lx l a • v)
    (f : MvPolynomial (ι × ι) F) : f ∈ Submodule.span F {f | IsGenEigenvectorWithDerivWeight h Y l f} := by
  induction f using MvPolynomial.induction_on with
  | C r => exact Submodule.subset_span (wt_C h Y l r)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p q hp => exact mul_mem_span_weightVectors hp (var_mem hu hY q.1 q.2)

omit [IsAlgClosed F] [DecidableEq ι] in
theorem pol_of_mem {h Y : Matrix ι ι F} {l : Additive Fˣ →+ F} (f : MvPolynomial (ι × ι) F)
    (hf : f ∈ Submodule.span F {f | IsGenEigenvectorWithDerivWeight h Y l f}) : ∃ (s : Finset F) (N : ℕ), ∀ p : F[X],
      (∀ χ ∈ s, (X - C χ) ^ N ∣ p - C (lx l χ)) → Polynomial.aeval (rT h).toLinearMap p f = rightDirectionalDeriv Y f := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨χ, _, ⟨N, hN⟩, hd⟩ := hf
    refine ⟨{χ}, N, fun p hp => ?_⟩
    obtain ⟨q, hq⟩ := hp χ (Finset.mem_singleton_self χ)
    have e := congrArg (Polynomial.aeval (rT h).toLinearMap) (hq.trans (mul_comm _ _))
    rw [map_sub, aeval_C, map_mul, map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, sub_eq_iff_eq_add] at e
    rw [e, LinearMap.add_apply, Module.End.mul_apply, hN, map_zero, zero_add, hd, LinearMap.smul_apply,
      Module.End.one_apply]
  | zero => exact ⟨∅, 0, fun p _ => by rw [map_zero, rightDirectionalDeriv_zero]⟩
  | add f g _ _ hf hg =>
    obtain ⟨s, N, hs⟩ := hf
    obtain ⟨s', N', hs'⟩ := hg
    refine ⟨s ∪ s', max N N', fun p hp => ?_⟩
    rw [map_add, rightDirectionalDeriv_add,
      hs p fun χ hχ => (pow_dvd_pow _ (le_max_left _ _)).trans (hp χ (Finset.mem_union_left _ hχ)),
      hs' p fun χ hχ => (pow_dvd_pow _ (le_max_right _ _)).trans (hp χ (Finset.mem_union_right _ hχ))]
  | smul r f _ hf =>
    obtain ⟨s, N, hs⟩ := hf
    exact ⟨s, N, fun p hp => by rw [map_smul, rightDirectionalDeriv_smul, hs p hp]⟩

theorem semisimplePartLogarithm_proof : SemisimplePartLogarithm := by
  intro F ι _ _ _ _ _ h hu l
  obtain ⟨Y, hYa, hY⟩ := DeRhamReciprocity.HermiteInterpolationAction.exists_act h (lx l)
  refine ⟨Y, hYa, fun f => ?_, fun a v N hv => by rw [hY a v N hv, lx_coe_units]⟩
  obtain ⟨s, N, hs⟩ := pol_of_mem f (all_mem hu hY f)
  obtain ⟨p, hp⟩ := DeRhamReciprocity.HermiteInterpolationAction.herm s (lx l) N
  exact ⟨p, (hs p hp).symm⟩

end DeRhamReciprocity.SemisimplePartLieAlgebra
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.LieAlgebraVanishingIdeal
open DeRhamReciprocity.AlgebraicLieAlgebraParts

variable {F : Type} [Field F]

theorem eval_rightTranslation {ι : Type} [Fintype ι] (h M : Matrix ι ι F) (f : MvPolynomial (ι × ι) F) :
    MvPolynomial.eval (fun q => M q.1 q.2) (rT h f) = MvPolynomial.eval (fun q => (M * h) q.1 q.2) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [rT]
  | add p q hp hq => simp_all
  | mul_X p q hp =>
    simp only [map_mul]
    rw [hp]
    simp [rT, Matrix.mul_apply]

theorem rightTranslation_mem_vanishingPolynomials {ι : Type} [Fintype ι] [DecidableEq ι] (H : Subgroup (GL ι F)) (h : GL ι F) (hh : h ∈ H)
    (f : MvPolynomial (ι × ι) F) (hf : f ∈ VanishingPolynomials ((fun g : GL ι F => g.val) '' H)) :
    rT h.val f ∈ VanishingPolynomials ((fun g : GL ι F => g.val) '' H) := by
  rintro x ⟨g, hg, rfl⟩
  rw [eval_rightTranslation]
  exact hf _ ⟨g * h, H.mul_mem hg hh, by simp⟩

theorem van_pow {ι : Type} [Fintype ι] [DecidableEq ι] (H : Subgroup (GL ι F)) (h : GL ι F) (hh : h ∈ H) (n : ℕ)
    (f : MvPolynomial (ι × ι) F) (hf : f ∈ VanishingPolynomials ((fun g : GL ι F => g.val) '' H)) :
    ((rT h.val).toLinearMap ^ n) f ∈ VanishingPolynomials ((fun g : GL ι F => g.val) '' H) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact rightTranslation_mem_vanishingPolynomials H h hh _ ih

theorem van_aeval {ι : Type} [Fintype ι] [DecidableEq ι] (H : Subgroup (GL ι F)) (h : GL ι F) (hh : h ∈ H)
    (p : Polynomial F) (f : MvPolynomial (ι × ι) F) (hf : f ∈ VanishingPolynomials ((fun g : GL ι F => g.val) '' H)) :
    Polynomial.aeval (rT h.val).toLinearMap p f ∈ VanishingPolynomials ((fun g : GL ι F => g.val) '' H) := by
  intro x hx
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [LinearMap.smul_apply, MvPolynomial.smul_eval]
  rw [van_pow H h hh i f hf x hx, mul_zero]

theorem lie_of_pol {ι : Type} [Fintype ι] [DecidableEq ι] (H : Subgroup (GL ι F)) (h : GL ι F) (hh : h ∈ H)
    (X : Matrix ι ι F) (hX : AlgebraicLieAlgebraParts.IsPolynomialInRightTranslation h.val X) : X ∈ ZariskiLieAlgebra ((fun g : GL ι F => g.val) '' H) := by
  intro f hf
  obtain ⟨p, hp⟩ := hX f
  rw [hp]
  exact van_aeval H h hh p f hf

def IsBlockDiagonalEntrywise {m n : ℕ} (Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F) : Prop :=
  (∀ i j, Y (Sum.inl i) (Sum.inr j) = 0) ∧ ∀ i j, Y (Sum.inr i) (Sum.inl j) = 0

def lift {m n : ℕ} (v : Fin m → F) : Fin m ⊕ Fin n → F := Sum.elim v 0

variable {m n : ℕ}

theorem bd_adjoin (h : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F) (hh : IsBlockDiagonalEntrywise h) {X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F}
    (hX : X ∈ Algebra.adjoin F {h}) : IsBlockDiagonalEntrywise X := by
  induction hX using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact hh
  | algebraMap r => constructor <;> intro i j <;> simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ hx hy => constructor <;> intro i j <;> simp [hx.1, hy.1, hx.2, hy.2]
  | mul x y _ _ hx hy =>
    constructor <;> intro i j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, hx.1, hy.1, hx.2, hy.2]

theorem lift_mulVec {Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F} (hY : IsBlockDiagonalEntrywise Y) (v : Fin m → F) :
    Y *ᵥ lift (n := n) v = lift (Y.toBlocks₁₁ *ᵥ v) := by
  funext i
  cases i with
  | inl i => simp [lift, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₁₁]
  | inr i => simp [lift, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hY.2]

theorem lift_pow {Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F} (hY : IsBlockDiagonalEntrywise Y) (N : ℕ) (v : Fin m → F) :
    (Y ^ N) *ᵥ lift (n := n) v = lift ((Y.toBlocks₁₁ ^ N) *ᵥ v) := by
  induction N generalizing v with
  | zero => funext i; cases i <;> simp [lift]
  | succ N ih => rw [pow_succ, ← Matrix.mulVec_mulVec, lift_mulVec hY, ih, pow_succ, Matrix.mulVec_mulVec]

theorem lift_inj {v w : Fin m → F} (e : lift (n := n) v = lift w) : v = w :=
  funext fun i => congrFun e (Sum.inl i)

theorem lift_smul (c : F) (v : Fin m → F) : c • lift (n := n) v = lift (c • v) := by
  funext i; cases i <;> simp [lift]

theorem lift_zero : lift (n := n) (0 : Fin m → F) = 0 := by
  funext i; cases i <;> simp [lift]

theorem bd_sub {h : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F} (hh : IsBlockDiagonalEntrywise h) (a : F) : IsBlockDiagonalEntrywise (h - a • 1) := by
  constructor <;> intro i j <;> simp [hh.1, hh.2]

theorem blk_sub (h : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F) (a : F) :
    (h - a • 1).toBlocks₁₁ = h.toBlocks₁₁ - a • 1 := by
  ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]

theorem toB {Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) F} (hY : IsBlockDiagonalEntrywise Y) : Y.toBlocks₁₂ = 0 ∧ Y.toBlocks₂₁ = 0 :=
  ⟨by ext i j; simp [Matrix.toBlocks₁₂, hY.1], by ext i j; simp [Matrix.toBlocks₂₁, hY.2]⟩

theorem logarithmInZariskiLieAlgebra_of (hS : SemisimplePartLogarithm) (hN : UnipotentPartLogarithm) (hD : EigenvalueRatioNotRootOfUnity) (hA : AdditiveMapDetectsInfiniteOrder) : LogarithmInZariskiLieAlgebra := by
  intro F _ _ _ m n H h hh h12 h21 hnt
  have hbd : IsBlockDiagonalEntrywise h.val := ⟨fun i j => by simpa [Matrix.toBlocks₁₂] using congrFun (congrFun h12 i) j,
    fun i j => by simpa [Matrix.toBlocks₂₁] using congrFun (congrFun h21 i) j⟩
  have hu : IsUnit h.val := Units.isUnit h
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact absurd (Matrix.ext fun i => i.elim0) (hnt 1 one_pos 0)
    · exact hm
  have hAu : IsUnit h.val.toBlocks₁₁ := by
    have e : h.val = Matrix.fromBlocks h.val.toBlocks₁₁ 0 0 h.val.toBlocks₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks h.val]
      rw [h12, h21]
    have := (Matrix.isUnit_iff_isUnit_det _).1 hu
    rw [e, Matrix.det_fromBlocks_zero₂₁] at this
    exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left this)
  obtain ⟨X, hXa, hXp, hXn, hXr⟩ := hN F _ h.val hu
  have hXb := bd_adjoin h.val hbd hXa
  by_cases hXs : ∀ c : F, X.toBlocks₁₁ ≠ c • 1
  · exact ⟨X, lie_of_pol H h hh X hXp, (toB hXb).1, (toB hXb).2, hXs⟩
  push_neg at hXs
  obtain ⟨c, hc⟩ := hXs
  obtain ⟨N, hN0⟩ := hXn
  have hc0 : c = 0 := by
    have e := congrFun (lift_pow hXb N (Pi.single (⟨0, hm⟩ : Fin m) (1 : F))) (Sum.inl ⟨0, hm⟩)
    simp [hN0, hc, lift, smul_pow] at e
    exact pow_eq_zero_iff'.1 e.symm |>.1
  have hnr : ∀ (a : F) (v : Fin m → F), ((h.val.toBlocks₁₁ - a • 1) ^ 2) *ᵥ v = 0 →
      (h.val.toBlocks₁₁ - a • 1) *ᵥ v = 0 := by
    intro a v h2
    by_contra h1
    refine hXr a (lift v) (by rw [lift_pow (bd_sub hbd a), blk_sub, h2, lift_zero]) ?_ ?_
    · rw [lift_mulVec (bd_sub hbd a), blk_sub]
      exact fun e => h1 (lift_inj (e.trans lift_zero.symm))
    · rw [lift_mulVec hXb, hc, hc0, zero_smul, Matrix.zero_mulVec, lift_zero]
  obtain ⟨a, b, v, w, hv, hw, hav, hbw, hab⟩ := hD F m _ hAu hnr hnt
  obtain ⟨l, hl⟩ := hA F (a / b) hab
  obtain ⟨Y, hYa, hYp, hYe⟩ := hS F _ h.val hu l
  have hYb := bd_adjoin h.val hbd hYa
  have eig : ∀ (a : Fˣ) (v : Fin m → F), h.val.toBlocks₁₁ *ᵥ v = (a : F) • v →
      Y.toBlocks₁₁ *ᵥ v = l (Additive.ofMul a) • v := by
    intro a v hv
    have := hYe a (lift v) 1 (by
      rw [pow_one, lift_mulVec (bd_sub hbd _), blk_sub, Matrix.sub_mulVec, hv, Matrix.smul_mulVec,
        Matrix.one_mulVec, sub_self, lift_zero])
    rw [lift_mulVec hYb, lift_smul] at this
    exact lift_inj this
  refine ⟨Y, lie_of_pol H h hh Y hYp, (toB hYb).1, (toB hYb).2, fun c hc => hl ?_⟩
  have e1 := eig a v hav
  have e2 := eig b w hbw
  rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec] at e1 e2
  have c1 : c = l (Additive.ofMul a) := smul_left_injective F hv e1
  have c2 : c = l (Additive.ofMul b) := smul_left_injective F hw e2
  rw [ofMul_div, map_sub, ← c1, ← c2, sub_self]

end DeRhamReciprocity.LieAlgebraVanishingIdeal
end
end
section

namespace DeRhamReciprocity.AlgebraicLieAlgebraParts

theorem semisimplePartLogarithm_holds : SemisimplePartLogarithm := DeRhamReciprocity.SemisimplePartLieAlgebra.semisimplePartLogarithm_proof

end DeRhamReciprocity.AlgebraicLieAlgebraParts

namespace DeRhamReciprocity.LieAlgebraConclusion

theorem logarithmInZariskiLieAlgebra_of_parts (hN : DeRhamReciprocity.AlgebraicLieAlgebraParts.UnipotentPartLogarithm) (hD : DeRhamReciprocity.AlgebraicLieAlgebraParts.EigenvalueRatioNotRootOfUnity) (hA : DeRhamReciprocity.AlgebraicLieAlgebraParts.AdditiveMapDetectsInfiniteOrder) : DeRhamReciprocity.LogarithmInZariskiLieAlgebra :=
  DeRhamReciprocity.LieAlgebraVanishingIdeal.logarithmInZariskiLieAlgebra_of DeRhamReciprocity.AlgebraicLieAlgebraParts.semisimplePartLogarithm_holds hN hD hA

end DeRhamReciprocity.LieAlgebraConclusion

end
