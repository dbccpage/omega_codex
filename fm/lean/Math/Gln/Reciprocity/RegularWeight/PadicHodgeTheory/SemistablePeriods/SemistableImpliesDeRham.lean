import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.SenTheorem
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Realisation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Integrality
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Minors.OrthogonalIdempotentBasis
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin Polynomial

namespace SemistableCompatibility.T
variable (p : ℕ) [Fact p.Prime]
def SStMax : Prop := ∀ (n : ℕ) (E : PadicCoeffField p) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) (OE E)),
  FiniteDimensional ℚ_[p] E → IsRepL H (toL ρ) → (SSt H (toL ρ) ↔
    ∃ (E' : PadicCoeffField p) (h : E ≤ E') (P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E'))) (c d : ℕ),
      FiniteDimensional ℚ_[p] E' ∧ P * Q = tSp p (OE E') ^ c • (1 : Matrix (Fin n) (Fin n) _) ∧ ∀ g ∈ H,
        (ρ g).val.map ((coeffToPolynomialPeriods p (OE E')).comp (inc h).toRingHom) * P.map (galoisActionPolynomial _ g) =
          (C (W.zB p (OE E') (chi g)) : SemistablePeriodRing₂ p (OE E')) ^ d • P)
def IntP1 : Prop := ∀ (E : PadicCoeffField p) (n h : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) (OE E)),
  FiniteDimensional ℚ_[p] E → IsRepL H (toL ρ) → (IsSemistableBoundedWeights H ρ h ↔ SWt H (toL ρ) (Set.Icc 0 h))
def RealN1 : Prop := ∀ (n : ℕ) (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E')
  (lam : Sg E → Fin n → ℕ) (δ : Dat lam (inc h)) N H ρ, FiniteDimensional ℚ_[p] E' → GalN δ N H ρ →
  SSt H (toL ρ) ∧ DeR H (toL ρ) ∧ ∀ (γ : Γ p) (σ : Sg E), (∀ a : E, γ (σ a) = a) →
    HasHT H (toL ρ) γ (Finset.univ.val.map fun l => (lam σ l : ℤ))
def WeilDeligneOfPeriodMatrix : Prop := ∀ (E : PadicCoeffField p) (n c : ℕ) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) (OE E))
  (P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E))) (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))),
  FiniteDimensional ℚ_[p] E → IsRepL H (toL ρ) → HasInvariantPeriodColumns H ρ P →
  P * Q = tSp p (OE E) ^ c • (1 : Matrix (Fin n) (Fin n) _) → (P.map fun f => derivative f) = -(P * N.map C) →
  ∃ r N₀, IsWeilDeligneRepOf H (toL ρ) r N₀ ∧ (∀ J, RkLe J N ↔ RkLe J N₀) ∧
    (∀ J, RkLe J ((P.map fun f => derivative f : Matrix (Fin n) (Fin n) _) * Q) ↔ RkLe J N₀) ∧
    ∀ J : Matrix (Fin n) (Fin n) ℤ, TyN J N ↔ ∀ i, (N₀ ^ i).rank = rkJ J i
end SemistableCompatibility.T
end
section

open Polynomial
open scoped TensorProduct Matrix

namespace SemistableCompatibility
namespace AdmissibleOfSemistable
open PadicHodge PadicHodge.W BreuilKisin
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable (A : Type) [CommRing A] [Algebra ℤ_[p] A]
def galoisPolyHom (g : Γ p) : (BmaxInvertT p A)[X] →ₐ[ℤ_[p]] (BmaxInvertT p A)[X] :=
  eval₂AlgHom ((IsScalarTower.toAlgHom ℤ_[p] (BmaxInvertT p A) (BmaxInvertT p A)[X]).comp (σT A g))
    (X + C (bT p A (logKummerCocycle A g))) fun _ => Commute.all _ _
def bstToPoly : Bst p →ₐ[ℤ_[p]] (BmaxInvertT p A)[X] :=
  eval₂AlgHom ((IsScalarTower.toAlgHom ℤ_[p] (BmaxInvertT p A) (BmaxInvertT p A)[X]).comp (βT A)) X fun _ => Commute.all _ _
variable {A}
theorem galoisPolyHom_C (g : Γ p) (y) : galoisPolyHom A g (C y) = C (σT A g y) := eval₂_C _ _
theorem galoisPolyHom_X (g : Γ p) : galoisPolyHom A g X = X + C (bT p A (logKummerCocycle A g)) := eval₂_X _ _
theorem bstToPoly_C (y : Bcris p) : bstToPoly A (C y) = C (βT A y) := eval₂_C _ _
theorem bstToPoly_X : bstToPoly A (X : Bst p) = X := eval₂_X _ _
theorem galoisActionBst_C (g : Γ p) (y) : σS g (C y) = C (σB g y) := eval₂_C _ _
theorem bstToPoly_σ (g : Γ p) (y : Bst p) : bstToPoly A (σS g y) = galoisPolyHom A g (bstToPoly A y) := by
  refine RingHom.congr_fun (Polynomial.ringHom_ext' (f := (bstToPoly A).toRingHom.comp (σS g).toRingHom)
    (g := (galoisPolyHom A g).toRingHom.comp (bstToPoly A).toRingHom) (RingHom.ext fun b => ?_) ?_) y
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [galoisActionBst_C, bstToPoly_C, bstToPoly_C, galoisPolyHom_C, βT_σ]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [galois_bst_X, map_add, bstToPoly_X, bstToPoly_C, galoisPolyHom_X, βT_c]
    rfl
end

theorem exists_invariant_periodMatrix_polynomial {n : ℕ} (E : PadicCoeffField p) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) (OE E)) [FiniteDimensional ℚ_[p] E]
    (h : Adm σS H (toL ρ)) : ∃ (E' : PadicCoeffField p) (h : E ≤ E') (W : GL (Fin n) (BmaxInvertT p (OE E'))[X]),
      FiniteDimensional ℚ_[p] E' ∧ ∀ g ∈ H, (ρ g).val.map ((C.comp (bT p _)).comp ((rB p _).comp ((aR p _).comp
        (inc h).toRingHom))) * W.val.map (galoisPolyHom _ g) = W.val := by
  obtain ⟨W, hW⟩ := h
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
  obtain ⟨F, hF⟩ : ∃ F : E' ⊗[ℤ_[p]] Bst p →+* (BmaxInvertT p (OE E'))[X], ∀ a b, F (a ⊗ₜ b) = C (j a) * bstToPoly _ b :=
    ⟨(Algebra.TensorProduct.productMap ja (bstToPoly _)).toRingHom, fun _ _ => rfl⟩
  let U : Matrix (Fin n) (Fin n) _ := fun a b => y (true, a, b)
  let V : Matrix (Fin n) (Fin n) _ := fun a b => y (false, a, b)
  have hU : U.map (eQ E') = W.val := by ext a b; exact hy (true, a, b)
  have hV : V.map (eQ E') = W⁻¹.val := by ext a b; exact hy (false, a, b)
  have inj := Matrix.map_injective (m := Fin n) (n := Fin n) (eQ_inj (B := Bst p) E')
  have UV : U * V = 1 := inj (by simp [Matrix.map_mul, hU, hV])
  have h1 : U.map F * V.map F = 1 := by rw [← Matrix.map_mul, UV]; simp
  refine ⟨E', le, ⟨_, _, h1, mul_eq_one_comm.1 h1⟩, fd, fun g hg => ?_⟩
  let s := Algebra.TensorProduct.map (AlgHom.id ℤ_[p] E') (σS g)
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
section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem clearX {ι : Type} [Fintype ι] (x : ι → (BmaxInvertT p A)[X]) : ∃ (d : ℕ) (y : ι → (BmaxPlusWithCoefficients p A)[X]),
    ∀ i, (y i).map (bT p A) = C (bT p A (tB p A)) ^ d * x i := by
  obtain ⟨d, z, hz⟩ := clear (ι := ι × Fin (Finset.univ.sup (fun i => (x i).natDegree) + 1))
    fun q => (x q.1).coeff q.2
  refine ⟨d, fun i => ∑ k : Fin _, monomial k (z (i, k)), fun i => ?_⟩
  have lt : (x i).natDegree < Finset.univ.sup (fun i => (x i).natDegree) + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (x i).natDegree) (Finset.mem_univ i))
  rw [Polynomial.map_sum]
  simp only [Polynomial.map_monomial, hz]
  conv_rhs => rw [(x i).as_sum_range' _ lt, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← C_pow, C_mul_monomial]
theorem map_galoisActionPolynomial_localization (g : Γ p) (f : (BmaxPlusWithCoefficients p A)[X]) : (galoisActionPolynomial A g f).map (bT p A) = galoisPolyHom A g (f.map (bT p A)) := by
  refine RingHom.congr_fun (Polynomial.ringHom_ext' (f := (mapRingHom (bT p A)).comp (galoisActionPolynomial A g))
    (g := (galoisPolyHom A g).toRingHom.comp (mapRingHom (bT p A))) (RingHom.ext fun b => ?_) ?_) f
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_mapRingHom]
    rw [map_C, galoisPolyHom_C, σT_b, galoisActionPolynomial, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, map_C]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_mapRingHom]
    rw [galoisActionPolynomial, coe_eval₂RingHom, eval₂_X, Polynomial.map_add, Polynomial.map_X, map_C, galoisPolyHom_X]
end

theorem admFwd {n : ℕ} (E : PadicCoeffField p) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) (OE E)) [FiniteDimensional ℚ_[p] E]
    (h : Adm σS H (toL ρ)) :
    ∃ (E' : PadicCoeffField p) (h : E ≤ E') (P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E'))) (c d : ℕ),
      FiniteDimensional ℚ_[p] E' ∧ P * Q = tSp p (OE E') ^ c • (1 : Matrix (Fin n) (Fin n) _) ∧ ∀ g ∈ H,
        (ρ g).val.map ((coeffToPolynomialPeriods p (OE E')).comp (inc h).toRingHom) * P.map (galoisActionPolynomial _ g) =
          (C (PadicHodge.W.zB p (OE E') (chi g)) : SemistablePeriodRing₂ p (OE E')) ^ d • P := by
  obtain ⟨E', le, W, fd, hW⟩ := exists_invariant_periodMatrix_polynomial E H ρ h
  obtain ⟨d, P, hP⟩ := clearX fun i : Fin n × Fin n => W.val i.1 i.2
  obtain ⟨e, Q, hQ⟩ := clearX fun i : Fin n × Fin n => W⁻¹.val i.1 i.2
  let mb : (BmaxPlusWithCoefficients p (OE E'))[X] →+* (BmaxInvertT p (OE E'))[X] := mapRingHom (bT p _)
  have i0 : Function.Injective mb := Polynomial.map_injective _ (bT_injective (integers_isCoefficientRing E'))
  have inj := Matrix.map_injective (m := Fin n) (n := Fin n) i0
  let P' : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E')) := fun a b => P (a, b)
  let Q' : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E')) := fun a b => Q (a, b)
  have p1 : P'.map mb = C (bT p (OE E') (tB p _)) ^ d • W.val := Matrix.ext fun a b => hP (a, b)
  have q1 : Q'.map mb = C (bT p (OE E') (tB p _)) ^ e • W⁻¹.val := Matrix.ext fun a b => hQ (a, b)
  refine ⟨E', le, P', Q', d + e, d, fd, inj ?_, fun g hg => inj ?_⟩
  · simp only [Matrix.map_mul, p1, q1, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.mul_inv]
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply, tSp, smul_eq_mul]
    split_ifs <;> simp [mb, pow_add, mul_comm]
  · have : (P'.map (galoisActionPolynomial _ g)).map mb =
        (C (bT p (OE E') (PadicHodge.W.zB p _ (chi g))) ^ d * C (bT p (OE E') (tB p _)) ^ d) • W.val.map (galoisPolyHom _ g) := by
      refine Matrix.ext fun a b => ?_
      have := congrArg (galoisPolyHom _ g) (hP (a, b))
      rw [map_mul, map_pow, galoisPolyHom_C, σT_b, PadicHodge.W.σ_t, ← map_galoisActionPolynomial_localization, map_mul, C_mul, mul_pow, mul_assoc] at this
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      rw [mul_assoc]; exact this
    simp only [Matrix.map_mul]
    rw [this, Matrix.mul_smul, Matrix.map_map, ← RingHom.coe_comp]
    rw [show mb.comp ((coeffToPolynomialPeriods p (OE E')).comp (inc le).toRingHom) = (C.comp (bT p _)).comp ((rB p _).comp
      ((aR p _).comp (inc le).toRingHom)) from RingHom.ext fun a => by simp [mb], hW g hg, mul_smul, ← p1]
    refine Matrix.ext fun a b => ?_
    simp [mb]

end
end AdmissibleOfSemistable
end SemistableCompatibility
end
section

open Polynomial
open scoped TensorProduct Matrix

namespace SemistableCompatibility
namespace SemistableOfAdmissible
open PadicHodge PadicHodge.W BreuilKisin PhiModuleTheory.X PhiModuleTheory.X.SemistablePolynomialExtension
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem semistable_of_periodMatrix {n : ℕ} (E : PadicCoeffField p) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) (OE E)) (E' : PadicCoeffField p) (le : E ≤ E')
    (P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E'))) (c d : ℕ) [FiniteDimensional ℚ_[p] E']
    (hρ : IsRepL H (toL ρ)) (h1 : P * Q = tSp p (OE E') ^ c • (1 : Matrix (Fin n) (Fin n) _))
    (h2 : ∀ g ∈ H, (ρ g).val.map ((coeffToPolynomialPeriods p (OE E')).comp (inc le).toRingHom) * P.map (galoisActionPolynomial _ g) =
      (C (PadicHodge.W.zB p (OE E') (chi g)) : SemistablePeriodRing₂ p (OE E')) ^ d • P) : SSt H (toL ρ) := by
  obtain ⟨G, a1, ⟨u, hu⟩, a3, a4⟩ := CrystallineCoefficientTwist.exists_equivariant_map_to_bcris E'
  have az : ∀ a, G (PadicHodge.W.zB p _ a) = algebraMap (Qp p) _ (algebraMap ℤ_[p] (Qp p) a) :=
    fun a => by simp only [PadicHodge.W.zB, RingHom.comp_apply]; rw [← aR_alg, a1]; rfl
  let uS : (Qp p ⊗[ℤ_[p]] Bst p)ˣ := Units.map (inS (p := p)).toRingHom.toMonoidHom u
  have huS : polynomialToBst G (C (tB p _)) = uS.val := by rw [polynomialToBst_C, ← hu]; rfl
  obtain ⟨W, hW⟩ := CrystallineCoefficientTwist.gl_tw (polynomialToBst G) P Q (C (tB p _)) c d uS huS h1
  refine ⟨hρ, W, fun g hg' => ?_⟩
  have e2 : algClosureTensorMap (σB g) u.val = algebraMap (Qp p) _ (algebraMap ℤ_[p] (Qp p) (chi g)) * u := by
    rw [hu, ← a3, PadicHodge.W.σ_t, map_mul, az]
  rw [act, hW]
  refine CrystallineCoefficientTwist.twist (polynomialToBst G) (galoisActionPolynomial _ g) (algClosureTensorMap (σS g)).toRingHom (polynomialToBst_galois G a3 a4 g) _ P
    (C (PadicHodge.W.zB p (OE E') (chi g))) d uS ?_ (h2 g hg') _ ?_
  · change algClosureTensorMap (σS g) (inS u.val) = _
    rw [← inS_tmap_galois, e2, map_mul, polynomialToBst_C, az]
    rfl
  · refine Matrix.ext fun a b => ?_
    change algebraMap (Qp p) _ (((ρ g).val a b : OE E) : Qp p) = polynomialToBst G (C _)
    rw [polynomialToBst_C]
    change _ = inS (G (rB p _ (aR p _ (inc le ((ρ g).val a b)))))
    rw [a1, AlgHom.commutes]
    rfl

end
end SemistableOfAdmissible

theorem sStMax {p : ℕ} [Fact p.Prime] (_hE : T.NilpotentExpLaws p) (_hC : T.LogCocycleLaws p) (_hI : T.PeriodInvariants₂ p) : T.SStMax p := by
  intro n E H ρ fd hρ
  exact ⟨fun h => AdmissibleOfSemistable.admFwd E H ρ h.2, fun ⟨E', le, P, Q, c, d, fd', h1, h2⟩ =>
    SemistableOfAdmissible.semistable_of_periodMatrix E H ρ E' le P Q c d hρ h1 h2⟩
end SemistableCompatibility
end
section

open Polynomial
open scoped TensorProduct Matrix

namespace SemistableCompatibility
namespace BstToBdR
open PadicHodge PadicHodge.G PadicHodge.W BreuilKisin
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def τBot : Sg (⊥ : PadicCoeffField p) := (⊥ : PadicCoeffField p).val
theorem τBot_eq (σ : Sg (⊥ : PadicCoeffField p)) : σ = τBot := AlgHom.ext fun a => by
  obtain ⟨b, rfl⟩ := (IntermediateField.botEquiv ℚ_[p] (Qp p)).symm.surjective a
  exact (σ.commutes b).trans (τBot.commutes b).symm
def bmaxToBdR : BmaxPlusWithCoefficients p (OE (⊥ : PadicCoeffField p)) →+* BdR p := (dD p).comp ((piD τBot).comp (io (integers_isCoefficientRing (⊥ : PadicCoeffField p))))
theorem bmaxToBdR_t : bmaxToBdR (tB p _) = tU p := by
  rw [bmaxToBdR, RingHom.comp_apply, RingHom.comp_apply, coe_bmaxToDeRham_eq_iota,
    ← (ex_t (p := p) max drs).choose_spec.2.2 _ (integers_isCoefficientRing (⊥ : PadicCoeffField p)), deRhamProj_inclusion]
  rfl
theorem bmaxToBdR_σ (g : Γ p) (x) : bmaxToBdR ((mσ _ g).B x) = σD g (bmaxToBdR x) := by
  simp only [bmaxToBdR, RingHom.comp_apply]
  rw [sD_d, ← deRhamProj_galois, τBot_eq (AlgHom.comp _ _), coe_bmaxToDeRham_eq_iota, (drs _ (integers_isCoefficientRing (⊥ : PadicCoeffField p))).iota_σ]
theorem bmaxToBdR_z (a : ℤ_[p]) : bmaxToBdR (PadicHodge.W.zB p _ a) = algebraMap _ _ a := by
  simp only [bmaxToBdR, PadicHodge.W.zB, RingHom.comp_apply]
  rw [io_rB_eq_rD, ← jD_aD_eq_rD_iR, deRhamProj_inclusion]; rfl
theorem bmaxToBdR_u : IsUnit (bmaxToBdR (tB p (OE (⊥ : PadicCoeffField p)))) := by rw [bmaxToBdR_t]; exact (tU p).isUnit
def bmaxInvTToBdR : BmaxInvertT p (OE (⊥ : PadicCoeffField p)) →ₐ[ℤ_[p]] BdR p :=
  ⟨IsLocalization.Away.lift (tB p _) (g := bmaxToBdR (p := p)) bmaxToBdR_u, fun a =>
    (IsLocalization.Away.lift_eq _ _ _).trans (bmaxToBdR_z a)⟩
theorem bmaxInvTToBdR_b (x) : bmaxInvTToBdR (bT p _ x) = bmaxToBdR x := IsLocalization.Away.lift_eq _ bmaxToBdR_u _
theorem bmaxInvTToBdR_σ (g : Γ p) (x) : bmaxInvTToBdR (σT _ g x) = σD g (bmaxInvTToBdR x) :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (tB p (OE (⊥ : PadicCoeffField p))))
    (j := (bmaxInvTToBdR (p := p)).toRingHom.comp (σT _ g).toRingHom) (k := (σD g).toRingHom.comp bmaxInvTToBdR.toRingHom)
    (RingHom.ext fun z => by
      change bmaxInvTToBdR (σT _ g (bT p _ z)) = σD g (bmaxInvTToBdR (bT p _ z))
      rw [σT_b, bmaxInvTToBdR_b, bmaxInvTToBdR_b, bmaxToBdR_σ])) x
def bstToBdRAt (l : BdRPlus p) : Bst p →ₐ[ℤ_[p]] BdR p :=
  eval₂AlgHom (bmaxInvTToBdR.comp (βT _)) (dD p (piD τBot (jD p _ l))) fun _ => Commute.all _ _
theorem bstToBdRAt_σ (l : BdRPlus p)
    (hl : ∀ g, gD (OE (⊥ : PadicCoeffField p)) g (jD p _ l) = jD p _ l + iota p _ (logKummerCocycle (OE (⊥ : PadicCoeffField p)) g))
    (g : Γ p) (x : Bst p) : bstToBdRAt l (σS g x) = σD g (bstToBdRAt l x) := by
  refine RingHom.congr_fun (Polynomial.ringHom_ext' (f := (bstToBdRAt l).toRingHom.comp (σS g).toRingHom)
    (g := (σD g).toRingHom.comp (bstToBdRAt l).toRingHom) (RingHom.ext fun b => ?_) ?_) x
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [galois_bst_C]
    simp only [bstToBdRAt, eval₂AlgHom_apply, eval₂_C]
    change bmaxInvTToBdR (βT _ (σB g b)) = σD g (bmaxInvTToBdR (βT _ b))
    rw [βT_σ, bmaxInvTToBdR_σ]
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [galois_bst_X]
    simp only [bstToBdRAt, eval₂AlgHom_apply, eval₂_C, eval₂_X, eval₂_add]
    change _ + bmaxInvTToBdR (βT _ (cB _)) = _
    rw [βT_c, bmaxInvTToBdR_b, sD_d, ← deRhamProj_galois, τBot_eq (AlgHom.comp _ _), hl, map_add, map_add, bmaxToBdR,
      RingHom.comp_apply, RingHom.comp_apply, coe_bmaxToDeRham_eq_iota]
    rfl

end
end BstToBdR

open PadicHodge PadicHodge.W BstToBdR in
theorem deRham_of_semistable {p : ℕ} [Fact p.Prime] (_hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) (_hI : T.PeriodInvariants₂ p) (n : ℕ)
    (H : Subgroup (Γ p)) (ρ : LRep p n) (h : SSt H ρ) : DeR H ρ := by
  obtain ⟨l, -, hl⟩ := hC.ell
  exact ⟨h.1, adm_map (bstToBdRAt l) (bstToBdRAt_σ l (hl _ (integers_isCoefficientRing (⊥ : PadicCoeffField p)))) h.2⟩
end SemistableCompatibility
end
section

open Polynomial
open scoped TensorProduct Matrix Nat

namespace SemistableCompatibility
namespace HodgeTateWeightsRealisation
open PadicHodge PadicHodge.G PadicHodge.W BreuilKisin
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable (hE : T.NilpotentExpLaws p) {R : Type} [CommRing R] {n : ℕ}
include hE
theorem nexp_smul_mul_nexp_smul₂ (hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) {M : Matrix (Fin n) (Fin n) R} (hM : IsNilpotent M)
    (a b : R) : nilpotentExp (a • M) * nilpotentExp (b • M) = nilpotentExp ((a + b) • M) := by
  rw [add_smul, hE.add R n _ _ hf (hM.smul a) (hM.smul b)
    (((Commute.refl M).smul_left a).smul_right b)]
theorem nilpotentExp_smul_mul_neg_smul (hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) {M : Matrix (Fin n) (Fin n) R} (hM : IsNilpotent M)
    (a : R) : nilpotentExp (a • M) * nilpotentExp ((-a) • M) = 1 := by
  rw [nexp_smul_mul_nexp_smul₂ hE hf hM, add_neg_cancel, zero_smul, hE.zero]
theorem nilpotentExp_neg_smul_mul_smul (hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) {M : Matrix (Fin n) (Fin n) R} (hM : IsNilpotent M)
    (a : R) : nilpotentExp ((-a) • M) * nilpotentExp (a • M) = 1 := by
  rw [nexp_smul_mul_nexp_smul₂ hE hf hM, neg_add_cancel, zero_smul, hE.zero]
theorem nilpotentExp_smul_map {R' : Type} [CommRing R'] (f : R →+* R') (hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R))
    {M : Matrix (Fin n) (Fin n) R} (hM : IsNilpotent M) (a : R) :
    (nilpotentExp (a • M)).map f = nilpotentExp (f a • M.map f) := by
  rw [hE.map R R' f n _ hf (hM.smul a), Matrix.map_smul' _ _ _ (map_mul f)]
end

variable {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {h : E ≤ E'} {n : ℕ} {lam : Sg E → Fin n → ℕ}

theorem e3N (hE : T.NilpotentExpLaws p) [FiniteDimensional ℚ_[p] E'] (δ : Dat lam (inc h)) {N H ρ}
    (hg : GalN δ N H ρ) {g : Γ p} (hgH : g ∈ H) :
    (ρ g).val.map ((coeffAinfToBdRPlus p _).comp (aR p _)) * (δ.M.val * Del lam (inc h)).map (gD _ g) =
      δ.M.val * Del lam (inc h) := by
  have hA := integers_isCoefficientRing E'
  have f0 : ∀ i : ℕ, IsUnit ((i ! : ℕ) : BmaxPlusWithCoefficients p (OE E')) := fun i => (hE.facB _ i).1
  have f1 : ∀ i : ℕ, IsUnit ((i ! : ℕ) : BdRPlusWithCoefficients p (OE E')) := fun i => (hE.facB _ i).2 hA
  have ioσ : ∀ y, io hA ((mσ _ g).B y) = gD _ g (io hA y) := fun y => by
    rw [coe_bmaxToDeRham_eq_iota]; exact (drs _ hA).iota_σ g y
  have nN : IsNilpotent N := hg.mon.nil
  set Nd := N.map (io hA) with hNd
  have nD : IsNilpotent Nd := nN.map (io hA).mapMatrix
  have gN : Nd.map (gD _ g) = Nd := Matrix.ext fun i j => by
    simp only [hNd, Matrix.map_apply]
    rw [← ioσ]; exact congrArg (io hA) (congrFun (congrFun (hg.fixN g hgH) i) j)
  set c := io hA (logKummerCocycle (OE E') g)
  have r1 : (rexp N g).map (io hA) = nilpotentExp (c • Nd) := nilpotentExp_smul_map hE (io hA) f0 nN _
  have hγ : δ.γ.val.map (gD _ g) = nilpotentExp ((-c) • Nd) * δ.γ.val := by
    have := hg.fixγ g hgH
    rw [← coe_bmaxToDeRham_eq_iota hA, r1] at this
    calc δ.γ.val.map (gD _ g) = (nilpotentExp ((-c) • Nd) * nilpotentExp (c • Nd)) * δ.γ.val.map (gD _ g) := by
          rw [nilpotentExp_neg_smul_mul_smul hE f1 nD, one_mul]
      _ = nilpotentExp ((-c) • Nd) * δ.γ.val := by rw [mul_assoc, this]
  have hP : (ρ g).val.map ((coeffAinfToBdRPlus p _).comp (aR p _)) * (δ.P.map (io hA)).map (gD _ g) =
      δ.P.map (io hA) * nilpotentExp (c • Nd) := by
    have := congrArg (·.map (io hA)) (hg.inv g hgH)
    simp only [Matrix.map_mul, Matrix.map_map] at this
    rw [← r1, Matrix.map_map, ← this]
    congr 1
    · exact Matrix.ext fun _ _ => (io_rB_eq_rD hA _).symm
    · exact Matrix.ext fun _ _ => (ioσ _).symm
  have lat' : δ.P.map (io hA) * δ.γ.val = δ.M.val * Del lam (inc h) := by rw [coe_bmaxToDeRham_eq_iota]; exact δ.lat
  rw [← lat', Matrix.map_mul, ← mul_assoc, hP, hγ, mul_assoc, ← mul_assoc (nilpotentExp _),
    nilpotentExp_smul_mul_neg_smul hE f1 nD, one_mul]

section
open Matrix
open scoped Classical
theorem hasHT_of_datum (hE : T.NilpotentExpLaws p) (hB : T.BdRPlusProperties p) (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E')
    (lam : Sg E → Fin n → ℕ) (δ : Dat lam (inc h)) (N0 H ρ) [FiniteDimensional ℚ_[p] E'] (hg : GalN δ N0 H ρ)
    (γ : Γ p) (σ : Sg E) (hσ : ∀ a : E, γ (σ a) = a) :
    HasHT H (toL ρ) γ (Finset.univ.val.map fun l => (lam σ l : ℤ)) := by
  obtain ⟨t, ht, htσ, -⟩ := hB.t
  rw [← coe_algClosureToBdRPlus] at htσ
  have t0 : t ≠ 0 := ht.ne_zero_iff.2 xB_ne_zero
  obtain ⟨u, hu⟩ := ht
  have hA := integers_isCoefficientRing E'
  obtain ⟨U, hU, hUf⟩ := open_fix E'
  let τ : Sg E' := ((γ⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp E'.val
  have hτ : τ.comp (IntermediateField.inclusion h) = σ := AlgHom.ext fun a => γ.symm_apply_eq.2 (hσ a).symm
  have hD : (Del lam (inc h)).map (piD τ) = diagonal fun l => xiBdRPlus p ^ lam σ l := by
    rw [Del, diagonal_map (map_zero _)]
    congr 1; ext l
    simp [deRhamProj_coeffInclusion, hτ, deRhamProj_embeddingIdempotent, deRhamProj_xi]
  let N := δ.M.val.map (piD τ) * diagonal fun l => u.val ^ lam σ l
  have hN : (δ.M.val * Del lam (inc h)).map (piD τ) = N * diagonal fun l => t ^ lam σ l := by
    rw [Matrix.map_mul, hD, Matrix.mul_assoc, diagonal_mul_diagonal]
    simp only [← mul_pow, mul_comm u.val, hu]
  have hcont : Continuous (MulAut.conj γ).toMonoidHom :=
    (continuous_const.mul continuous_id).mul continuous_const
  refine hasHT_of_invariant_columns γ hg.op (isRepL_of hg.op hg.hom hg.cont).2.1 hU
    (fun v hv g _ => Matrix.ext fun i j => hUf v hv _ ((ρ g).val i j).2.1)
    (H' := H ⊓ U.comap (MulAut.conj γ).toMonoidHom) (hg.op.inter (hU.preimage hcont)) inf_le_left
    (N.map (thD p)) (IsUnit.map (thD p).mapMatrix ((δ.M.isUnit.map (piD τ).mapMatrix).mul ?_)) _ fun g hgH l => ?_
  · rw [isUnit_iff_isUnit_det, det_diagonal]
    exact IsUnit.prod_iff.2 fun l _ => u.isUnit.pow _
  have e1 : (g : Qp p →ₐ[ℚ_[p]] Qp p).comp τ = τ := AlgHom.ext fun a => by
    have := hUf _ (show γ * g * γ⁻¹ ∈ U from hgH.2) a a.2
    exact γ.eq_symm_apply.2 this
  have e2 : ∀ y, piD τ (gD _ g y) = σDp g (piD τ y) := fun y => by
    conv_lhs => rw [← e1, deRhamProj_galois]
  have e3 := e3N hE δ hg hgH.1
  have e4 := congrArg (·.map (piD τ)) e3
  simp only [hN] at e4
  have e7 : ∀ X : Matrix (Fin n) (Fin n) _, (X.map (gD _ g)).map (piD τ) = (X.map (piD τ)).map (σDp g) :=
    fun X => Matrix.ext fun i j => e2 _
  rw [Matrix.map_mul, e7, hN, Matrix.map_mul, ← Matrix.mul_assoc, diagonal_map (map_zero _)] at e4
  ext i
  have e5 := congrFun (congrFun e4 i) l
  rw [mul_diagonal, mul_diagonal, map_pow, htσ, mul_pow, ← mul_assoc] at e5
  have e6 := congrArg (thD p) (mul_right_cancel₀ (pow_ne_zero _ t0) e5)
  simp only [map_mul, map_pow, thetaBdR_algClosureToBdRPlus, Matrix.mul_apply, map_sum, Matrix.map_apply, thetaBdR_galois, RingHom.comp_apply,
    deRhamProj_coeff] at e6
  rw [mul_comm] at e6
  simp only [twistedSemilinearAction, zpow_natCast, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  exact e6

end

end
end HodgeTateWeightsRealisation

open PadicHodge PadicHodge.G HodgeTateWeightsRealisation in
theorem realN1 {p : ℕ} [Fact p.Prime] (hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) (hI : T.PeriodInvariants₂ p) : T.RealN1 p := by
  intro n E E' _ h lam δ N H ρ hE' hg
  have hρ := isRepL_of hg.op hg.hom hg.cont
  have fS : ∀ i : ℕ, IsUnit ((i ! : ℕ) : SemistablePeriodRing₂ p (OE E')) := fun i => by
    simpa using (hE.facB (OE E') i).1.map (C : BmaxPlusWithCoefficients p (OE E') →+* SemistablePeriodRing₂ p (OE E'))
  have nS : IsNilpotent (N.map (C : BmaxPlusWithCoefficients p (OE E') →+* SemistablePeriodRing₂ p (OE E'))) := hg.mon.nil.map C.mapMatrix
  have s : SSt H (toL ρ) := SemistableOfAdmissible.semistable_of_periodMatrix E' H ρ E' le_rfl
    (δ.P.map C * nilpotentExp (-((X : SemistablePeriodRing₂ p (OE E')) • N.map C))) (nilpotentExp ((X : SemistablePeriodRing₂ p (OE E')) • N.map C) * δ.Q.map C)
    δ.c 0 hρ (by
      rw [mul_assoc, ← mul_assoc (nilpotentExp _), ← neg_smul, nilpotentExp_neg_smul_mul_smul hE fS nS, one_mul, ← Matrix.map_mul, δ.PQ,
        Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _), map_pow]) fun g hg' => by
      rw [pow_zero, one_smul]; exact hI.ofN _ H n n ρ δ.P N hg.mon.nil hg.fixN hg.inv g hg'
  exact ⟨s, deRham_of_semistable hE hC hI _ _ _ s, hasHT_of_datum hE (PadicHodge.bdRPlusProperties_holds p) E E' h lam δ N H ρ hg⟩
end SemistableCompatibility
end
section

open Polynomial
open scoped TensorProduct Matrix

namespace SemistableCompatibility
namespace FrobeniusOnPeriodPolynomials
open PadicHodge PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}

theorem fSp_C (y : BmaxPlusWithCoefficients p A) : fSp p A (C y) = C (fB A y) := eval₂_C _ _
theorem fSp_X : fSp p A (X : SemistablePeriodRing₂ p A) = (p : SemistablePeriodRing₂ p A) * X := eval₂_X _ _
theorem gSp_C (g : Γ p) (y : BmaxPlusWithCoefficients p A) : galoisActionPolynomial A g (C y) = C (gB A g y) := eval₂_C _ _
theorem gSp_X (g : Γ p) : galoisActionPolynomial A g (X : SemistablePeriodRing₂ p A) = X + C (logKummerCocycle A g) := eval₂_X _ _
theorem fSp_g (hC : T.LogCocycleLaws p) (g : Γ p) (f : SemistablePeriodRing₂ p A) : fSp p A (galoisActionPolynomial A g f) = galoisActionPolynomial A g (fSp p A f) := by
  refine RingHom.congr_fun (Polynomial.ringHom_ext' (f := (fSp p A).comp (galoisActionPolynomial A g))
    (g := (galoisActionPolynomial A g).comp (fSp p A)) (RingHom.ext fun b => ?_) ?_) f
  · simp only [RingHom.comp_apply]
    rw [gSp_C, fSp_C, fSp_C, gSp_C]
    exact congrArg C (σB_φB g b).symm
  · simp only [RingHom.comp_apply]
    rw [gSp_X, fSp_X, map_add, fSp_X, fSp_C, hC.phi, C_mul, map_natCast, map_mul, map_natCast, gSp_X]
    ring
theorem fSp_mono (k : ℕ) (a : BmaxPlusWithCoefficients p A) : fSp p A (monomial k a) = monomial k ((p : BmaxPlusWithCoefficients p A) ^ k * fB A a) := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, fSp_C, fSp_X, mul_pow, ← C_mul_X_pow_eq_monomial,
    ← map_natCast C, ← map_pow C, ← mul_assoc, ← C_mul, mul_comm (fB A a)]
theorem fSp_coeff (f : SemistablePeriodRing₂ p A) (k : ℕ) : (fSp p A f).coeff k = (p : BmaxPlusWithCoefficients p A) ^ k * fB A (f.coeff k) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, coeff_add, hf, hg, coeff_add, map_add, mul_add]
  | monomial j a =>
    rw [fSp_mono, coeff_monomial, coeff_monomial]
    split_ifs <;> simp_all
theorem iter_coeff (m : ℕ) (f : SemistablePeriodRing₂ p A) (k : ℕ) :
    ((fSp p A)^[m] f).coeff k = (p : BmaxPlusWithCoefficients p A) ^ (m * k) * (fB A)^[m] (f.coeff k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', fSp_coeff, ih, map_mul, map_pow, map_natCast, ← mul_assoc, ← pow_add,
      Function.iterate_succ_apply']
    congr 2; ring

theorem fSp_a (a : A) : fSp p A (coeffToPolynomialPeriods p A a) = coeffToPolynomialPeriods p A a := by
  rw [RingHom.comp_apply, fSp_C, BreuilKisin.GaloisInvariantsOfPeriods.frobenius_coefficient]
theorem fSp_z (a : ℤ_[p]) : fSp p A (C (PadicHodge.W.zB p A a)) = C (PadicHodge.W.zB p A a) := by rw [fSp_C, frobenius_padicInt_scalar]
theorem fSp_t : fSp p A (tSp p A) = (p : SemistablePeriodRing₂ p A) * tSp p A := by
  rw [fSp_C, t_phi, C_mul, map_natCast]
theorem pS_unit : IsUnit (p : SemistablePeriodRing₂ p A) := by simpa using (isUnit_p_bmaxPlusWithCoefficients (A := A)).map (C : BmaxPlusWithCoefficients p A →+* SemistablePeriodRing₂ p A)

theorem galois_eigen_map_frobenius_iterate (hC : T.LogCocycleLaws p) {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) A} {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A)}
    {c d : ℕ} (h : P * Q = tSp p A ^ c • (1 : Matrix (Fin n) (Fin n) _))
    (h2 : ∀ g ∈ H, (ρ g).val.map (coeffToPolynomialPeriods p A) * P.map (galoisActionPolynomial A g) = C (PadicHodge.W.zB p A (chi g)) ^ d • P) (m : ℕ) :
    (∃ u, IsUnit u ∧ P.map (fSp p A)^[m] * Q.map (fSp p A)^[m] = (u * tSp p A ^ c) • (1 : Matrix (Fin n) (Fin n) _)) ∧
    ∀ g ∈ H, (ρ g).val.map (coeffToPolynomialPeriods p A) * (P.map (fSp p A)^[m]).map (galoisActionPolynomial A g) =
      C (PadicHodge.W.zB p A (chi g)) ^ d • P.map (fSp p A)^[m] := by
  induction m with
  | zero => exact ⟨⟨1, isUnit_one, by rw [one_mul]; exact h⟩, h2⟩
  | succ m ih =>
    obtain ⟨⟨u, hu, e⟩, e2⟩ := ih
    simp only [Function.iterate_succ', ← Matrix.map_map]
    refine ⟨⟨fSp p A u * p ^ c, (hu.map _).mul (pS_unit.pow c), ?_⟩, fun g hg => ?_⟩
    · rw [← Matrix.map_mul, e, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
        map_mul, map_pow, fSp_t, mul_pow, mul_assoc]
    · have := congrArg (·.map (fSp p A)) (e2 g hg)
      simp only [Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul (fSp p A)), map_pow, fSp_z] at this
      rw [← this]
      congr 1
      · exact Matrix.ext fun _ _ => (fSp_a _).symm
      · exact Matrix.ext fun _ _ => (fSp_g hC _ _).symm

end
end FrobeniusOnPeriodPolynomials
end SemistableCompatibility
end
section

open Polynomial
open scoped TensorProduct Matrix

namespace SemistableCompatibility
namespace PeriodPolynomialShape
open PadicHodge PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

def evalLogAddNat (σ : Sg E) (ell : BdRPlus p) (a : ℕ) : SemistablePeriodRing₂ p (OE E) →+* BdRPlus p :=
  eval₂RingHom (pI σ) (piD σ (jD p _ ell) + a)
theorem evalLogAddNat_C (σ : Sg E) (ell : BdRPlus p) (a : ℕ) (y) : evalLogAddNat σ ell a (C y) = pI σ y := eval₂_C _ _
theorem evalLogAddNat_eq_eval (σ : Sg E) (ell : BdRPlus p) (a : ℕ) (f : SemistablePeriodRing₂ p (OE E)) :
    evalLogAddNat σ ell a f = (f.map (pI σ)).eval (piD σ (jD p _ ell) + a) := (eval_map _ _).symm
theorem evalLogAddNat_galoisActionPolynomial {ell : BdRPlus p}
    (hl : ∀ g, gD (OE E) g (jD p _ ell) = jD p _ ell + iota p _ (logKummerCocycle (OE E) g))
    {σ : Sg E} {g : Γ p} (e1 : (g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ = σ) (a : ℕ) (y : SemistablePeriodRing₂ p (OE E)) :
    evalLogAddNat σ ell a (galoisActionPolynomial _ g y) = σDp g (evalLogAddNat σ ell a y) := by
  refine RingHom.congr_fun (Polynomial.ringHom_ext' (f := (evalLogAddNat σ ell a).comp (galoisActionPolynomial _ g))
    (g := (σDp g).comp (evalLogAddNat σ ell a)) (RingHom.ext fun b => ?_) ?_) y
  · simp only [RingHom.comp_apply]
    rw [galoisActionPolynomial, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, evalLogAddNat_C, evalLogAddNat_C, pI_gB_of_comp_eq e1]
  · simp only [RingHom.comp_apply]
    rw [galoisActionPolynomial, coe_eval₂RingHom, eval₂_X, map_add, evalLogAddNat_C]
    simp only [evalLogAddNat, coe_eval₂RingHom, eval₂_X]
    have := deRhamProj_galois g σ (jD p _ ell)
    rw [e1, hl, map_add] at this
    rw [map_add, map_natCast, ← this, pI, RingHom.comp_apply, coe_bmaxToDeRham_eq_iota]
    ring

set_option maxHeartbeats 800000 in
theorem shapeX {ell : BdRPlus p}
    (hl : ∀ g, gD (OE E) g (jD p _ ell) = jD p _ ell + iota p _ (logKummerCocycle (OE E) g))
    {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) (OE E)} (hρ : IsRepL H (toL ρ)) (δ : Γ p)
    {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E))} {u : SemistablePeriodRing₂ p (OE E)} (hu : IsUnit u) {c d : ℕ}
    (h : P * Q = (u * tSp p _ ^ c) • (1 : Matrix (Fin n) (Fin n) _))
    (h2 : ∀ g ∈ H, (ρ g).val.map (coeffToPolynomialPeriods p (OE E)) * P.map (galoisActionPolynomial _ g) = C (PadicHodge.W.zB p (OE E) (chi g)) ^ d • P)
    (a : ℕ) :
    ∃ lam : Fin n → ℕ, HasHT H (toL ρ) δ (Finset.univ.val.map fun l => (lam l : ℤ) - d) ∧ (∀ l, lam l ≤ c) ∧
      (∀ k, (∀ l, k ≤ lam l) → ∀ i j, tD p ^ k ∣ evalLogAddNat (sgI E δ) ell a (P i j)) ∧
      ∀ k, (∀ l, lam l + k ≤ c) → ∀ i j, tD p ^ k ∣ evalLogAddNat (sgI E δ) ell a (Q i j) := by
  obtain ⟨U, hU, hUf⟩ := open_fix E
  have hcont : Continuous (MulAut.conj δ).toMonoidHom :=
    (continuous_const.mul continuous_id).mul continuous_const
  obtain ⟨lam, a', b⟩ := shapeD (V := H ⊓ U.comap (MulAut.conj δ).toMonoidHom)
    (hρ.1.inter (hU.preimage hcont)) (toL ρ) δ (P := P.map (evalLogAddNat (sgI E δ) ell a))
    (Q := Q.map (evalLogAddNat (sgI E δ) ell a))
    (hu.map (evalLogAddNat (sgI E δ) ell a)) (c := c) (d := d) (by
      rw [← Matrix.map_mul, h, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
        map_mul, map_pow, evalLogAddNat_C, pI_tB]) fun g hg => by
      have e1 : (g : Qp p →ₐ[ℚ_[p]] Qp p).comp (sgI E δ) = sgI E δ := AlgHom.ext fun a => by
        have := hUf _ (show δ * g * δ⁻¹ ∈ U from hg.2) a a.2
        exact δ.eq_symm_apply.2 this
      have := map_rel (evalLogAddNat (sgI E δ) ell a) (coeffToPolynomialPeriods p (OE E)) (galoisActionPolynomial _ g) (σDp g) ((rI δ).comp (OE E).val.toRingHom)
        (fun x => (evalLogAddNat_C _ _ _ _).trans (pI_sgI_aB δ x)) (evalLogAddNat_galoisActionPolynomial hl e1 a) (h2 g hg.1)
      rw [map_pow, evalLogAddNat_C, pI_zB_chi] at this
      exact this
  exact ⟨lam, a'.has hρ, b⟩

end
end PeriodPolynomialShape
end SemistableCompatibility
end
section

open Polynomial
open scoped TensorProduct Matrix

namespace SemistableCompatibility
namespace TDivisibilityPeriodMatrix
open PadicHodge PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods FrobeniusOnPeriodPolynomials PeriodPolynomialShape
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem nat_unit (k : ℕ) (hk : k ≠ 0) : IsUnit (k : BdRPlus p) := by
  have : IsUnit (k : Qp p) := (Nat.cast_ne_zero.2 hk).isUnit
  have h2 := this.map (fD p)
  rwa [map_natCast] at h2
set_option maxHeartbeats 2000000 in
theorem coeff_dvd (σ : Sg E) (ell : BdRPlus p) (f : SemistablePeriodRing₂ p (OE E)) (k : ℕ)
    (hf : ∀ a : ℕ, tD p ^ k ∣ evalLogAddNat σ ell a f) (j : ℕ) : tD p ^ k ∣ pI σ (f.coeff j) := by
  let I : Ideal (BdRPlus p) := Ideal.span {tD p ^ k}
  have hF : ∀ a : ℕ, a ≤ (f.map (pI σ)).natDegree → (f.map (pI σ)).eval (piD σ (jD p _ ell) + a) ∈ I :=
    fun a _ => by rw [← evalLogAddNat_eq_eval]; exact Ideal.mem_span_singleton.2 (hf a)
  have := PolynomialRootInterpolation.interp (R := BdRPlus p) (nat_unit (p := p)) I _ _ hF j
  rwa [coeff_map, Ideal.mem_span_singleton] at this
theorem C_mem_nonZeroDivisors {R : Type} [CommRing R] {a : R} (h : a ∈ nonZeroDivisors R) : C a ∈ nonZeroDivisors R[X] :=
  mem_nonZeroDivisors_iff_right.2 fun x hx => Polynomial.ext fun k => by
    have := congrArg (coeff · k) hx
    simp only [coeff_mul_C, coeff_zero] at this
    exact (mem_nonZeroDivisors_iff_right.1 h) _ this
theorem t_pow_dvd_of_images (P : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E))) (k : ℕ) (ell : BdRPlus p)
    (hP : ∀ m δ a i j, tD p ^ k ∣ evalLogAddNat (sgI E δ) ell a ((fSp p _)^[m] (P i j))) (i j) :
    tSp p (OE E) ^ k ∣ P i j := by
  rw [← map_pow, Polynomial.C_dvd_iff_dvd_coeff]
  intro e
  refine (BreuilKisin.rg p _ (integers_isCoefficientRing E)).tcrit k _ fun m => xiD_pow_dvd_iota_of_forall_dvd_pI fun δ => ?_
  have := coeff_dvd (sgI E δ) ell _ k (fun a => hP m δ a i j) e
  rwa [iter_coeff, map_mul, map_pow, map_natCast, (IsUnit.pow _ (nat_unit p
    (Fact.out : p.Prime).ne_zero)).dvd_mul_left] at this

end
end TDivisibilityPeriodMatrix
end SemistableCompatibility
end
section

open Polynomial
open scoped TensorProduct Matrix

namespace SemistableCompatibility
namespace AdmissibleWeightRange
open PadicHodge PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods FrobeniusOnPeriodPolynomials PeriodPolynomialShape TDivisibilityPeriodMatrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem t_pow_mem_nonZeroDivisors (d : ℕ) : tSp p (OE E) ^ d ∈ nonZeroDivisors (SemistablePeriodRing₂ p (OE E)) := by
  rw [← map_pow]; exact C_mem_nonZeroDivisors (t_pow_mem_nonZeroDivisors₂ (integers_isCoefficientRing E) d)
omit [FiniteDimensional ℚ_[p] E] in
theorem galoisActionPolynomial_t_pow (g : Γ p) (d : ℕ) :
    galoisActionPolynomial (OE E) g (tSp p (OE E) ^ d) = C (PadicHodge.W.zB p (OE E) (chi g)) ^ d * tSp p (OE E) ^ d := by
  rw [map_pow, gSp_C, PadicHodge.W.σ_t, C_mul, mul_pow]

set_option maxHeartbeats 1000000 in
theorem isSemistableBoundedWeights_of_period_hodgeTate_range (hC : T.LogCocycleLaws p) {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) (OE E)} (hρ : IsRepL H (toL ρ))
    {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE E))} {c d h : ℕ}
    (h1 : P * Q = tSp p (OE E) ^ c • (1 : Matrix (Fin n) (Fin n) _))
    (h2 : ∀ g ∈ H, (ρ g).val.map (coeffToPolynomialPeriods p (OE E)) * P.map (galoisActionPolynomial _ g) = C (PadicHodge.W.zB p (OE E) (chi g)) ^ d • P)
    (hw : ∀ γ (i : ℤ), Module.finrank (Qp p) (HodgeTateSpace H (toL ρ) γ i) ≠ 0 → 0 ≤ i ∧ i ≤ h) : IsSemistableBoundedWeights H ρ h := by
  obtain ⟨ell, -, hl0⟩ := hC.ell
  have hl := hl0 _ (integers_isCoefficientRing E)
  have h1' : P * (tSp p (OE E) ^ (d + h) • Q) =
      tSp p (OE E) ^ (c + (d + h)) • (1 : Matrix (Fin n) (Fin n) _) := by
    rw [Matrix.mul_smul, h1, smul_smul, ← pow_add, add_comm]
  have key : ∀ m δ a i j, tD p ^ d ∣ evalLogAddNat (sgI E δ) ell a ((fSp p _)^[m] (P i j)) ∧
      tD p ^ c ∣ evalLogAddNat (sgI E δ) ell a ((fSp p _)^[m] ((tSp p (OE E) ^ (d + h) • Q) i j)) := fun m δ a i j => by
    obtain ⟨⟨u, hu, e⟩, e2⟩ := galois_eigen_map_frobenius_iterate hC h1' h2 m
    obtain ⟨lam, a1, -, a2, a3⟩ := shapeX hl hρ δ hu e e2 a
    have := fun l => hw δ _ ((wt_ne a1 _).2 ⟨l, rfl⟩)
    exact ⟨a2 d (fun l => by have := this l; omega) i j, a3 c (fun l => by have := this l; omega) i j⟩
  choose P0 hP using fun i j => t_pow_dvd_of_images P d ell (fun m δ a i j => (key m δ a i j).1) i j
  choose Q0 hQ using fun i j => t_pow_dvd_of_images _ c ell (fun m δ a i j => (key m δ a i j).2) i j
  obtain rfl : P = tSp p (OE E) ^ d • Matrix.of P0 := Matrix.ext hP
  rw [show tSp p (OE E) ^ (d + h) • Q = tSp p (OE E) ^ c • Matrix.of Q0 from Matrix.ext hQ] at h1'
  refine ⟨Matrix.of P0, Matrix.of Q0, fun g hg => BreuilKisin.GaloisInvariantsOfPeriods.smul_cancel
    (mul_mem (((chi_unit g).map (C : BmaxPlusWithCoefficients p (OE E) →+* _)).pow d).mem_nonZeroDivisors (t_pow_mem_nonZeroDivisors d)) ?_,
    BreuilKisin.GaloisInvariantsOfPeriods.smul_cancel (t_pow_mem_nonZeroDivisors (c + d)) ?_⟩
  · have := h2 g hg
    rwa [Matrix.map_smul' _ _ _ (map_mul _), galoisActionPolynomial_t_pow, Matrix.mul_smul, smul_smul] at this
  · rw [smul_smul, ← pow_add, add_assoc, ← h1', Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← pow_add]

end
end AdmissibleWeightRange
end SemistableCompatibility
end
section

open Polynomial
open scoped TensorProduct Matrix

namespace SemistableCompatibility
namespace AdmissibleOfBoundedWeights
open PadicHodge PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods PeriodPolynomialShape AdmissibleWeightRange
variable {p : ℕ} [Fact p.Prime]

theorem admissible_of_isSemistableBoundedWeights {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ} {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) A}
    {h : ℕ} (a : IsSemistableBoundedWeights H ρ h) : IsSpannedByInvariantPeriods H ρ h :=
  let ⟨P, Q, b⟩ := a; ⟨n, P, Q, b⟩

end AdmissibleOfBoundedWeights

open PadicHodge PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods PeriodPolynomialShape AdmissibleWeightRange AdmissibleOfBoundedWeights in
theorem intP1 {p : ℕ} [Fact p.Prime] (hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) (hI : T.PeriodInvariants₂ p) (hS : T.SqP p)
    (hO : T.PeriodFormalOperations p) : T.IntP1 p := by
  intro E n h H ρ fd hρ
  constructor
  · rintro ⟨P, Q, h1, h2⟩
    refine ⟨SemistableOfAdmissible.semistable_of_periodMatrix E H ρ E le_rfl P Q h 0 hρ h2 (fun g hg => by rw [pow_zero, one_smul]; exact h1 g hg),
      fun γ i hi => ?_⟩
    obtain ⟨ell, -, hl0⟩ := hC.ell
    obtain ⟨lam, a1, a2, -⟩ := shapeX (hl0 _ (integers_isCoefficientRing E)) hρ γ (P := P) (Q := Q) (c := h) isUnit_one (d := 0)
      (by rw [one_mul]; exact h2) (fun g hg => by rw [pow_zero, one_smul]; exact h1 g hg) 0
    obtain ⟨l, rfl⟩ := (wt_ne a1 i).1 hi
    have := a2 l
    exact ⟨by omega, by omega⟩
  · rintro ⟨hc, hw⟩
    obtain ⟨E', le, P, Q, c, d, fd', h1, h2⟩ := (sStMax hE hC hI n E H ρ fd hρ).1 hc
    have a : IsSemistableBoundedWeights H (psh (inc le).toRingHom ρ) h := isSemistableBoundedWeights_of_period_hodgeTate_range hC (ρ := psh (inc le).toRingHom ρ) hρ h1 h2 hw
    have ff : FF p (OE E) := ⟨inferInstance, inferInstance⟩
    refine hS _ n h H ρ ff inferInstance hρ.1
      (hO.pts _ n h H _ ff fun x hx => ⟨E', inc le, fd', inc_ne le hx, admissible_of_isSemistableBoundedWeights a⟩)
      (hO.pts _ n h H _ ff fun x hx => ⟨E', inc le, fd', inc_ne le hx, ?_⟩)
    rw [psh_detTwist]
    exact admissible_of_isSemistableBoundedWeights (hO.dual _ n h H _ (integers_isCoefficientRing E') a)
end SemistableCompatibility
end
section

namespace SemistableCompatibility
variable {p : ℕ} [Fact p.Prime]
theorem adLaws (hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) (hI : T.PeriodInvariants₂ p) (hS : T.SqP p) (hO : T.PeriodFormalOperations p) :
    T.SStMax p ∧ (∀ n (H : Subgroup (PadicHodge.Γ p)) (ρ : PadicHodge.LRep p n), PadicHodge.SSt H ρ → PadicHodge.DeR H ρ) ∧ T.RealN1 p ∧
      T.IntP1 p :=
  ⟨sStMax hE hC hI, deRham_of_semistable hE hC hI, realN1 hE hC hI, intP1 hE hC hI hS hO⟩
end SemistableCompatibility
end
