import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.BlockSums
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.WeightSpaces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.RestrictionConjugation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.CyclotomicTwist
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.Twist
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.IdempotentInvariants
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.WeilGroupIdempotents
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.WeilGroupMatrixIdentity
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.SemistableImpliesDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Integrality
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.UniqueMinimalPrime
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.TensorWithLattice
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SplittingModule
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.MainTheorems
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.RationalVectors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.IsomorphismInvariance
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.MonodromyCocycle
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.TraceForm
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SteinbergBlocks.SwissCheeseFunctions
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TriangularPaths.TangentBoundIdeals
section

open scoped Matrix
open PadicHodge PhiModuleTheory.G.SymmetricPowerMatrixProperties PhiModuleTheory.G.SymmetricPowerDerivative PhiModuleTheory.G.GenEigenspaceRoots PhiModuleTheory.G.NilpotentJordanWeights

namespace PhiModuleTheory.G.SymmetricPowerPurity
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem gl_conj_inv_conj_cancel {n : ℕ} (V : GL (Fin n) (Qp p)) (X : Matrix (Fin n) (Fin n) (Qp p)) :
    V.val * (V⁻¹.val * X * V.val) * V⁻¹.val = X := by
  rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv, mul_one]

theorem purePair_symmetricPower (ι : Qp p ≃+* ℂ) {q : ℝ} (hq : 1 < q) (w : ℤ) (k : ℕ) {Φ N : Matrix (Fin 2) (Fin 2) (Qp p)}
    {Q : Qp p} (hQ : ‖ι Q‖ = q) (h0 : N ≠ 0) (hnil : IsNilpotent N) (hΦ : IsUnit Φ)
    (hrel : N * Φ = Q • (Φ * N)) (hQ1 : Q ≠ 1) (h : SemistableCompatibility.PurePair ι q w Φ N) :
    SemistableCompatibility.PurePair ι q ((k : ℤ) * w) (DeRhamReciprocity.F.symMat k Φ) (dSym k N) := by
  obtain ⟨V, α, -, hN, hΦV⟩ := struct2 h0 hnil hΦ hrel hQ1
  have h1 := PhiModuleTheory.G.PurePairConjugation.purePair_conj ι V h
  rw [conj_of hN, conj_of hΦV] at h1
  have hw := wt_alpha ι hq hQ h1
  have hq0 : q ≠ 0 := by linarith
  have h2 := PhiModuleTheory.G.PurePairDiagonal.purePair_diagonal_derivMatrix ι hq w k (fun j : Fin (k + 1) => α ^ (k - j.val) * (Q * α) ^ j.val) fun j => by
    have hj : j.val ≤ k := Nat.lt_succ_iff.1 j.2
    calc ‖ι (α ^ (k - j.val) * (Q * α) ^ j.val)‖ ^ 2 =
          (‖ι α‖ ^ 2) ^ (k - j.val) * (‖ι Q‖ ^ 2 * ‖ι α‖ ^ 2) ^ j.val := by
          simp only [map_mul, map_pow, norm_mul, norm_pow]; ring
      _ = (q ^ (w - 1)) ^ (k - j.val) * (q ^ (2 : ℤ) * q ^ (w - 1)) ^ j.val := by
          rw [hw, hQ, zpow_two, sq]
      _ = q ^ ((w - 1) * ((k - j.val : ℕ) : ℤ) + (2 + (w - 1)) * (j.val : ℤ)) := by
          rw [zpow_add₀ hq0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, zpow_add₀ hq0]
      _ = q ^ ((k : ℤ) * w + (2 * (j.val : ℤ) - k)) := by
          congr 1; rw [Nat.cast_sub hj]; ring
  have s1 : (symPowerGL k V)⁻¹.val * DeRhamReciprocity.F.symMat k Φ * (symPowerGL k V).val =
      Matrix.diagonal fun j : Fin (k + 1) => α ^ (k - j.val) * (Q * α) ^ j.val := by
    rw [show (symPowerGL k V)⁻¹.val = DeRhamReciprocity.F.symMat k V⁻¹.val from rfl, symPowerGL_val, ← symMat_mul, ← symMat_mul,
      conj_of hΦV, symMat_diag]
  have s2 : (symPowerGL k V)⁻¹.val * dSym k N * (symPowerGL k V).val = PhiModuleTheory.G.PurePairDiagonal.dMat p k := by
    rw [show (symPowerGL k V)⁻¹.val = DeRhamReciprocity.F.symMat k V⁻¹.val from rfl, symPowerGL_val,
      ← dSym_conj k V.val V⁻¹.val N (Units.inv_mul V), conj_of hN, nilpotentJordanTwo, derivSymPower_nilpotentJordanTwo]; rfl
  rw [← s1, ← s2] at h2
  have h3 := PhiModuleTheory.G.PurePairConjugation.purePair_conj ι (symPowerGL k V)⁻¹ h2
  rwa [inv_inv, gl_conj_inv_conj_cancel, gl_conj_inv_conj_cancel] at h3

theorem pure_symmetricPower (hW : SemistableCompatibility.T.WeilDeligneLaws p) {k : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p 2} {S : LRep p (k + 1)}
    (hS : ∀ g ∈ H, (S g).val = DeRhamReciprocity.F.symMat k (ρ g).val) (ι : Qp p ≃+* ℂ) (w : ℤ) :
    SemistableCompatibility.IsWeilDelignePure ι w H ρ → SemistableCompatibility.IsWeilDelignePure ι (k * w) H S := by
  rintro ⟨r, N, hr, hpure⟩
  obtain ⟨hnil, hunit, -, hrel, -⟩ := hW.str 2 H ρ r N hr
  refine ⟨_, _, PhiModuleTheory.G.SymmetricPowerHodgeTate.wd_sym hS hr, fun g hg f hf hd => ?_⟩
  have hq : (1 : ℝ) < (p : ℝ) ^ f := one_lt_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) hf.ne'
  have hpp := hpure g hg f hf hd
  show SemistableCompatibility.PurePair ι ((p : ℝ) ^ f) ((k : ℤ) * w) (DeRhamReciprocity.F.symMat k (r g)) (dSym k N)
  by_cases hN : N = 0
  · subst hN
    rw [dSym_zero]
    refine purePair_zero_of_norm_charpoly_roots ι hq _ fun μ hμ => ?_
    rw [norm_sym ι k (zero_roots ι w hpp) μ hμ, ← zpow_natCast, ← zpow_mul, mul_comm]
  · have e := hrel g hg 0 f hd
    rw [pow_zero, one_smul] at e
    have hQ : ‖ι ((p : Qp p) ^ f)‖ = (p : ℝ) ^ f := by simp
    have hQ1 : (p : Qp p) ^ f ≠ 1 := fun h1 => by
      rw [h1, map_one, norm_one] at hQ; linarith
    exact purePair_symmetricPower ι hq w k hQ hN hnil (hunit g hg ⟨0, f, hd⟩) e.symm hQ1 hpp

end
end PhiModuleTheory.G.SymmetricPowerPurity
end
section

open PadicHodge PhiModuleTheory.G.SymmetricPowerHodgeTate

namespace PhiModuleTheory.G

theorem symmetricPower_laws (p : ℕ) [Fact p.Prime] (hN : SemistableCompatibility.T.SemistableRepLaws p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) : SemistableCompatibility.T.SymL p := by
  intro k H ρ S hS
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun ι w => ?_, fun ι w => ?_, ?_, fun r N h => ?_⟩
  · exact ⟨rep_sym hS h.1, adm_sym σS hS h.2⟩
  · exact ⟨rep_sym hS h.1, adm_sym σB hS h.2⟩
  · refine ⟨⟨rep_sym hS h.1, admissible_symPower hS h.2⟩, fun γ a b => ht_sym hS h.1 γ a b⟩
  · exact PhiModuleTheory.G.SymmetricPowerPurity.pure_symmetricPower hW hS ι w
  · exact PhiModuleTheory.G.GenEigenspaceRoots.pureZeroMonodromy_symPower hS ι w
  · exact monodromyType_symPower_jordanBlock hW hS
  · exact ⟨_, wd_sym hS h⟩

end PhiModuleTheory.G
end
section

open PadicHodge

namespace PhiModuleTheory.G
open SemistableCompatibility PhiModuleTheory.G.PermutationConjugation PhiModuleTheory.G.BlockSumInduction

theorem blockDiagonal_laws (p : ℕ) [Fact p.Prime] (hN : SemistableCompatibility.T.SemistableRepLaws p) (hW : SemistableCompatibility.T.WeilDeligneLaws p) : SemistableCompatibility.T.FiniteDirectSumLaws p := by
  intro I _ N d H e ρ τ hH hb
  let σ := Fintype.equivFin I
  have hb' : IsBlk H (e.trans (Equiv.prodCongr σ (Equiv.refl _))) (fun j => ρ (σ.symm j)) τ := by
    intro g hg s t
    rw [hb g hg s t]
    by_cases h : (e s).1 = (e t).1 <;> simp [h, σ.injective.eq_iff]
  exact cc_equiv σ (cc_fin hN hW hH _ _ _ _ _ _ hb')

end PhiModuleTheory.G
end
section

end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.W BreuilKisin Polynomial SemistableCompatibility.CoefficientTensorMap SemistableCompatibility.CoefficientTensorInjective

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace EichlerShimuraIwahori.SemistableRingPolynomialMap
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} (fd : FiniteDimensional ℚ_[p] E)

def semistableRingPolyMap : SemistableCompatibility.SemistablePeriodRing₂ p (OE E) →+* (TT p)[X] := mapRingHom (jJ E fd)

theorem semistableRingPolyMap_C (b : BmaxPlusWithCoefficients p (OE E)) : semistableRingPolyMap fd (C b) = C (jJ E fd b) := map_C _
theorem semistableRingPolyMap_X : semistableRingPolyMap fd (X : SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) = X := map_X _

theorem jJ_cKB_eq_cT (hc : SemistableCompatibility.T.LogCocycleLaws p) (g : Γ p) : jJ E fd (SemistableCompatibility.logKummerCocycle (OE E) g) = cT g := by
  rw [← hc.map ℤ_[p] (OE E) (Algebra.ofId _ _) g, jJ_mx_eq_one_tmul]
  rfl

theorem semistableRingPolyMap_galoisAction (hc : SemistableCompatibility.T.LogCocycleLaws p) (g : Γ p) (x : SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) :
    semistableRingPolyMap fd (SemistableCompatibility.galoisActionPolynomial (OE E) g x) = σX g (semistableRingPolyMap fd x) := by
  have : (semistableRingPolyMap fd).comp (SemistableCompatibility.galoisActionPolynomial (OE E) g) = (σX g).toRingHom.comp (semistableRingPolyMap fd) :=
    Polynomial.ringHom_ext (fun b => by
      simp only [RingHom.comp_apply, SemistableCompatibility.galoisActionPolynomial, coe_eval₂RingHom, eval₂_C, semistableRingPolyMap_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, σX_C, jJ_gB]) (by
      simp only [RingHom.comp_apply, SemistableCompatibility.galoisActionPolynomial, coe_eval₂RingHom, eval₂_X, map_add, semistableRingPolyMap_C, semistableRingPolyMap_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, σX_X, jJ_cKB_eq_cT fd hc])
  exact RingHom.congr_fun this x

theorem semistableRingPolyMap_frobenius (x : SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) : semistableRingPolyMap fd (SemistableCompatibility.fSp p (OE E) x) = φX (semistableRingPolyMap fd x) := by
  have : (semistableRingPolyMap fd).comp (SemistableCompatibility.fSp p (OE E)) = (φX (p := p)).toRingHom.comp (semistableRingPolyMap fd) :=
    Polynomial.ringHom_ext (fun b => by
      simp only [RingHom.comp_apply, SemistableCompatibility.fSp, coe_eval₂RingHom, eval₂_C, semistableRingPolyMap_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, φX_C, jJ_fB]) (by
      simp only [RingHom.comp_apply, SemistableCompatibility.fSp, coe_eval₂RingHom, eval₂_X, map_mul, map_natCast, semistableRingPolyMap_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φX_X])
  exact RingHom.congr_fun this x

theorem semistableRingPolyMap_derivative (x : SemistableCompatibility.SemistablePeriodRing₂ p (OE E)) : semistableRingPolyMap fd (derivative x) = derivative (semistableRingPolyMap fd x) :=
  (derivative_map x (jJ E fd)).symm

theorem semistableRingPolyMap_coeff (a : OE E) : semistableRingPolyMap fd (SemistableCompatibility.coeffToPolynomialPeriods p (OE E) a) = algebraMap (Qp p) (TT p)[X] (a : Qp p) := by
  show semistableRingPolyMap fd (C (BreuilKisin.aB (OE E) a)) = _
  rw [semistableRingPolyMap_C, jJ_aB_eq_algebraMap]
  rfl

end
end EichlerShimuraIwahori.SemistableRingPolynomialMap
end
section

open scoped TensorProduct Matrix
open Polynomial

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace EichlerShimuraIwahori.PolynomialMapFrobeniusDerivative
open PadicHodge PadicHodge.Z PadicHodge.W BreuilKisin EichlerShimuraIwahori.SemistableRingPolynomialMap EichlerShimuraIwahori.WeilGroupPeriodAction SemistableCompatibility.CoefficientTensorMap SemistableCompatibility.CoefficientTensorInjective
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} (fd : FiniteDimensional ℚ_[p] E) {n : ℕ}

theorem map_semistableRingPolyMap_invariant (hc : SemistableCompatibility.T.LogCocycleLaws p) {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) (OE E)}
    {P : Matrix (Fin n) (Fin n) (SemistableCompatibility.SemistablePeriodRing₂ p (OE E))} (h : SemistableCompatibility.HasInvariantPeriodColumns H ρ P) :
    ∀ g ∈ H, acT σX (toL ρ) g (P.map (semistableRingPolyMap fd)) = P.map (semistableRingPolyMap fd) := fun g hg => by
  have := congrArg (·.map (semistableRingPolyMap fd)) (h g hg)
  simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, semistableRingPolyMap_coeff, semistableRingPolyMap_galoisAction fd hc] at this
  exact this

theorem isUnit_jJ_tB : IsUnit (jJ E fd (tB p (OE E))) := by
  rw [← coeffMap_period_t (Algebra.ofId ℤ_[p] (OE E)), jJ_mx_eq_one_tmul]
  exact (tT_unit (p := p) (A := ℤ_[p])).map (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p))

theorem rinv {c : ℕ} {P Q : Matrix (Fin n) (Fin n) (SemistableCompatibility.SemistablePeriodRing₂ p (OE E))}
    (h : P * Q = SemistableCompatibility.tSp p (OE E) ^ c • (1 : Matrix (Fin n) (Fin n) _)) :
    ∃ Q' : Matrix (Fin n) (Fin n) (TT p)[X], P.map (semistableRingPolyMap fd) * Q' = 1 := by
  obtain ⟨u, hu⟩ := ((isUnit_jJ_tB fd).map (C : TT p →+* (TT p)[X])).pow c
  refine ⟨(↑u⁻¹ : (TT p)[X]) • Q.map (semistableRingPolyMap fd), ?_⟩
  have e : P.map (semistableRingPolyMap fd) * Q.map (semistableRingPolyMap fd) = (u : (TT p)[X]) • (1 : Matrix (Fin n) (Fin n) _) := by
    rw [← Matrix.map_mul, h, hu]
    refine Matrix.ext fun i j => ?_
    by_cases e : i = j <;> simp [e, SemistableCompatibility.tSp, semistableRingPolyMap_C, Matrix.one_apply]
  rw [Matrix.mul_smul, e, smul_smul, Units.inv_mul, one_smul]

def frobPow (A : Matrix (Fin n) (Fin n) (TT p)) : ℕ → Matrix (Fin n) (Fin n) (TT p)
  | 0 => 1
  | k + 1 => frobPow A k * A.map ((algClosureTensorMap φT)^[k])

theorem map_frobenius_pow_eq_mul_frobPow {M : Matrix (Fin n) (Fin n) (TT p)[X]} {A : Matrix (Fin n) (Fin n) (TT p)}
    (h : M.map φX = M * A.map C) (k : ℕ) : M.map (φX ^ k) = M * (frobPow A k).map C := by
  induction k with
  | zero =>
    rw [pow_zero, frobPow, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    exact Matrix.ext fun _ _ => rfl
  | succ k ih =>
    have e : M.map (φX ^ (k + 1)) = (M.map φX).map (φX ^ k) := by
      rw [Matrix.map_map]; rfl
    rw [e, h, Matrix.map_mul, ih, frobPow, Matrix.map_mul, Matrix.mul_assoc, Matrix.map_map]
    congr 2
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Function.comp_apply, phi_pow_C]

theorem map_semistableRingPolyMap_frobenius {P : Matrix (Fin n) (Fin n) (SemistableCompatibility.SemistablePeriodRing₂ p (OE E))} {a : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))}
    (h : P.map (SemistableCompatibility.fSp p _) = P * a.map C) :
    (P.map (semistableRingPolyMap fd)).map φX = P.map (semistableRingPolyMap fd) * (a.map (jJ E fd)).map C := by
  have := congrArg (·.map (semistableRingPolyMap fd)) h
  simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, semistableRingPolyMap_frobenius, semistableRingPolyMap_C] at this
  exact this

theorem map_semistableRingPolyMap_derivative {P : Matrix (Fin n) (Fin n) (SemistableCompatibility.SemistablePeriodRing₂ p (OE E))} {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))}
    (h : (P.map fun f => derivative f) = -(P * N.map C)) :
    (P.map (semistableRingPolyMap fd)).map (fun f => -derivative f) = P.map (semistableRingPolyMap fd) * (N.map (jJ E fd)).map C := by
  refine Matrix.ext fun i j => ?_
  have := congrFun (congrFun h i) j
  simp only [Matrix.map_apply, Matrix.neg_apply] at this ⊢
  rw [← semistableRingPolyMap_derivative, this, map_neg, neg_neg, Matrix.mul_apply, Matrix.mul_apply, map_sum]
  simp [semistableRingPolyMap_C]

end
end EichlerShimuraIwahori.PolynomialMapFrobeniusDerivative
end
section

open scoped TensorProduct Matrix
open Polynomial

namespace EichlerShimuraIwahori.FrobeniusIterateUnitDeterminant
open PadicHodge PadicHodge.Z PadicHodge.W EichlerShimuraIwahori.WeilGroupPeriodAction EichlerShimuraIwahori.PolynomialMapFrobeniusDerivative
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem map_C_map_frobenius_pow (M : Matrix (Fin n) (Fin n) (TT p)) (k : ℕ) :
    (M.map C).map (φX ^ k) = (M.map (SemistableCompatibility.frobeniusTensor ^ k)).map C := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply]
  rw [phi_pow_C, AlgHom.coe_pow]

theorem det_unit {V : GL (Fin n) (TT p)[X]} {c0 : Matrix (Fin n) (Fin n) (TT p)}
    {Pt Q' : Matrix (Fin n) (Fin n) (TT p)[X]} (h1 : Pt = V.val * c0.map C) (h2 : Pt * Q' = 1) :
    IsUnit c0.det := by
  have e : c0.map C * (Q' * V.val) = 1 := by
    rw [h1, Matrix.mul_assoc, _root_.mul_eq_one_comm] at h2
    rw [← Matrix.mul_assoc]
    exact h2
  have := Matrix.isUnit_det_of_right_inverse e
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at this
  exact Polynomial.isUnit_C.1 this

theorem n_rel {V : GL (Fin n) (TT p)[X]} {c0 : Matrix (Fin n) (Fin n) (TT p)} {N0 : Matrix (Fin n) (Fin n) (Qp p)}
    {Pt : Matrix (Fin n) (Fin n) (TT p)[X]} {Nt : Matrix (Fin n) (Fin n) (TT p)}
    (hV : V.val.map (fun f => -derivative f) = V.val * N0.map (algebraMap _ _)) (h1 : Pt = V.val * c0.map C)
    (hP : Pt.map (fun f => -derivative f) = Pt * Nt.map C) :
    N0.map (algebraMap (Qp p) (TT p)) * c0 = c0 * Nt := by
  have e : V.val * (N0.map (algebraMap (Qp p) (TT p)) * c0).map C = V.val * (c0 * Nt).map C := by
    rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h1, ← hP, h1, der_mul, hV,
      PadicHodge.Z.map_algebraMap_polynomial_eq_map_C]
  have e2 := congrArg (V⁻¹.val * ·) e
  simp only [← Matrix.mul_assoc, V.inv_mul, Matrix.one_mul] at e2
  exact Matrix.map_injective C_injective e2

theorem frob_rel {ρ : LRep p n} {V : GL (Fin n) (TT p)[X]} {c1 At : Matrix (Fin n) (Fin n) (TT p)}
    {Pt Q' : Matrix (Fin n) (Fin n) (TT p)[X]} {g : Γ p} {a b : ℕ} {R : Matrix (Fin n) (Fin n) (Qp p)}
    (hfr : (acT σX ρ g V.val).map (φX ^ b) = V.val.map (φX ^ a) * R.map (algebraMap _ _))
    (hV : V.val = Pt * c1.map C) (hinv : acT σX ρ g Pt = Pt) (hφ : Pt.map φX = Pt * At.map C) (hQ : Q' * Pt = 1) :
    frobPow At b * (c1.map (SemistableCompatibility.galoisActionTensor g)).map (SemistableCompatibility.frobeniusTensor ^ b) =
      frobPow At a * c1.map (SemistableCompatibility.frobeniusTensor ^ a) * R.map (algebraMap (Qp p) (TT p)) := by
  rw [hV, ac_mul, hinv, Matrix.map_mul, Matrix.map_mul, map_frobenius_pow_eq_mul_frobPow hφ, map_frobenius_pow_eq_mul_frobPow hφ, map_C_map_frobenius_pow, map_C_map_frobenius_pow, PadicHodge.Z.map_algebraMap_polynomial_eq_map_C] at hfr
  have e2 := congrArg (Q' * ·) hfr
  simp only [← Matrix.mul_assoc, hQ, Matrix.one_mul] at e2
  refine Matrix.map_injective C_injective ?_
  simp only [Matrix.map_mul]
  exact e2

theorem smul_map (f : TT p →ₐ[Qp p] TT p) (c : TT p) (M : Matrix (Fin n) (Fin n) (TT p)) :
    (c • M).map f = f c • M.map f := by
  ext i j; simp

theorem frobPow_mul_map_frobeniusTensor_pow {At Yt : Matrix (Fin n) (Fin n) (TT p)} (hY : At * Yt.map SemistableCompatibility.frobeniusTensor = (p : TT p) • (Yt * At)) (k : ℕ) :
    frobPow At k * Yt.map (SemistableCompatibility.frobeniusTensor ^ k) = (p : TT p) ^ k • (Yt * frobPow At k) := by
  induction k with
  | zero =>
    rw [frobPow, pow_zero, pow_zero, one_smul, Matrix.one_mul, Matrix.mul_one]
    exact Matrix.ext fun _ _ => rfl
  | succ k ih =>
    have e : Yt.map (SemistableCompatibility.frobeniusTensor ^ (k + 1)) = (Yt.map SemistableCompatibility.frobeniusTensor).map (SemistableCompatibility.frobeniusTensor ^ k) := by
      rw [Matrix.map_map]; rfl
    have e' : At.map (⇑(algClosureTensorMap φT))^[k] = At.map (SemistableCompatibility.frobeniusTensor ^ k) := by rw [AlgHom.coe_pow]
    rw [frobPow, e, e', Matrix.mul_assoc, ← Matrix.map_mul, hY, smul_map, map_natCast, Matrix.map_mul,
      Matrix.mul_smul, ← Matrix.mul_assoc, ih, Matrix.smul_mul, smul_smul, pow_succ', Matrix.mul_assoc]

theorem isUnit_det_frobPow {At : Matrix (Fin n) (Fin n) (TT p)} (h : IsUnit At.det) (k : ℕ) : IsUnit (frobPow At k).det := by
  induction k with
  | zero => simp [frobPow]
  | succ k ih =>
    rw [frobPow, Matrix.det_mul]
    refine ih.mul ?_
    have e : At.map (⇑(algClosureTensorMap φT))^[k] = (SemistableCompatibility.frobeniusTensor ^ k : TT p →ₐ[Qp p] TT p).toRingHom.mapMatrix At :=
      Matrix.ext fun i j => by
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.coe_pow]
    rw [e, ← RingHom.map_det]
    exact h.map _

end
end EichlerShimuraIwahori.FrobeniusIterateUnitDeterminant
end
section

open scoped TensorProduct Matrix

namespace EichlerShimuraIwahori.IdempotentMatrixComponents
open PadicHodge PadicHodge.Z PadicHodge.W EichlerShimuraIwahori.CyclicIdempotentExistence
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {U : Subgroup (Γ p)} {m : ℕ} {ε : ℕ → TT p}

theorem eps_f (hε : EpsCyc U m ε) (a i : ℕ) : (SemistableCompatibility.frobeniusTensor ^ a) (ε i) = ε (a + i) := by
  induction a generalizing i with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, AlgHom.mul_apply, show SemistableCompatibility.frobeniusTensor (ε i) = ε (i + 1) from (hε.succ i).symm, ih]
    exact congrArg ε (by omega)

theorem galoisActionTensor_frobeniusTensor_pow (g : Γ p) (k : ℕ) (x : TT p) : SemistableCompatibility.galoisActionTensor g ((SemistableCompatibility.frobeniusTensor ^ k) x) = (SemistableCompatibility.frobeniusTensor ^ k) (SemistableCompatibility.galoisActionTensor g x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, AlgHom.mul_apply, AlgHom.mul_apply, ih]
    congr 1
    exact tmap_tmap_eq_of_comm_sq (σT_φ g) x

theorem eps_u (hε : EpsCyc U m ε) {g : Γ p} {a b : ℕ} (hd : Deg g a b) (i : ℕ) :
    (SemistableCompatibility.frobeniusTensor ^ b) (SemistableCompatibility.galoisActionTensor g (ε i)) = ε (a + i) := by
  have e0 : ε i = (SemistableCompatibility.frobeniusTensor ^ i) (ε 0) := (eps_f hε i 0).symm
  have e1 : (SemistableCompatibility.frobeniusTensor ^ b) (SemistableCompatibility.galoisActionTensor g (ε 0)) = ε a := by
    rw [AlgHom.coe_pow]
    exact hε.deg g a b hd
  rw [e0, galoisActionTensor_frobeniusTensor_pow, ← AlgHom.mul_apply, ← pow_add, add_comm, pow_add, AlgHom.mul_apply, e1, eps_f hε]
  exact congrArg ε (by omega)

theorem alg_cancel (hε : EpsCyc U m ε) (i : ℕ) {x : Qp p} (h : algebraMap (Qp p) (TT p) x * ε i = 0) : x = 0 := by
  by_contra hne
  exact hε.ne i (((IsUnit.mk0 _ hne).map (algebraMap (Qp p) (TT p))).mul_right_eq_zero.1 h)

theorem mat_cancel (hε : EpsCyc U m ε) (i : ℕ) {M M' : Matrix (Fin n) (Fin n) (Qp p)}
    (h : ε i • M.map (algebraMap _ (TT p)) = ε i • M'.map (algebraMap _ (TT p))) : M = M' := by
  ext j k
  have := congrFun (congrFun h j) k
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
  refine sub_eq_zero.1 (alg_cancel hε i ?_)
  rw [map_sub, sub_mul, mul_comm _ (ε i), mul_comm _ (ε i), this, sub_self]

theorem mat_comp (hε : EpsCyc U m ε) (Y : Matrix (Fin n) (Fin n) (TT p)) (hY : ∀ g ∈ U, Y.map (SemistableCompatibility.galoisActionTensor g) = Y)
    (i : ℕ) : ∃ y : Matrix (Fin n) (Fin n) (Qp p), ε i • Y = ε i • y.map (algebraMap _ _) := by
  choose y hy using fun j k => hε.P (Y j k) (fun g hg => congrFun (congrFun (hY g hg) j) k) i
  refine ⟨Matrix.of y, Matrix.ext fun j k => ?_⟩
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  rw [mul_comm, hy, mul_comm]

theorem mat_zero (hε : EpsCyc U m ε) (Y : Matrix (Fin n) (Fin n) (TT p)) (h : ∀ i < m, ε i • Y = 0) : Y = 0 := by
  ext j k
  rw [← mul_one (Y j k), ← hε.sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have := congrFun (congrFun (h i (Finset.mem_range.1 hi)) j) k
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
  rw [mul_comm, this]

end
end EichlerShimuraIwahori.IdempotentMatrixComponents
end
section

open scoped TensorProduct Matrix
open Polynomial

namespace EichlerShimuraIwahori.WeilActionPeriodRelation
open PadicHodge PadicHodge.Z PadicHodge.W EichlerShimuraIwahori.CyclicIdempotentExistence EichlerShimuraIwahori.WeilGroupPeriodAction EichlerShimuraIwahori.PolynomialMapFrobeniusDerivative EichlerShimuraIwahori.FrobeniusIterateUnitDeterminant EichlerShimuraIwahori.IdempotentMatrixComponents EichlerShimuraIwahori.WeilRelationMatrixIdentity
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem alg_smul_map (c : Qp p) (M : Matrix (Fin n) (Fin n) (Qp p)) :
    (c • M).map (algebraMap (Qp p) (TT p)) = algebraMap (Qp p) (TT p) c • M.map (algebraMap _ _) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

theorem eps_rel {e : TT p} {Z1 Z2 : Matrix (Fin n) (Fin n) (TT p)} {y R : Matrix (Fin n) (Fin n) (Qp p)} {a b : ℕ}
    (h1 : e • Z1 = e • y.map (algebraMap _ _)) (h2 : e • Z2 = e • y.map (algebraMap _ _))
    (hk : ((p : TT p) ^ a) • (R.map (algebraMap _ _) * Z1) = ((p : TT p) ^ b) • (Z2 * R.map (algebraMap _ _))) :
    e • (((p : Qp p) ^ a • (R * y)).map (algebraMap (Qp p) (TT p))) =
      e • (((p : Qp p) ^ b • (y * R)).map (algebraMap (Qp p) (TT p))) := by
  have s1 : ∀ (c : TT p) (Z : Matrix (Fin n) (Fin n) (TT p)),
      e • (c • (R.map (algebraMap (Qp p) (TT p)) * Z)) = c • (R.map (algebraMap (Qp p) (TT p)) * (e • Z)) :=
    fun c Z => by rw [Matrix.mul_smul, smul_comm]
  have s2 : ∀ (c : TT p) (Z : Matrix (Fin n) (Fin n) (TT p)),
      e • (c • (Z * R.map (algebraMap (Qp p) (TT p)))) = c • ((e • Z) * R.map (algebraMap (Qp p) (TT p))) :=
    fun c Z => by rw [Matrix.smul_mul, smul_comm]
  have := congrArg (e • ·) hk
  simp only [s1, s2, h1, h2] at this
  rw [alg_smul_map, alg_smul_map, Matrix.map_mul, Matrix.map_mul, map_pow, map_pow, map_natCast, s1, s2]
  exact this

theorem keyWeil {H : Subgroup (Γ p)} {ρ : LRep p n} {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)}
    {V : GL (Fin n) (TT p)[X]} {Pt Q' : Matrix (Fin n) (Fin n) (TT p)[X]} {At Yt c0 c1 : Matrix (Fin n) (Fin n) (TT p)}
    (hVfr : ∀ g ∈ H, ∀ a b, Deg g a b →
      (acT σX ρ g V.val).map (φX ^ b) = V.val.map (φX ^ a) * (r g).map (algebraMap _ _))
    (hV : V.val = Pt * c1.map C) (hinv : ∀ g ∈ H, acT σX ρ g Pt = Pt) (hφ : Pt.map φX = Pt * At.map C)
    (hQ : Q' * Pt = 1) (hA : IsUnit At.det) (hc10 : c1 * c0 = 1) (hc1 : IsUnit c1.det)
    (hYg : ∀ g ∈ H, Yt.map (SemistableCompatibility.galoisActionTensor g) = Yt) (hYf : At * Yt.map SemistableCompatibility.frobeniusTensor = (p : TT p) • (Yt * At))
    {g : Γ p} (hg : g ∈ H) {a b : ℕ} (hdeg : Deg g a b) :
    ((p : TT p) ^ a) • ((r g).map (algebraMap (Qp p) (TT p)) *
        (c0 * Yt * c1).map ((SemistableCompatibility.frobeniusTensor ^ b).comp (SemistableCompatibility.galoisActionTensor g))) =
      ((p : TT p) ^ b) • ((c0 * Yt * c1).map (SemistableCompatibility.frobeniusTensor ^ a) * (r g).map (algebraMap (Qp p) (TT p))) := by
  have fr := frob_rel (hVfr g hg a b hdeg) hV (hinv g hg) hφ hQ
  have mu : ∀ M : Matrix (Fin n) (Fin n) (TT p),
      M.map ((SemistableCompatibility.frobeniusTensor ^ b).comp (SemistableCompatibility.galoisActionTensor g)) = (M.map (SemistableCompatibility.galoisActionTensor g)).map (SemistableCompatibility.frobeniusTensor ^ b) := fun M => by
    rw [Matrix.map_map]; rfl
  have hYb : frobPow At b * Yt.map ((SemistableCompatibility.frobeniusTensor ^ b).comp (SemistableCompatibility.galoisActionTensor g)).toRingHom = ((p : TT p) ^ b) • (Yt * frobPow At b) := by
    rw [show Yt.map ((SemistableCompatibility.frobeniusTensor ^ b).comp (SemistableCompatibility.galoisActionTensor g)).toRingHom = Yt.map ((SemistableCompatibility.frobeniusTensor ^ b).comp (SemistableCompatibility.galoisActionTensor g)) from rfl,
      mu, hYg g hg]
    exact frobPow_mul_map_frobeniusTensor_pow hYf b
  have hYa : frobPow At a * Yt.map (SemistableCompatibility.frobeniusTensor ^ a).toRingHom = ((p : TT p) ^ a) • (Yt * frobPow At a) := frobPow_mul_map_frobeniusTensor_pow hYf a
  have hun : IsUnit (frobPow At a * c1.map (SemistableCompatibility.frobeniusTensor ^ a).toRingHom).det := by
    rw [Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (isUnit_det_frobPow hA a).mul (hc1.map _)
  exact key_rel ((SemistableCompatibility.frobeniusTensor ^ b).comp (SemistableCompatibility.galoisActionTensor g)).toRingHom (SemistableCompatibility.frobeniusTensor ^ a).toRingHom hc10
    (by rw [show c1.map ((SemistableCompatibility.frobeniusTensor ^ b).comp (SemistableCompatibility.galoisActionTensor g)).toRingHom = c1.map ((SemistableCompatibility.frobeniusTensor ^ b).comp (SemistableCompatibility.galoisActionTensor g)) from rfl,
      mu]; exact fr) hYa hYb hun

end
end EichlerShimuraIwahori.WeilActionPeriodRelation
end
section

open scoped TensorProduct Matrix
open Polynomial

namespace EichlerShimuraIwahori.SemistablePeriodVanishing
open PadicHodge PadicHodge.Z PadicHodge.W EichlerShimuraIwahori.CyclicIdempotentExistence EichlerShimuraIwahori.WeilGroupPeriodAction EichlerShimuraIwahori.PolynomialMapFrobeniusDerivative EichlerShimuraIwahori.FrobeniusIterateUnitDeterminant EichlerShimuraIwahori.IdempotentMatrixComponents EichlerShimuraIwahori.WeilActionPeriodRelation
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem y_zero {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {ρ : LRep p n}
    {r : Γ p → Matrix (Fin n) (Fin n) (Qp p)} {N0 : Matrix (Fin n) (Fin n) (Qp p)} (hwd : IsWeilDeligneRepOf H ρ r N0)
    (hgen : ∀ Y : Matrix (Fin n) (Fin n) (Qp p), (∀ g ∈ H, ∀ a b, Deg g a b →
      (p : Qp p) ^ a • (r g * Y) = (p : Qp p) ^ b • (Y * r g)) → Y * N0 = N0 * Y → Y = 0)
    {Pt Q' : Matrix (Fin n) (Fin n) (TT p)[X]} {At Nt Yt : Matrix (Fin n) (Fin n) (TT p)}
    (hPQ : Pt * Q' = 1) (hinv : ∀ g ∈ H, acT σX ρ g Pt = Pt) (hφ : Pt.map φX = Pt * At.map C)
    (hd : Pt.map (fun f => -derivative f) = Pt * Nt.map C) (hA : IsUnit At.det)
    (hYg : ∀ g ∈ H, Yt.map (SemistableCompatibility.galoisActionTensor g) = Yt) (hYf : At * Yt.map SemistableCompatibility.frobeniusTensor = (p : TT p) • (Yt * At))
    (hYN : Yt * Nt = Nt * Yt) : Yt = 0 := by
  obtain ⟨H', V, hH'o, -, hExp_neg_tsum_add_half_pairing, hVN, hVfr⟩ := wd_full hwd
  have hUo : IsOpen ((H' ⊓ H : Subgroup (Γ p)) : Set (Γ p)) := hH'o.inter hH
  obtain ⟨c0, hc1, hc2⟩ := quot hUo V Pt (fun g hg => hExp_neg_tsum_add_half_pairing g hg.1) (fun g hg => hinv g hg.2)
  have hdet := det_unit hc1 hPQ
  have hc01 : c0 * c0⁻¹ = 1 := Matrix.mul_nonsing_inv c0 hdet
  have hc10 : c0⁻¹ * c0 = 1 := Matrix.nonsing_inv_mul c0 hdet
  have hV : V.val = Pt * c0⁻¹.map C := by
    rw [hc1, Matrix.mul_assoc, ← Matrix.map_mul, hc01, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  have hQ : Q' * Pt = 1 := mul_eq_one_comm.1 hPQ
  have hN := n_rel hVN hc1 hd
  obtain ⟨U', hU'n, hU'o, hU'le⟩ := ex_core hUo
  haveI := hU'n
  obtain ⟨m, ε, hε⟩ := ex_eps hU'o
  have hc2' : ∀ g ∈ U', c0.map (SemistableCompatibility.galoisActionTensor g) = c0 := fun g hg => hc2 g (hU'le hg)
  have hc1i : ∀ g ∈ U', c0⁻¹.map (SemistableCompatibility.galoisActionTensor g) = c0⁻¹ := fun g hg => by
    calc c0⁻¹.map (SemistableCompatibility.galoisActionTensor g) = c0⁻¹ * c0 * c0⁻¹.map (SemistableCompatibility.galoisActionTensor g) := by rw [hc10, Matrix.one_mul]
      _ = c0⁻¹ * (c0 * c0⁻¹).map (SemistableCompatibility.galoisActionTensor g) := by rw [Matrix.map_mul, hc2' g hg, Matrix.mul_assoc]
      _ = c0⁻¹ := by rw [hc01, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  have hYU : ∀ g ∈ U', (c0 * Yt * c0⁻¹).map (SemistableCompatibility.galoisActionTensor g) = c0 * Yt * c0⁻¹ := fun g hg => by
    rw [Matrix.map_mul, Matrix.map_mul, hc2' g hg, hc1i g hg, hYg g (hU'le hg).2]
  have hN0 : N0.map (algebraMap (Qp p) (TT p)) = c0 * Nt * c0⁻¹ := by
    rw [← hN, Matrix.mul_assoc, hc01, Matrix.mul_one]
  have hYN' : (c0 * Yt * c0⁻¹) * N0.map (algebraMap (Qp p) (TT p)) =
      N0.map (algebraMap (Qp p) (TT p)) * (c0 * Yt * c0⁻¹) := by
    rw [hN0]
    calc c0 * Yt * c0⁻¹ * (c0 * Nt * c0⁻¹) = c0 * Yt * (c0⁻¹ * c0) * Nt * c0⁻¹ := by simp only [Matrix.mul_assoc]
      _ = c0 * (Yt * Nt) * c0⁻¹ := by rw [hc10, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = c0 * (Nt * Yt) * c0⁻¹ := by rw [hYN]
      _ = c0 * Nt * (c0⁻¹ * c0) * Yt * c0⁻¹ := by rw [hc10, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = c0 * Nt * c0⁻¹ * (c0 * Yt * c0⁻¹) := by simp only [Matrix.mul_assoc]
  have comp0 : ∀ i, ε i • (c0 * Yt * c0⁻¹) = 0 := by
    intro i
    obtain ⟨y, hy⟩ := mat_comp hε _ hYU i
    suffices y = 0 by rw [hy, this, Matrix.map_zero _ (map_zero _), smul_zero]
    refine hgen y (fun g hg a b hdeg => ?_) ?_
    · have k := keyWeil hVfr hV hinv hφ hQ hA hc10 (Matrix.isUnit_nonsing_inv_det c0 hdet) hYg hYf hg hdeg
      refine mat_cancel hε (a + i) (eps_rel (Z1 := (c0 * Yt * c0⁻¹).map ((SemistableCompatibility.frobeniusTensor ^ b).comp (SemistableCompatibility.galoisActionTensor g)))
        (Z2 := (c0 * Yt * c0⁻¹).map (SemistableCompatibility.frobeniusTensor ^ a)) ?_ ?_ k)
      · have := congrArg (·.map ((SemistableCompatibility.frobeniusTensor ^ b).comp (SemistableCompatibility.galoisActionTensor g))) hy
        simp only [smul_map, AlgHom.comp_apply, eps_u hε hdeg] at this
        rw [this, Matrix.map_map]
        congr 1
        exact Matrix.ext fun j k => by simp only [Matrix.map_apply, Function.comp_apply, AlgHom.commutes]
      · have := congrArg (·.map (SemistableCompatibility.frobeniusTensor ^ a)) hy
        simp only [smul_map, eps_f hε] at this
        rw [this, Matrix.map_map]
        congr 1
        exact Matrix.ext fun j k => by simp only [Matrix.map_apply, Function.comp_apply, AlgHom.commutes]
    · refine mat_cancel hε i ?_
      rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.smul_mul, ← hy, Matrix.smul_mul, hYN', ← Matrix.mul_smul, hy,
        Matrix.mul_smul]
  have hY' : c0 * Yt * c0⁻¹ = 0 := mat_zero hε _ fun i _ => comp0 i
  calc Yt = c0⁻¹ * (c0 * Yt * c0⁻¹) * c0 := by
        simp only [← Matrix.mul_assoc, hc10, Matrix.one_mul]; rw [Matrix.mul_assoc, hc10, Matrix.mul_one]
    _ = 0 := by rw [hY', Matrix.mul_zero, Matrix.zero_mul]

end
end EichlerShimuraIwahori.SemistablePeriodVanishing
end
section

open scoped TensorProduct Matrix
open Polynomial

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace EichlerShimuraIwahori.PeriodRingElementVanishing
open PadicHodge PadicHodge.Z PadicHodge.W BreuilKisin SemistableCompatibility.CoefficientTensorMap SemistableCompatibility.CoefficientTensorInjective EichlerShimuraIwahori.SemistableRingPolynomialMap EichlerShimuraIwahori.PolynomialMapFrobeniusDerivative EichlerShimuraIwahori.SemistablePeriodVanishing
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eq_zero_of_frobenius_eq_smul_of_commute (hc : SemistableCompatibility.T.LogCocycleLaws p) (hWD : SemistableCompatibility.T.WeilDeligneOfPeriodMatrix p) {E K : PadicCoeffField p} {n c : ℕ} {ρ : Γ p → GL (Fin n) (OE E)}
    {P Q : Matrix (Fin n) (Fin n) (SemistableCompatibility.SemistablePeriodRing₂ p (OE E))} {a : GL (Fin n) (BmaxPlusWithCoefficients p (OE E))}
    {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))} (fd : FiniteDimensional ℚ_[p] E)
    (hrep : IsRepL K.fixingSubgroup (toL ρ)) (hinv : SemistableCompatibility.HasInvariantPeriodColumns K.fixingSubgroup ρ P)
    (hPQ : P * Q = SemistableCompatibility.tSp p (OE E) ^ c • (1 : Matrix (Fin n) (Fin n) _)) (hφP : P.map (SemistableCompatibility.fSp p _) = P * a.val.map C)
    (hder : (P.map fun f => derivative f) = -(P * N.map C)) (hgen : SemistableCompatibility.IsWeilDeligneGeneric K.fixingSubgroup (toL ρ))
    {Y : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))} (hY : ∀ i j, Y i j ∈ K0 (OE E) K)
    (hYf : a.val * Y.map (fB _) = (p : BmaxPlusWithCoefficients p (OE E)) • (Y * a.val)) (hYN : Y * N = N * Y) : Y = 0 := by
  obtain ⟨r, N0, hwd, -⟩ := hWD E n c K.fixingSubgroup ρ P Q N fd hrep hinv hPQ hder
  obtain ⟨Q', hQ'⟩ := rinv fd hPQ
  have hA : IsUnit (a.val.map (jJ E fd)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 a.isUnit).map _
  have hYg : ∀ g ∈ K.fixingSubgroup, (Y.map (jJ E fd)).map (SemistableCompatibility.galoisActionTensor g) = Y.map (jJ E fd) := fun g hg =>
    Matrix.ext fun i j => by
      simp only [Matrix.map_apply]
      rw [← jJ_gB, BreuilKisin.GaloisInvariantsOfPeriods.galois_fixes_coefficientUnramifiedSubring (BreuilKisin.GaloisInvariantsOfPeriods.mem_coefficientUnramifiedSubring_iff.2 (hY i j)) hg]
  have hYf' : a.val.map (jJ E fd) * (Y.map (jJ E fd)).map SemistableCompatibility.frobeniusTensor =
      (p : TT p) • (Y.map (jJ E fd) * a.val.map (jJ E fd)) := by
    have := congrArg (·.map (jJ E fd)) hYf
    simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, jJ_fB] at this
    rw [Matrix.map_map, Function.comp_def, this, ← Matrix.map_mul]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast]
  have hYN' : Y.map (jJ E fd) * N.map (jJ E fd) = N.map (jJ E fd) * Y.map (jJ E fd) := by
    rw [← Matrix.map_mul, hYN, Matrix.map_mul]
  have h0 := y_zero hrep.1 hwd (fun Y' h1 h2 => hgen r N0 hwd Y' h1 h2) hQ' (map_semistableRingPolyMap_invariant fd hc hinv) (map_semistableRingPolyMap_frobenius fd hφP)
    (map_semistableRingPolyMap_derivative fd hder) hA hYg hYf' hYN'
  exact Matrix.ext fun i j => jJ_injective fd (by
    rw [Matrix.zero_apply, map_zero]; exact congrFun (congrFun h0 i) j)

end
end EichlerShimuraIwahori.PeriodRingElementVanishing
end
section

open scoped TensorProduct
open Polynomial

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace EichlerShimuraIwahori.InvariantPeriodsReduced
open PadicHodge PadicHodge.Z PadicHodge.W BreuilKisin SemistableCompatibility.CoefficientTensorMap SemistableCompatibility.CoefficientTensorInjective EichlerShimuraIwahori.CyclicIdempotentExistence EichlerShimuraIwahori.IdempotentMatrixComponents EichlerShimuraIwahori.WeilGroupPeriodAction
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev padicToPeriodTensor : ℚ_[p] →+* TT p := (algebraMap (Qp p) (TT p)).comp (algebraMap ℚ_[p] (Qp p))

theorem jJ_qA_eq_qToT {E : PadicCoeffField p} (fd : FiniteDimensional ℚ_[p] E) (a : ℚ_[p]) :
    jJ E fd (BreuilKisin.GaloisInvariantsOfPeriods.qA (OE E) a) = padicToPeriodTensor a := by
  change jJ E fd ((mx (Algebra.ofId ℤ_[p] (OE E))).B (padicToBmaxPlus a)) = _
  rw [jJ_mx_eq_one_tmul]
  have := q_tmul (q1 (p := p)) a (1 : Qp p) (1 : B1 p)
  rw [mul_one] at this
  change (1 : Qp p) ⊗ₜ[ℤ_[p]] (q1 (p := p)).q a = _
  rw [← this, ← Algebra.algebraMap_eq_smul_one]
  rfl

theorem fB_apply_qA {E : PadicCoeffField p} (a : ℚ_[p]) : BreuilKisin.fB (p := p) (OE E) (BreuilKisin.GaloisInvariantsOfPeriods.qA (OE E) a) = BreuilKisin.GaloisInvariantsOfPeriods.qA (OE E) a :=
  (coeffMap_frobenius_comm _ _).symm.trans (congrArg (BreuilKisin.GaloisInvariantsOfPeriods.periodRingBaseChange₂ (OE E)) (mor_q _ a))

theorem qA_mem_KS_OE {E K : PadicCoeffField p} (a : ℚ_[p]) : BreuilKisin.GaloisInvariantsOfPeriods.qA (OE E) a ∈ BreuilKisin.GaloisInvariantsOfPeriods.CoefficientUnramifiedSubring (OE E) K := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖(p : ℚ_[p]) ^ k * a‖ ≤ 1 := by
    by_cases ha : a = 0
    · exact ⟨0, by simp [ha]⟩
    have h1 : (0 : ℝ) < ‖a‖⁻¹ := inv_pos.2 (norm_pos_iff.2 ha)
    have h2 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one h1 h2
    refine ⟨k, ?_⟩
    rw [norm_mul, norm_pow, Padic.norm_p]
    calc ((p : ℝ)⁻¹) ^ k * ‖a‖ ≤ ‖a‖⁻¹ * ‖a‖ := by gcongr
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)
  let z : ℤ_[p] := ⟨(p : ℚ_[p]) ^ k * a, hk⟩
  refine ⟨k, ?_⟩
  have e : (p : BmaxPlusWithCoefficients p (OE E)) ^ k * BreuilKisin.GaloisInvariantsOfPeriods.qA (OE E) a = BreuilKisin.aB (OE E) (algebraMap ℤ_[p] _ z) * BreuilKisin.iB (OE E) 1 := by
    rw [map_one, mul_one, BreuilKisin.GaloisInvariantsOfPeriods.aB_alg, ← BreuilKisin.GaloisInvariantsOfPeriods.qA_coe_padicInt_eq_zB, ← map_natCast (BreuilKisin.GaloisInvariantsOfPeriods.qA (OE E)), ← map_pow, ← map_mul]
  rw [e]
  exact AddSubgroup.subset_closure ⟨_, 1, BreuilKisin.GaloisInvariantsOfPeriods.mem_wittSubring_iff.1 (one_mem _), rfl⟩

theorem ex_cyc (K : PadicCoeffField p) (fK : FiniteDimensional ℚ_[p] K) : ∃ (U : Subgroup (Γ p)) (m : ℕ) (ε : ℕ → TT p),
    U ≤ K.fixingSubgroup ∧ EpsCyc U m ε := by
  obtain ⟨U, hn, ho, hle⟩ := ex_core (BreuilKisin.GaloisInvariantsOfPeriods.K_open K)
  have := hn
  obtain ⟨m, ε, h⟩ := ex_eps ho
  exact ⟨U, m, ε, hle, h⟩

variable {U : Subgroup (Γ p)} {m : ℕ} {ε : ℕ → TT p}

theorem eq_of_eps (hε : EpsCyc U m ε) {y y' : TT p} (h : ∀ i < m, y * ε i = y' * ε i) : y = y' := by
  rw [← mul_one y, ← mul_one y', ← hε.sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.1 hi)

theorem eps_per (hε : EpsCyc U m ε) (i : ℕ) : ε (m + i) = ε i := by
  induction i with
  | zero => exact hε.per
  | succ i ih => rw [← add_assoc, hε.succ, ih, ← hε.succ]

theorem per_TT (hε : EpsCyc U m ε) {y : TT p} (hy : ∀ g ∈ U, SemistableCompatibility.galoisActionTensor g y = y) : (SemistableCompatibility.frobeniusTensor ^ m) y = y :=
  eq_of_eps hε fun i _ => by
    obtain ⟨c, hc⟩ := hε.P y hy i
    have := congrArg (SemistableCompatibility.frobeniusTensor ^ m) hc
    rw [map_mul, map_mul, AlgHom.commutes, eps_f hε, eps_per hε] at this
    rw [this, hc]

theorem nil_TT (hε : EpsCyc U m ε) {y : TT p} (hy : ∀ g ∈ U, SemistableCompatibility.galoisActionTensor g y = y) {k : ℕ} (hk : y ^ k = 0) : y = 0 :=
  eq_of_eps hε fun i _ => by
    obtain ⟨c, hc⟩ := hε.P y hy i
    have h1 : ∀ j : ℕ, y ^ j * ε i = algebraMap (Qp p) (TT p) (c ^ j) * ε i := by
      intro j
      induction j with
      | zero => rw [pow_zero, pow_zero, map_one]
      | succ j ih => rw [pow_succ, mul_assoc, hc, mul_left_comm, ih, ← mul_assoc, ← map_mul, pow_succ']
    have h2 := h1 k
    rw [hk, zero_mul] at h2
    have hc0 : c = 0 := pow_eq_zero_iff'.1 (alg_cancel hε i h2.symm) |>.1
    simp [hc, hc0]

end
end EichlerShimuraIwahori.InvariantPeriodsReduced
end
section

open scoped TensorProduct
open Polynomial

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace EichlerShimuraIwahori.UnramifiedCoefficientIntegrality
open PadicHodge PadicHodge.Z PadicHodge.W BreuilKisin SemistableCompatibility.CoefficientTensorMap SemistableCompatibility.CoefficientTensorInjective EichlerShimuraIwahori.CyclicIdempotentExistence EichlerShimuraIwahori.IdempotentMatrixComponents EichlerShimuraIwahori.InvariantPeriodsReduced
noncomputable section
variable {p : ℕ} [Fact p.Prime] {U : Subgroup (Γ p)} {m : ℕ} {ε : ℕ → TT p}

theorem int_TT (hε : EpsCyc U m ε) {y : TT p} (hy : ∀ g ∈ U, SemistableCompatibility.galoisActionTensor g y = y) :
    ∃ F : ℚ_[p][X], F.Monic ∧ F.eval₂ padicToPeriodTensor y = 0 := by
  choose c hc using fun i => hε.P y hy i
  have hi : ∀ i, IsIntegral ℚ_[p] (c i) := fun i => Algebra.IsIntegral.isIntegral (c i)
  refine ⟨∏ i ∈ Finset.range m, minpoly ℚ_[p] (c i), monic_prod_of_monic _ _ fun i _ => minpoly.monic (hi i),
    eq_of_eps hε fun i him => ?_⟩
  rw [zero_mul]
  set F := ∏ i ∈ Finset.range m, minpoly ℚ_[p] (c i)
  have e1 : (F.eval₂ padicToPeriodTensor y - F.eval₂ padicToPeriodTensor (algebraMap (Qp p) (TT p) (c i))) * ε i = 0 := by
    obtain ⟨w, hw⟩ := Polynomial.sub_dvd_eval_sub y (algebraMap (Qp p) (TT p) (c i)) (F.map padicToPeriodTensor)
    rw [eval_map, eval_map] at hw
    rw [hw, mul_comm _ w, mul_assoc, sub_mul, hc, sub_self, mul_zero]
  have e2 : F.eval₂ padicToPeriodTensor (algebraMap (Qp p) (TT p) (c i)) = 0 := by
    rw [show padicToPeriodTensor = (algebraMap (Qp p) (TT p)).comp (algebraMap ℚ_[p] (Qp p)) from rfl, ← Polynomial.hom_eval₂]
    have : aeval (c i) F = 0 := by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.2 him) (minpoly.aeval _ _)
    rw [← Polynomial.aeval_def, this, map_zero]
  rw [sub_mul, e2, zero_mul, sub_zero] at e1
  exact e1

variable {E K : PadicCoeffField p}

theorem jJ_iterate_fB (fd : FiniteDimensional ℚ_[p] E) (k : ℕ) (x : BmaxPlusWithCoefficients p (OE E)) : jJ E fd ((BreuilKisin.fB (OE E))^[k] x) = (SemistableCompatibility.frobeniusTensor ^ k) (jJ E fd x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', jJ_fB, ih, pow_succ', AlgHom.mul_apply]

theorem galoisActionTensor_eq_of_mem_KS (fd : FiniteDimensional ℚ_[p] E) (hU : U ≤ K.fixingSubgroup) {x : BmaxPlusWithCoefficients p (OE E)} (hx : x ∈ BreuilKisin.GaloisInvariantsOfPeriods.CoefficientUnramifiedSubring (OE E) K) :
    ∀ g ∈ U, SemistableCompatibility.galoisActionTensor g (jJ E fd x) = jJ E fd x := fun g hg => by
  rw [← jJ_gB, BreuilKisin.GaloisInvariantsOfPeriods.galois_fixes_coefficientUnramifiedSubring hx (hU hg)]

theorem per_K0 (fd : FiniteDimensional ℚ_[p] E) (fK : FiniteDimensional ℚ_[p] K) :
    ∃ m, 0 < m ∧ ∀ x ∈ BreuilKisin.GaloisInvariantsOfPeriods.CoefficientUnramifiedSubring (OE E) K, (BreuilKisin.fB (OE E))^[m] x = x := by
  obtain ⟨U, m, ε, hU, hε⟩ := ex_cyc K fK
  exact ⟨m, hε.pos, fun x hx => jJ_injective fd (by rw [jJ_iterate_fB, per_TT hε (galoisActionTensor_eq_of_mem_KS fd hU hx)])⟩

theorem nil_K0 (fd : FiniteDimensional ℚ_[p] E) (fK : FiniteDimensional ℚ_[p] K) {x : BmaxPlusWithCoefficients p (OE E)} (hx : x ∈ BreuilKisin.GaloisInvariantsOfPeriods.CoefficientUnramifiedSubring (OE E) K) {k : ℕ}
    (hk : x ^ k = 0) : x = 0 := by
  obtain ⟨U, m, ε, hU, hε⟩ := ex_cyc K fK
  exact jJ_injective fd (by rw [map_zero]; exact nil_TT hε (galoisActionTensor_eq_of_mem_KS fd hU hx) (by rw [← map_pow, hk, map_zero]))

theorem int_K0 (fd : FiniteDimensional ℚ_[p] E) (fK : FiniteDimensional ℚ_[p] K) {x : BmaxPlusWithCoefficients p (OE E)} (hx : x ∈ BreuilKisin.GaloisInvariantsOfPeriods.CoefficientUnramifiedSubring (OE E) K) :
    ∃ F : ℚ_[p][X], F.Monic ∧ F.eval₂ (BreuilKisin.GaloisInvariantsOfPeriods.qA (OE E)) x = 0 := by
  obtain ⟨U, m, ε, hU, hε⟩ := ex_cyc K fK
  obtain ⟨F, hF, h0⟩ := int_TT hε (galoisActionTensor_eq_of_mem_KS fd hU hx)
  refine ⟨F, hF, jJ_injective fd ?_⟩
  rw [map_zero, Polynomial.hom_eval₂, show (jJ E fd).comp (BreuilKisin.GaloisInvariantsOfPeriods.qA (OE E)) = padicToPeriodTensor from
    RingHom.ext (jJ_qA_eq_qToT fd), h0]

end
end EichlerShimuraIwahori.UnramifiedCoefficientIntegrality
end
section

open scoped TensorProduct Matrix
open Polynomial

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace EichlerShimuraIwahori.UnramifiedCoefficientGenerators
open PadicHodge PadicHodge.Z PadicHodge.W BreuilKisin EichlerShimuraIwahori.UnramifiedCoefficientIntegrality EichlerShimuraIwahori.InvariantPeriodsReduced
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem iterate_fB_mem_KS {E K : PadicCoeffField p} {x : BmaxPlusWithCoefficients p (OE E)} (hx : x ∈ BreuilKisin.GaloisInvariantsOfPeriods.CoefficientUnramifiedSubring (OE E) K) (k : ℕ) :
    (BreuilKisin.fB (OE E))^[k] x ∈ BreuilKisin.GaloisInvariantsOfPeriods.CoefficientUnramifiedSubring (OE E) K := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact BreuilKisin.GaloisInvariantsOfPeriods.map_mem_KS (mφ p (OE E)) (fun w hw => BreuilKisin.GaloisInvariantsOfPeriods.frobenius_mem_wittResidue w hw) ih

def gens {E : PadicCoeffField p} {n : ℕ} (M : ℕ) (mats : Fin 4 → Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))) : Set (BmaxPlusWithCoefficients p (OE E)) :=
  Set.range fun t : Fin M × Fin 4 × Fin n × Fin n => (BreuilKisin.fB (OE E))^[t.1] (mats t.2.1 t.2.2.1 t.2.2.2)

theorem frobenius_mem_gens {E : PadicCoeffField p} {n M : ℕ} {mats : Fin 4 → Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))}
    (hM : ∀ l i j, (BreuilKisin.fB (OE E))^[M] (mats l i j) = mats l i j) {y : BmaxPlusWithCoefficients p (OE E)} (hy : y ∈ gens M mats) :
    BreuilKisin.fB (OE E) y ∈ gens M mats := by
  obtain ⟨⟨k, l, i, j⟩, rfl⟩ := hy
  by_cases hk : k.1 + 1 < M
  · exact ⟨(⟨k.1 + 1, hk⟩, l, i, j), by simp only [Function.iterate_succ_apply']⟩
  · have e : k.1 + 1 = M := by omega
    refine ⟨(⟨0, by omega⟩, l, i, j), ?_⟩
    simp only [Function.iterate_zero, id]
    rw [← Function.iterate_succ_apply' (BreuilKisin.fB (OE E)), Nat.succ_eq_add_one, e, hM]

theorem mem_gens {E : PadicCoeffField p} {n M : ℕ} (hM : 0 < M) (mats : Fin 4 → Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E)))
    (l : Fin 4) (i j : Fin n) : mats l i j ∈ gens M mats :=
  ⟨(⟨0, hM⟩, l, i, j), rfl⟩

end
end EichlerShimuraIwahori.UnramifiedCoefficientGenerators
end
section

open scoped TensorProduct Matrix
open Polynomial

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace EichlerShimuraIwahori.UnramifiedCoefficientSurjection
open PadicHodge PadicHodge.Z PadicHodge.W BreuilKisin EichlerShimuraIwahori.UnramifiedCoefficientIntegrality EichlerShimuraIwahori.InvariantPeriodsReduced EichlerShimuraIwahori.UnramifiedCoefficientGenerators
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem surj_K0 (hc : SemistableCompatibility.T.LogCocycleLaws p) (hWD : SemistableCompatibility.T.WeilDeligneOfPeriodMatrix p) {E K : PadicCoeffField p} {n c : ℕ} {ρ : Γ p → GL (Fin n) (OE E)}
    {P Q : Matrix (Fin n) (Fin n) (SemistableCompatibility.SemistablePeriodRing₂ p (OE E))} {a : GL (Fin n) (BmaxPlusWithCoefficients p (OE E))}
    {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))} (fd : FiniteDimensional ℚ_[p] E) (fK : FiniteDimensional ℚ_[p] K)
    (hrep : IsRepL K.fixingSubgroup (toL ρ)) (hinv : SemistableCompatibility.HasInvariantPeriodColumns K.fixingSubgroup ρ P)
    (hPQ : P * Q = SemistableCompatibility.tSp p (OE E) ^ c • (1 : Matrix (Fin n) (Fin n) _)) (hφP : P.map (SemistableCompatibility.fSp p _) = P * a.val.map C)
    (hder : (P.map fun f => derivative f) = -(P * N.map C))
    (hK : ∀ i j, a.val i j ∈ K0 (OE E) K ∧ a⁻¹.val i j ∈ K0 (OE E) K ∧ N i j ∈ K0 (OE E) K)
    (hgen : SemistableCompatibility.IsWeilDeligneGeneric K.fixingSubgroup (toL ρ)) (Z : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E)))
    (hZ : ∀ i j, Z i j ∈ K0 (OE E) K) :
    ∃ Z₁ Z₂ : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E)), (∀ i j, Z₁ i j ∈ K0 (OE E) K ∧ Z₂ i j ∈ K0 (OE E) K) ∧
      Z = (Z₁ * N - N * Z₁) - ((p : BmaxPlusWithCoefficients p (OE E)) • (a.val * Z₂.map (fB _) * a⁻¹.val) - Z₂) := by
  letI : Algebra ℚ_[p] (BmaxPlusWithCoefficients p (OE E)) := (BreuilKisin.GaloisInvariantsOfPeriods.qA (OE E)).toAlgebra
  obtain ⟨M, hM0, hM⟩ := per_K0 fd fK
  let mats : Fin 4 → Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E)) := ![a.val, a⁻¹.val, N, Z]
  have hmK : ∀ l i j, mats l i j ∈ BreuilKisin.GaloisInvariantsOfPeriods.CoefficientUnramifiedSubring (OE E) K := by
    intro l i j
    fin_cases l
    · exact (hK i j).1
    · exact (hK i j).2.1
    · exact (hK i j).2.2
    · exact hZ i j
  have hGK : gens M mats ⊆ BreuilKisin.GaloisInvariantsOfPeriods.CoefficientUnramifiedSubring (OE E) K := by
    rintro _ ⟨⟨k, l, i, j⟩, rfl⟩
    exact iterate_fB_mem_KS (hmK l i j) k
  let R1 : Subalgebra ℚ_[p] (BmaxPlusWithCoefficients p (OE E)) := Algebra.adjoin ℚ_[p] (gens M mats)
  have hR1K : ∀ x ∈ R1, x ∈ BreuilKisin.GaloisInvariantsOfPeriods.CoefficientUnramifiedSubring (OE E) K := by
    let KSa : Subalgebra ℚ_[p] (BmaxPlusWithCoefficients p (OE E)) :=
      { BreuilKisin.GaloisInvariantsOfPeriods.CoefficientUnramifiedSubring (OE E) K with algebraMap_mem' := fun a => qA_mem_KS_OE a }
    exact fun x hx => (Algebra.adjoin_le (S := KSa) hGK) hx
  have hfin : FiniteDimensional ℚ_[p] R1 := by
    refine Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) fun x hx => ?_
    obtain ⟨F, hF, h0⟩ := int_K0 fd fK (hGK hx)
    exact ⟨F, hF, h0⟩
  have hred : IsReduced R1 := ⟨fun x ⟨k, hk⟩ => Subtype.ext (nil_K0 fd fK (hR1K x x.2) (k := k) (by
    have := congrArg Subtype.val hk
    simpa using this))⟩
  let fBa : BmaxPlusWithCoefficients p (OE E) →ₐ[ℚ_[p]] BmaxPlusWithCoefficients p (OE E) := { BreuilKisin.fB (OE E) with commutes' := fun a => fB_apply_qA a }
  have hmap : ∀ x ∈ R1, BreuilKisin.fB (OE E) x ∈ R1 := by
    have : R1.map fBa ≤ R1 := by
      rw [AlgHom.map_adjoin]
      exact Algebra.adjoin_le fun y ⟨x, hx, e⟩ =>
        e ▸ Algebra.subset_adjoin (frobenius_mem_gens (fun l i j => hM _ (hmK l i j)) hx)
    exact fun x hx => this ⟨x, hx, rfl⟩
  let σ0 : R1 →ₐ[ℚ_[p]] R1 := (fBa.comp R1.val).codRestrict R1 fun x => hmap x.1 x.2
  have hσ0 : ∀ x : R1, (σ0 x : BmaxPlusWithCoefficients p (OE E)) = BreuilKisin.fB (OE E) x := fun x => rfl
  have hit : ∀ (k : ℕ) (x : R1), ((σ0)^[k] x : BmaxPlusWithCoefficients p (OE E)) = (BreuilKisin.fB (OE E))^[k] x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hσ0, ih]
  have hper : ∀ x : R1, (σ0)^[M] x = x := fun x => Subtype.ext (by rw [hit]; exact hM _ (hR1K x x.2))
  have hbij : Function.Bijective σ0 := by
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    refine ⟨fun x y h => ?_, fun x => ⟨(σ0)^[M'] x, ?_⟩⟩
    · rw [← hper x, ← hper y, Function.iterate_succ_apply, Function.iterate_succ_apply, h]
    · rw [← Function.iterate_succ_apply' σ0, hper]
  let σe : R1 ≃ₐ[ℚ_[p]] R1 := AlgEquiv.ofBijective σ0 hbij
  have memR : ∀ l i j, mats l i j ∈ R1 := fun l i j => Algebra.subset_adjoin (mem_gens hM0 mats l i j)
  let toR : Fin 4 → Matrix (Fin n) (Fin n) R1 := fun l => Matrix.of fun i j => ⟨mats l i j, memR l i j⟩
  let vM : Matrix (Fin n) (Fin n) R1 →+* Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E)) := R1.val.toRingHom.mapMatrix
  have hv : Function.Injective vM := Matrix.map_injective Subtype.val_injective
  have htoR : ∀ l, vM (toR l) = mats l := fun l => Matrix.ext fun i j => rfl
  have hσ : ∀ X, vM (X.map σe) = (vM X).map (BreuilKisin.fB (OE E)) := fun X => Matrix.ext fun i j => rfl
  have hsm : ∀ X, vM ((p : ℚ_[p]) • X) = (p : BmaxPlusWithCoefficients p (OE E)) • vM X := fun X => Matrix.ext fun i j => by
    change ((p : ℚ_[p]) • X i j : BmaxPlusWithCoefficients p (OE E)) = (p : BmaxPlusWithCoefficients p (OE E)) * (X i j : BmaxPlusWithCoefficients p (OE E))
    rw [Algebra.smul_def]
    congr 1
    exact map_natCast (BreuilKisin.GaloisInvariantsOfPeriods.qA (OE E)) p
  have m0 : mats 0 = a.val := rfl
  have m1 : mats 1 = a⁻¹.val := rfl
  have m2 : mats 2 = N := rfl
  have m3 : mats 3 = Z := rfl
  have haa : toR 0 * toR 1 = 1 := hv (by rw [map_mul, htoR, htoR, m0, m1, map_one]; exact a.mul_inv)
  have h : ∀ Y : Matrix (Fin n) (Fin n) R1, toR 0 * Y.map σe = (p : ℚ_[p]) • (Y * toR 0) →
      Y * toR 2 = toR 2 * Y → Y = 0 := by
    intro Y h1 h2
    apply hv
    rw [map_zero]
    refine PeriodRingElementVanishing.eq_zero_of_frobenius_eq_smul_of_commute hc hWD fd hrep hinv hPQ hφP hder hgen (fun i j => hR1K _ (Y i j).2) ?_ ?_
    · have := congrArg vM h1
      rw [map_mul, htoR, hσ, hsm, map_mul, htoR, m0] at this
      exact this
    · have := congrArg vM h2
      rw [map_mul, map_mul, htoR, m2] at this
      exact this
  obtain ⟨W1, W2, hW⟩ := TraceCommutationSurjective.surj (F := ℚ_[p]) σe (toR 0) (toR 1) (toR 2) haa (p : ℚ_[p]) h (toR 3)
  refine ⟨vM W1, vM W2, fun i j => ⟨hR1K _ (W1 i j).2, hR1K _ (W2 i j).2⟩, ?_⟩
  have := congrArg vM hW
  rw [htoR, m3, map_sub, map_sub, map_sub, map_mul, map_mul, hsm, map_mul, map_mul, hσ, htoR, htoR, htoR, m0, m1,
    m2] at this
  exact this

end
end EichlerShimuraIwahori.UnramifiedCoefficientSurjection
end
section

namespace EichlerShimuraIwahori

theorem genSurj {p : ℕ} [Fact p.Prime] (hc : SemistableCompatibility.T.LogCocycleLaws p) (hWD : SemistableCompatibility.T.WeilDeligneOfPeriodMatrix p) : SemistableCompatibility.T.GenSurj p := by
  intro E K n c ρ P Q a N fd fK hrep hinv hPQ hφP hder _ hK hgen Z hZ
  exact UnramifiedCoefficientSurjection.surj_K0 hc hWD fd fK hrep hinv hPQ hφP hder hK hgen Z hZ

end EichlerShimuraIwahori

end
section

namespace SemistableCompatibility.Main0
theorem relL (p : ℕ) [Fact p.Prime] : T.OrbitConnectedBasicLaws p := SemistableCompatibility.orbitConnectedBasicLaws_holds (PadicHodge.local_admissibility_laws p) (PadicHodge.weilDeligneProperties_holds p) (A.lawN p) (A.weilDeligneLaws_holds p)
theorem relL2 (p : ℕ) [Fact p.Prime] : T.OrbitConnectedTensorTwistLaws p := SemistableCompatibility.orbitConnectedTensorTwistLaws_holds (PadicHodge.local_admissibility_laws p) (PadicHodge.weilDeligneProperties_holds p) (A.lawN p) (A.weilDeligneLaws_holds p)
theorem purityLaws_holds (p : ℕ) [Fact p.Prime] : T.PurityLaws p := PhiModuleTheory.G.purityLaws_of_weilDeligneLaws p (A.lawN p) (A.weilDeligneLaws_holds p)
theorem locS : T.SemistableLocalLaws := fun p _ => ⟨A.lawN p, A.weilDeligneLaws_holds p, relL p, purityLaws_holds p, PhiModuleTheory.G.blockDiagonal_laws p (A.lawN p) (A.weilDeligneLaws_holds p),
  PhiModuleTheory.G.symmetricPower_laws p (A.lawN p) (A.weilDeligneLaws_holds p), PhiModuleTheory.X.mono p⟩
end SemistableCompatibility.Main0
end
section

namespace SemistableCompatibility.Main1
variable (hW : ∀ (p : ℕ) [Fact p.Prime], T.WeilDeligneOfPeriodMatrix p)
include hW
theorem intP (p : ℕ) [Fact p.Prime] : T.SemistableIntegralPeriods p :=
  intP_of_weilDeligneLaws (A.exponentialLaws_holds p) (A.logCocycleLaws_holds p) (A.ivP p) (A.intP1 p) (hW p) (A.weilDeligneLaws_holds p)
theorem realN (p : ℕ) [Fact p.Prime] : T.MonodromyDatumPoints p :=
  realN_of_weilDeligneLaws (A.exponentialLaws_holds p) (A.logCocycleLaws_holds p) (A.ivP p) (A.realN1 p) (hW p) (A.weilDeligneLaws_holds p)
theorem laws_and_exponential_and_logCocycle (p : ℕ) [Fact p.Prime] : SemistablePeriodLaws p ∧ T.NilpotentExpLaws p ∧ T.LogCocycleLaws p :=
  ⟨⟨A.ivP p, A.sqP p, A.opsP p, intP hW p, A.lawN p, A.weilDeligneLaws_holds p⟩, A.exponentialLaws_holds p, A.logCocycleLaws_holds p⟩
theorem semistableLimit_holds : T.SemistableBoxLimit := semistableBoxLimit_holds (laws_and_exponential_and_logCocycle hW)
theorem algBox : SemistableCompatibility.CrystallineLimits.AlgBox := algBox_B (laws_and_exponential_and_logCocycle hW)
theorem clJ : T.ClJ := semistable_bounded_monodromy_closed (laws_and_exponential_and_logCocycle hW)
theorem boxReg : T.BoxReg := boxReg_B (laws_and_exponential_and_logCocycle hW)
theorem semistableLinksAtPRefined_of_tangentBound (hT : T.SemistableGenericTangentBound) : T.SemistableLinksAtPRefined :=
  semistableLinksAtPRefined_of_purityLaws A.exponentialLaws_holds A.logCocycleLaws_holds A.ivP A.sqP (intP hW) A.lawN A.weilDeligneLaws_holds (realN hW) A.sStMax hW
    (fun p _ => galT_of_logCocycleLaws (A.exponentialLaws_holds p) (A.logCocycleLaws_holds p)) (clJ hW) (boxReg hW) hT Main0.purityLaws_holds
end SemistableCompatibility.Main1
end
section

namespace SemistableCompatibility.BlockC
theorem genSurj (p : ℕ) [Fact p.Prime] : T.GenSurj p := EichlerShimuraIwahori.genSurj (A.logCocycleLaws_holds p) (A.weilDeligneOfPeriodMatrix_holds p)
theorem semistable_tangentBound : T.SemistableGenericTangentBound :=
  tangent_bound_of_cocycle_bound (fun p _ => semistableCocycleDimBound_of_cocycleLaws p (A.ivP p) (genSurj p) (A.logCocycleLaws_holds p)) A.logCocycleLaws_holds A.ivP A.sqP A.lawN
    (Main1.clJ A.weilDeligneOfPeriodMatrix_holds) (Main1.boxReg A.weilDeligneOfPeriodMatrix_holds)
theorem famSt : T.FamSt :=
  famSt_blockC A.exponentialLaws_holds A.logCocycleLaws_holds A.ivP A.sqP A.intP A.lawN A.weilDeligneLaws_holds A.realN A.sStMax A.weilDeligneOfPeriodMatrix_holds
    (fun p _ => galT_of_logCocycleLaws (A.exponentialLaws_holds p) (A.logCocycleLaws_holds p)) (Main1.clJ A.weilDeligneOfPeriodMatrix_holds)
theorem boxSLaw : T.BoxSLaw := EichlerShimuraIwahori.boxSLaw (Main1.clJ A.weilDeligneOfPeriodMatrix_holds) (Main1.boxReg A.weilDeligneOfPeriodMatrix_holds) semistable_tangentBound
theorem semistableLinksAtPRefined_holds : T.SemistableLinksAtPRefined := Main1.semistableLinksAtPRefined_of_tangentBound A.weilDeligneOfPeriodMatrix_holds semistable_tangentBound
end SemistableCompatibility.BlockC

end
