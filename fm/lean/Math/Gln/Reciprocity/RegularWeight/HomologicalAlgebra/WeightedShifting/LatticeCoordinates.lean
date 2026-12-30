import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.TensorLatticeStatements
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.PlacesUnderEmbeddings
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.NilpotentEntryBounds
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.CharacterCounting
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.MatrixIntegrality
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.TwistedCupProduct
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.GlobalIwasawa
section
set_option linter.unusedVariables false
open Matrix
noncomputable section
namespace WeightedShifting
namespace IntegralCoordinates
open SiegelBlockStatements CoordinateBasisCancellation
variable {Mx : Type} [AddCommGroup Mx] {R : ℕ} {L : AddSubgroup Mx} (b : Module.Basis (Fin R) ℤ L) {p : ℕ} (k : ℕ)
theorem pi_sum {ι : Type} (s : Finset ι) (g : ι → Mx) (hg : ∀ i, PI L p (g i)) : PI L p (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pi_mem (p := p) L.zero_mem
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact pi_add (hg a) ih
theorem latticeCoord_sum {ι : Type} (s : Finset ι) (g : ι → Mx) (hg : ∀ i, PI L p (g i)) :
    LatticeCoordinates.integralCoordinatesModPow L b p k (∑ i ∈ s, g i) = ∑ i ∈ s, LatticeCoordinates.integralCoordinatesModPow L b p k (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using latticeCoord_zero₂ b k (p := p)
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, crd_add_of_PI b k (hg a) (pi_sum s g hg), ih]
theorem sum_b (Y : L) : (Y : Mx) = ∑ j, (b.repr Y j) • ((b j : L) : Mx) := by
  conv_lhs => rw [← b.sum_repr Y]
  rw [← L.subtype_apply, map_sum]
  simp
def mat (f : Mx →+ Mx) : Matrix (Fin R) (Fin R) (ZMod (p ^ k)) := Matrix.of fun i j => LatticeCoordinates.integralCoordinatesModPow L b p k (f (b j : Mx)) i
theorem crd_map_eq_mat_mulVec (f : Mx →+ Mx) (hf : ∀ Y ∈ L, PI L p (f Y)) {Y : Mx} (hY : Y ∈ L) :
    LatticeCoordinates.integralCoordinatesModPow L b p k (f Y) = mat b k f *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k Y := by
  have e : f Y = ∑ j, (b.repr ⟨Y, hY⟩ j) • f ((b j : L) : Mx) := by
    calc f Y = f ((⟨Y, hY⟩ : L) : Mx) := rfl
      _ = _ := by rw [sum_b b ⟨Y, hY⟩, map_sum]; simp [map_zsmul]
  rw [e, latticeCoord_sum b k _ _ (fun j => pi_zsmul (hf _ (b j).2) _), crd_of_mem b k hY]
  funext i
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, mat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [crd_zsmul_of_PI b k (hf _ (b j).2), Pi.smul_apply, smul_eq_mul, mul_comm]
theorem crd_map_eq_mulVec (f : Mx →+ Mx) (hf : ∀ Y ∈ L, PI L p (f Y)) {Y : Mx} (hY : PI L p Y) :
    LatticeCoordinates.integralCoordinatesModPow L b p k (f Y) = mat b k f *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k Y := by
  obtain ⟨n, hn, hm⟩ := hY
  have h1 := crd_map_eq_mat_mulVec b k f hf hm
  have hfY : PI L p (f Y) := pi_of_smul hn (by rw [← map_nsmul]; exact hf _ hm)
  rw [map_nsmul, crd_nsmul_of_PI b k hfY, crd_nsmul_of_PI b k ⟨n, hn, hm⟩, Matrix.mulVec_smul] at h1
  exact cancel k hn h1
theorem crd_surjective [Fact p.Prime] (u : Fin R → ZMod (p ^ k)) : ∃ Y ∈ L, LatticeCoordinates.integralCoordinatesModPow L b p k Y = u := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨(b.repr.symm (Finsupp.equivFunOnFinite.symm (fun j => ((u j).val : ℤ))) : L), SetLike.coe_mem _, ?_⟩
  rw [crd_of_mem b k (SetLike.coe_mem _)]
  funext i
  have e : b.repr ⟨_, SetLike.coe_mem (b.repr.symm (Finsupp.equivFunOnFinite.symm (fun j => ((u j).val : ℤ))))⟩ =
      Finsupp.equivFunOnFinite.symm (fun j => ((u j).val : ℤ)) := by
    rw [Subtype.coe_eta]; exact b.repr.apply_symm_apply _
  rw [e]
  simp
end IntegralCoordinates
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
open Matrix
noncomputable section
namespace WeightedShifting
namespace ConjugationAction
open SiegelBlockStatements CoordinateBasisCancellation IntegralCoordinates
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
  {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {prq : siegel F →* GLq F Rank.r}
def cjA (A : Matrix (Fin Rank.r) (Fin Rank.r) F) : Matrix (Fin Rank.r) (Fin Rank.r) F →+ Matrix (Fin Rank.r) (Fin Rank.r) F :=
  (AddMonoidHom.mulRight Aᴴ).comp (AddMonoidHom.mulLeft A)
theorem cjA_apply (A Y : Matrix (Fin Rank.r) (Fin Rank.r) F) : cjA A Y = A * Y * Aᴴ := rfl
theorem cjA_mul (A B Y : Matrix (Fin Rank.r) (Fin Rank.r) F) : cjA (A * B) Y = cjA A (cjA B Y) := by
  simp only [cjA_apply, conjTranspose_mul, Matrix.mul_assoc]
theorem cjA_one (Y : Matrix (Fin Rank.r) (Fin Rank.r) F) : cjA 1 Y = Y := by simp [cjA_apply]
variable {R : ℕ} {L : AddSubgroup (Matrix (Fin Rank.r) (Fin Rank.r) F)} (b : Module.Basis (Fin R) ℤ L) {p : ℕ} (k : ℕ)
theorem mat_mul (A B : Matrix (Fin Rank.r) (Fin Rank.r) F) (hA : ∀ Y ∈ L, PI L p (cjA A Y))
    (hB : ∀ Y ∈ L, PI L p (cjA B Y)) :
    mat (p := p) b k (cjA (A * B)) = mat (p := p) b k (cjA A) * mat (p := p) b k (cjA B) := by
  ext i j
  have e := crd_map_eq_mulVec b k (cjA A) hA (hB _ (b j).2)
  have e2 := congrFun e i
  simp only [mat, Matrix.of_apply, cjA_mul] at e2 ⊢
  rw [e2, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  simp only [Matrix.of_apply]
theorem mat_one : mat b k (p := p) (cjA (1 : Matrix (Fin Rank.r) (Fin Rank.r) F)) = 1 := by
  ext i j
  simp only [mat, Matrix.of_apply, cjA_one, latticeCoord_basis, Matrix.one_apply, Pi.single_apply]
theorem aB_pi (hp : IsSiegelProjection prq) {ΓM : Subgroup (GLq F Rank.r)} (π : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* ΓM)
    (hπ : ∀ γ, (π γ).1 = prq ⟨γ.1, γ.2.2⟩) (g : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) :
    aB g = ((π g).1 : GL (Fin Rank.r) F).val := by
  ext i j
  rw [hπ g, hp]; rfl
end ConjugationAction
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
open Matrix
noncomputable section
namespace WeightedShifting
namespace CrossedHomomorphismCoordinates
open SiegelBlockStatements CoordinateBasisCancellation IntegralCoordinates ConjugationAction
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
  {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {prq : siegel F →* GLq F Rank.r}
  {R : ℕ} {L : AddSubgroup (Matrix (Fin Rank.r) (Fin Rank.r) F)} (b : Module.Basis (Fin R) ℤ L) {p : ℕ} (k : ℕ)
theorem pIntegral_cjA_aB (hp : IsSiegelProjection prq) (hreal : ∀ Y ∈ L, ∃ a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq, UnipotentBlockInjective.blk a = Y)
    (hint : ∀ γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F), PI L p (uD γ)) (g : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) :
    ∀ Y ∈ L, PI L p (cjA (aB g) Y) := by
  intro Y hY
  obtain ⟨a, ha, rfl⟩ := hreal Y hY
  rw [cjA_apply, UnipotentBlockConjugation.conj_eq hp g a ha]
  exact pi_sub (hint _) (hint _)
theorem pIntegral_cjA_levi (hp : IsSiegelProjection prq) (hreal : ∀ Y ∈ L, ∃ a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq, UnipotentBlockInjective.blk a = Y)
    (hint : ∀ γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F), PI L p (uD γ)) {ΓM : Subgroup (GLq F Rank.r)}
    (π : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* ΓM) (hπ : ∀ γ, (π γ).1 = prq ⟨γ.1, γ.2.2⟩) (hs : Function.Surjective π)
    (x : ΓM) : ∀ Y ∈ L, PI L p (cjA ((x.1 : GL (Fin Rank.r) F).val) Y) := by
  obtain ⟨g, rfl⟩ := hs x
  rw [← aB_pi hp π hπ g]
  exact pIntegral_cjA_aB hp hreal hint g
def rho {ΓM : Subgroup (GLq F Rank.r)} (P P' : Matrix (Fin R) (Fin R) (ZMod (p ^ k)))
    (hPP : P * P' = 1) (hP'P : P' * P = 1)
    (hx : ∀ x : ΓM, ∀ Y ∈ L, PI L p (cjA ((x.1 : GL (Fin Rank.r) F).val) Y)) :
    ΓM →* Matrix (Fin R) (Fin R) (ZMod (p ^ k)) where
  toFun x := P * mat (p := p) b k (cjA ((x.1 : GL (Fin Rank.r) F).val)) * P'
  map_one' := by
    show P * mat (p := p) b k (cjA (1 : Matrix (Fin Rank.r) (Fin Rank.r) F)) * P' = 1
    rw [mat_one, Matrix.mul_one, hPP]
  map_mul' x y := by
    show P * mat (p := p) b k (cjA ((x.1 : GL (Fin Rank.r) F).val * (y.1 : GL (Fin Rank.r) F).val)) * P' = _
    rw [mat_mul b k _ _ (hx x) (hx y)]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P' P, hP'P, Matrix.one_mul]
theorem rho_apply {ΓM : Subgroup (GLq F Rank.r)} (P P' : Matrix (Fin R) (Fin R) (ZMod (p ^ k)))
    (hPP : P * P' = 1) (hP'P : P' * P = 1)
    (hx : ∀ x : ΓM, ∀ Y ∈ L, PI L p (cjA ((x.1 : GL (Fin Rank.r) F).val) Y)) (x : ΓM) :
    rho b k P P' hPP hP'P hx x = P * mat (p := p) b k (cjA ((x.1 : GL (Fin Rank.r) F).val)) * P' := rfl
theorem crossed (hp : IsSiegelProjection prq) (hreal : ∀ Y ∈ L, ∃ a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq, UnipotentBlockInjective.blk a = Y)
    (hint : ∀ γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F), PI L p (uD γ)) {ΓM : Subgroup (GLq F Rank.r)}
    (π : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* ΓM) (hπ : ∀ γ, (π γ).1 = prq ⟨γ.1, γ.2.2⟩)
    (P P' : Matrix (Fin R) (Fin R) (ZMod (p ^ k))) (hPP : P * P' = 1) (hP'P : P' * P = 1)
    (hx : ∀ x : ΓM, ∀ Y ∈ L, PI L p (cjA ((x.1 : GL (Fin Rank.r) F).val) Y)) (g h : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) :
    P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k (uD (g * h)) = P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k (uD g) +
      rho b k P P' hPP hP'P hx (π g) *ᵥ (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k (uD h)) := by
  have hc : uD h = uD h := rfl
  rw [UnipotentBlockConjugation.unipotentPart_mul, ← cjA_apply, crd_add_of_PI b k (hint g) (by
      obtain ⟨n, hn, hm⟩ := hint h
      exact pi_of_smul hn (by rw [← map_nsmul]; exact pIntegral_cjA_aB hp hreal hint g _ hm)),
    crd_map_eq_mulVec b k _ (pIntegral_cjA_aB hp hreal hint g) (hint h), rho_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, aB_pi hp π hπ g, Matrix.mul_assoc, Matrix.mul_assoc, hP'P, Matrix.mul_one]
end CrossedHomomorphismCoordinates
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
open Matrix
noncomputable section
namespace WeightedShifting
namespace IdempotentCoordinates
open SiegelBlockStatements CoordinateBasisCancellation IntegralCoordinates ConjugationAction
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
  {R : ℕ} {L : AddSubgroup (Matrix (Fin Rank.r) (Fin Rank.r) F)} (b : Module.Basis (Fin R) ℤ L) {p : ℕ} (k : ℕ)
  (e : F) (P P' : Matrix (Fin R) (Fin R) (ZMod (p ^ k))) (q : ℕ)
theorem pi_e (hSm : ∀ Y ∈ L, e • Y ∈ L) {Y : Matrix (Fin Rank.r) (Fin Rank.r) F} (hY : PI L p Y) : PI L p (e • Y) := by
  obtain ⟨n, hn, hm⟩ := hY
  exact ⟨n, hn, by rw [smul_comm]; exact hSm _ hm⟩
theorem pi_1e (hSm : ∀ Y ∈ L, e • Y ∈ L) {Y : Matrix (Fin Rank.r) (Fin Rank.r) F} (hY : PI L p Y) :
    PI L p ((1 - e) • Y) := by
  rw [sub_smul, one_smul]; exact pi_sub hY (pi_e e hSm hY)
theorem crd_eq_of_pk_sub {Y Z : Matrix (Fin Rank.r) (Fin Rank.r) F} (hY : PI L p Y) (hZ : PI L p Z) (h : CoprimeMultipleMemPrimePowLattice L p k (Y - Z)) :
    LatticeCoordinates.integralCoordinatesModPow L b p k Y = LatticeCoordinates.integralCoordinatesModPow L b p k Z := by
  have := crd_eq_zero_of_Pk b k (pi_sub hY hZ) h
  rw [latticeCoord_sub b k hY hZ] at this
  exact sub_eq_zero.1 this
theorem hE' (hSm : ∀ Y ∈ L, e • Y ∈ L)
    (hE : ∀ Y ∈ L, P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k (e • Y) = fun i => if q ≤ i.val then (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k Y) i else 0)
    {Y : Matrix (Fin Rank.r) (Fin Rank.r) F} (hY : PI L p Y) :
    P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k (e • Y) = fun i => if q ≤ i.val then (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k Y) i else 0 := by
  obtain ⟨n, hn, hm⟩ := hY
  have h1 := hE _ hm
  rw [smul_comm, crd_nsmul_of_PI b k (pi_e e hSm ⟨n, hn, hm⟩), crd_nsmul_of_PI b k ⟨n, hn, hm⟩, Matrix.mulVec_smul,
    Matrix.mulVec_smul] at h1
  refine cancel k hn ?_
  rw [h1]
  funext i
  simp only [Pi.smul_apply]
  split_ifs <;> simp
theorem low (hSm : ∀ Y ∈ L, e • Y ∈ L)
    (hE : ∀ Y ∈ L, P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k (e • Y) = fun i => if q ≤ i.val then (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k Y) i else 0)
    {Z : Matrix (Fin Rank.r) (Fin Rank.r) F} (hZ : PI L p Z) (i : Fin R) (hi : i.val < q) :
    (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k Z) i = (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k ((1 - e) • Z)) i := by
  rw [sub_smul, one_smul, latticeCoord_sub b k hZ (pi_e e hSm hZ), Matrix.mulVec_sub, hE' b k e P q hSm hE hZ]
  simp [Nat.not_le.2 hi]
theorem high (hSm : ∀ Y ∈ L, e • Y ∈ L)
    (hE : ∀ Y ∈ L, P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k (e • Y) = fun i => if q ≤ i.val then (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k Y) i else 0)
    {Z : Matrix (Fin Rank.r) (Fin Rank.r) F} (hZ : PI L p Z) (i : Fin R) (hi : q ≤ i.val) :
    (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k Z) i = (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k (e • Z)) i := by
  rw [hE' b k e P q hSm hE hZ]; simp [hi]
end IdempotentCoordinates
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
open Matrix
noncomputable section
namespace WeightedShifting
namespace ScalarUnitShape
open SiegelBlockStatements CoordinateBasisCancellation IntegralCoordinates ConjugationAction IdempotentCoordinates
variable [Rank] {F : Fld} [NumberField F] [IsCMField F]
  {R : ℕ} {L : AddSubgroup (Matrix (Fin Rank.r) (Fin Rank.r) F)} (b : Module.Basis (Fin R) ℤ L) {p : ℕ} (k : ℕ)
  (e : F) (P P' : Matrix (Fin R) (Fin R) (ZMod (p ^ k))) (q : ℕ)
theorem shape [Fact p.Prime] (hSm : ∀ Y ∈ L, e • Y ∈ L)
    (hE : ∀ Y ∈ L, P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k (e • Y) = fun i => if q ≤ i.val then (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k Y) i else 0)
    (hPP : P * P' = 1) (hP'P : P' * P = 1) (A : Matrix (Fin Rank.r) (Fin Rank.r) F) (hA : ∀ Y ∈ L, PI L p (cjA A Y))
    (hT : ∀ Y ∈ L, CoprimeMultipleMemPrimePowLattice L p k ((1 - e) • (A * Y * Aᴴ - Y))) (i j : Fin R) (hij : i.val < q ∨ j.val < q) :
    (P * mat (p := p) b k (cjA A) * P') i j = if i = j then 1 else 0 := by
  have hv : (P * mat (p := p) b k (cjA A) * P') i j = ((P * mat (p := p) b k (cjA A) * P') *ᵥ Pi.single j 1) i := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  obtain ⟨Y, hYL, hY⟩ := crd_surjective b k (P' *ᵥ Pi.single j 1)
  have hPY : P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k Y = Pi.single j 1 := by rw [hY, Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec]
  have hMv : (P * mat (p := p) b k (cjA A) * P') *ᵥ Pi.single j 1 = P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k (cjA A Y) := by
    rw [crd_map_eq_mulVec b k _ hA (pi_mem hYL), hY]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hv, hMv]
  by_cases hi : i.val < q
  · rw [low b k e P q hSm hE (hA Y hYL) i hi,
      crd_eq_of_pk_sub b k (pi_1e e hSm (hA Y hYL)) (pi_1e e hSm (pi_mem hYL)) (by rw [← smul_sub, cjA_apply]; exact hT Y hYL),
      ← low b k e P q hSm hE (pi_mem hYL) i hi, hPY, Pi.single_apply]
  · have hj : j.val < q := hij.resolve_left hi
    have hq : q ≤ i.val := Nat.not_lt.1 hi
    have hne : i ≠ j := fun h => by rw [h] at hq; omega
    have e1 : e • cjA A Y = cjA A (e • Y) := by simp [cjA_apply, Matrix.mul_smul, Matrix.smul_mul]
    have h0 : LatticeCoordinates.integralCoordinatesModPow L b p k (e • Y) = 0 := by
      have h1 := hE Y hYL
      rw [hPY] at h1
      have h2 : (fun i : Fin R => if q ≤ i.val then (Pi.single j (1 : ZMod (p ^ k)) : Fin R → ZMod (p ^ k)) i else 0) = 0 := by
        funext i'
        by_cases h : q ≤ i'.val
        · have : i' ≠ j := fun h' => by rw [h'] at h; omega
          simp [h, this]
        · simp [h]
      rw [h2] at h1
      have := congrArg (fun v => P' *ᵥ v) h1
      simpa [Matrix.mulVec_mulVec, hP'P] using this
    rw [high b k e P q hSm hE (hA Y hYL) i hq, e1, crd_map_eq_mulVec b k _ hA (pi_e e hSm (pi_mem hYL)), h0]
    simp [hne]
theorem unitS {n : ℕ} (hn : n.Coprime p) {a c : ZMod (p ^ k)} (h : (n : ZMod (p ^ k)) * a = (n : ZMod (p ^ k)) * c) :
    a = c := by
  have hu := LatticeCoordinates.natCast_mul_inv_eq_one_of_coprime p k hn
  have := congrArg (fun x => ((n : ZMod (p ^ k)))⁻¹ * x) h
  simp only [← mul_assoc] at this
  rwa [mul_comm _ (n : ZMod (p ^ k)), hu, one_mul, one_mul] at this
theorem scal_mem (hSm : ∀ Y ∈ L, e • Y ∈ L)
    (hE : ∀ Y ∈ L, P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k (e • Y) = fun i => if q ≤ i.val then (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k Y) i else 0)
    (c : F) (hc : ∀ Y ∈ L, PI L p (c • Y)) (h1 : ∀ Y ∈ L, CoprimeMultipleMemPrimePowLattice L p k ((1 - e) • (c • Y - Y)))
    (h2 : ∀ Y ∈ L, CoprimeMultipleMemPrimePowLattice L p k (e • (((1 + p : F) * c) • Y - Y))) {Y : Matrix (Fin Rank.r) (Fin Rank.r) F} (hY : Y ∈ L)
    (i : Fin R) : (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k (c • Y)) i =
      (if q ≤ i.val then ((1 + p : ZMod (p ^ k)))⁻¹ else 1) * (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k Y) i := by
  by_cases hi : q ≤ i.val
  · rw [if_pos hi]
    have hcp : (1 + p).Coprime p := Nat.coprime_add_self_left.2 (Nat.coprime_one_left p)
    have e2 : ((1 + p : F) * c) • Y = (1 + p) • (c • Y) := by
      rw [mul_smul, ← Nat.cast_smul_eq_nsmul F]; push_cast; rfl
    have h2' := h2 Y hY
    rw [e2] at h2'
    have h4 : LatticeCoordinates.integralCoordinatesModPow L b p k (e • ((1 + p) • (c • Y))) = LatticeCoordinates.integralCoordinatesModPow L b p k (e • Y) := by
      refine crd_eq_of_pk_sub b k ?_ (pi_e e hSm (pi_mem hY)) ?_
      · exact pi_e e hSm (by have := pi_zsmul (hc Y hY) ((1 + p : ℕ) : ℤ); rwa [natCast_zsmul] at this)
      · rw [← smul_sub]; exact h2'
    have h5 : (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k Y) i = ((1 + p : ℕ) : ZMod (p ^ k)) * (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k (c • Y)) i := by
      rw [high b k e P q hSm hE (pi_mem hY) i hi, ← h4, smul_comm, crd_nsmul_of_PI b k (pi_e e hSm (hc Y hY)),
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← high b k e P q hSm hE (hc Y hY) i hi]
    rw [h5, ← mul_assoc]
    push_cast
    rw [← Nat.cast_one, ← Nat.cast_add, mul_comm ((((1 + p : ℕ)) : ZMod (p ^ k)))⁻¹, LatticeCoordinates.natCast_mul_inv_eq_one_of_coprime p k hcp, one_mul]
  · rw [if_neg hi, one_mul, low b k e P q hSm hE (hc Y hY) i (Nat.lt_of_not_le hi),
      crd_eq_of_pk_sub b k (pi_1e e hSm (hc Y hY)) (pi_1e e hSm (pi_mem hY)) (by rw [← smul_sub]; exact h1 Y hY),
      ← low b k e P q hSm hE (pi_mem hY) i (Nat.lt_of_not_le hi)]
end ScalarUnitShape
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
open Matrix
noncomputable section
namespace WeightedShifting
namespace PrimeIdealNormMembership
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
theorem asIdeal_not_le_of_ne {v u : Pl F} (h : v ≠ u) : ¬ v.asIdeal ≤ u.asIdeal := fun hle =>
  h (IsDedekindDomain.HeightOneSpectrum.ext (v.isMaximal.eq_of_le u.isPrime.ne_top hle))
theorem avoid {w₀ w w' : Pl F} (h1 : w₀ ≠ w) (h2 : w₀ ≠ w') :
    ∃ x : 𝓞 F, x ∈ w₀.asIdeal ∧ x ∉ w.asIdeal ∧ x ∉ w'.asIdeal := by
  obtain ⟨a, ha0, ha⟩ := Set.not_subset.1 (asIdeal_not_le_of_ne h1)
  obtain ⟨b, hb0, hb⟩ := Set.not_subset.1 (asIdeal_not_le_of_ne h2)
  by_cases hab : a ∈ w'.asIdeal
  · by_cases hbw : b ∈ w.asIdeal
    · refine ⟨a + b, w₀.asIdeal.add_mem ha0 hb0, fun h => ha ?_, fun h => hb ?_⟩
      · have := w.asIdeal.sub_mem h hbw; simpa using this
      · have := w'.asIdeal.sub_mem h hab; simpa using this
    · exact ⟨b, hb0, hbw, hb⟩
  · exact ⟨a, ha0, ha, hab⟩
theorem norm_mem {w₀ : Pl F} (x : 𝓞 F) (hx : x ∈ w₀.asIdeal) : ((Algebra.norm ℤ x : ℤ) : 𝓞 F) ∈ w₀.asIdeal := by
  have h := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 F) x
  rw [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at h
  exact w₀.asIdeal.mem_of_dvd h hx
theorem prime_dvd_of_intCast_mem_asIdeal {w₀ : Pl F} (hp : ((p : ℕ) : 𝓞 F) ∈ w₀.asIdeal) (n : ℤ) (hn : (n : 𝓞 F) ∈ w₀.asIdeal) : (p : ℤ) ∣ n := by
  by_contra h
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)
  obtain ⟨u, v, huv⟩ := (Irreducible.coprime_iff_not_dvd hpr.irreducible).2 h
  apply w₀.isPrime.ne_top
  rw [Ideal.eq_top_iff_one]
  have e : (1 : 𝓞 F) = (u : 𝓞 F) * ((p : ℤ) : 𝓞 F) + (v : 𝓞 F) * (n : 𝓞 F) := by
    have := congrArg (Int.cast : ℤ → 𝓞 F) huv; push_cast at this ⊢; exact this.symm
  rw [e]
  exact w₀.asIdeal.add_mem (w₀.asIdeal.mul_mem_left _ (by exact_mod_cast hp)) (w₀.asIdeal.mul_mem_left _ hn)
end PrimeIdealNormMembership
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
open Matrix
noncomputable section
namespace WeightedShifting
namespace NormProductEmbedding
open PrimeIdealNormMembership
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
theorem prodNorm (ι : Ql p ≃+* ℂ) (x : 𝓞 F) :
    ‖ι.symm ((Algebra.norm ℤ x : ℤ) : ℂ)‖ = ∏ τ : F →+* ℂ, ‖ι.symm (τ (x : F))‖ := by
  rw [← DiagonalCurves.JacobiSumHeckeCharacter.emb_prod x, map_prod, norm_prod]
theorem intLe (m : ℤ) : ‖((m : ℤ) : PadicAlgCl p)‖ ≤ 1 :=
  EmbeddingIdealAboveP.norm_le_one_int _ (by simpa using (isIntegral_algebraMap (R := ℤ) (A := PadicAlgCl p) (x := m)))
theorem exTau (ι : Ql p ≃+* ℂ) {w w₀ : Pl F} (hw₀ : w₀ ∈ UnitaryTraceFormula.ovP F p) (h1 : w₀ ≠ w) (h2 : w₀ ≠ cP w) :
    ∃ τ : F →+* ℂ, ¬ OvA ι τ w ∧ ¬ OvA ι τ (cP w) := by
  by_contra hall
  push_neg at hall
  obtain ⟨x, hx0, hxw, hxc⟩ := avoid h1 h2
  have hone : ∀ τ : F →+* ℂ, ‖ι.symm (τ (x : F))‖ = 1 := by
    intro τ
    refine le_antisymm (EmbeddingIdealAboveP.norm_emb_le ι τ x) (not_lt.1 fun hlt => ?_)
    by_cases hτ : OvA ι τ w
    · exact hxw ((hτ x).2 hlt)
    · exact hxc ((hall τ hτ x).2 hlt)
  have hprod := prodNorm ι x
  simp only [hone, Finset.prod_const_one] at hprod
  obtain ⟨m, hm⟩ := prime_dvd_of_intCast_mem_asIdeal (p := p) hw₀ _ (norm_mem x hx0)
  rw [hm] at hprod
  push_cast at hprod
  rw [map_mul, map_natCast, map_intCast, norm_mul] at hprod
  have h3 := EmbeddingIdealAboveP.norm_p_lt (p := p)
  have h4 := intLe (p := p) m
  have h5 : ‖((p : ℕ) : PadicAlgCl p)‖ * ‖((m : ℤ) : PadicAlgCl p)‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) h4) h3
  exact absurd hprod (ne_of_lt h5)
end NormProductEmbedding
theorem embeddingsOverPlaceLtComplexPlaces_holds : SiegelBlockStatements.EmbeddingsOverPlaceLtComplexPlaces := by
  intro _ F _ _ p _ ι w w₀ hw hw₀ h1 h2 hc
  obtain ⟨τ, hτ1, hτ2⟩ := NormProductEmbedding.exTau ι hw₀ h1 h2
  have hdis : Disjoint (Finset.univ.filter fun τ : F →+* ℂ => OvA ι τ w)
      (Finset.univ.filter fun τ : F →+* ℂ => OvA ι τ (cP w)) := by
    rw [Finset.disjoint_filter]
    intro σ _ h h'
    exact hc (OtherPlaceAboveP.place_under_embedding_unique h' h)
  have hsub : (Finset.univ.filter fun τ : F →+* ℂ => OvA ι τ w) ∪
      (Finset.univ.filter fun τ : F →+* ℂ => OvA ι τ (cP w)) ⊆ Finset.univ.erase τ := by
    intro σ hσ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_univ _⟩
    subst e
    rcases hσ with h | h
    · exact hτ1 h
    · exact hτ2 h
  have hc1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, OtherPlaceAboveP.card_c, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, NumberField.Embeddings.card] at hc1
  have hd := SkewLatticeRank.dim_eq F
  rw [Fintype.card_fin] at hd
  have hr := IwahoriModel.Rank.pos
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hr2 : 0 < Rank.r ^ 2 := by positivity
  have key : 2 * (Finset.univ.filter fun τ : F →+* ℂ => OvA ι τ w).card < 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) := by
    have : Rank.r ^ 2 * (2 * Fintype.card (AutomorphicRepresentationsGL.CP F)) = Rank.r ^ 2 * Module.finrank ℚ F := by rw [← hd]; ring
    have h6 : 2 * Fintype.card (AutomorphicRepresentationsGL.CP F) = Module.finrank ℚ F := Nat.eq_of_mul_eq_mul_left hr2 this
    omega
  exact Nat.mul_lt_mul_of_pos_left (by omega) hr2
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
open Matrix
noncomputable section
namespace WeightedShifting
namespace RadicalActionAssembly
open SiegelBlockStatements CoordinateBasisCancellation IntegralCoordinates ConjugationAction CrossedHomomorphismCoordinates IdempotentCoordinates ScalarUnitShape SiegelIwahoriStatements
variable [Rank] {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)}
  {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {prq : siegel F →* GLq F Rank.r}
theorem smul_nsmul_comm_matrix (c : F) (n : ℕ) (Y : Matrix (Fin Rank.r) (Fin Rank.r) F) : c • (n • Y) = n • (c • Y) := by
  rw [← Nat.cast_smul_eq_nsmul F n, ← Nat.cast_smul_eq_nsmul F n, smul_smul, smul_smul, mul_comm]
theorem scal_pi {R : ℕ} {L : AddSubgroup (Matrix (Fin Rank.r) (Fin Rank.r) F)} (b : Module.Basis (Fin R) ℤ L) {p : ℕ}
    (k : ℕ) (e : F) (P : Matrix (Fin R) (Fin R) (ZMod (p ^ k))) (q : ℕ) (hSm : ∀ Y ∈ L, e • Y ∈ L)
    (hE : ∀ Y ∈ L, P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k (e • Y) = fun i => if q ≤ i.val then (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k Y) i else 0)
    (c : F) (hc : ∀ Y ∈ L, PI L p (c • Y)) (h1 : ∀ Y ∈ L, CoprimeMultipleMemPrimePowLattice L p k ((1 - e) • (c • Y - Y)))
    (h2 : ∀ Y ∈ L, CoprimeMultipleMemPrimePowLattice L p k (e • (((1 + p : F) * c) • Y - Y))) {Y : Matrix (Fin Rank.r) (Fin Rank.r) F} {n : ℕ}
    (hn : n.Coprime p) (hm : n • Y ∈ L) (hcY : PI L p (c • Y)) (i : Fin R) : (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k (c • Y)) i =
      (if q ≤ i.val then ((1 + p : ZMod (p ^ k)))⁻¹ else 1) * (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k Y) i := by
  have h := scal_mem b k e P q hSm hE c hc h1 h2 hm i
  have e1 : LatticeCoordinates.integralCoordinatesModPow L b p k (c • (n • Y)) = (n : ZMod (p ^ k)) • LatticeCoordinates.integralCoordinatesModPow L b p k (c • Y) := by
    rw [smul_nsmul_comm_matrix]; exact crd_nsmul_of_PI b k hcY n
  have e2 := crd_nsmul_of_PI b k ⟨n, hn, hm⟩ n
  refine unitS k hn ?_
  calc (n : ZMod (p ^ k)) * (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k (c • Y)) i = (P *ᵥ LatticeCoordinates.integralCoordinatesModPow L b p k (c • (n • Y))) i := by
        rw [e1, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    _ = _ := h
    _ = _ := by rw [e2, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring
theorem pi_ker {ΓM : Subgroup (GLq F Rank.r)} (π : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) →* ΓM)
    (hπ : ∀ γ, (π γ).1 = prq ⟨γ.1, γ.2.2⟩) (a : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F)) (ha : a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq) : π a = 1 :=
  Subtype.ext ((hπ a).trans (MonoidHom.mem_ker.1 ha))
def bas {R p k : ℕ} (P P' : Matrix (Fin R) (Fin R) (ZMod (p ^ k))) (hPP : P * P' = 1) (hP'P : P' * P = 1) :
    Module.Basis (Fin R) (ZMod (p ^ k)) (Fin R → ZMod (p ^ k)) :=
  (Pi.basisFun (ZMod (p ^ k)) (Fin R)).map (LinearEquiv.ofLinear (Matrix.toLin' P) (Matrix.toLin' P')
    (by rw [← Matrix.toLin'_mul, hPP, Matrix.toLin'_one]) (by rw [← Matrix.toLin'_mul, hP'P, Matrix.toLin'_one]))
theorem bas_apply {R p k : ℕ} (P P' : Matrix (Fin R) (Fin R) (ZMod (p ^ k))) (hPP : P * P' = 1) (hP'P : P' * P = 1)
    (i : Fin R) : bas P P' hPP hP'P i = P *ᵥ Pi.single i 1 := by
  simp [bas, Matrix.toLin'_apply]
theorem assemble (hB : LatticeHasIntegerBasis) (hI : UnipotentCoordinatePIntegral) (hC : ChineseRemainderElementExists) (hSm : LatticeChineseRemainderStable) (hT : LeviActsTriviallyModPrimePow) (hV : KernelLocalPartVanishesModPrimePow) (hR : RkW) (hD : CentralElementScaling)
    (hL : EmbeddingsOverPlaceLtComplexPlaces) : SiegelUnipotentCoordinates.SiegelUnipotentCrossedHom := by
  intro _ iw F _ _ p _ ι k S w w₀ m J lam X pr prq H hms ΓM π hπ hπs hle
  have hp := H.isSiegelProjection_rational
  obtain ⟨b⟩ := hB iw F p k S w w₀ m J lam X pr prq H
  have hwS : w ∈ S := H.ovp H.wover
  obtain ⟨e, he⟩ := hC F p k w H.wover (H.spl w hwS).1
  obtain ⟨P, P', hPP, hP'P, hE⟩ := hR iw F p ι k S w w₀ m J lam X pr prq H e he b
  have hS' := hSm iw F p k S w w₀ m J lam X pr prq H e he
  have hint : ∀ γ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F), PI (SkewLatticeStatements.Lc (S := S) (J := J) hp) p (uD γ) :=
    hI iw F p k S w w₀ m J lam X pr prq H
  have hreal : ∀ Y ∈ SkewLatticeStatements.Lc (S := S) (J := J) hp, ∃ a ∈ SiegelDataStatements.siegelUnipotentKernel S J prq, UnipotentBlockInjective.blk a = Y :=
    fun Y ⟨a, ha, hb, _⟩ => ⟨a, ha, hb⟩
  have hx := pIntegral_cjA_levi hp hreal hint π hπ hπs
  have hT' := hT iw F p k S w w₀ m J lam X pr prq H hms e he
  obtain ⟨d, c, hdA, hdu, hcI, hc1, hc2, hdw⟩ := hD iw F p k S w w₀ m J lam X pr prq H hms e he
  have hlt := hL F p ι w w₀ H.wover H.wzero H.ne1 H.ne2 (H.spl w hwS).1
  refine ⟨_, _, hlt, fun γ => P *ᵥ LatticeCoordinates.integralCoordinatesModPow _ b p k (uD γ), rho b k P P' hPP hP'P hx, d, rfl, rfl,
    fun g h => crossed b k hp hreal hint π hπ P P' hPP hP'P hx g h, ?_, ?_, ?_, ?_, ?_, hdw⟩
  ·
    intro x i j hij
    obtain ⟨g, rfl⟩ := hπs x
    rw [rho_apply, ← aB_pi hp π hπ g]
    exact shape b k e P P' _ hS' hE hPP hP'P (aB g) (pIntegral_cjA_aB hp hreal hint g) (hT' g) i j hij
  ·
    refine ⟨fun a ha a' ha' => ⟨UnipotentKernelTorsionFree.kerComm hp a ha a' ha', ?_⟩, fun a ha n hn h1 => UnipotentKernelTorsionFree.unipotentKernel_torsionFree hp a ha n hn h1,
      LatticeCoordinateBijection.nZero hp (SkewLatticeStatements.Lc (S := S) (J := J) hp), fun a ha => ha.1, ?_, ?_⟩
    · beta_reduce
      rw [crossed b k hp hreal hint π hπ P P' hPP hP'P hx a a', pi_ker π hπ a ha, map_one, Matrix.one_mulVec]
    · have hbij := LatticeCoordinateBijection.fCo_bij (S := S) (J := J) hp _ b hreal
      refine ⟨_, (MulEquiv.ofBijective _ hbij).symm, bas P P' hPP hP'P, fun i => ?_⟩
      set a := (MulEquiv.ofBijective _ hbij).symm (Multiplicative.ofAdd (Pi.single i 1)) with ha
      have hfa : LatticeCoordinateBijection.blockCoordinateHom hp _ b a = Multiplicative.ofAdd (Pi.single i 1) := by
        rw [ha]; exact (MulEquiv.ofBijective _ hbij).apply_symm_apply _
      rw [bas_apply]
      show P *ᵥ Pi.single i 1 = P *ᵥ LatticeCoordinates.integralCoordinatesModPow _ b p k (uD a.1)
      rw [UnipotentBlockConjugation.uD_eq_blk_of_mem_kerQ hp a.1 a.2.1, crd_of_mem b k a.2.2]
      congr 1
      funext j
      have e2 : b.repr ⟨UnipotentBlockInjective.blk a.1, a.2.2⟩ j = (Pi.single i (1 : ℤ) : Fin _ → ℤ) j :=
        congrFun (Multiplicative.ofAdd.injective hfa) j
      rw [e2]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    · intro a ha
      obtain ⟨n, hn, hM⟩ := hint a
      refine ⟨n, hn, (SiegelDataStatements.siegelUnipotentKernel S J prq).pow_mem ha n, ?_⟩
      rw [UnipotentBlockInjective.blk_pow hp a ha n, ← UnipotentBlockConjugation.uD_eq_blk_of_mem_kerQ hp a ha]
      exact hM
  ·
    intro a ha hdeep i hi
    have h0 : LatticeCoordinates.integralCoordinatesModPow _ b p k (e • uD a) = 0 := by
      rw [UnipotentBlockConjugation.uD_eq_blk_of_mem_kerQ hp a ha] at *
      exact crd_eq_zero_of_Pk b k (pi_e e hS' (by rw [← UnipotentBlockConjugation.uD_eq_blk_of_mem_kerQ hp a ha]; exact hint a))
        (hV iw F p k S w w₀ m J lam X pr prq H e he a ha hdeep)
    have h1 := congrFun (hE' b k e P _ hS' hE (hint a)) i
    rw [h0, Matrix.mulVec_zero, if_pos hi] at h1
    exact h1.symm
  ·
    intro γ
    exact Subtype.ext (Units.ext (by rw [← aB_pi hp π hπ, ← aB_pi hp π hπ, hdA]))
  ·
    intro γ i
    obtain ⟨n, hn, hm⟩ := hint γ
    have hcY : PI (SkewLatticeStatements.Lc (S := S) (J := J) hp) p (c • uD γ) := by
      obtain ⟨n', hn', hm'⟩ := hcI _ hm
      exact pi_of_smul hn ⟨n', hn', by rwa [← smul_nsmul_comm_matrix c n (uD γ)]⟩
    show (P *ᵥ LatticeCoordinates.integralCoordinatesModPow _ b p k (uD (d⁻¹ * γ * d))) i = _
    rw [hdu]
    exact scal_pi b k e P _ hS' hE c hcI hc1 hc2 hn hm hcY i
end RadicalActionAssembly
theorem siegelUnipotentCrossedHom_holds (hB : SiegelBlockStatements.LatticeHasIntegerBasis) (hI : SiegelBlockStatements.UnipotentCoordinatePIntegral) (hC : SiegelBlockStatements.ChineseRemainderElementExists) (hSm : SiegelBlockStatements.LatticeChineseRemainderStable)
    (hT : SiegelBlockStatements.LeviActsTriviallyModPrimePow) (hV : SiegelBlockStatements.KernelLocalPartVanishesModPrimePow) (hR : SiegelBlockStatements.RkW) (hD : SiegelBlockStatements.CentralElementScaling) :
    SiegelUnipotentCoordinates.SiegelUnipotentCrossedHom :=
  RadicalActionAssembly.assemble hB hI hC hSm hT hV hR hD embeddingsOverPlaceLtComplexPlaces_holds
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace IntegralMatrixNorms
section clear
open AutomorphyLiftingStatement hiding Pl
variable {p : ℕ} [Fact p.Prime]
theorem mem_Ol_iff_norm_le_one (x : Ql p) : x ∈ Ol p ↔ ‖x‖ ≤ 1 := by
  show Valued.v x ≤ 1 ↔ _
  rw [PadicAlgCl.valuation_def, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
theorem norm_p : ‖(p : Ql p)‖ = 1 / (p : ℝ) := by
  have h := congrArg (fun x : NNReal => (x : ℝ)) (PadicAlgCl.valuation_p p)
  simpa [PadicAlgCl.valuation_coe] using h
theorem norm_p_lt : ‖(p : Ql p)‖ < 1 := by
  rw [norm_p]; have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [div_lt_one (by linarith)]; exact this
theorem p_mem : (p : Ql p) ∈ Ol p := (mem_Ol_iff_norm_le_one (p := p) _).2 (norm_p_lt (p := p)).le
theorem pow_mul_mem (x : Ql p) : ∃ c : ℕ, ∀ c' ≥ c, (p : Ql p) ^ c' * x ∈ Ol p := by
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (‖x‖ + 1) by positivity) (norm_p_lt (p := p))
  refine ⟨c, fun c' hc' => (mem_Ol_iff_norm_le_one _).2 ?_⟩
  rw [norm_mul, norm_pow]
  have h1 : ‖(p : Ql p)‖ ^ c' ≤ ‖(p : Ql p)‖ ^ c := pow_le_pow_of_le_one (norm_nonneg _) norm_p_lt.le hc'
  have h2 : ‖(p : Ql p)‖ ^ c * (‖x‖ + 1) < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hc; linarith
  nlinarith [norm_nonneg x, pow_nonneg (norm_nonneg (p : Ql p)) c']
theorem pow_mul_mem_fin {α : Type} [Fintype α] (x : α → Ql p) : ∃ c : ℕ, ∀ a, (p : Ql p) ^ c * x a ∈ Ol p := by
  choose c hc using fun a => pow_mul_mem (p := p) (x a)
  exact ⟨∑ a, c a, fun a => hc a _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))⟩
def IsPrimePowMultiple (k : ℕ) (x : Ql p) : Prop := ∃ o : Ol p, x = (p : Ql p) ^ k * o
theorem cg_zero (k : ℕ) : IsPrimePowMultiple (p := p) k 0 := ⟨0, by simp⟩
theorem cg_add {k : ℕ} {x y : Ql p} (hx : IsPrimePowMultiple k x) (hy : IsPrimePowMultiple k y) : IsPrimePowMultiple k (x + y) := by
  obtain ⟨o, rfl⟩ := hx; obtain ⟨o', rfl⟩ := hy; exact ⟨o + o', by push_cast; ring⟩
theorem cg_neg {k : ℕ} {x : Ql p} (hx : IsPrimePowMultiple k x) : IsPrimePowMultiple k (-x) := by
  obtain ⟨o, rfl⟩ := hx; exact ⟨-o, by push_cast; ring⟩
theorem cg_sub {k : ℕ} {x y : Ql p} (hx : IsPrimePowMultiple k x) (hy : IsPrimePowMultiple k y) : IsPrimePowMultiple k (x - y) := by
  rw [sub_eq_add_neg]; exact cg_add hx (cg_neg hy)
theorem cg_mul {k : ℕ} {x y : Ql p} (hy : y ∈ Ol p) (hx : IsPrimePowMultiple k x) : IsPrimePowMultiple k (y * x) := by
  obtain ⟨o, rfl⟩ := hx; exact ⟨⟨y, hy⟩ * o, by push_cast; ring⟩
theorem cg_sum {k : ℕ} {α : Type} (s : Finset α) (f : α → Ql p) (h : ∀ a ∈ s, IsPrimePowMultiple k (f a)) : IsPrimePowMultiple k (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cg_zero k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact cg_add (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
theorem prod_mem {α : Type} (s : Finset α) (f : α → Ql p) (h : ∀ a ∈ s, f a ∈ Ol p) : ∏ a ∈ s, f a ∈ Ol p :=
  Subring.prod_mem (Ol p).toSubring h
theorem cg_prod {k : ℕ} {α : Type} (s : Finset α) (f d : α → Ql p) (hf : ∀ a ∈ s, f a ∈ Ol p) (hd : ∀ a ∈ s, d a ∈ Ol p)
    (h : ∀ a ∈ s, IsPrimePowMultiple k (f a - d a)) : IsPrimePowMultiple k (∏ a ∈ s, f a - ∏ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cg_zero k
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have e : f a * ∏ b ∈ s, f b - d a * ∏ b ∈ s, d b =
        f a * (∏ b ∈ s, f b - ∏ b ∈ s, d b) + (∏ b ∈ s, d b) * (f a - d a) := by ring
    rw [e]
    exact cg_add (cg_mul (hf a (Finset.mem_insert_self a s))
        (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)) (fun b hb => hd b (Finset.mem_insert_of_mem hb))
          (fun b hb => h b (Finset.mem_insert_of_mem hb))))
      (cg_mul (prod_mem s d fun b hb => hd b (Finset.mem_insert_of_mem hb)) (h a (Finset.mem_insert_self a s)))
theorem algebraMap_Ok_eq_zero_of_cg {k : ℕ} (x : Ol p) (h : IsPrimePowMultiple k (x : Ql p)) : algebraMap (Ol p) (Ok p k) x = 0 := by
  obtain ⟨o, ho⟩ := h
  rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
  exact ⟨o, Subtype.ext (by rw [ho]; push_cast; ring)⟩
end clear
section block
open AutomorphyLiftingStatement hiding Pl
variable {p : ℕ} [Fact p.Prime] {M R D : Type} [Fintype M] [Fintype R] [Fintype D] [DecidableEq R]
theorem blockI (k : ℕ) (Mw : M → M → Ql p) (Rr : R → R → Ql p) (Ii : M × R → D → Ql p) (Wq : D → D → Ql p) (s cq : Ql p)
    (hI : ∀ x d, Ii x d ∈ Ol p) (hM : ∀ t t', s * Mw t t' ∈ Ol p) (hRc : ∀ i i', IsPrimePowMultiple k (Rr i i' - if i = i' then 1 else 0))
    (h : ∀ t i d, ∑ t', ∑ i', Mw t t' * Rr i i' * Ii (t', i') d = cq * ∑ d', Ii (t, i) d' * Wq d' d) (i : R) (t : M) (d : D) :
    IsPrimePowMultiple k (∑ t', s * Mw t t' * Ii (t', i) d - s * cq * ∑ d', Ii (t, i) d' * Wq d' d) := by
  have e1 : ∑ t', ∑ i', s * Mw t t' * (Rr i i' - if i = i' then 1 else 0) * Ii (t', i') d =
      s * (∑ t', ∑ i', Mw t t' * Rr i i' * Ii (t', i') d) - ∑ t', s * Mw t t' * Ii (t', i) d := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t' _ => ?_
    have e2 : ∑ i', s * Mw t t' * (if i = i' then (1 : Ql p) else 0) * Ii (t', i') d = s * Mw t t' * Ii (t', i) d := by
      simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]; rw [Finset.sum_ite_eq]; simp
    rw [Finset.mul_sum, ← e2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i' _ => by ring
  have e3 : ∑ t', s * Mw t t' * Ii (t', i) d - s * cq * ∑ d', Ii (t, i) d' * Wq d' d =
      -(∑ t', ∑ i', s * Mw t t' * (Rr i i' - if i = i' then 1 else 0) * Ii (t', i') d) := by
    rw [e1, h t i d]; ring
  rw [e3]
  refine cg_neg (cg_sum _ _ fun t' _ => cg_sum _ _ fun i' _ => ?_)
  rw [show s * Mw t t' * (Rr i i' - if i = i' then 1 else 0) * Ii (t', i') d =
    (s * Mw t t' * Ii (t', i') d) * (Rr i i' - if i = i' then 1 else 0) by ring]
  exact cg_mul (Subring.mul_mem (Ol p).toSubring (hM t t') (hI _ _)) (hRc i i')
theorem blockP (k : ℕ) (Mw : M → M → Ql p) (Rr : R → R → Ql p) (Pi : D → M × R → Ql p) (Wq : D → D → Ql p) (s cq : Ql p)
    (hP : ∀ d x, Pi d x ∈ Ol p) (hM : ∀ t t', s * Mw t t' ∈ Ol p) (hRc : ∀ i i', IsPrimePowMultiple k (Rr i i' - if i = i' then 1 else 0))
    (h : ∀ d t i, ∑ t', ∑ i', Pi d (t', i') * Mw t' t * Rr i' i = cq * ∑ d', Wq d d' * Pi d' (t, i)) (i : R) (t : M) (d : D) :
    IsPrimePowMultiple k (∑ t', Pi d (t', i) * (s * Mw t' t) - s * cq * ∑ d', Wq d d' * Pi d' (t, i)) := by
  have e1 : ∑ t', ∑ i', Pi d (t', i') * (s * Mw t' t) * (Rr i' i - if i' = i then 1 else 0) =
      s * (∑ t', ∑ i', Pi d (t', i') * Mw t' t * Rr i' i) - ∑ t', Pi d (t', i) * (s * Mw t' t) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t' _ => ?_
    have e2 : ∑ i', Pi d (t', i') * (s * Mw t' t) * (if i' = i then (1 : Ql p) else 0) = Pi d (t', i) * (s * Mw t' t) := by
      simp only [mul_ite, mul_one, mul_zero]; rw [Finset.sum_ite_eq']; simp
    rw [Finset.mul_sum, ← e2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i' _ => by ring
  have e3 : ∑ t', Pi d (t', i) * (s * Mw t' t) - s * cq * ∑ d', Wq d d' * Pi d' (t, i) =
      -(∑ t', ∑ i', Pi d (t', i') * (s * Mw t' t) * (Rr i' i - if i' = i then 1 else 0)) := by
    rw [e1, h d t i]; ring
  rw [e3]
  exact cg_neg (cg_sum _ _ fun t' _ => cg_sum _ _ fun i' _ =>
    cg_mul (Subring.mul_mem (Ol p).toSubring (hP _ _) (hM t' t)) (hRc i' i))
theorem cg_delta {α β : Type} [Fintype α] [DecidableEq β] (k : ℕ) (f : α → Ql p) (x y : α → β)
    (hf : ∀ a, ∃ o : Ol p, f a = (if x a = y a then 1 else 0) + (p : Ql p) ^ k * o) :
    (∀ a, f a ∈ Ol p) ∧ IsPrimePowMultiple k (∏ a, f a - ∏ a, (if x a = y a then (1 : Ql p) else 0)) := by
  have hm : ∀ a, f a ∈ Ol p := fun a => by
    obtain ⟨o, ho⟩ := hf a; rw [ho]
    refine Subring.add_mem (Ol p).toSubring ?_ (Subring.mul_mem (Ol p).toSubring (Subring.pow_mem _ p_mem k) o.2)
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  refine ⟨hm, cg_prod _ _ _ (fun a _ => hm a) (fun a _ => ?_) (fun a _ => ?_)⟩
  · split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  · obtain ⟨o, ho⟩ := hf a; exact ⟨o, by rw [ho]; ring⟩
end block
section factors
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLq)
open scoped Classical Matrix
open TensorLatticeShifting
def tensorPowerDegree {F : Fld} {n : ℕ} (lam : (F →+* ℂ) → Fin n → ℤ) (sg : Bool) (j : ℤ) (σ : F →+* ℂ) : ℕ :=
  (∑ t, (if sg then lam σ t + j else j - lam σ t)).toNat
theorem tensorPowerDegree_cast {F : Fld} {n : ℕ} (lam : (F →+* ℂ) → Fin n → ℤ) (sg : Bool) (j : ℤ) (σ : F →+* ℂ)
    (h : ∀ t, 0 ≤ (if sg then lam σ t + j else j - lam σ t)) :
    (tensorPowerDegree lam sg j σ : ℤ) = ∑ t, (if sg then lam σ t + j else j - lam σ t) :=
  Int.toNat_of_nonneg (Finset.sum_nonneg fun t _ => h t)
theorem append_comp {α : Type} {r : ℕ} (f : (α → ℕ)) (u v : Fin r → α) :
    Fin.append (fun i => f (u i)) (fun i => f (v i)) = fun i => f (Fin.append u v i) := by
  funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp only [Fin.append_left, Fin.append_right]
theorem inv_map {F : Fld} {n : ℕ} (σ : F →+* ℂ) (g : GLq F n) : (g.val.map σ)⁻¹ = (g⁻¹).val.map σ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [← Matrix.map_mul (f := σ), show (g⁻¹).val * g.val = 1 from g.inv_mul, Matrix.map_one _ σ.map_zero σ.map_one]
theorem repMatrixInBasis_eq {F : Fld} [NumberField F] {n dW : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρC : Representation ℂ (GLq F n) V) (e : V ≃ₗ[ℂ] (Fin dW → ℂ)) (γ : GLq F n) (Aq : Matrix (Fin dW) (Fin dW) ℂ)
    (h : ∀ v, e (ρC γ v) = Aq *ᵥ e v) : repMatrixInBasis ρC e γ = Aq := by
  ext a b
  simp only [repMatrixInBasis, LinearMap.toMatrix'_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [h, LinearEquiv.apply_symm_apply, Matrix.mulVec_single_one]; rfl
end factors
end IntegralMatrixNorms
end WeightedShifting
end
end
section
open NumberField
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLq)
open IwahoriModel (Rank)
open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ReindexedDeltaProduct
open TensorLatticeShifting IntegralMatrixNorms
open AlgebraicLatticeStatements (TM)
theorem sum_reindex_prod_equiv {β : Type} [AddCommMonoid β] {X T R : Type} [Fintype X] [Fintype T] [Fintype R] {dM nC : ℕ}
    (eX : X ≃ T × R) (eqM : T ≃ Fin dM) (eR : R ≃ Fin nC) (g : X → β) :
    ∑ i : Fin nC, ∑ t : Fin dM, g (eX.symm (eqM.symm t, eR.symm i)) = ∑ x, g x := by
  calc _ = ∑ v : R, ∑ t : Fin dM, g (eX.symm (eqM.symm t, v)) :=
        Equiv.sum_comp eR.symm (fun v => ∑ t : Fin dM, g (eX.symm (eqM.symm t, v)))
    _ = ∑ v : R, ∑ u : T, g (eX.symm (u, v)) := Finset.sum_congr rfl fun v _ => Equiv.sum_comp eqM.symm (fun u => g (eX.symm (u, v)))
    _ = ∑ y : T × R, g (eX.symm y) := by rw [Finset.sum_comm, Fintype.sum_prod_type]
    _ = ∑ x, g x := Equiv.sum_comp eX.symm g
theorem facApp {F : Fld} [NumberField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {n r : ℕ} (sgb : Bool)
    (τ1 τ2 : Fin r → (F →+* ℂ)) (rv1 rv2 : Bool) (A B : Fin r → Matrix (Fin n) (Fin n) (Ql p)) (g : GLq F n)
    (hA : ∀ i a b, ι.symm (signedEmbeddingFactor sgb rv1 (g.val.map (τ1 i)) a b) = A i a b)
    (hB : ∀ i a b, ι.symm (signedEmbeddingFactor sgb rv2 (g.val.map (τ2 i)) a b) = B i a b) (j : Fin (r + r)) (a b : Fin n) :
    ι.symm (signedEmbeddingFactor sgb (Fin.append (fun _ => rv1) (fun _ => rv2) j) (g.val.map ⇑(Fin.append τ1 τ2 j)) a b) =
      Fin.append A B j a b := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.append_left]; exact hA j a b
  · simp only [Fin.append_right]; exact hB j a b
set_option maxHeartbeats 1000000 in
theorem prod_delta {S : Type} [Fintype S] {m : S → ℕ} {n : ℕ} {K : Type} [CommRing K]
    (i i' : (s : S) → Fin (m s) → Fin n) :
    ∏ s, ∏ u, (if i s u = i' s u then (1 : K) else 0) = if i = i' then 1 else 0 := by
  by_cases hh : i = i'
  · subst hh; simp
  · rw [if_neg hh]
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hh
    obtain ⟨u, hu⟩ := Function.ne_iff.1 hs
    exact Finset.prod_eq_zero (Finset.mem_univ s) (Finset.prod_eq_zero (Finset.mem_univ u) (if_neg hu))
theorem core [Rank] (hC : TwistedWeightDirectSummand) {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
    {dW : ℕ} (lam : (F →+* ℂ) → Fin Rank.r → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρC : Representation ℂ (GLq F Rank.r) V) (e : V ≃ₗ[ℂ] (Fin dW → ℂ)) (hwt : AutomorphicCohomology.IsWt lam ρC)
    {Γ₀ : Subgroup (GLq F Rank.r)} (W : Γ₀ →* Matrix (Fin dW) (Fin dW) (Ol p))
    (hWe : ∀ (γ : Γ₀) v, e (ρC γ v) = (W γ).map (fun o => ι (o : Ql p)) *ᵥ e v)
    (sgb : Bool) (jj : ℤ) (hnn : ∀ σ t, 0 ≤ (if sgb then lam σ t + jj else jj - lam σ t))
    {r : ℕ} (τ1 τ2 : Fin r → (F →+* ℂ)) (hinj : Function.Injective (Fin.append τ1 τ2)) (rv1 rv2 : Bool)
    (A B : GLq F Rank.r → Fin r → Matrix (Fin Rank.r) (Fin Rank.r) (Ql p))
    (hA : ∀ γ i a b, ι.symm (signedEmbeddingFactor sgb rv1 (γ.val.map (τ1 i)) a b) = A γ i a b)
    (hB : ∀ γ i a b, ι.symm (signedEmbeddingFactor sgb rv2 (γ.val.map (τ2 i)) a b) = B γ i a b)
    (Dp : ℕ → GLq F Rank.r → Prop) (hDinv : ∀ k γ, Dp k γ → Dp k γ⁻¹)
    (hrest : ∀ σ, σ ∉ Set.range (Fin.append τ1 τ2) → ∀ k γ, Dp k γ → ∀ a b,
      ∃ o : Ol p, ι.symm (σ (γ.val a b)) = (if a = b then 1 else 0) + (p : Ql p) ^ k * o) :
    ∃ c nC : ℕ, ∀ (dM : ℕ) (eqM : TM r (fun i => tensorPowerDegree lam sgb jj (τ1 i)) (fun i => tensorPowerDegree lam sgb jj (τ2 i)) ≃ Fin dM),
      ∃ (P : Fin nC → Matrix (Fin dW) (Fin dM) (Ol p)) (I : Fin nC → Matrix (Fin dM) (Fin dW) (Ol p)),
      ∑ i, P i * I i = (p : Ol p) ^ c • (1 : Matrix (Fin dW) (Fin dW) (Ol p)) ∧
      ∀ (k : ℕ) (Γ : Subgroup (GLq F Rank.r)) (h : Γ ≤ Γ₀) (WM : Γ →* Matrix (Fin dM) (Fin dM) (Ol p)) (γ : Γ) (ν : Ol p)
        (sc : Ql p), (WM γ).map (algebraMap (Ol p) (Ql p)) = (sc • tprod (Fin.append (A γ.1) (B γ.1))
          (Fin.append (fun i => tensorPowerDegree lam sgb jj (τ1 i)) (fun i => tensorPowerDegree lam sgb jj (τ2 i)))).reindex eqM eqM →
        Dp k γ.1 → (ν : Ql p) = sc * nDet p γ.1 ^ (if sgb then jj else -jj) → ∀ i,
        (WM γ * I i - ν • (I i * W ⟨γ.1, h γ.2⟩)).map (algebraMap (Ol p) (Ok p k)) = 0 ∧
        (P i * WM γ - ν • (W ⟨γ.1, h γ.2⟩ * P i)).map (algebraMap (Ol p) (Ok p k)) = 0 := by
  classical
  let φ₀ := Fin.append τ1 τ2
  let Rest := {σ : F →+* ℂ // σ ∉ Set.range φ₀}
  let φ : (Fin (r + r) ⊕ Rest) ≃ (F →+* ℂ) :=
    (Equiv.sumCongr (Equiv.ofInjective φ₀ hinj) (Equiv.refl Rest)).trans (Equiv.sumCompl (· ∈ Set.range φ₀))
  have hφl : ∀ i, φ (Sum.inl i) = φ₀ i := fun i => rfl
  have hφr : ∀ s, φ (Sum.inr s) = s.1 := fun s => rfl
  let a := fun i => tensorPowerDegree lam sgb jj (τ1 i)
  let b := fun i => tensorPowerDegree lam sgb jj (τ2 i)
  let mκ : (Fin (r + r) ⊕ Rest) → ℕ := Sum.elim (Fin.append a b) (fun s => tensorPowerDegree lam sgb jj s.1)
  let rvκ : (Fin (r + r) ⊕ Rest) → Bool := Sum.elim (Fin.append (fun _ => rv1) (fun _ => rv2)) (fun _ => false)
  have hm : ∀ x, (mκ x : ℤ) = ∑ t, (if sgb then lam (φ x) t + jj else jj - lam (φ x) t) := by
    rintro (i | s)
    · rw [← tensorPowerDegree_cast lam sgb jj _ (hnn _)]
      show ((Fin.append a b i : ℕ) : ℤ) = _
      rw [append_comp (tensorPowerDegree lam sgb jj) τ1 τ2]; rfl
    · exact tensorPowerDegree_cast lam sgb jj _ (hnn _)
  obtain ⟨I, P, hPI, hint⟩ := hC F Rank.r dW lam V ρC e hwt sgb jj _ φ mκ rvκ (fun x t => hnn _ t) hm
  let X := (x : Fin (r + r) ⊕ Rest) → Fin (mκ x) → Fin Rank.r
  obtain ⟨c₁, hc₁⟩ := pow_mul_mem_fin (p := p) (fun z : X × Fin dW => ι.symm (I z.1 z.2))
  obtain ⟨c₂, hc₂⟩ := pow_mul_mem_fin (p := p) (fun z : Fin dW × X => ι.symm (P z.1 z.2))
  let RI := (s : Rest) → Fin (tensorPowerDegree lam sgb jj s.1) → Fin Rank.r
  refine ⟨c₁ + c₂, Fintype.card RI, fun dM eqM => ?_⟩
  let eX : X ≃ TM r a b × RI := Equiv.sumPiEquivProdPi (fun x => Fin (mκ x) → Fin Rank.r)
  let eR := Fintype.equivFin RI
  let Io : X → Fin dW → Ol p := fun x d => ⟨_, hc₁ (x, d)⟩
  let Po : Fin dW → X → Ol p := fun d x => ⟨_, hc₂ (d, x)⟩
  have hIo : ∀ x d, algebraMap (Ol p) (Ql p) (Io x d) = (p : Ql p) ^ c₁ * ι.symm (I x d) := fun _ _ => rfl
  have hPo : ∀ d x, algebraMap (Ol p) (Ql p) (Po d x) = (p : Ql p) ^ c₂ * ι.symm (P d x) := fun _ _ => rfl
  refine ⟨fun i => Matrix.of fun d t => Po d (eX.symm (eqM.symm t, eR.symm i)),
    fun i => Matrix.of fun t d => Io (eX.symm (eqM.symm t, eR.symm i)) d, ?_, ?_⟩
  · ext d d'
    have hPIq : ∑ x, ι.symm (P d x) * ι.symm (I x d') = if d = d' then 1 else 0 := by
      have h1 := congrArg ι.symm (congrFun (congrFun hPI d) d')
      rw [Matrix.mul_apply, map_sum] at h1; simp only [map_mul] at h1; rw [h1, Matrix.one_apply]; split_ifs <;> simp
    rw [← ValuationSubring.algebraMap_apply, ← ValuationSubring.algebraMap_apply]
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, map_sum, map_mul, smul_eq_mul]
    rw [sum_reindex_prod_equiv eX eqM eR (fun x => algebraMap (Ol p) (Ql p) (Po d x) * algebraMap (Ol p) (Ql p) (Io x d'))]
    simp only [hIo, hPo]
    rw [show ∑ x, (p : Ql p) ^ c₂ * ι.symm (P d x) * ((p : Ql p) ^ c₁ * ι.symm (I x d')) =
      (p : Ql p) ^ (c₁ + c₂) * ∑ x, ι.symm (P d x) * ι.symm (I x d') by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring, hPIq]
    split_ifs <;> simp
  · intro k Γ h WM γ ν sc hPin hD hν i
    have hWm : (W ⟨γ.1, h γ.2⟩).map (fun o => ι (o : Ql p)) = repMatrixInBasis ρC e γ.1 :=
      (repMatrixInBasis_eq ρC e γ.1 _ (fun v => hWe ⟨γ.1, h γ.2⟩ v)).symm
    have hWq : ∀ d d', algebraMap (Ol p) (Ql p) (W ⟨γ.1, h γ.2⟩ d d') = ι.symm (repMatrixInBasis ρC e γ.1 d d') := by
      intro d d'; rw [← hWm, Matrix.map_apply, RingEquiv.symm_apply_apply]; rfl
    obtain ⟨hI1, hP1⟩ := hint γ.1
    let fac : (Fin (r + r) ⊕ Rest) → Matrix (Fin Rank.r) (Fin Rank.r) ℂ := fun x => signedEmbeddingFactor sgb (rvκ x) (γ.1.val.map (φ x))
    let Mw : TM r a b → TM r a b → Ql p := fun t t' => ∏ j, ∏ u, ι.symm (fac (Sum.inl j) (t j u) (t' j u))
    let Rr : RI → RI → Ql p := fun i i' => ∏ s, ∏ u, ι.symm (fac (Sum.inr s) (i s u) (i' s u))
    have hfull : ∀ x y, ι.symm (fullT φ mκ sgb rvκ γ.1 x y) = Mw (eX x).1 (eX y).1 * Rr (eX x).2 (eX y).2 := by
      intro x y; simp only [fullT, AutomorphicCohomology.tens, map_prod]; rw [Fintype.prod_sum_type]; rfl
    have hfac : ∀ j a' b', ι.symm (fac (Sum.inl j) a' b') = Fin.append (A γ.1) (B γ.1) j a' b' := by
      intro j a' b'
      show ι.symm (signedEmbeddingFactor sgb (rvκ (Sum.inl j)) ((γ.1.val).map (φ (Sum.inl j))) a' b') = _
      rw [hφl]; exact facApp ι sgb τ1 τ2 rv1 rv2 (A γ.1) (B γ.1) γ.1 (hA γ.1) (hB γ.1) j a' b'
    have hMw : ∀ t t', tprod (Fin.append (A γ.1) (B γ.1)) (Fin.append a b) t t' = Mw t t' := by
      intro t t'; simp only [tprod, AutomorphicCohomology.tens, Mw, hfac]
    have hM : ∀ t t', sc * Mw t t' ∈ Ol p := by
      intro t t'
      have := congrFun (congrFun hPin (eqM t)) (eqM t')
      simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.smul_apply, smul_eq_mul] at this
      have e2 : sc * Mw t t' = algebraMap (Ol p) (Ql p) (WM γ (eqM t) (eqM t')) := by
        rw [this]; exact congrArg (sc * ·) (hMw t t').symm
      rw [e2]; exact (WM γ (eqM t) (eqM t')).2
    have hrc1 : ∀ (s : Rest) a' b', ∃ o : Ol p,
        ι.symm (fac (Sum.inr s) a' b') = (if a' = b' then 1 else 0) + (p : Ql p) ^ k * o := by
      intro s a' b'
      show ∃ o : Ol p, ι.symm (signedEmbeddingFactor sgb false ((γ.1.val).map (φ (Sum.inr s))) a' b') = _
      rw [hφr]
      cases sgb
      · simp only [signedEmbeddingFactor, Bool.false_eq_true, if_false, Matrix.transpose_apply]
        rw [inv_map]
        obtain ⟨o, ho⟩ := hrest s.1 s.2 k _ (hDinv k _ hD) b' a'
        refine ⟨o, ?_⟩
        rw [Matrix.map_apply, ho]
        by_cases hab : a' = b'
        · subst hab; simp
        · simp [hab, Ne.symm hab]
      · simp only [signedEmbeddingFactor, if_true, Bool.false_eq_true, if_false]
        exact hrest s.1 s.2 k _ hD a' b'
    have hRc : ∀ i i' : RI, IsPrimePowMultiple k (Rr i i' - if i = i' then 1 else 0) := by
      intro i i'
      have hin : ∀ s, (∀ u, ι.symm (fac (Sum.inr s) (i s u) (i' s u)) ∈ Ol p) ∧
          IsPrimePowMultiple k (∏ u, ι.symm (fac (Sum.inr s) (i s u) (i' s u)) - ∏ u, (if i s u = i' s u then (1 : Ql p) else 0)) :=
        fun s => cg_delta k _ (i s) (i' s) (fun u => hrc1 s _ _)
      rw [← prod_delta i i']
      refine cg_prod _ _ _ (fun s _ => prod_mem _ _ fun u _ => (hin s).1 u) (fun s _ => prod_mem _ _ fun u _ => ?_)
        (fun s _ => (hin s).2)
      split_ifs
      · exact Subring.one_mem (Ol p).toSubring
      · exact Subring.zero_mem (Ol p).toSubring
    let cq : Ql p := nDet p γ.1 ^ (if sgb then jj else -jj)
    have hcq : ι.symm (((Algebra.norm ℚ γ.1.val.det : ℚ) : ℂ) ^ (if sgb then jj else -jj)) = cq := by
      simp only [cq, nDet, map_zpow₀, map_ratCast]
    let Ii : TM r a b × RI → Fin dW → Ql p := fun z d => (p : Ql p) ^ c₁ * ι.symm (I (eX.symm z) d)
    let Pi : Fin dW → TM r a b × RI → Ql p := fun d z => (p : Ql p) ^ c₂ * ι.symm (P d (eX.symm z))
    let Wq : Fin dW → Fin dW → Ql p := fun d d' => ι.symm (repMatrixInBasis ρC e γ.1 d d')
    have hblk : ∀ t i d, ∑ t', ∑ i', Mw t t' * Rr i i' * Ii (t', i') d = cq * ∑ d', Ii (t, i) d' * Wq d' d := by
      intro t i d
      have h1 := congrArg ι.symm (congrFun (congrFun hI1 (eX.symm (t, i))) d)
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, map_mul, hcq, map_sum, map_sum] at h1
      simp only [map_mul, hfull, Equiv.apply_symm_apply] at h1
      rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type] at h1
      simp only [Equiv.apply_symm_apply] at h1
      calc _ = (p : Ql p) ^ c₁ * ∑ t', ∑ i', Mw t t' * Rr i i' * ι.symm (I (eX.symm (t', i')) d) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t' _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i' _ => by ring
        _ = _ := by
              rw [h1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun d' _ => by ring
    have hblkP : ∀ d t i, ∑ t', ∑ i', Pi d (t', i') * Mw t' t * Rr i' i = cq * ∑ d', Wq d d' * Pi d' (t, i) := by
      intro d t i
      have h1 := congrArg ι.symm (congrFun (congrFun hP1 d) (eX.symm (t, i)))
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, map_mul, hcq, map_sum, map_sum] at h1
      simp only [map_mul, hfull, Equiv.apply_symm_apply] at h1
      rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type] at h1
      simp only [Equiv.apply_symm_apply] at h1
      calc _ = (p : Ql p) ^ c₂ * ∑ t', ∑ i', ι.symm (P d (eX.symm (t', i'))) * (Mw t' t * Rr i' i) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t' _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i' _ => by ring
        _ = _ := by
              rw [h1, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun d' _ => by ring
    have hWMe : ∀ t₀ t₁, algebraMap (Ol p) (Ql p) (WM γ t₀ t₁) = sc * Mw (eqM.symm t₀) (eqM.symm t₁) := by
      intro t₀ t₁
      have := congrFun (congrFun hPin t₀) t₁
      simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul] at this
      rw [this]; exact congrArg (sc * ·) (hMw _ _)
    have hν' : algebraMap (Ol p) (Ql p) ν = sc * cq := hν
    have hIi : ∀ x d, Ii x d ∈ Ol p := fun x d => (Io (eX.symm x) d).2
    have hPi : ∀ d x, Pi d x ∈ Ol p := fun d x => (Po d (eX.symm x)).2
    refine ⟨?_, ?_⟩
    · ext t₀ d
      rw [Matrix.map_apply, Matrix.zero_apply]
      apply algebraMap_Ok_eq_zero_of_cg
      have hb := blockI k Mw Rr Ii Wq sc cq hIi hM hRc hblk (eR.symm i) (eqM.symm t₀) d
      rw [← ValuationSubring.algebraMap_apply]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, map_sub, map_sum, map_mul,
        smul_eq_mul, hWMe, hν', hIo, hWq]
      convert hb using 2
      exact Equiv.sum_comp eqM.symm (fun t' => sc * Mw (eqM.symm t₀) t' * Ii (t', eR.symm i) d)
    · ext d t₀
      rw [Matrix.map_apply, Matrix.zero_apply]
      apply algebraMap_Ok_eq_zero_of_cg
      have hb := blockP k Mw Rr Pi Wq sc cq hPi hM hRc hblkP (eR.symm i) (eqM.symm t₀) d
      rw [← ValuationSubring.algebraMap_apply]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, map_sub, map_sum, map_mul,
        smul_eq_mul, hWMe, hν', hPo, hWq]
      convert hb using 2
      exact Equiv.sum_comp eqM.symm (fun t' => Pi d (t', eR.symm i) * (sc * Mw t' (eqM.symm t₀)))
end ReindexedDeltaProduct
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace LatticeDeterminantNonzero
section aux
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open scoped Classical Matrix
open TensorLatticeShifting IntegralMatrixNorms ReindexedDeltaProduct
theorem appInj {α : Type} {r : ℕ} (u v : Fin r → α) (hu : Function.Injective u) (hv : Function.Injective v)
    (hd : ∀ i i', u i ≠ v i') : Function.Injective (Fin.append u v) := by
  intro x y hxy
  induction x using Fin.addCases with
  | left i =>
    induction y using Fin.addCases with
    | left i' => simp only [Fin.append_left] at hxy; rw [hu hxy]
    | right i' => simp only [Fin.append_left, Fin.append_right] at hxy; exact absurd hxy (hd i i')
  | right i =>
    induction y using Fin.addCases with
    | left i' => simp only [Fin.append_left, Fin.append_right] at hxy; exact absurd hxy.symm (hd i' i)
    | right i' => simp only [Fin.append_right] at hxy; rw [hv hxy]
theorem mem_app {α : Type} {r : ℕ} (u v : Fin r → α) (i : Fin r) :
    u i ∈ Set.range (Fin.append u v) ∧ v i ∈ Set.range (Fin.append u v) :=
  ⟨⟨Fin.castAdd r i, Fin.append_left u v i⟩, ⟨Fin.natAdd r i, Fin.append_right u v i⟩⟩
theorem tensorPowerDegree_le {F : Fld} {n : ℕ} (lam : (F →+* ℂ) → Fin n → ℤ) (sg : Bool) (jj : ℤ) (σ : F →+* ℂ) (N : ℕ)
    (h : ∀ t, (if sg then lam σ t + jj else jj - lam σ t) ≤ N) : tensorPowerDegree lam sg jj σ ≤ n * N := by
  unfold tensorPowerDegree
  rw [Int.toNat_le]
  calc _ ≤ ∑ _t : Fin n, (N : ℤ) := Finset.sum_le_sum fun t _ => h t
    _ = _ := by simp
theorem nDet_ne {F : Fld} [NumberField F] {p : ℕ} [Fact p.Prime] {n : ℕ} (g : GLq F n) : nDet p g ≠ 0 := by
  unfold nDet
  rw [Rat.cast_ne_zero, Algebra.norm_ne_zero_iff]
  have := (Matrix.GeneralLinearGroup.det g).ne_zero
  rwa [Matrix.GeneralLinearGroup.val_det_apply] at this
end aux
section main
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open scoped Classical Matrix
open TensorLatticeShifting IntegralMatrixNorms ReindexedDeltaProduct
set_option maxHeartbeats 1000000 in
theorem normDetTwistedWeightLattice_of_cx_of_loc (hC : TwistedWeightDirectSummand) (hL : Loc) : NormDetTwistedWeightLattice := by
  intro _ F _ _ p _ ι w B j r dW lam τ Γ₀ W sg hw hcw hen hB hj hW
  obtain ⟨V, _, _, ρC, e, hwt, hWe⟩ := hW
  obtain ⟨hdis, hrest⟩ := hL F p ι w Rank.r r τ hw hcw hen
  let τs : Fin r → (F →+* ℂ) := fun i => (τ i).comp (starRingEnd F)
  have hτs : ∀ i x, τs i x = τ i (star x) := fun i x => rfl
  have hinjτ : Function.Injective τ := hen.1
  have hinjs : Function.Injective τs := by
    intro i i' h
    apply hinjτ; ext x
    have := RingHom.congr_fun h (star x)
    rwa [hτs, hτs, star_star] at this
  have hd : ∀ i i', τ i ≠ τs i' := by
    intro i i' h; exact hdis i' i fun x => by rw [h]; rfl
  let Dp : ℕ → GLq F Rank.r → Prop := fun k γ => ∀ u ∈ UnitaryTraceFormula.ovP F p, u ≠ w → u ≠ cP w →
    localComponentGL u (rationalToAdelicGL₅ F Rank.r γ) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ u Rank.r (k * Module.finrank ℚ F)
  have hDinv : ∀ k γ, Dp k γ → Dp k γ⁻¹ := by
    intro k γ hγ u hu h1 h2; rw [map_inv, map_inv]; exact inv_mem (hγ u hu h1 h2)
  have hrestG : ∀ (u v : Fin r → (F →+* ℂ)), (∀ i, τ i ∈ Set.range (Fin.append u v)) →
      (∀ i, τs i ∈ Set.range (Fin.append u v)) → ∀ σ, σ ∉ Set.range (Fin.append u v) → ∀ k γ, Dp k γ → ∀ a b,
      ∃ o : Ol p, ι.symm (σ (γ.val a b)) = (if a = b then 1 else 0) + (p : Ql p) ^ k * o := by
    intro u v h1 h2 σ hσ k γ hγ a b
    refine hrest σ ?_ ?_ k γ hγ a b
    · rintro ⟨i, rfl⟩; exact hσ (h1 i)
    · intro i hi
      have : σ = τs i := RingHom.ext fun x => hi x
      exact hσ (this ▸ h2 i)
  have hj' : (B : ℤ) + Rank.r ≤ j := by exact_mod_cast hj
  have hlam : ∀ σ t, -(B : ℤ) ≤ lam σ t ∧ lam σ t ≤ B := fun σ t => abs_le.mp (hB σ t)
  by_cases hs : sg
  · obtain ⟨c, nC, hcore⟩ := core hC ι lam ρC e hwt W hWe true (j : ℤ)
      (fun σ t => by show 0 ≤ lam σ t + (j : ℤ); have := hlam σ t; omega)
      τ τs (appInj τ τs hinjτ hinjs hd) false true
      (fun γ i => γ.val.map (fun x => ι.symm (τ i x)))
      (fun γ i => (γ.val.map (fun x => ι.symm (τ i (star x)))).submatrix Fin.rev Fin.rev)
      (fun γ i a b => by simp only [signedEmbeddingFactor, ↓reduceIte, Bool.false_eq_true, Matrix.map_apply])
      (fun γ i a b => by simp only [signedEmbeddingFactor, ↓reduceIte, Matrix.map_apply, Matrix.submatrix_apply]; rfl)
      Dp hDinv (hrestG τ τs (fun i => (mem_app τ τs i).1) (fun i => (mem_app τ τs i).2))
    refine ⟨fun i => tensorPowerDegree lam true j (τ i), fun i => tensorPowerDegree lam true j (τs i), c, nC, fun i => ⟨?_, ?_⟩, fun dM eqM => ?_⟩
    · exact tensorPowerDegree_le lam true j _ _ fun t => by
        show lam _ t + (j : ℤ) ≤ ((j + B : ℕ) : ℤ); have := hlam (τ i) t; push_cast; omega
    · exact tensorPowerDegree_le lam true j _ _ fun t => by
        show lam _ t + (j : ℤ) ≤ ((j + B : ℕ) : ℤ); have := hlam (τs i) t; push_cast; omega
    · obtain ⟨P, I, hsum, hI⟩ := hcore dM eqM
      refine ⟨P, I, hsum, fun k Γ h WM γ ν hPin hdeep hν i => hI k Γ h WM γ ν 1 ?_ hdeep ?_ i⟩
      · have := hPin γ; rw [if_pos hs] at this; rw [this, one_smul]; rfl
      · rw [hν, if_pos hs, one_mul]; rfl
  · obtain ⟨c, nC, hcore⟩ := core hC ι lam ρC e hwt W hWe false ((j : ℤ) - Rank.r)
      (fun σ t => by show 0 ≤ ((j : ℤ) - Rank.r) - lam σ t; have := hlam σ t; omega)
      τs τ (appInj τs τ hinjs hinjτ fun i i' h => hd i' i h.symm) true false
      (fun γ i => ((γ⁻¹.val.map (fun x => ι.symm (τ i (star x)))).submatrix Fin.rev Fin.rev)ᵀ)
      (fun γ i => (γ⁻¹.val.map (fun x => ι.symm (τ i x)))ᵀ)
      (fun γ i a b => by
        simp only [signedEmbeddingFactor, ↓reduceIte, Bool.false_eq_true, Matrix.submatrix_apply, Matrix.transpose_apply]
        rw [inv_map]; rfl)
      (fun γ i a b => by
        simp only [signedEmbeddingFactor, ↓reduceIte, Bool.false_eq_true, Matrix.transpose_apply]
        rw [inv_map]; rfl)
      Dp hDinv (hrestG τs τ (fun i => (mem_app τs τ i).2) (fun i => (mem_app τs τ i).1))
    refine ⟨fun i => tensorPowerDegree lam false ((j : ℤ) - Rank.r) (τs i), fun i => tensorPowerDegree lam false ((j : ℤ) - Rank.r) (τ i), c, nC,
      fun i => ⟨?_, ?_⟩, fun dM eqM => ?_⟩
    · exact tensorPowerDegree_le lam false _ _ _ fun t => by
        show ((j : ℤ) - Rank.r) - lam _ t ≤ ((j + B : ℕ) : ℤ); have := hlam (τs i) t; push_cast; omega
    · exact tensorPowerDegree_le lam false _ _ _ fun t => by
        show ((j : ℤ) - Rank.r) - lam _ t ≤ ((j + B : ℕ) : ℤ); have := hlam (τ i) t; push_cast; omega
    · obtain ⟨P, I, hsum, hI⟩ := hcore dM eqM
      refine ⟨P, I, hsum, fun k Γ h WM γ ν hPin hdeep hν i =>
        hI k Γ h WM γ ν (nDet p γ.1 ^ Rank.r)⁻¹ ?_ hdeep ?_ i⟩
      · have := hPin γ; rw [if_neg hs] at this; rw [this]; rfl
      · rw [hν, if_neg hs]
        show nDet p γ.1 ^ (-(j : ℤ)) = (nDet p γ.1 ^ Rank.r)⁻¹ * nDet p γ.1 ^ (-((j : ℤ) - Rank.r))
        rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ (nDet_ne γ.1)]; congr 1; ring
end main
end LatticeDeterminantNonzero
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace PlaceOverEmbedding
section valu
open scoped NumberField Classical
open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
example (x : F) : star x = IsCMField.complexConj F x := rfl
theorem norm_le_one_int (y : PadicAlgCl p) (hy : IsIntegral ℤ y) : ‖y‖ ≤ 1 := by
  have hv := Valuation.integer.integers (Valued.v : Valuation (PadicAlgCl p) NNReal)
  have h2 : IsIntegral (Valued.v : Valuation (PadicAlgCl p) NNReal).integer y := hy.tower_top
  have h3 := hv.isIntegral_iff_v_le_one.1 h2
  rw [← PadicAlgCl.valuation_coe]
  exact_mod_cast h3
theorem norm_emb_le (ι : Ql p ≃+* ℂ) (τ : F →+* ℂ) (x : 𝓞 F) : ‖ι.symm (τ (x : F))‖ ≤ 1 := by
  apply norm_le_one_int
  have := (RingOfIntegers.isIntegral_coe x).map ((ι.symm.toRingHom.comp τ).toIntAlgHom)
  simpa using this
theorem norm_p_lt : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  push_cast
  exact (div_lt_one (by linarith)).2 this
theorem p_notin (u : Pl F) (hu : ((p : ℕ) : 𝓞 F) ∈ u.asIdeal) :
    ((p : ℕ) : 𝓞 F) ∉ u.asIdeal ^ (Module.finrank ℚ F + 1) := by
  intro h
  have hN : Ideal.absNorm (Ideal.span {((p : ℕ) : 𝓞 F)}) = p ^ Module.finrank ℚ F := by
    rw [Ideal.absNorm_span_singleton]
    have : ((p : ℕ) : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) := by simp
    rw [this, Algebra.norm_algebraMap, RingOfIntegers.rank]
    simp
  have h1 : Ideal.absNorm u.asIdeal ∣ p ^ Module.finrank ℚ F :=
    hN ▸ Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hu)
  have h2 : Ideal.absNorm u.asIdeal ^ (Module.finrank ℚ F + 1) ∣ p ^ Module.finrank ℚ F := by
    rw [← map_pow, ← hN]; exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 h)
  obtain ⟨f, hf, hf'⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 h1
  have hf1 : f ≠ 0 := by
    rintro rfl
    have : Ideal.absNorm u.asIdeal = 1 := by simpa using hf'
    exact u.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 this)
  rw [hf', ← pow_mul, Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt] at h2
  have : 1 ≤ f := Nat.pos_of_ne_zero hf1
  nlinarith
theorem val_p_ge (u : Pl F) (hu : ((p : ℕ) : 𝓞 F) ∈ u.asIdeal) :
    WithZero.exp (-(Module.finrank ℚ F : ℤ)) ≤ u.valuation F ((p : ℕ) : F) := by
  have hp0 : ((p : ℕ) : F) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hne : u.valuation F ((p : ℕ) : F) ≠ 0 := (Valuation.ne_zero_iff _).2 hp0
  have e := WithZero.exp_log hne
  by_contra hlt
  push_neg at hlt
  rw [← e, WithZero.exp_lt_exp] at hlt
  have h2 : u.valuation F ((p : ℕ) : F) ≤ WithZero.exp (-((Module.finrank ℚ F + 1 : ℕ) : ℤ)) := by
    rw [← e, WithZero.exp_le_exp]; push_cast; omega
  rw [show ((p : ℕ) : F) = algebraMap (𝓞 F) F ((p : ℕ) : 𝓞 F) by simp, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_le_pow_iff_mem] at h2
  exact p_notin u hu h2
theorem cong_of (ι : Ql p ≃+* ℂ) (σ : F →+* ℂ) (u : Pl F) (hσ : OvA ι σ u) (hu : u ∈ UnitaryTraceFormula.ovP F p) (k m : ℕ)
    (hm : k * Module.finrank ℚ F ≤ m) (x : F) (hx : ‖algebraMap F (Fv F u) x‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ m) :
    ∃ o : Ol p, ι.symm (σ x) = (p : Ql p) ^ k * o := by
  have hp0 : ((p : ℕ) : F) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hvx : u.valuation F x ≤ WithZero.exp (-(m : ℤ)) := by
    by_cases hx0 : x = 0
    · simp [hx0]
    have hne : Valued.v (algebraMap F (Fv F u) x) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero_iff _ (algebraMap F (Fv F u)).injective).2 hx0)
    have e := (WithZero.exp_log hne).symm
    have hn := SymplecticTransfer.norm_of_val u e
    rw [hn, inv_pow, ← zpow_natCast, ← zpow_neg, zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ u)] at hx
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    change Valued.v (algebraMap F (Fv F u) x) ≤ _
    rw [e, WithZero.exp_le_exp]; exact hx
  have hvz : u.valuation F (x / ((p : ℕ) : F) ^ k) ≤ 1 := by
    rw [map_div₀, map_pow]
    have hpk : WithZero.exp (-(m : ℤ)) ≤ (u.valuation F ((p : ℕ) : F)) ^ k := by
      calc WithZero.exp (-(m : ℤ)) ≤ WithZero.exp ((k : ℤ) * (-(Module.finrank ℚ F : ℤ))) := by
            rw [WithZero.exp_le_exp]
            have : ((k * Module.finrank ℚ F : ℕ) : ℤ) ≤ m := by exact_mod_cast hm
            push_cast at this; linarith
        _ = WithZero.exp (-(Module.finrank ℚ F : ℤ)) ^ k := by rw [← WithZero.exp_nsmul, nsmul_eq_mul]
        _ ≤ _ := pow_le_pow_left₀ zero_le (val_p_ge u hu) k
    exact div_le_one_of_le₀ (hvx.trans hpk) zero_le
  obtain ⟨n, s, hns⟩ := u.exists_primeCompl_mul_eq_of_integer (x / ((p : ℕ) : F) ^ k) hvz
  have hs1 : ‖ι.symm (σ ((s : 𝓞 F) : F))‖ = 1 :=
    le_antisymm (norm_emb_le ι σ s) (not_lt.1 fun h => s.2 ((hσ s).2 h))
  have hz : ‖ι.symm (σ (x / ((p : ℕ) : F) ^ k))‖ ≤ 1 := by
    have h1 := congrArg (fun y => ‖ι.symm (σ y)‖) hns
    simp only [map_mul, norm_mul] at h1
    change _ * ‖ι.symm (σ ((s : 𝓞 F) : F))‖ = ‖ι.symm (σ ((n : 𝓞 F) : F))‖ at h1
    rw [hs1, mul_one] at h1
    rw [h1]; exact norm_emb_le ι σ n
  refine ⟨⟨_, (IntegralMatrixNorms.mem_Ol_iff_norm_le_one _).2 hz⟩, ?_⟩
  show ι.symm (σ x) = (p : Ql p) ^ k * ι.symm (σ (x / ((p : ℕ) : F) ^ k))
  conv_lhs => rw [show x = ((p : ℕ) : F) ^ k * (x / ((p : ℕ) : F) ^ k) by field_simp]
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast]
end valu
section loc
open scoped NumberField Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open AutomorphyLiftingStatement (Ql Ol)
open ArithmeticGroupCohomology (GLq rationalToAdelicGL₅ localComponentGL)
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
def embeddingPrimeIdeal (ι : Ql p ≃+* ℂ) (τ : F →+* ℂ) : Ideal (𝓞 F) where
  carrier := {x | ‖ι.symm (τ (x : F))‖ < 1}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ‖ι.symm (τ ((x + y : 𝓞 F) : F))‖ < 1
    push_cast
    rw [map_add, map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  smul_mem' := by
    intro c x hx
    change ‖ι.symm (τ ((c * x : 𝓞 F) : F))‖ < 1
    push_cast
    rw [map_mul, map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_emb_le ι τ c)) hx
theorem mem_embeddingPrimeIdeal {ι : Ql p ≃+* ℂ} {τ : F →+* ℂ} {x : 𝓞 F} : x ∈ embeddingPrimeIdeal ι τ ↔ ‖ι.symm (τ (x : F))‖ < 1 := Iff.rfl
theorem p_mem (ι : Ql p ≃+* ℂ) (τ : F →+* ℂ) : ((p : ℕ) : 𝓞 F) ∈ embeddingPrimeIdeal ι τ := by
  rw [mem_embeddingPrimeIdeal]
  simpa using (norm_p_lt (p := p))
theorem embeddingPrimeIdeal_isPrime (ι : Ql p ≃+* ℂ) (τ : F →+* ℂ) : (embeddingPrimeIdeal ι τ).IsPrime := by
  rw [Ideal.isPrime_iff]
  refine ⟨fun h => ?_, fun {x y} h => ?_⟩
  · have : (1 : 𝓞 F) ∈ embeddingPrimeIdeal ι τ := h ▸ Submodule.mem_top
    rw [mem_embeddingPrimeIdeal] at this
    simp at this
  · rw [mem_embeddingPrimeIdeal] at h ⊢
    rw [mem_embeddingPrimeIdeal]
    by_contra hc
    simp only [not_or, not_lt] at hc
    have e : ‖ι.symm (τ ((x * y : 𝓞 F) : F))‖ = ‖ι.symm (τ (x : F))‖ * ‖ι.symm (τ (y : F))‖ := by
      push_cast; rw [map_mul, map_mul, norm_mul]
    rw [e] at h
    nlinarith [hc.1, hc.2]
def embeddingPlace₂ (ι : Ql p ≃+* ℂ) (τ : F →+* ℂ) : Pl F := ⟨embeddingPrimeIdeal ι τ, embeddingPrimeIdeal_isPrime ι τ, fun h => by
  have := p_mem ι τ
  rw [h] at this
  exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast (Submodule.mem_bot _).1 this)⟩
theorem ovA_plc (ι : Ql p ≃+* ℂ) (τ : F →+* ℂ) : OvA ι τ (embeddingPlace₂ ι τ) := fun _ => Iff.rfl
theorem plc_mem_ovP (ι : Ql p ≃+* ℂ) (τ : F →+* ℂ) : embeddingPlace₂ ι τ ∈ UnitaryTraceFormula.ovP F p := p_mem ι τ
theorem ovA_unique {ι : Ql p ≃+* ℂ} {τ : F →+* ℂ} {w w' : Pl F} (h : OvA ι τ w) (h' : OvA ι τ w') : w = w' :=
  IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => (h x).trans (h' x).symm)
def cc : F →+* F := (IsCMField.complexConj F).toRingEquiv.toRingHom
theorem cc_cc (x : F) : cc (cc x) = x := IsCMField.complexConj_apply_apply _ _
theorem mem_cP_iff_complexConj_mem {a : Pl F} {x : 𝓞 F} : x ∈ (cP a).asIdeal ↔ IsCMField.ringOfIntegersComplexConj F x ∈ a.asIdeal :=
  Iff.rfl
theorem over_conj_iff {ι : Ql p ≃+* ℂ} {τ : F →+* ℂ} {a : Pl F} : OvA ι τ (cP a) ↔ OvA ι (τ.comp cc) a := by
  constructor
  · intro h x
    have := h (IsCMField.ringOfIntegersComplexConj F x)
    rw [mem_cP_iff_complexConj_mem] at this
    have e : IsCMField.ringOfIntegersComplexConj F (IsCMField.ringOfIntegersComplexConj F x) = x :=
      RingOfIntegers.ext (by simp only [IsCMField.coe_ringOfIntegersComplexConj]; exact cc_cc (x : F))
    rw [e] at this
    exact this
  · intro h x
    rw [mem_cP_iff_complexConj_mem, h]
    change ‖ι.symm (τ (cc (cc (x : F))))‖ < 1 ↔ _
    rw [cc_cc]
theorem loc_holds : TensorLatticeShifting.Loc := by
  intro F _ _ p _ ι w n r τ hw hcw hen
  refine ⟨fun i i' h => ?_, fun σ hσ hσ' k γ hγ a b => ?_⟩
  · have h1 : OvA ι (τ i') w := (hen.2 _).2 ⟨i', rfl⟩
    have h2 : OvA ι (τ i) w := (hen.2 _).2 ⟨i, rfl⟩
    have e : τ i' = (τ i).comp cc := RingHom.ext fun x => h x
    rw [e, ← over_conj_iff] at h1
    exact hcw (ovA_unique h1 h2)
  · have hu : OvA ι σ (embeddingPlace₂ ι σ) := ovA_plc ι σ
    have huw : embeddingPlace₂ ι σ ≠ w := fun e => hσ ((hen.2 σ).1 (e ▸ hu))
    have hucw : embeddingPlace₂ ι σ ≠ cP w := by
      intro e
      have : OvA ι (σ.comp cc) w := over_conj_iff.1 (e ▸ hu)
      obtain ⟨i, hi⟩ := (hen.2 _).1 this
      exact hσ' i fun x => by
        rw [hi]; show σ x = σ (cc (cc x)); rw [cc_cc]
    have hK := hγ (embeddingPlace₂ ι σ) (plc_mem_ovP ι σ) huw hucw
    rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL, SymplecticTransfer.mem_principalCongruenceSubgroupGL] at hK
    have hc := hK.1 a b
    have e : ((localComponentGL (embeddingPlace₂ ι σ) (rationalToAdelicGL₅ F n γ)).val - 1) a b =
        algebraMap F (Fv F (embeddingPlace₂ ι σ)) (γ.val a b - if a = b then 1 else 0) := by
      rw [Matrix.sub_apply, Matrix.one_apply, map_sub]
      congr 1
      split_ifs <;> simp
    rw [e] at hc
    obtain ⟨o, ho⟩ := cong_of ι σ (embeddingPlace₂ ι σ) hu (plc_mem_ovP ι σ) k _ le_rfl _ hc
    refine ⟨o, ?_⟩
    rw [map_sub, map_sub] at ho
    split_ifs at ho ⊢ <;> simp only [map_one, map_zero] at ho <;> linear_combination ho
end loc
end PlaceOverEmbedding
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem normDetTwistedWeightLattice_of_cx (hC : TensorLatticeShifting.TwistedWeightDirectSummand) : NormDetTwistedWeightLattice := LatticeDeterminantNonzero.normDetTwistedWeightLattice_of_cx_of_loc hC PlaceOverEmbedding.loc_holds
end WeightedShifting
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv toV)
open Matrix
open IwahoriModel (Rank)
open IwahoriModel.VH (UUq rationalToAdelicUnitary₂ unitaryLocalComponent ix4 siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
open UpperRightBlock UnipotentFunctionalApproximation NilpotentBlockIndices NilpotentEntryBound ResidueCardinalityPowers in
theorem siegelUnipotentGenerator_holds : SiegelUnipotentCoordinates.SiegelUnipotentGenerator := by
  intro _ iw F _ _ p _ ι k S w w₀ m J lam X pr prq hy
  obtain ⟨u, hu, hlu⟩ := hy.isCuspidalType₂.onto (Multiplicative.ofAdd 1)
  obtain ⟨r₁, hd⟩ := hy.isCuspidalType₂.deep
  have huK : u.1 ∈ SymplecticTransfer.IntegralGLSubgroup w₀ (Fin (2 * Rank.r)) :=
    (Subgroup.closure_le _).2 (fun g hg => hg.1) (hy.isCuspidalType₂.le u.2)
  have hB : ∀ a b, ‖(u.1.val - 1) a b‖ ≤ 1 := fun a b => by
    rw [Matrix.sub_apply, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((SymplecticTransfer.mem_integralGLSubgroup.1 huK).1 a b) ?_)
    rw [norm_neg, Matrix.one_apply]; split_ifs <;> simp
  have hw₀S : w₀ ∈ S := hy.ovp hy.wzero
  have hc := hy.spl w₀ hw₀S
  let f : Pl F → ℝ := fun w => (SymplecticTransfer.qv w)⁻¹ ^ (m w + r₁ + k * Module.finrank ℚ F)
  obtain ⟨hε0, hεw⟩ := eps S f (fun w => residueCard_inv_pow_pos w _) (fun w => inv_qv_pow_le_one w _)
  set ε := ∏ w ∈ S, f w with hεd
  have hε1 : ε ≤ 1 := (hεw w₀ hw₀S).trans (inv_qv_pow_le_one w₀ _)
  have hεm : ∀ w ∈ S, ε ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w := fun w hw => (hεw w hw).trans (residueCard_inv_pow_le w (by omega))
  have hεr : ε ≤ (SymplecticTransfer.qv w₀)⁻¹ ^ r₁ := (hεw w₀ hw₀S).trans (residueCard_inv_pow_le w₀ (by omega))
  have hwS : w ∈ S := hy.ovp hy.wover
  have hεk : ε ≤ (SymplecticTransfer.qv w)⁻¹ ^ (k * Module.finrank ℚ F) := (hεw w hwS).trans (residueCard_inv_pow_le w (by omega))
  let B : Fin Rank.r → Fin Rank.r → Fv F w₀ := fun i j => (u.1.val - 1) (ix4 (Sum.inl i)) (ix4 (Sum.inr j))
  choose Y hY _ using fun ij : Fin Rank.r × Fin Rank.r =>
    SymplecticTransfer.IteratedFiniteDifferences.strong_approx (Pi.single w₀ (B ij.1 ij.2) : (v : Pl F) → Fv F v)
      ((Set.finite_singleton w₀).eventually_cofinite_notMem.mono fun v hv => by
        rw [Pi.single_eq_of_ne (by simpa using hv), norm_zero]; exact zero_le_one) S hε0
  let Ym : Matrix (Fin Rank.r) (Fin Rank.r) F := fun i j => Y (i, j)
  have hYw : ∀ v ∈ S, v ≠ w₀ → ∀ i j, ‖toV v (Ym i j)‖ ≤ ε := fun v hv hne i j => by
    have := hY (i, j) v hv
    rwa [Pi.single_eq_of_ne hne, zero_sub, norm_neg] at this
  have hY0 : ∀ i j, ‖toV w₀ (Ym i j) - B i j‖ ≤ ε := fun i j => by
    have := hY (i, j) w₀ hw₀S
    rwa [Pi.single_eq_same, norm_sub_rev] at this
  have hYc : ∀ i j, ‖toV (UnitaryLift.cP w₀) (Ym i j)‖ ≤ ε := hYw _ hc.2 hc.1
  have hY1 : ∀ i j, ‖toV w₀ (Ym i j)‖ ≤ 1 := fun i j => by
    have e : toV w₀ (Ym i j) = (toV w₀ (Ym i j) - B i j) + B i j := by abel
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hY0 i j).trans hε1) (hB _ _))
  have hNu : IsUpperRightBlockSupported Rank.r (u.1.val - 1) := fun a b h => by rw [Matrix.sub_apply, hu a b h, sub_self]
  obtain ⟨hg₀, hl₀⟩ := lam_near lam hd u hu (nl_isUR w₀ Ym) (cmp_val w₀ Ym) hε1 hεr
    (bound w₀ Ym hNu hε0.le fun i j => by
      rw [nl_apply_inl_inr]
      have e : toV w₀ (Ym i j) - toV w₀ (star (Ym j i)) - (u.1.val - 1) (ix4 (Sum.inl i)) (ix4 (Sum.inr j)) =
          (toV w₀ (Ym i j) - B i j) + -toV w₀ (star (Ym j i)) := by simp only [B]; abel
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hY0 i j) ?_)
      rw [norm_neg, NilpotentEntryBound.norm_star]; exact hYc j i)
  have hwb : ∀ u ∈ S, u ≠ w₀ → UnitaryLift.cP u ≠ w₀ → ∀ a b, ‖nl u Ym a b‖ ≤ ε := fun u hu h1 h3 =>
    bound0 u Ym hε0.le (hYw u hu h1) fun i j => hYw _ (hy.spl u hu).2 h3 j i
  have hmem : ∀ u ∈ S, unitaryLocalComponent u (rationalToAdelicUnitary₂ F (elt Ym)) ∈ J u := fun u hu => by
    by_cases h1 : u = w₀
    · subst h1; exact hg₀
    by_cases h2 : u = UnitaryLift.cP w₀
    · have h3 : UnitaryLift.cP u = w₀ := by rw [h2, UnitaryLift.conjPlace_conjPlace₆]
      rw [h2, hy.top, ← h2]
      refine unipotent_mem_integralGL_of_norm_le (nl_isUR u Ym) (cmp_val u Ym) le_rfl (bound0 u Ym zero_le_one (fun i j => (hYw u hu h1 i j).trans hε1)
        fun i j => ?_)
      rw [h3]; exact hY1 j i
    have h3 : UnitaryLift.cP u ≠ w₀ := fun e => h2 (by rw [← e, UnitaryLift.conjPlace_conjPlace₆])
    have hk1 := unipotent_mem_integralGL_of_norm_le (nl_isUR u Ym) (cmp_val u Ym) hε1 (hwb u hu h1 h3)
    by_cases h4 : u = w
    · rw [h4, hy.jw, ← h4, unitaryLocalLevel]
      split_ifs
      · refine Subgroup.subset_closure ⟨hk1, fun a b hab => ?_⟩
        have hz : nl u Ym a b = 0 := nl_isUR u Ym a b (by
          intro h; have h5 := h.1; have h6 := h.2; have h7 : b.val < a.val := hab; omega)
        rw [cmp_val, Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hab), hz, add_zero, norm_zero]
        exact zero_lt_one
      · exact hk1
    by_cases h5 : u = UnitaryLift.cP w
    · rw [h5, hy.level_conjPlace_eq_integral, ← h5]; exact hk1
    · rw [hy.level_eq_congruence u hu h1 h2 h4 h5]
      exact mem_principalCongruence_of_upperRight (nl_isUR u Ym) (cmp_val u Ym) hε1 (hwb u hu h1 h3) _ (hεm u hu)
  have hsieg : elt Ym ∈ siegel F := by
    show (UnitaryLift.mat (elt Ym)).toBlocks₂₁ = 0
    rw [elt, UnitaryLift.mat_siegelUnipotent₃, Matrix.toBlocks_fromBlocks₂₁]
  have hcong : elt Ym ∈ unitaryCongruenceSubgroup S J :=
    Subgroup.mem_iInf.2 fun w => Subgroup.mem_iInf.2 fun hw => hmem w hw
  refine ⟨⟨elt Ym, hcong, hsieg⟩, ?_, ⟨hg₀, hl₀.trans hlu⟩, ?_⟩
  swap
  · exact mem_principalCongruence_of_upperRight (nl_isUR w Ym) (cmp_val w Ym) hε1 (hwb w hwS (fun e => hy.ne1 e.symm) (fun e => hy.ne2 e.symm)) _ hεk
  refine MonoidHom.mem_ker.2 (Units.ext (Matrix.ext fun i j => ?_))
  rw [MonoidHom.comp_apply, hy.isSiegelProjection_rational]
  show UnitaryLift.mat (elt Ym) (Sum.inl i) (Sum.inl j) = (1 : Matrix (Fin Rank.r) (Fin Rank.r) F) i j
  rw [elt, UnitaryLift.mat_siegelUnipotent₃]
  simp
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SiegelCrossedHomAssembly
theorem assemble (hP : SiegelUnipotentCoordinates.SiegelUnipotentCrossedHom) (hO : SiegelUnipotentCoordinates.SiegelUnipotentGenerator) : SiegelLeviQuotientStatements.SiegelCrossedHomomorphism := by
  intro _ iw F _ _ p _ ι k S w w₀ m J lam X pr prq H hms ΓM π hπ hπs hle
  obtain ⟨R, Ra, hR, ψ, A, d, hRe, hRa, hψ, hA, hP', hvan, hd1, hd2, hd3⟩ :=
    hP iw F p ι k S w w₀ m J lam X pr prq H hms ΓM π hπ hπs hle
  obtain ⟨a, ha, ⟨ha0, hl⟩, haw⟩ := hO iw F p ι k S w w₀ m J lam X pr prq H
  have hw : w₀ ∈ S := H.ovp H.wzero
  let ℓ : ↥(unitaryCongruenceSubgroup S J ⊓ siegel F) → ZMod (p ^ k) := fun γ => Multiplicative.toAdd (lam ⟨_, UnipotentCoordinateLevel.memJ hw γ⟩)
  have hℓ : ∀ g h, ℓ (g * h) = ℓ g + ℓ h := by
    intro g h
    simp only [ℓ, ← toAdd_mul, ← map_mul]
    congr 2
    apply Subtype.ext
    simp
  have hℓa : ℓ a = 1 := by simp only [ℓ]; rw [show (⟨_, UnipotentCoordinateLevel.memJ hw a⟩ : J w₀) = ⟨_, ha0⟩ from rfl, hl]; rfl
  have hz : (⟨0, by omega⟩ : Fin R).val < R - Ra := by show 0 < R - Ra; omega
  obtain ⟨j, hj, hPy⟩ := WeightedShiftLattice.exists_lattice_mixedCoordinates H.kpos _ ψ ℓ hℓ hP' a ha hℓa (hvan a ha haw) ⟨0, by omega⟩ hz
  refine ⟨R, Ra, hR, WeightedShiftLattice.yMix ψ ℓ ⟨0, by omega⟩ j, A, d, hRe, hRa,
    WeightedShiftLattice.crossed (⇑A) (⇑π) ψ ℓ hψ hA hℓ _ j hz hj, hA,
    fun γ => ⟨UnipotentCoordinateLevel.memJ hw γ, WeightedShiftLattice.yMix_z _ _ _ _ _⟩, hPy, hd1, fun γ i => ?_, hd3⟩
  by_cases hi : i = ⟨0, by omega⟩
  · rw [hi, WeightedShiftLattice.yMix_z, WeightedShiftLattice.yMix_z, if_neg (by show ¬ (R - Ra ≤ 0); omega), one_mul]
    have h0 : ℓ d⁻¹ + ℓ d = 0 := by rw [← hℓ, inv_mul_cancel, MixedMapInjectivity.addZero ℓ hℓ]
    rw [hℓ, hℓ]
    linear_combination h0
  · rw [WeightedShiftLattice.yMix_ne _ _ _ _ _ _ hi, WeightedShiftLattice.yMix_ne _ _ _ _ _ _ hi, hd2]
    have hs := WeightedShiftLattice.swapLow _ j i hz hj
    by_cases hlow : i.val < R - Ra
    · rw [if_neg (not_le.2 (hs.2 hlow)), if_neg (not_le.2 hlow)]
    · rw [if_pos (not_lt.1 fun h => hlow (hs.1 h)), if_pos (not_lt.1 hlow)]
end SiegelCrossedHomAssembly
theorem siegelCrossedHomomorphism_holds (hP : SiegelUnipotentCoordinates.SiegelUnipotentCrossedHom) : SiegelLeviQuotientStatements.SiegelCrossedHomomorphism :=
  SiegelCrossedHomAssembly.assemble hP siegelUnipotentGenerator_holds
end WeightedShifting
end
end
