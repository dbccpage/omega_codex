import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.IwahoriLocalRing
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.LocalDataComparison
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.UnitriangularElimination
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.KernelModuleQuotients
section

noncomputable section
namespace PhiModuleTheory.D.TorusConjugationUnits
open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality

theorem unit_pow_eq {E : Type} [Field E] {O' : Subring E} {τ : O'} (hτ0 : τ ≠ 0) (hτu : ¬ IsUnit τ)
    (a b : O'ˣ) (k₁ : ℕ) (k : ℤ) (h : ((a : O') : E) * (τ : E) ^ k₁ = (τ : E) ^ k * ((b : O') : E)) :
    k = k₁ ∧ a = b := by
  have hτE : (τ : E) ≠ 0 := fun h0 => hτ0 (Subtype.ext h0)
  have key : ∀ (n : ℕ) (x y : O'ˣ), ((x : O') : E) = (τ : E) ^ n * ((y : O') : E) → n = 0 ∧ x = y := by
    intro n x y hxy
    have h1 : (x : O') = τ ^ n * y := Subtype.ext (by simpa using hxy)
    have h2 : IsUnit (τ ^ n) := by
      have : τ ^ n = (x : O') * ((y⁻¹ : O'ˣ) : O') := by rw [h1, mul_assoc, Units.mul_inv, mul_one]
      rw [this]; exact (x * y⁻¹).isUnit
    rcases Nat.eq_zero_or_pos n with hn | hn
    · refine ⟨hn, Units.ext ?_⟩
      rw [h1, hn, pow_zero, one_mul]
    · exact absurd ((isUnit_pow_iff hn.ne').1 h2) hτu
  rcases le_or_gt (k₁ : ℤ) k with hk | hk
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hk)
    have hk' : k = (k₁ : ℤ) + n := by omega
    have : ((a : O') : E) = (τ : E) ^ n * ((b : O') : E) := by
      rw [hk', zpow_add₀ hτE, zpow_natCast, zpow_natCast, mul_assoc] at h
      exact mul_left_cancel₀ (pow_ne_zero k₁ hτE) (by rw [← h]; ring)
    obtain ⟨h0, hab⟩ := key n a b this
    exact ⟨by omega, hab⟩
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hk.le)
    have hk' : (k₁ : ℤ) = k + n := by omega
    have : ((b : O') : E) = (τ : E) ^ n * ((a : O') : E) := by
      have h' : ((a : O') : E) * ((τ : E) ^ k * (τ : E) ^ n) = (τ : E) ^ k * ((b : O') : E) := by
        rw [← zpow_natCast, ← zpow_add₀ hτE, ← hk', zpow_natCast]; exact h
      have hz : (τ : E) ^ k ≠ 0 := zpow_ne_zero _ hτE
      exact mul_left_cancel₀ hz (by rw [← h']; ring)
    obtain ⟨h0, hab⟩ := key n b a this
    exact ⟨by omega, hab.symm⟩

variable {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}

theorem tconj_mul {ϖ : R} (hϖ : ϖ ≠ 0) {e : Fin m → ℕ} (he : Antitone e) {A B : Matrix (Fin m) (Fin m) R}
    (hA : IsUni A) (hB : IsUni B) : upperPowerConj ϖ e (A * B) = upperPowerConj ϖ e A * upperPowerConj ϖ e B := by
  refine mul_diagonalPow_right_cancel (e := e) hϖ ?_
  rw [tconj_mul_diagonalPow he (uni_mul hA hB), Matrix.mul_assoc (upperPowerConj ϖ e A), tconj_mul_diagonalPow he hB,
    ← Matrix.mul_assoc (upperPowerConj ϖ e A), tconj_mul_diagonalPow he hA, Matrix.mul_assoc]

end PhiModuleTheory.D.TorusConjugationUnits

namespace PhiModuleTheory.D.TorusConjugationUnits
open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular

theorem t0_pow {O : Type} [CommRing O] (L : LocalDataAtP O) (s : ℕ) : L.t0 ^ s = DiagonalPow L.ϖp (scaledReverseExponent L.m s) := by
  rw [LocalDataAtP.t0, diagonal_pow, DiagonalPow]
  congr 1
  funext i
  simp only [Pi.pow_apply, scaledReverseExponent, ← pow_mul, mul_comm]

end PhiModuleTheory.D.TorusConjugationUnits
end
end
section

noncomputable section
namespace PhiModuleTheory.D.TorusPointAction
open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality PhiModuleTheory.D

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} (D : LocalDataDictionary O' LB LC) (s : ℕ)

def eU (e' : LC.Emb) : (Finset.univ : Finset LB.Emb) := ⟨D.em.symm e', Finset.mem_univ _⟩

theorem eU_em_eq_self (e : (Finset.univ : Finset LB.Emb)) : eU D (D.em e) = e := Subtype.ext (by simp [eU])

variable {D s}
def PointMatrixOverIntegers (q : Pt LB s Finset.univ) (e : (Finset.univ : Finset LB.Emb)) : Matrix (Fin LB.m) (Fin LB.m) O' :=
  (LB.τ e).mapMatrix q.1.rep * ScaledUnipotentMatrix (LB.τ e LB.ϖp) s (q.2 e)

theorem pointMatrix_eq_map_integralPointMatrix (q : Pt LB s Finset.univ) (e : (Finset.univ : Finset LB.Emb)) : PointMatrix q e = omap O' LB.m (PointMatrixOverIntegers q e) := rfl

theorem isUnitriangular_integralPointMatrix (q : Pt LB s Finset.univ) (e : (Finset.univ : Finset LB.Emb)) : IsUni (PointMatrixOverIntegers q e) :=
  uni_mul (uni_map' _ q.1.rep_uni) (isUni_umat _ _ _)

variable (D)
def rho (q : Pt LB s Finset.univ) : LC.Var LB.m → O := fun v => D.oe.symm (PointMatrixOverIntegers q (eU D v.1) v.2.1.1 v.2.1.2)
variable {D}

theorem algebraMap_eq_coe_ringEmbedding (x : O) : algebraMap O E x = ((D.oe x : O') : E) := (D.coe_integerMap_eq_algebraMap x).symm

theorem map_unitriangular_eq_unitriangularOfCoords {N : ℕ} (y : {x : Fin N × Fin N // x.1 < x.2} → O) :
    (Classicality.upperUnipotentMatrix y).map (algebraMap O E) = omap O' N (UnitriangularOfCoords fun v => D.oe (y v)) := by
  ext i j
  simp only [Classicality.upperUnipotentMatrix, UnitriangularOfCoords, omap, map_apply, of_apply, RingHom.mapMatrix_apply, Subring.coe_subtype]
  split_ifs <;> simp [algebraMap_eq_coe_ringEmbedding (D := D)]

theorem map_unitriangular_rho_eq_pointMatrix (q : Pt LB s Finset.univ) (e : (Finset.univ : Finset LB.Emb)) :
    (Classicality.upperUnipotentMatrix fun x => rho D q (D.em e, x)).map (algebraMap O E) = PointMatrix q e := by
  rw [map_unitriangular_eq_unitriangularOfCoords (D := D), pointMatrix_eq_map_integralPointMatrix]
  congr 1
  have : (fun v : UnipotentCoordinates.PositiveRoot LB.m => D.oe (rho D q (D.em e, v))) = fun v => PointMatrixOverIntegers q e v.1.1 v.1.2 := by
    funext v; simp [rho, eU_em_eq_self]
  rw [this, of_uni (isUnitriangular_integralPointMatrix q e)]

theorem gam_phi (δ : LB.IwahoriTorusMonoid) (e : (Finset.univ : Finset LB.Emb)) :
    ((D.φ δ : LC.G LB.m) (LC.pl (D.em e))).val.map (LC.τ (D.em e)) = embeddedMatrix (F := E) δ.1 e := by
  ext i j
  simp only [map_apply, embeddedMatrix, omap, RingHom.mapMatrix_apply, Subring.coe_subtype, D.φ_eq, D.τ_eq]

theorem tau_eq' (e : (Finset.univ : Finset LB.Emb)) :
    LC.τ (D.em e) (LC.ϖ (LC.pl (D.em e)) : LC.K (LC.pl (D.em e))) = ((LB.τ e LB.ϖp : O') : E) := by
  rw [D.τ_eq, D.op_ϖ]

end

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} {D : LocalDataDictionary O' LB LC} {s : ℕ}

variable (LB s) in
def c0 : Cos LB s := Quotient.mk (cosSetoid LB s) ⟨1, uni_one⟩

theorem inContractedUnipotent_rep0 : InContractedUnipotent LB.ϖp s (c0 LB s).rep := by
  have h1 : (Quotient.mk (cosSetoid LB s) ⟨(c0 LB s).rep, (c0 LB s).rep_uni⟩ : Cos LB s) = c0 LB s := Cos.mk_rep _
  have h2 : InContractedUnipotent LB.ϖp s ((c0 LB s).rep⁻¹ * 1) := Quotient.exact h1
  rw [Matrix.mul_one] at h2
  have := inContractedUnipotent_inv h2
  rwa [Matrix.nonsing_inv_nonsing_inv _ (by rw [det_uni (c0 LB s).rep_uni]; exact isUnit_one)] at this

variable (LB s) in
def w0 : LB.IntegralMatrix₂ := (inContractedUnipotent_rep0 (LB := LB) (s := s)).2.choose

theorem w0_spec : IsUni (w0 LB s) ∧ (c0 LB s).rep * DiagonalPow LB.ϖp (scaledReverseExponent LB.m s) = DiagonalPow LB.ϖp (scaledReverseExponent LB.m s) * w0 LB s :=
  (inContractedUnipotent_rep0 (LB := LB) (s := s)).2.choose_spec

theorem mapMatrix_baseCoset_rep_eq_torusConj {e : LB.Emb} (hτ : LB.τ e LB.ϖp ≠ 0) :
    (LB.τ e).mapMatrix (c0 LB s).rep = upperPowerConj (LB.τ e LB.ϖp) (scaledReverseExponent LB.m s) ((LB.τ e).mapMatrix (w0 LB s)) := by
  refine mul_diagonalPow_right_cancel (e := scaledReverseExponent LB.m s) hτ ?_
  rw [tconj_mul_diagonalPow (scaledReverseExponent_antitone s) (uni_map' _ w0_spec.1), ← mapMatrix_diagonalPow, ← map_mul, w0_spec.2, map_mul]

variable (D) in
def xs (y : LC.Var LB.m → O) (e : (Finset.univ : Finset LB.Emb)) : UnipotentCoordinates.PositiveRoot LB.m → O' := fun v =>
  (((LB.τ e).mapMatrix (w0 LB s))⁻¹ * UnitriangularOfCoords (fun v' => D.oe (y (D.em e, v')))) v.1.1 v.1.2

variable (D s) in
def sig (y : LC.Var LB.m → O) : Pt LB s Finset.univ := (c0 LB s, xs (s := s) D y)

theorem integralPointMatrix_section_eq (h : Hyp LB s) (y : LC.Var LB.m → O) (e : (Finset.univ : Finset LB.Emb)) :
    PointMatrixOverIntegers (sig D s y) e = ScaledUnipotentMatrix (LB.τ e LB.ϖp) s (fun v => D.oe (y (D.em e, v))) := by
  have hw := uni_map' (LB.τ e) (w0_spec (LB := LB) (s := s)).1
  have hx : UnitriangularOfCoords (xs D y e) = ((LB.τ e).mapMatrix (w0 LB s))⁻¹ * UnitriangularOfCoords (fun v' => D.oe (y (D.em e, v'))) :=
    of_uni (uni_mul (uni_inv hw) (isUni_unitriangularOfCoords _))
  rw [PointMatrixOverIntegers, sig, mapMatrix_baseCoset_rep_eq_torusConj (h.hτ e), ScaledUnipotentMatrix, hx, ← TorusConjugationUnits.tconj_mul (h.hτ e) (scaledReverseExponent_antitone s) hw
    (uni_mul (uni_inv hw) (isUni_unitriangularOfCoords _)), ← Matrix.mul_assoc, uni_mul_inv hw, Matrix.one_mul]
  rfl

theorem cosAct_t (h : Hyp LB s) (c : Cos LB s) : cosAct LB s (DiagonalPow LB.ϖp (scaledReverseExponent LB.m s)) c = c0 LB s := by
  have he : DiagonalPow LB.ϖp (scaledReverseExponent LB.m s) * c.rep = upperPowerConj LB.ϖp (scaledReverseExponent LB.m s) c.rep * DiagonalPow LB.ϖp (scaledReverseExponent LB.m s) :=
    (tconj_mul_diagonalPow (scaledReverseExponent_antitone s) c.rep_uni).symm
  have hu := (upper_lower_factors_eq_of_eq_mul (upperPowerConj_uni c.rep_uni) (isRegularLowerTriangular_diagonalPow h.hϖ) he).1
  refine Quotient.sound ?_
  show InContractedUnipotent LB.ϖp s ((upperUnitriangularFactor _)⁻¹ * 1)
  rw [hu, Matrix.mul_one]
  exact inContractedUnipotent_inv (inContractedUnipotent_upperPowerConj s c.rep_uni)

theorem t_mem : DiagonalPow LB.ϖp (scaledReverseExponent LB.m s) ∈ LB.IwahoriTorusMonoid := by
  rw [← TorusConjugationUnits.t0_pow]; exact pow_mem LB.t0_mem s

theorem gam_t (e : LB.Emb) :
    embeddedMatrix (F := E) (DiagonalPow LB.ϖp (scaledReverseExponent LB.m s)) e = DiagonalPow ((LB.τ e LB.ϖp : O') : E) (scaledReverseExponent LB.m s) := by
  rw [embeddedMatrix, mapMatrix_diagonalPow, omap_diagonalPow]; rfl

theorem sig_rho (h : Hyp LB s) (q : Pt LB s Finset.univ) (e : (Finset.univ : Finset LB.Emb)) :
    PointMatrix (sig D s (rho D q)) e = upperPowerConj ((LB.τ e LB.ϖp : O') : E) (scaledReverseExponent LB.m s) (PointMatrix q e) := by
  rw [pointMatrix_eq_map_integralPointMatrix, integralPointMatrix_section_eq h, pointMatrix_eq_map_integralPointMatrix]
  have : (fun v : UnipotentCoordinates.PositiveRoot LB.m => D.oe (rho D q (D.em e, v))) = fun v => PointMatrixOverIntegers q e v.1.1 v.1.2 := by
    funext v; simp [rho, eU_em_eq_self]
  rw [this, ScaledUnipotentMatrix, of_uni (isUnitriangular_integralPointMatrix q e), omap, upperPowerConj_map]
  rfl

theorem ptAct_t [IsLocalRing O'] (h : Hyp LB s) (q : Pt LB s Finset.univ) :
    ptAct (DiagonalPow LB.ϖp (scaledReverseExponent LB.m s)) q = sig D s (rho D q) ∧
      ∀ e, lowB (DiagonalPow LB.ϖp (scaledReverseExponent LB.m s)) q e = DiagonalPow ((LB.τ e LB.ϖp : O') : E) (scaledReverseExponent LB.m s) := by
  have key : ∀ e, PointMatrix (sig D s (rho D q)) e = PointMatrix (ptAct (DiagonalPow LB.ϖp (scaledReverseExponent LB.m s)) q) e ∧
      DiagonalPow ((LB.τ e LB.ϖp : O') : E) (scaledReverseExponent LB.m s) = lowB (DiagonalPow LB.ϖp (scaledReverseExponent LB.m s)) q e := by
    intro e
    obtain ⟨h1, h2, -⟩ := pointMatrix_key h.hJ h.hϖ h.hτ h.hτu t_mem q e
    have hτE : ((LB.τ e LB.ϖp : O') : E) ≠ 0 := fun h0 => h.hτ e (Subtype.ext h0)
    refine upper_lower_factorization_unique (isUni_pointMatrix _ _) (isUni_pointMatrix _ _) (isRegularLowerTriangular_diagonalPow (mem_nonZeroDivisors_of_ne_zero hτE)) h2.1 ?_
    rw [← h1, sig_rho h, tconj_mul_diagonalPow (scaledReverseExponent_antitone s) (isUni_pointMatrix q e), gam_t]
  refine ⟨pt_ext h.hτ (by exact cosAct_t h q.1) fun e => (key e).1.symm, fun e => (key e).2.symm⟩

end
end PhiModuleTheory.D.TorusPointAction
end
end
section

noncomputable section
namespace PhiModuleTheory.D.LowerFactorDecomposition
open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality PhiModuleTheory.D PhiModuleTheory.D.TorusPointAction

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} {D : LocalDataDictionary O' LB LC} {s : ℕ}

theorem low_of {b : Matrix (Fin LB.m) (Fin LB.m) E} (hb : ∀ i j, i < j → b i j = 0) : b.IsLowerTriangular :=
  fun i j h => hb i j (OrderDual.toDual_lt_toDual.1 h)

variable (D) in
include D in
theorem am_inj : Function.Injective (algebraMap O E) := fun x y h => by
  rw [algebraMap_eq_coe_ringEmbedding (D := D), algebraMap_eq_coe_ringEmbedding (D := D)] at h
  exact D.oe.injective (Subtype.ext h)

variable (D) in
include D in
theorem am_unit_ne (u : Oˣ) : algebraMap O E u ≠ 0 := by
  rw [algebraMap_eq_coe_ringEmbedding (D := D)]
  intro h0
  exact (Units.map D.oe.toMonoidHom u).ne_zero (Subtype.ext h0)

variable (D) in
include D in
theorem isUnitriangular_map_algebraMap {N : ℕ} (y : {x : Fin N × Fin N // x.1 < x.2} → O) : IsUni ((Classicality.upperUnipotentMatrix y).map (algebraMap O E)) := by
  rw [map_unitriangular_eq_unitriangularOfCoords (D := D)]; exact uni_map' _ (isUni_unitriangularOfCoords _)

theorem map_unitriangular_apply_of_lt {N : ℕ} (y : {x : Fin N × Fin N // x.1 < x.2} → O) (x : {x : Fin N × Fin N // x.1 < x.2}) :
    (Classicality.upperUnipotentMatrix y).map (algebraMap O E) x.1.1 x.1.2 = algebraMap O E (y x) := by
  simp [Classicality.upperUnipotentMatrix, x.2]

theorem coe_embedding_uniformizer_ne_zero (h : Hyp LB s) (e : LB.Emb) : ((LB.τ e LB.ϖp : O') : E) ≠ 0 := fun h0 => h.hτ e (Subtype.ext h0)

theorem unit_zpow_eq {τ : O'} (hτ0 : τ ≠ 0) (hτu : ¬ IsUnit τ) (a b : O'ˣ) (k₁ k : ℤ)
    (hab : ((a : O') : E) * (τ : E) ^ k₁ = (τ : E) ^ k * ((b : O') : E)) : a = b := by
  have hτE : (τ : E) ≠ 0 := fun h0 => hτ0 (Subtype.ext h0)
  refine (TorusConjugationUnits.unit_pow_eq hτ0 hτu a b 0 (k - k₁) ?_).2
  rw [pow_zero, mul_one, zpow_sub₀ hτE, div_mul_eq_mul_div, ← hab, mul_div_assoc, div_self (zpow_ne_zero _ hτE),
    mul_one]

theorem exp_nonneg {τ c : O'} (hτ0 : τ ≠ 0) (hτu : ¬ IsUnit τ) (U : O'ˣ) (k : ℤ)
    (h : (c : E) = (τ : E) ^ k * ((U : O') : E)) : 0 ≤ k := by
  by_contra hk
  push Not at hk
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
  have hτE : (τ : E) ≠ 0 := fun h0 => hτ0 (Subtype.ext h0)
  have h1 : ((c * τ ^ n : O') : E) = ((U : O') : E) := by
    rw [Subring.coe_mul, Subring.coe_pow, h, mul_comm ((τ : E) ^ k), mul_assoc, ← zpow_natCast, ← zpow_add₀ hτE,
      ← hn, add_neg_cancel, zpow_zero, mul_one]
  have h2 : IsUnit (τ ^ n) := isUnit_of_mul_isUnit_right ((Subtype.ext h1 : c * τ ^ n = U) ▸ U.isUnit)
  exact hτu ((isUnit_pow_iff (by omega)).1 h2)

theorem dec_pt [IsLocalRing O'] (h : Hyp LB s) (δ : LB.IwahoriTorusMonoid) (q : Pt LB s Finset.univ) (y' : LC.Var LB.m → O)
    (u : LC.Emb → Fin LB.m → Oˣ) (hd : Classicality.LocalDataAtPrime.Dec (D.φ δ : LC.G LB.m) (rho D q) y' u) :
    y' = rho D (ptAct δ.1 q) ∧ ∀ e i, ∃ k : ℕ,
      lowB δ.1 q e i i = ((Units.map D.oe.toMonoidHom (u (D.em e) i) : O'ˣ) : E) * ((LB.τ e LB.ϖp : O') : E) ^ k := by
  have key : ∀ e : (Finset.univ : Finset LB.Emb), PointMatrix (ptAct δ.1 q) e = (Classicality.upperUnipotentMatrix fun x => y' (D.em e, x)).map (algebraMap O E) ∧
      ∀ i, ∃ k : ℕ, lowB δ.1 q e i i =
        ((Units.map D.oe.toMonoidHom (u (D.em e) i) : O'ˣ) : E) * ((LB.τ e LB.ϖp : O') : E) ^ k := by
    intro e
    obtain ⟨b, k, hb0, hbd, hbe⟩ := hd (D.em e)
    rw [gam_phi, map_unitriangular_rho_eq_pointMatrix, (pointMatrix_key h.hJ h.hϖ h.hτ h.hτu δ.2 q e).1] at hbe
    obtain ⟨hN, hB⟩ := upper_lower_factorization_unique (isUni_pointMatrix _ _) (isUnitriangular_map_algebraMap D _) (pointMatrix_key h.hJ h.hϖ h.hτ h.hτu δ.2 q e).2.1
      (low_of hb0) hbe
    refine ⟨hN, fun i => ?_⟩
    have hd' : lowB δ.1 q e i i = ((LB.τ e LB.ϖp : O') : E) ^ (k i) *
        ((Units.map D.oe.toMonoidHom (u (D.em e) i) : O'ˣ) : E) := by
      rw [hB, hbd, tau_eq']
      simp [algebraMap_eq_coe_ringEmbedding (D := D)]
    obtain ⟨c, K, -, hc⟩ := lowB_diag_dvd_pow h.hJ h.hϖ h.hτ h.hτu δ.2 q e i
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (exp_nonneg (h.hτ e) (h.hτu e) _ (k i) (hc.symm.trans hd'))
    exact ⟨n, by rw [hd', hn, zpow_natCast, mul_comm]⟩
  refine ⟨funext fun v => ?_, fun e i => (key e).2 i⟩
  obtain ⟨e', x⟩ := v
  have h1 := congrFun (congrFun ((key (eU D e')).1.symm.trans (map_unitriangular_rho_eq_pointMatrix (D := D) (ptAct δ.1 q) (eU D e')).symm) x.1.1) x.1.2
  rw [map_unitriangular_apply_of_lt, map_unitriangular_apply_of_lt] at h1
  have hem : D.em (eU D e') = e' := by simp [eU]
  rw [hem] at h1
  exact am_inj D h1

end
end PhiModuleTheory.D.LowerFactorDecomposition
end
end
section

noncomputable section
namespace PhiModuleTheory.D.CosetPointPairing
open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality PhiModuleTheory.D PhiModuleTheory.D.TorusPointAction PhiModuleTheory.D.LowerFactorDecomposition

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} {D : LocalDataDictionary O' LB LC} {s : ℕ}

variable (D) in
theorem prod_em {M : Type*} [CommMonoid M] (g : LC.Emb → M) :
    ∏ e : (Finset.univ : Finset LB.Emb), g (D.em e) = ∏ e', g e' :=
  (Finset.prod_coe_sort Finset.univ (fun e => g (D.em e))).trans (Equiv.prod_comp D.em g)

variable (D s) in
def WeightsArePowersOfUnitParts (A : Type) [CommRing A] [Algebra O' A] (β : LC.Emb → Fin LB.m → ℤ)
    (W : LB.IntegralMatrix₂ → Pt LB s Finset.univ → Matrix Unit Unit A) : Prop :=
  ∀ γ ∈ LB.IwahoriTorusMonoid, ∀ (q : Pt LB s Finset.univ) (u : ↥(Finset.univ : Finset LB.Emb) → Fin LB.m → O'ˣ)
    (k : ↥(Finset.univ : Finset LB.Emb) → Fin LB.m → ℕ),
    (∀ e i, lowB γ q e i i = ((u e i : O') : E) * ((LB.τ e LB.ϖp : O') : E) ^ k e i) →
    W γ q () () = algebraMap O' A ((∏ e, ∏ i, u e i ^ β (D.em e) i : O'ˣ) : O')

def uP {N : ℕ} (β : LC.Emb → Fin N → ℤ) (u : LC.Emb → Fin N → Oˣ) : Oˣ := ∏ e', ∏ i, u e' i ^ β e' i

theorem W_dec [IsLocalRing O'] (h : Hyp LB s) {A : Type} [CommRing A] [Algebra O' A] [Algebra O A]
    {β : LC.Emb → Fin LB.m → ℤ} {W : LB.IntegralMatrix₂ → Pt LB s Finset.univ → Matrix Unit Unit A} (hW : WeightsArePowersOfUnitParts D s A β W)
    (hc : ∀ x, algebraMap O' A (D.oe x) = algebraMap O A x) (δ : LB.IwahoriTorusMonoid) (q : Pt LB s Finset.univ)
    (y' : LC.Var LB.m → O) (u : LC.Emb → Fin LB.m → Oˣ) (hd : Classicality.LocalDataAtPrime.Dec (D.φ δ : LC.G LB.m) (rho D q) y' u) :
    W δ.1 q () () = algebraMap O A (uP β u : O) := by
  have hk := (dec_pt h δ q y' u hd).2
  choose k hk using hk
  rw [hW δ.1 δ.2 q _ k hk, ← hc, uP]
  congr 1
  show _ = D.oe.toMonoidHom _
  rw [← Units.coe_map D.oe.toMonoidHom]
  congr 1
  rw [map_prod, ← prod_em D]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow]

theorem sig_U (h : Hyp LB s) (y : LC.Var LB.m → O) (e : (Finset.univ : Finset LB.Emb)) :
    PointMatrix (sig D s y) e = upperPowerConj ((LB.τ e LB.ϖp : O') : E) (scaledReverseExponent LB.m s)
      ((Classicality.upperUnipotentMatrix fun x => y (D.em e, x)).map (algebraMap O E)) := by
  rw [pointMatrix_eq_map_integralPointMatrix, integralPointMatrix_section_eq h, map_unitriangular_eq_unitriangularOfCoords (D := D), ScaledUnipotentMatrix, omap, upperPowerConj_map]
  rfl

theorem lower_factorisation_double_coset [IsLocalRing O'] (h : Hyp LB s) (δ₁ δ₂ : LB.IwahoriTorusMonoid) (y y₂ : LC.Var LB.m → O) (u₂ : LC.Emb → Fin LB.m → Oˣ)
    (hd : Classicality.LocalDataAtPrime.Dec (D.φ δ₂ : LC.G LB.m) y y₂ u₂) (e : (Finset.univ : Finset LB.Emb)) :
    ∃ b : Matrix (Fin LB.m) (Fin LB.m) E, IsRegularLowerTriangular b ∧
      (∃ k : Fin LB.m → ℤ, ∀ i, b i i = ((LB.τ e LB.ϖp : O') : E) ^ k i *
        ((Units.map D.oe.toMonoidHom (u₂ (D.em e) i) : O'ˣ) : E)) ∧
      embeddedMatrix (F := E) (δ₁.1 * DiagonalPow LB.ϖp (scaledReverseExponent LB.m s) * δ₂.1) e * (Classicality.upperUnipotentMatrix fun x => y (D.em e, x)).map (algebraMap O E) =
        PointMatrix (ptAct δ₁.1 (sig D s y₂)) e * (lowB δ₁.1 (sig D s y₂) e * DiagonalPow ((LB.τ e LB.ϖp : O') : E) (scaledReverseExponent LB.m s) * b) := by
  obtain ⟨b, k, hb0, hbd, hbe⟩ := hd (D.em e)
  rw [gam_phi] at hbe
  have hbd' : ∀ i, b i i = ((LB.τ e LB.ϖp : O') : E) ^ k i *
      ((Units.map D.oe.toMonoidHom (u₂ (D.em e) i) : O'ˣ) : E) := fun i => by
    rw [hbd, tau_eq']; simp [algebraMap_eq_coe_ringEmbedding (D := D)]
  have hτE := coe_embedding_uniformizer_ne_zero h e
  refine ⟨b, ⟨low_of hb0, fun i => mem_nonZeroDivisors_of_ne_zero ?_⟩, ⟨k, hbd'⟩, ?_⟩
  · rw [hbd' i]
    refine mul_ne_zero (zpow_ne_zero _ hτE) fun h0 => ?_
    exact (Units.map D.oe.toMonoidHom (u₂ (D.em e) i)).ne_zero (Subtype.ext h0)
  have e1 : embeddedMatrix (F := E) (DiagonalPow LB.ϖp (scaledReverseExponent LB.m s)) e * (Classicality.upperUnipotentMatrix fun x => y₂ (D.em e, x)).map (algebraMap O E) =
      PointMatrix (sig D s y₂) e * DiagonalPow ((LB.τ e LB.ϖp : O') : E) (scaledReverseExponent LB.m s) := by
    rw [gam_t, sig_U h, tconj_mul_diagonalPow (scaledReverseExponent_antitone s) (isUnitriangular_map_algebraMap D _)]
  have e2 := (pointMatrix_key h.hJ h.hϖ h.hτ h.hτu δ₁.2 (sig D s y₂) e).1
  rw [gam_mul, gam_mul, Matrix.mul_assoc, hbe]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (embeddedMatrix δ₁.1 e), e1]
  simp only [← Matrix.mul_assoc]
  rw [e2]

theorem coset_pair (h : Hyp LB s) (δ₁ δ₂ : LB.IwahoriTorusMonoid) (y : LC.Var LB.m → O) :
    (ptAct δ₁.1 (sig D s y)).1 = cosAct LB s (δ₁.1 * DiagonalPow LB.ϖp (scaledReverseExponent LB.m s) * δ₂.1) (c0 LB s) := by
  show cosAct LB s δ₁.1 (c0 LB s) = _
  rw [cosAct_mul h.hJ h.hϖ (mul_mem δ₁.2 t_mem) δ₂.2, cosAct_mul h.hJ h.hϖ δ₁.2 t_mem, cosAct_t h]

theorem pair_pt [IsLocalRing O'] (h : Hyp LB s) (δ₁ δ₂ δ₃ δ₄ : LB.IwahoriTorusMonoid)
    (ht : δ₁ * (⟨LB.t0, LB.t0_mem⟩ ^ s : LB.IwahoriTorusMonoid) * δ₂ = δ₃ * (⟨LB.t0, LB.t0_mem⟩ ^ s : LB.IwahoriTorusMonoid) * δ₄)
    (y y₂ y₄ z₁ z₃ : LC.Var LB.m → O) (u₁ u₂ u₃ u₄ : LC.Emb → Fin LB.m → Oˣ)
    (hd2 : Classicality.LocalDataAtPrime.Dec (D.φ δ₂ : LC.G LB.m) y y₂ u₂) (hd4 : Classicality.LocalDataAtPrime.Dec (D.φ δ₄ : LC.G LB.m) y y₄ u₄)
    (hd1 : Classicality.LocalDataAtPrime.Dec (D.φ δ₁ : LC.G LB.m) (rho D (sig D s y₂)) z₁ u₁)
    (hd3 : Classicality.LocalDataAtPrime.Dec (D.φ δ₃ : LC.G LB.m) (rho D (sig D s y₄)) z₃ u₃) :
    ptAct δ₁.1 (sig D s y₂) = ptAct δ₃.1 (sig D s y₄) ∧ ∀ e' i, u₁ e' i * u₂ e' i = u₃ e' i * u₄ e' i := by
  have hT : δ₁.1 * DiagonalPow LB.ϖp (scaledReverseExponent LB.m s) * δ₂.1 = δ₃.1 * DiagonalPow LB.ϖp (scaledReverseExponent LB.m s) * δ₄.1 := by
    have := congrArg Subtype.val ht
    simpa [TorusConjugationUnits.t0_pow] using this
  have key : ∀ e, PointMatrix (ptAct δ₁.1 (sig D s y₂)) e = PointMatrix (ptAct δ₃.1 (sig D s y₄)) e ∧
      ∀ i, u₁ (D.em e) i * u₂ (D.em e) i = u₃ (D.em e) i * u₄ (D.em e) i := by
    intro e
    obtain ⟨b₂, hb₂, ⟨k₂, hk₂⟩, he₂⟩ := lower_factorisation_double_coset h δ₁ δ₂ y y₂ u₂ hd2 e
    obtain ⟨b₄, hb₄, ⟨k₄, hk₄⟩, he₄⟩ := lower_factorisation_double_coset h δ₃ δ₄ y y₄ u₄ hd4 e
    rw [hT] at he₂
    have hg1 := (pointMatrix_key h.hJ h.hϖ h.hτ h.hτu δ₁.2 (sig D s y₂) e).2.1
    have hg3 := (pointMatrix_key h.hJ h.hϖ h.hτ h.hτu δ₃.2 (sig D s y₄) e).2.1
    have hτE := coe_embedding_uniformizer_ne_zero h e
    have hD : IsRegularLowerTriangular (DiagonalPow ((LB.τ e LB.ϖp : O') : E) (scaledReverseExponent LB.m s)) := isRegularLowerTriangular_diagonalPow (mem_nonZeroDivisors_of_ne_zero hτE)
    obtain ⟨hN, hB⟩ := upper_lower_factorization_unique (isUni_pointMatrix _ _) (isUni_pointMatrix _ _) (isRegularLowerTriangular_mul (isRegularLowerTriangular_mul hg1 hD) hb₂)
      (isRegularLowerTriangular_mul (isRegularLowerTriangular_mul hg3 hD) hb₄).1 (he₂.symm.trans he₄)
    refine ⟨hN, fun i => ?_⟩
    obtain ⟨n₁, hn₁⟩ := (dec_pt h δ₁ _ z₁ u₁ hd1).2 e i
    obtain ⟨n₃, hn₃⟩ := (dec_pt h δ₃ _ z₃ u₃ hd3).2 e i
    have hdiag := congrFun (congrFun hB i) i
    rw [diag_mul_low (isRegularLowerTriangular_mul hg1 hD).1 hb₂.1, diag_mul_low hg1.1 hD.1, diag_mul_low (isRegularLowerTriangular_mul hg3 hD).1 hb₄.1,
      diag_mul_low hg3.1 hD.1, hn₁, hn₃, hk₂, hk₄] at hdiag
    simp only [DiagonalPow, diagonal_apply_eq] at hdiag
    have hu := unit_zpow_eq (h.hτ e) (h.hτu e) (Units.map D.oe.toMonoidHom (u₁ (D.em e) i * u₂ (D.em e) i))
      (Units.map D.oe.toMonoidHom (u₃ (D.em e) i * u₄ (D.em e) i))
      ((n₁ : ℤ) + (scaledReverseExponent LB.m s i : ℤ) + k₂ i) ((n₃ : ℤ) + (scaledReverseExponent LB.m s i : ℤ) + k₄ i) (by
        rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Subring.coe_mul, Subring.coe_mul, zpow_add₀ hτE,
          zpow_add₀ hτE, zpow_add₀ hτE, zpow_add₀ hτE, zpow_natCast, zpow_natCast, zpow_natCast]
        linear_combination hdiag)
    exact Units.ext (D.oe.injective (congrArg Units.val hu))
  refine ⟨pt_ext h.hτ (by rw [coset_pair h δ₁ δ₂, coset_pair h δ₃ δ₄, hT]) fun e => (key e).1, fun e' i => ?_⟩
  have := (key (eU D e')).2 i
  rwa [show D.em (eU D e') = e' by simp [eU]] at this

end
end PhiModuleTheory.D.CosetPointPairing
end
end
section

noncomputable section
namespace PhiModuleTheory.D.RadiusWeightedDegree
open Matrix MvPolynomial ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.D.TorusPointAction PhiModuleTheory.D.WeightBoundProducts

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} (D : LocalDataDictionary O' LB LC) (s : ℕ)
  (A : Type) [CommRing A] [Algebra O A] [Algebra O' A]

def UnipotentEntryPolynomial (e : (Finset.univ : Finset LB.Emb)) (k j : Fin LB.m) : MvPolynomial (PositiveRootVariables LB Finset.univ) A :=
  if h : k < j then C (algebraMap O' A (LB.τ e LB.ϖp ^ (s * ((j : ℕ) - k)))) * X (e, ⟨(k, j), h⟩)
  else if k = j then 1 else 0

def TranslatedEntryPolynomial (c : Cos LB s) (v : LC.Var LB.m) : MvPolynomial (PositiveRootVariables LB Finset.univ) A :=
  ∑ k, C (algebraMap O' A ((LB.τ (eU D v.1)).mapMatrix c.rep v.2.1.1 k)) * UnipotentEntryPolynomial s A (eU D v.1) k v.2.1.2

def resP (c : Cos LB s) (j : LC.MonomialExponent LB.m) : MvPolynomial (PositiveRootVariables LB Finset.univ) A := j.prod fun v n => TranslatedEntryPolynomial D s A c v ^ n

def Res (j : LC.MonomialExponent LB.m) (x : CosetMonomialIndex LB s Finset.univ × Unit) : A := coeff x.1.2 (resP D s A x.1.1 j)

variable {D s A}

def xh (q : Pt LB s Finset.univ) : PositiveRootVariables LB Finset.univ → A := fun w => algebraMap O' A (q.2 w.1 w.2)

def yh (y : LC.Var LB.m → O) : LC.Var LB.m → A := fun v => algebraMap O A (y v)

theorem eval_unipotentEntryPolynomial (q : Pt LB s Finset.univ) (e : (Finset.univ : Finset LB.Emb)) (k j : Fin LB.m) :
    eval (xh q) (UnipotentEntryPolynomial s A e k j) = algebraMap O' A (ScaledUnipotentMatrix (LB.τ e LB.ϖp) s (q.2 e) k j) := by
  unfold UnipotentEntryPolynomial
  split_ifs with h h'
  · rw [umat_apply_of_lt _ _ _ h, eval_mul, eval_C, eval_X, xh, ← map_mul, mul_comm]
  · subst h'; rw [(isUni_umat _ _ _).2, map_one, map_one]
  · rw [(isUni_umat (LB.τ e LB.ϖp) s (q.2 e)).1 (show id j < id k by
      simp only [id]; exact lt_of_le_of_ne (not_lt.1 h) (Ne.symm h')), map_zero, map_zero]

theorem eval_translatedEntryPolynomial (hc : ∀ x, algebraMap O' A (D.oe x) = algebraMap O A x) (q : Pt LB s Finset.univ)
    (v : LC.Var LB.m) : eval (xh q) (TranslatedEntryPolynomial D s A q.1 v) = algebraMap O A (rho D q v) := by
  rw [TranslatedEntryPolynomial, map_sum, rho, ← hc, RingEquiv.apply_symm_apply, PointMatrixOverIntegers, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_C, eval_unipotentEntryPolynomial, ← map_mul]

theorem eval_restrictionPolynomial (hc : ∀ x, algebraMap O' A (D.oe x) = algebraMap O A x) (q : Pt LB s Finset.univ)
    (j : LC.MonomialExponent LB.m) : eval (xh q) (resP D s A q.1 j) = monomialValue₄ (yh (rho D q)) j := by
  rw [resP, monomialValue₄, map_finsuppProd]
  refine Finsupp.prod_congr fun v _ => ?_
  rw [map_pow, eval_translatedEntryPolynomial hc]
  rfl

open Classical in
theorem res_sum (hc : ∀ x, algebraMap O' A (D.oe x) = algebraMap O A x) (I : Ideal A) (q : Pt LB s Finset.univ)
    (j : LC.MonomialExponent LB.m) :
    IsLimSum I (fun x => Res D s A j x * cosetMonomialValue LB s Finset.univ A x.1 q) (monomialValue₄ (yh (rho D q)) j) := by
  set P := resP D s A q.1 j
  set S : Finset (CosetMonomialIndex LB s Finset.univ × Unit) := P.support.image fun l => ((q.1, l), ())
  have hS : ∀ x ∉ S, Res D s A j x * cosetMonomialValue LB s Finset.univ A x.1 q = 0 := by
    intro x hx
    by_cases h1 : q.1 = x.1.1
    · have : x.1.2 ∉ P.support := fun hl => hx (Finset.mem_image.2 ⟨x.1.2, hl, by rw [h1]⟩)
      rw [Res, ← h1, CompatibilityTheory.MvPolynomial.notMem_support_iff.1 this, zero_mul]
    · rw [cosetMonomialValue, if_neg h1, mul_zero]
  have := isLimSum_of_support (I := I) S hS
  convert this using 1
  rw [Finset.sum_image (fun l _ l' _ h => by simpa using h), ← eval_restrictionPolynomial hc q j, CompatibilityTheory.MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Res, cosetMonomialValue, if_pos rfl]
  rfl

theorem wb_sub_Ut_entry (e : (Finset.univ : Finset LB.Emb)) (k j : Fin LB.m) :
    MonomialWeightsLe (wv LB Finset.univ) ((j : ℕ) - k) (UnipotentEntryPolynomial s A e k j) := by
  unfold UnipotentEntryPolynomial
  split_ifs with h h'
  · exact WB_C_mul_X _ _
  · exact monomialWeightsLe_mono (Nat.zero_le _) (monomialWeightsLe_C 1)
  · exact monomialWeightsLe_zero _

theorem wb_sub_Ya_var (c : Cos LB s) (v : LC.Var LB.m) :
    MonomialWeightsLe (wv LB Finset.univ) ((v.2.1.2 : ℕ) - v.2.1.1) (TranslatedEntryPolynomial D s A c v) := by
  refine monomialWeightsLe_sum _ fun k _ => ?_
  by_cases hk : k < v.2.1.1
  · have : (LB.τ (eU D v.1)).mapMatrix c.rep v.2.1.1 k = 0 := by
      rw [RingHom.mapMatrix_apply, map_apply, c.rep_uni.1 (show id k < id v.2.1.1 from hk), map_zero]
    rw [this, map_zero, C_0, zero_mul]
    exact monomialWeightsLe_zero _
  · have := monomialWeightsLe_mul (monomialWeightsLe_C (w := wv LB Finset.univ) (algebraMap O' A ((LB.τ (eU D v.1)).mapMatrix c.rep v.2.1.1 k)))
      (wb_sub_Ut_entry (s := s) (A := A) (eU D v.1) k v.2.1.2)
    rw [zero_add] at this
    exact monomialWeightsLe_mono (Nat.sub_le_sub_left (not_lt.1 hk) _) this

theorem finsuppWeight_eq_weightedDegree {ι : Type} (w : ι → ℕ) (l : ι →₀ ℕ) : Finsupp.weight w l = weightedDegree w l := by
  rw [Finsupp.weight_apply, weightedDegree]
  exact Finsupp.sum_congr fun i _ => by rw [smul_eq_mul, mul_comm]

theorem res_deg (j : LC.MonomialExponent LB.m) (x : CosetMonomialIndex LB s Finset.univ × Unit) (hx : Res D s A j x ≠ 0) :
    monomialWeightedDegree₂ LB s Finset.univ x.1 ≤ Classicality.LocalDataAtPrime.deg j := by
  classical
  have hw := monomialWeightsLe_finsupp_prod j (fun v : LC.Var LB.m => (v.2.1.2 : ℕ) - v.2.1.1) (wb_sub_Ya_var (D := D) (s := s) (A := A) x.1.1)
  have := hw x.1.2 (mem_support_iff.2 hx)
  rw [finsuppWeight_eq_weightedDegree] at this
  refine this.trans (le_of_eq ?_)
  rw [Classicality.LocalDataAtPrime.deg]
  exact Finsupp.sum_congr fun i _ => mul_comm _ _

end
end PhiModuleTheory.D.RadiusWeightedDegree
end
end
section

noncomputable section
namespace PhiModuleTheory.D.RadiusWeightBound
open Matrix MvPolynomial ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.D.TorusPointAction PhiModuleTheory.D.WeightBoundProducts PhiModuleTheory.D.RadiusWeightedDegree

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} (D : LocalDataDictionary O' LB LC) (s : ℕ)
  (A : Type) [CommRing A] [Algebra O A] [Algebra O' A]

def UnipotentEntryPolynomial₂ (e : (Finset.univ : Finset LB.Emb)) (k j : Fin LB.m) : MvPolynomial (LC.Var LB.m) A :=
  if h : k < j then X (D.em e, ⟨(k, j), h⟩) else if k = j then 1 else 0

def CoordinateChangePolynomial (w : PositiveRootVariables LB Finset.univ) : MvPolynomial (LC.Var LB.m) A :=
  ∑ k, C (algebraMap O' A (((LB.τ w.1).mapMatrix (w0 LB s))⁻¹ w.2.1.1 k)) * UnipotentEntryPolynomial₂ D A w.1 k w.2.1.2

def tP (l : PositiveRootVariables LB Finset.univ →₀ ℕ) : MvPolynomial (LC.Var LB.m) A := l.prod fun w n => CoordinateChangePolynomial D s A w ^ n

open Classical in
def Tm (x : CosetMonomialIndex LB s Finset.univ × Unit) (j : LC.MonomialExponent LB.m) : A :=
  if x.1.1 = c0 LB s then coeff j (tP D s A x.1.2) else 0

variable {D s A}

theorem eval_Wt (hc : ∀ x, algebraMap O' A (D.oe x) = algebraMap O A x) (y : LC.Var LB.m → O)
    (e : (Finset.univ : Finset LB.Emb)) (k j : Fin LB.m) :
    eval (yh y) (UnipotentEntryPolynomial₂ D A e k j) = algebraMap O' A (UnitriangularOfCoords (fun v => D.oe (y (D.em e, v))) k j) := by
  simp only [UnipotentEntryPolynomial₂, UnitriangularOfCoords, Matrix.of_apply]
  split_ifs with h h' <;> simp [yh, hc]

theorem eval_Xa (hc : ∀ x, algebraMap O' A (D.oe x) = algebraMap O A x) (y : LC.Var LB.m → O)
    (w : PositiveRootVariables LB Finset.univ) : eval (yh y) (CoordinateChangePolynomial D s A w) = algebraMap O' A (xs (s := s) D y w.1 w.2) := by
  rw [CoordinateChangePolynomial, map_sum, xs, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_mul, eval_C, eval_Wt hc, ← map_mul]

open Classical in
theorem T_sum (hc : ∀ x, algebraMap O' A (D.oe x) = algebraMap O A x) (I : Ideal A) (y : LC.Var LB.m → O)
    (x : CosetMonomialIndex LB s Finset.univ × Unit) :
    IsLimSum I (fun j => Tm D s A x j * monomialValue₄ (yh y) j) (cosetMonomialValue LB s Finset.univ A x.1 (sig D s y)) := by
  by_cases h1 : x.1.1 = c0 LB s
  · have hS : ∀ j ∉ (tP D s A x.1.2).support, Tm D s A x j * monomialValue₄ (yh y) j = 0 := fun j hj => by
      rw [Tm, if_pos h1, CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hj, zero_mul]
    have := isLimSum_of_support (I := I) _ hS
    convert this using 1
    have he : eval (yh y) (tP D s A x.1.2) = cosetMonomialValue LB s Finset.univ A x.1 (sig D s y) := by
      rw [tP, map_finsuppProd, cosetMonomialValue, if_pos (show (sig D s y).1 = x.1.1 from h1.symm)]
      refine Finsupp.prod_congr fun w _ => ?_
      rw [map_pow, eval_Xa hc]
      rfl
    rw [← he, CompatibilityTheory.MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Tm, if_pos h1]
    rfl
  · have hS : ∀ j ∉ (∅ : Finset (LC.MonomialExponent LB.m)), Tm D s A x j * monomialValue₄ (yh y) j = 0 := fun j _ => by
      rw [Tm, if_neg h1, zero_mul]
    have := isLimSum_of_support (I := I) _ hS
    convert this using 1
    rw [Finset.sum_empty, cosetMonomialValue, if_neg (show ¬ (sig D s y).1 = x.1.1 from fun h => h1 h.symm)]

def wz (v : LC.Var LB.m) : ℕ := (v.2.1.2 : ℕ) - v.2.1.1

theorem weightBound_entry_sub_index (e : (Finset.univ : Finset LB.Emb)) (k j : Fin LB.m) : MonomialWeightsLe wz ((j : ℕ) - k) (UnipotentEntryPolynomial₂ D A e k j) := by
  unfold UnipotentEntryPolynomial₂
  split_ifs with h h'
  · exact monomialWeightsLe_X _
  · exact monomialWeightsLe_mono (Nat.zero_le _) (monomialWeightsLe_C 1)
  · exact monomialWeightsLe_zero _

theorem weightBound_coordinateChangePolynomial (w : PositiveRootVariables LB Finset.univ) : MonomialWeightsLe wz (wv LB Finset.univ w) (CoordinateChangePolynomial D s A w) := by
  refine monomialWeightsLe_sum _ fun k _ => ?_
  have hN : IsUni ((LB.τ w.1).mapMatrix (w0 LB s))⁻¹ := uni_inv (uni_map' _ (w0_spec (LB := LB) (s := s)).1)
  by_cases hk : k < w.2.1.1
  · rw [hN.1 (show id k < id w.2.1.1 from hk), map_zero, C_0, zero_mul]
    exact monomialWeightsLe_zero _
  · have := monomialWeightsLe_mul (monomialWeightsLe_C (w := wz) (algebraMap O' A (((LB.τ w.1).mapMatrix (w0 LB s))⁻¹ w.2.1.1 k)))
      (weightBound_entry_sub_index (D := D) (A := A) w.1 k w.2.1.2)
    rw [zero_add] at this
    exact monomialWeightsLe_mono (Nat.sub_le_sub_left (not_lt.1 hk) _) this

theorem T_deg (x : CosetMonomialIndex LB s Finset.univ × Unit) (j : LC.MonomialExponent LB.m) (hx : Tm D s A x j ≠ 0) :
    Classicality.LocalDataAtPrime.deg j ≤ monomialWeightedDegree₂ LB s Finset.univ x.1 := by
  classical
  have h1 : x.1.1 = c0 LB s := by by_contra h; exact hx (by rw [Tm, if_neg h])
  rw [Tm, if_pos h1] at hx
  have := monomialWeightsLe_finsupp_prod x.1.2 (wv LB Finset.univ) (weightBound_coordinateChangePolynomial (D := D) (s := s) (A := A)) j (mem_support_iff.2 hx)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · rw [Classicality.LocalDataAtPrime.deg, Finsupp.weight_apply]
    exact Finsupp.sum_congr fun i _ => by rw [smul_eq_mul]; rfl
  · rw [monomialWeightedDegree₂, weightedDegree]

end
end PhiModuleTheory.D.RadiusWeightBound
end
end
section

noncomputable section
namespace PhiModuleTheory.D.IdentityTheoremByRadius
open Matrix MvPolynomial ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.D.TorusPointAction PhiModuleTheory.D.CosetPointPairing PhiModuleTheory.D.RadiusWeightedDegree

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} {D : LocalDataDictionary O' LB LC} {s : ℕ}
  {A : Type} [CommRing A] [Algebra O A] [Algebra O' A] {ϖ₀ : O} {ϖ : A}

theorem pow_mem_I (k : ℕ) : ϖ ^ k ∈ Ideal.span {ϖ} ^ k := Ideal.pow_mem_pow (Ideal.mem_span_singleton_self ϖ) k

theorem mem_I_of_dvd {k : ℕ} {x : A} (h : ϖ ^ k ∣ x) : x ∈ Ideal.span {ϖ} ^ k := by
  rw [Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton.2 h

theorem isLimSum_ext {I : Ideal A} {J : Type*} {g g' : J → A} {L : A} (h : IsLimSum I g L) (he : ∀ j, g j = g' j) :
    IsLimSum I g' L := by
  have : g = g' := funext he
  exact this ▸ h

variable [IsDomain A] [IsAdicComplete (Ideal.span {ϖ}) A]

theorem hP0 (hϖ : ϖ ≠ 0) (hϖ₀ : algebraMap O A ϖ₀ = ϖ) (k : ℕ) :
    ∃ x ∈ Set.range (algebraMap O A), x ≠ 0 ∧ x ∈ Ideal.span {ϖ} ^ k :=
  ⟨ϖ ^ k, ⟨ϖ₀ ^ k, by rw [map_pow, hϖ₀]⟩, pow_ne_zero _ hϖ, pow_mem_I k⟩

theorem id0 (hϖ : ϖ ≠ 0) (hϖ₀ : algebraMap O A ϖ₀ = ϖ) {c : LC.MonomialExponent LB.m → A} (hc : IsNull (Ideal.span {ϖ}) c)
    (h : ∀ y : LC.Var LB.m → O, IsLimSum (Ideal.span {ϖ}) (fun l => c l * monomialValue₄ (yh y) l) 0) : c = 0 := by
  have := eq_zero_of_restricted_eval_eq_zero (I := Ideal.span {ϖ}) (f := (c : MvPowerSeries (LC.Var LB.m) A)) hc (hP0 hϖ hϖ₀)
    fun a ha => by
      choose y hy using ha
      have ha' : a = yh y := funext fun i => (hy i).symm
      subst ha'
      exact nsum_eq_of_isNull_of_isLimSum (hc.mono fun k j h => Ideal.mul_mem_right _ _ h) (h y)
  exact this

omit [IsDomain A] [IsAdicComplete (Ideal.span {ϖ}) A] in
theorem cosetMonomial_eval_eq_of_coset_eq (q : Pt LB s Finset.univ) (x : CosetMonomialIndex LB s Finset.univ × Unit) (h : x.1.1 = q.1) :
    cosetMonomialValue LB s Finset.univ A x.1 q = monomialValue₄ (xh q) x.1.2 := by
  rw [cosetMonomialValue, if_pos h.symm]; rfl

theorem ids (hϖ : ϖ ≠ 0) (hϖ' : algebraMap O' A (D.oe ϖ₀) = ϖ) {c : CosetMonomialIndex LB s Finset.univ × Unit → A}
    (hc : IsNull (Ideal.span {ϖ}) c)
    (h : ∀ q : Pt LB s Finset.univ, IsLimSum (Ideal.span {ϖ}) (fun x => c x * cosetMonomialValue LB s Finset.univ A x.1 q) 0) :
    c = 0 := by
  classical
  have : Finite (UnipotentCoordinates.PositiveRoot LB.m) := inferInstanceAs (Finite {p : Fin LB.m × Fin LB.m // p.1 < p.2})
  have hP : ∀ k : ℕ, ∃ x ∈ Set.range (algebraMap O' A), x ≠ 0 ∧ x ∈ Ideal.span {ϖ} ^ k := fun k =>
    ⟨ϖ ^ k, ⟨D.oe ϖ₀ ^ k, by rw [map_pow, hϖ']⟩, pow_ne_zero _ hϖ, pow_mem_I k⟩
  have hinj : ∀ c₁ : Cos LB s, Function.Injective (fun l : PositiveRootVariables LB Finset.univ →₀ ℕ => ((c₁, l), ())) :=
    fun c₁ l l' hl => by simpa using hl
  have key : ∀ c₁ : Cos LB s, (fun l : PositiveRootVariables LB Finset.univ →₀ ℕ => c ((c₁, l), ())) = 0 := by
    intro c₁
    refine eq_zero_of_restricted_eval_eq_zero (I := Ideal.span {ϖ}) (f := fun l => c ((c₁, l), ()))
      (fun k => (hc k).preimage (hinj c₁).injOn) hP fun a ha => ?_
    choose x hx using ha
    set q : Pt LB s Finset.univ := (c₁, fun e α => x (e, α))
    have ha' : a = xh q := funext fun i => (hx i).symm
    subst ha'
    have hn : IsNull (Ideal.span {ϖ}) (fun l : PositiveRootVariables LB Finset.univ →₀ ℕ => c ((c₁, l), ())) :=
      fun k => (hc k).preimage (hinj c₁).injOn
    have e1 : ∀ j, (MvPowerSeries.coeff j (fun l => c ((c₁, l), ())) : A) * monomialValue₄ (xh q) j =
        c ((c₁, j), ()) * cosetMonomialValue LB s Finset.univ A ((c₁, j), ()).1 q := fun j => by
      rw [cosetMonomial_eval_eq_of_coset_eq q ((c₁, j), ()) rfl]; rfl
    refine nsum_eq_of_isNull_of_isLimSum (hn.mono fun k j h => Ideal.mul_mem_right _ _ h) fun k => ?_
    obtain ⟨S, hS, hSL⟩ := h q k
    refine ⟨S.preimage _ (hinj c₁).injOn, fun l hl => ?_, ?_⟩
    · rw [e1]
      exact hS ((c₁, l), ()) (by simpa using hl)
    · rw [Finset.sum_congr rfl fun j _ => e1 j]
      rw [Finset.sum_preimage (fun l => ((c₁, l), ())) S (hinj c₁).injOn
        (fun y => c y * cosetMonomialValue LB s Finset.univ A y.1 q) fun y _ hy => ?_]
      · exact hSL
      · have : y.1.1 ≠ q.1 := fun h1 => hy ⟨y.1.2, by rw [show q.1 = c₁ from rfl] at h1; rw [← h1]⟩
        rw [cosetMonomialValue, if_neg (Ne.symm this), mul_zero]
  funext x
  exact congrFun (key x.1.1) x.1.2

end
end PhiModuleTheory.D.IdentityTheoremByRadius
end
end
section

noncomputable section
namespace PhiModuleTheory.D.BasePointEvaluation
open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.D.CosetPointPairing PhiModuleTheory.D.RadiusWeightedDegree PhiModuleTheory.D.IdentityTheoremByRadius

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {LC : Classicality.LocalDataAtPrime p O E} {N : ℕ} {A : Type} [CommRing A] [Algebra O A] {ϖ₀ : O} {ϖ : A} {C : ℕ}
  (𝔞 : Classicality.MonoidActionMatrices (PowerSeries O) (LC.IwahoriDominantMonoid N) (LC.MonomialExponent N) (PowerSeries.C ϖ₀) Classicality.LocalDataAtPrime.deg C)

def a0 (δ : LC.IwahoriDominantMonoid N) (j l : LC.MonomialExponent N) : A := algebraMap O A (PowerSeries.constantCoeff (𝔞.a δ j l))

variable {𝔞}

theorem a0_mem (hϖ₀ : algebraMap O A ϖ₀ = ϖ) (δ : LC.IwahoriDominantMonoid N) (j l : LC.MonomialExponent N) (k : ℕ)
    (h : ¬ Classicality.LocalDataAtPrime.deg l ≤ Classicality.LocalDataAtPrime.deg j + C * k) : a0 (A := A) 𝔞 δ j l ∈ Ideal.span {ϖ} ^ k := by
  have h1 := 𝔞.bnd δ j l k (by omega)
  have h2 := map_dvd ((algebraMap O A).comp PowerSeries.constantCoeff) h1
  rw [map_pow, RingHom.comp_apply, PowerSeries.constantCoeff_C, hϖ₀] at h2
  exact mem_I_of_dvd h2

theorem a0_null (hϖ₀ : algebraMap O A ϖ₀ = ϖ) (δ : LC.IwahoriDominantMonoid N) (j : LC.MonomialExponent N) (v : LC.MonomialExponent N → A) :
    IsNull (Ideal.span {ϖ}) (fun l => a0 (A := A) 𝔞 δ j l * v l) := fun k =>
  (𝔞.fin (Classicality.LocalDataAtPrime.deg j + C * k)).subset fun l hl => by
    by_contra h
    exact hl (Ideal.mul_mem_right _ _ (a0_mem hϖ₀ δ j l k h))

def emU : LC.MonomialExponent N ↪ ↥(Set.univ : Set (LC.MonomialExponent N)) := ⟨fun l => ⟨l, Set.mem_univ l⟩, fun _ _ h => congrArg Subtype.val h⟩

theorem isLimSum_kernel_mul_act [IsLocalRing A] (hϖ₀ : algebraMap O A ϖ₀ = ϖ) {M₀ : ProfiniteCoefficientModule A (LC.IwahoriDominantMonoid N)}
    (e₀ : M₀.X ≃ₗ[A] (↥(Set.univ : Set (LC.MonomialExponent N)) → A))
    (hact : ∀ δ μ (j : ↥(Set.univ : Set (LC.MonomialExponent N))) (r : ℕ) (T : Finset ↥(Set.univ : Set (LC.MonomialExponent N))),
      (∀ l : ↥(Set.univ : Set (LC.MonomialExponent N)), Classicality.LocalDataAtPrime.deg l.1 ≤ Classicality.LocalDataAtPrime.deg j.1 + C * r → l ∈ T) →
      ((algebraMap O A).comp PowerSeries.constantCoeff) (PowerSeries.C ϖ₀) ^ r ∣
        e₀ (M₀.act δ μ) j - ∑ l ∈ T, ((algebraMap O A).comp PowerSeries.constantCoeff) (𝔞.a δ j.1 l.1) * e₀ μ l)
    (δ : LC.IwahoriDominantMonoid N) (μ : M₀.X) (j : LC.MonomialExponent N) :
    IsLimSum (Ideal.span {ϖ}) (fun l => a0 𝔞 δ j l * e₀ μ (emU l)) (e₀ (M₀.act δ μ) (emU j)) := by
  intro k
  set S := (𝔞.fin (Classicality.LocalDataAtPrime.deg j + C * k)).toFinset
  refine ⟨S, fun l hl => Ideal.mul_mem_right _ _ (a0_mem hϖ₀ δ j l k (by simpa [S] using hl)), ?_⟩
  have h := hact δ μ (emU j) k (S.map emU) fun l hl => Finset.mem_map.2 ⟨l.1, by rw [Set.Finite.mem_toFinset]; exact hl, rfl⟩
  rw [RingHom.comp_apply, PowerSeries.constantCoeff_C, hϖ₀, Finset.sum_map] at h
  rw [← neg_sub]
  exact (Ideal.neg_mem_iff _).2 (mem_I_of_dvd h)

def ev0 : PowerSeries O →ₐ[O] O :=
  { (PowerSeries.constantCoeff : PowerSeries O →+* O) with commutes' := fun r => by simp }

theorem isLimSum_kernel_mul_monomial_eval (hϖ₀ : algebraMap O A ϖ₀ = ϖ) {β η : LC.Emb → Fin N → ℤ} (hP : Classicality.LocalDataAtPrime.Pts β η 𝔞) (δ : LC.IwahoriDominantMonoid N)
    (y : LC.Var N → O) : ∃ y' u, Classicality.LocalDataAtPrime.Dec (δ : LC.G N) y y' u ∧ ∀ j, IsLimSum (Ideal.span {ϖ})
      (fun l => a0 𝔞 δ j l * (l.prod fun x k => algebraMap O A (y x) ^ k))
      (algebraMap O A (uP β u : O) * (j.prod fun x k => algebraMap O A (y' x) ^ k)) := by
  obtain ⟨y', u, hd, hv⟩ := hP δ y
  refine ⟨y', u, hd, fun j k => ?_⟩
  set S := (𝔞.fin (Classicality.LocalDataAtPrime.deg j + C * k)).toFinset
  refine ⟨S, fun l hl => Ideal.mul_mem_right _ _ (a0_mem hϖ₀ δ j l k (by simpa [S] using hl)), ?_⟩
  have h := hv ev0 0 (by rw [Nat.cast_zero, mul_zero]; exact PowerSeries.constantCoeff_X) j k S fun l hl => by simpa [S] using hl
  have h2 := map_dvd (algebraMap O A) h
  rw [map_pow, hϖ₀, map_sub, map_sum, map_mul] at h2
  refine mem_I_of_dvd ?_
  convert h2 using 2
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_finsuppProd]
    simp only [map_pow]
    rfl
  · rw [map_finsuppProd, uP]
    simp only [map_pow, Nat.cast_zero, mul_zero, zero_mul, add_zero]

end
end PhiModuleTheory.D.BasePointEvaluation
end
end
section

noncomputable section
namespace PhiModuleTheory.D.RadiusChangeMaps
open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.D.NullSectionSums PhiModuleTheory.D.TorusPointAction PhiModuleTheory.D.CosetPointPairing PhiModuleTheory.D.RadiusWeightedDegree PhiModuleTheory.D.RadiusWeightBound PhiModuleTheory.D.IdentityTheoremByRadius
  PhiModuleTheory.D.BasePointEvaluation PhiModuleTheory.D.NullProductSums IsLocalRing

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} (D : LocalDataDictionary O' LB LC) (s : ℕ)
  {A : Type} [CommRing A] [IsLocalRing A] [Algebra O A] [Algebra O' A] (ϖ : A)

def ιf (μ : CosetMonomialIndex LB s Finset.univ × Unit → A) (j : LC.MonomialExponent LB.m) : A :=
  adicSum₂ (Ideal.span {ϖ}) fun x => Res D s A j x * μ x

def ψf (v : LC.MonomialExponent LB.m → A) (x : CosetMonomialIndex LB s Finset.univ × Unit) : A :=
  adicSum₂ (Ideal.span {ϖ}) fun j => Tm D s A x j * v j

variable {D s ϖ}

theorem res_null {K : LB.IwahoriTorusMonoid → CosetMonomialIndex LB s Finset.univ × Unit → CosetMonomialIndex LB s Finset.univ × Unit → A}
    (hK : Ker A LB.IwahoriTorusMonoid ϖ (maximalIdeal A) A (CosetMonomialIndex LB s Finset.univ × Unit) (fun jb => monomialWeightedDegree₂ LB s Finset.univ jb.1) K)
    (j : LC.MonomialExponent LB.m) : {x | Res D s A j x ≠ 0}.Finite :=
  (hK.lev (Classicality.LocalDataAtPrime.deg j)).subset fun x hx => res_deg j x hx

theorem res_isNull {K : LB.IwahoriTorusMonoid → CosetMonomialIndex LB s Finset.univ × Unit → CosetMonomialIndex LB s Finset.univ × Unit → A}
    (hK : Ker A LB.IwahoriTorusMonoid ϖ (maximalIdeal A) A (CosetMonomialIndex LB s Finset.univ × Unit) (fun jb => monomialWeightedDegree₂ LB s Finset.univ jb.1) K)
    (j : LC.MonomialExponent LB.m) (μ : CosetMonomialIndex LB s Finset.univ × Unit → A) :
    IsNull (Ideal.span {ϖ}) (fun x => Res D s A j x * μ x) := fun k =>
  (res_null hK j).subset fun x hx =>
    fun h0 => hx (by show Res D s A j x * μ x ∈ _; rw [h0, zero_mul]; exact zero_mem _)

theorem finite_support_transitionMatrix {ϖ₀ : O} {C : ℕ} (𝔞 : Classicality.MonoidActionMatrices (PowerSeries O) (LC.IwahoriDominantMonoid LB.m) (LC.MonomialExponent LB.m) (PowerSeries.C ϖ₀)
    Classicality.LocalDataAtPrime.deg C) (x : CosetMonomialIndex LB s Finset.univ × Unit) : {j | Tm D s A x j ≠ 0}.Finite :=
  (𝔞.fin (monomialWeightedDegree₂ LB s Finset.univ x.1)).subset fun j hj => T_deg x j hj

theorem isNull_transitionMatrix_mul {ϖ₀ : O} {C : ℕ} (𝔞 : Classicality.MonoidActionMatrices (PowerSeries O) (LC.IwahoriDominantMonoid LB.m) (LC.MonomialExponent LB.m) (PowerSeries.C ϖ₀)
    Classicality.LocalDataAtPrime.deg C) (x : CosetMonomialIndex LB s Finset.univ × Unit) (v : LC.MonomialExponent LB.m → A) :
    IsNull (Ideal.span {ϖ}) (fun j => Tm D s A x j * v j) := fun k =>
  (finite_support_transitionMatrix 𝔞 x).subset fun j hj =>
    fun h0 => hj (by show Tm D s A x j * v j ∈ _; rw [h0, zero_mul]; exact zero_mem _)

theorem isLimSum_kernel_mul_cosetMonomial_eval {W : LB.IntegralMatrix₂ → Pt LB s Finset.univ → Matrix Unit Unit A}
    {K : LB.IwahoriTorusMonoid → CosetMonomialIndex LB s Finset.univ × Unit → CosetMonomialIndex LB s Finset.univ × Unit → A}
    (hR : ∀ γ : LB.IwahoriTorusMonoid, Repr (algebraMap A A ϖ) (cosetMonomialValue LB s Finset.univ A) (ptAct γ.1) (W γ.1) (K γ))
    (δ : LB.IwahoriTorusMonoid) (q : Pt LB s Finset.univ) (x : CosetMonomialIndex LB s Finset.univ × Unit) :
    IsLimSum (Ideal.span {ϖ}) (fun y => K δ x y * cosetMonomialValue LB s Finset.univ A y.1 q)
      (W δ.1 q () () * cosetMonomialValue LB s Finset.univ A x.1 (ptAct δ.1 q)) :=
  isLimSum_equiv (Equiv.prodPUnit _) (hR δ q x.1 () ())

end
end PhiModuleTheory.D.RadiusChangeMaps
end
end
section

noncomputable section
namespace PhiModuleTheory.D.RadiusKernelRows
open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.D.NullSectionSums PhiModuleTheory.D.TorusPointAction PhiModuleTheory.D.LowerFactorDecomposition PhiModuleTheory.D.CosetPointPairing PhiModuleTheory.D.RadiusWeightedDegree PhiModuleTheory.D.IdentityTheoremByRadius
  PhiModuleTheory.D.BasePointEvaluation PhiModuleTheory.D.NullProductSums PhiModuleTheory.D.RadiusChangeMaps IsLocalRing

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} [IsLocalRing O'] {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} {D : LocalDataDictionary O' LB LC} {s : ℕ}
  {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra O A] [Algebra O' A] {ϖ₀ : O} {ϖ : A}
  [IsAdicComplete (Ideal.span {ϖ}) A]
  {β η : LC.Emb → Fin LB.m → ℤ} {C : ℕ}
  {𝔞 : Classicality.MonoidActionMatrices (PowerSeries O) (LC.IwahoriDominantMonoid LB.m) (LC.MonomialExponent LB.m) (PowerSeries.C ϖ₀) Classicality.LocalDataAtPrime.deg C}
  {W : LB.IntegralMatrix₂ → Pt LB s Finset.univ → Matrix Unit Unit A}
  {K : LB.IwahoriTorusMonoid → CosetMonomialIndex LB s Finset.univ × Unit → CosetMonomialIndex LB s Finset.univ × Unit → A}
  (hK : Ker A LB.IwahoriTorusMonoid ϖ (maximalIdeal A) A (CosetMonomialIndex LB s Finset.univ × Unit) (fun jb => monomialWeightedDegree₂ LB s Finset.univ jb.1) K)
  (hϖ₀ : algebraMap O A ϖ₀ = ϖ)

include hK in
theorem rowNull' (δ : LB.IwahoriTorusMonoid) (x : CosetMonomialIndex LB s Finset.univ × Unit) : IsNull (Ideal.span {ϖ}) (K δ x) := by
  have := rowNull hK δ x
  exact this

include hK in
theorem K_mem (δ : LB.IwahoriTorusMonoid) (x y : CosetMonomialIndex LB s Finset.univ × Unit) (k : ℕ)
    (hk : monomialWeightedDegree₂ LB s Finset.univ x.1 + k ≤ monomialWeightedDegree₂ LB s Finset.univ y.1) : K δ x y ∈ Ideal.span {ϖ} ^ k := by
  have := hK.wt δ x y
  rw [← Ideal.span_singleton_pow] at this
  exact Ideal.pow_le_pow_right (by omega) this

include hK hϖ₀ in
theorem isNull_kernel_mul_restriction_mul (δ : LC.IwahoriDominantMonoid LB.m) (j : LC.MonomialExponent LB.m) (μ : CosetMonomialIndex LB s Finset.univ × Unit → A) :
    IsNull (Ideal.span {ϖ}) (fun z : LC.MonomialExponent LB.m × (CosetMonomialIndex LB s Finset.univ × Unit) =>
      a0 𝔞 δ j z.1 * (Res D s A z.1 z.2 * μ z.2)) :=
  isNull_prod_of fun k => ⟨{l | Classicality.LocalDataAtPrime.deg l ≤ Classicality.LocalDataAtPrime.deg j + C * k},
    {y | monomialWeightedDegree₂ LB s Finset.univ y.1 ≤ Classicality.LocalDataAtPrime.deg j + C * k}, 𝔞.fin _, hK.lev _, fun l y hly => by
      have h1 : Classicality.LocalDataAtPrime.deg l ≤ Classicality.LocalDataAtPrime.deg j + C * k := by
        by_contra h2; exact hly (Ideal.mul_mem_right _ _ (a0_mem hϖ₀ δ j l k h2))
      have h3 : Res D s A l y ≠ 0 := fun h0 => hly (by rw [h0, zero_mul, mul_zero]; exact zero_mem _)
      exact ⟨h1, (res_deg l y h3).trans h1⟩⟩

include hK in
theorem isNull_restriction_mul_kernel_mul (δ : LB.IwahoriTorusMonoid) (j : LC.MonomialExponent LB.m) (μ : CosetMonomialIndex LB s Finset.univ × Unit → A) :
    IsNull (Ideal.span {ϖ}) (fun z : (CosetMonomialIndex LB s Finset.univ × Unit) × (CosetMonomialIndex LB s Finset.univ × Unit) =>
      Res D s A j z.1 * (K δ z.1 z.2 * μ z.2)) :=
  isNull_prod_of fun k => ⟨{x | monomialWeightedDegree₂ LB s Finset.univ x.1 ≤ Classicality.LocalDataAtPrime.deg j},
    {y | monomialWeightedDegree₂ LB s Finset.univ y.1 ≤ Classicality.LocalDataAtPrime.deg j + k}, hK.lev _, hK.lev _, fun x y hxy => by
      have h3 : Res D s A j x ≠ 0 := fun h0 => hxy (by rw [h0, zero_mul]; exact zero_mem _)
      have h1 := res_deg j x h3
      refine ⟨h1, ?_⟩
      by_contra h2
      exact hxy (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (K_mem hK δ x y k (by simp at h2; omega))))⟩

def G1 (δ : LC.IwahoriDominantMonoid LB.m) (j : LC.MonomialExponent LB.m) (y : CosetMonomialIndex LB s Finset.univ × Unit) : A :=
  adicSum₂ (Ideal.span {ϖ}) fun l => a0 𝔞 δ j l * Res D s A l y

def G2 (δ : LB.IwahoriTorusMonoid) (j : LC.MonomialExponent LB.m) (y : CosetMonomialIndex LB s Finset.univ × Unit) : A :=
  adicSum₂ (Ideal.span {ϖ}) fun x => Res D s A j x * K δ x y

include hK hϖ₀ in
theorem L1 (δ : LC.IwahoriDominantMonoid LB.m) (j : LC.MonomialExponent LB.m) (μ : CosetMonomialIndex LB s Finset.univ × Unit → A) :
    adicSum₂ (Ideal.span {ϖ}) (fun l => a0 𝔞 δ j l * ιf D s ϖ μ l) =
      adicSum₂ (Ideal.span {ϖ}) (fun y => G1 (D := D) (𝔞 := 𝔞) (ϖ := ϖ) δ j y * μ y) := by
  have hF := isNull_kernel_mul_restriction_mul (D := D) (𝔞 := 𝔞) hK hϖ₀ δ j μ
  have e1 : ∀ l, a0 𝔞 δ j l * ιf D s ϖ μ l = adicSum₂ (Ideal.span {ϖ}) fun y => a0 𝔞 δ j l * (Res D s A l y * μ y) :=
    fun l => (nsum_mul_left_of_isNull (res_isNull hK l μ) _).symm
  rw [funext e1, adicSum_adicSum_eq_prod hF, ← adicSum_adicSum_swap_eq_prod hF]
  congr 1
  funext y
  rw [G1, ← adicSum_mul_right (a0_null hϖ₀ δ j _)]
  congr 1
  funext l
  ring

include hK in
theorem L2 (δ : LB.IwahoriTorusMonoid) (j : LC.MonomialExponent LB.m) (μ : CosetMonomialIndex LB s Finset.univ × Unit → A) :
    ιf D s ϖ (fun x => adicSum₂ (Ideal.span {ϖ}) fun y => K δ x y * μ y) j =
      adicSum₂ (Ideal.span {ϖ}) (fun y => G2 (D := D) (K := K) (ϖ := ϖ) δ j y * μ y) := by
  have hF := isNull_restriction_mul_kernel_mul (D := D) hK δ j μ
  have e1 : ∀ x, Res D s A j x * adicSum₂ (Ideal.span {ϖ}) (fun y => K δ x y * μ y) =
      adicSum₂ (Ideal.span {ϖ}) fun y => Res D s A j x * (K δ x y * μ y) := fun x =>
    (nsum_mul_left_of_isNull (IsNull.mul_right' (rowNull' hK δ x) μ) _).symm
  rw [ιf, funext e1, adicSum_adicSum_eq_prod hF, ← adicSum_adicSum_swap_eq_prod hF]
  congr 1
  funext y
  rw [G2, ← adicSum_mul_right (res_isNull hK j _)]
  congr 1
  funext x
  ring

end
end PhiModuleTheory.D.RadiusKernelRows
end
end
section

noncomputable section
namespace PhiModuleTheory.D.RadiusNullFamilies
open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.D.NullSectionSums PhiModuleTheory.D.TorusPointAction PhiModuleTheory.D.LowerFactorDecomposition PhiModuleTheory.D.CosetPointPairing PhiModuleTheory.D.RadiusWeightedDegree PhiModuleTheory.D.IdentityTheoremByRadius
  PhiModuleTheory.D.BasePointEvaluation PhiModuleTheory.D.NullProductSums PhiModuleTheory.D.RadiusChangeMaps PhiModuleTheory.D.RadiusKernelRows IsLocalRing

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} [IsLocalRing O'] {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} {D : LocalDataDictionary O' LB LC} {s : ℕ}
  {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra O A] [Algebra O' A] {ϖ₀ : O} {ϖ : A}
  [IsAdicComplete (Ideal.span {ϖ}) A]
  {β η : LC.Emb → Fin LB.m → ℤ} {C : ℕ}
  {𝔞 : Classicality.MonoidActionMatrices (PowerSeries O) (LC.IwahoriDominantMonoid LB.m) (LC.MonomialExponent LB.m) (PowerSeries.C ϖ₀) Classicality.LocalDataAtPrime.deg C}
  {W : LB.IntegralMatrix₂ → Pt LB s Finset.univ → Matrix Unit Unit A}
  {K : LB.IwahoriTorusMonoid → CosetMonomialIndex LB s Finset.univ × Unit → CosetMonomialIndex LB s Finset.univ × Unit → A}
  (h : Hyp LB s) (hc : ∀ x, algebraMap O' A (D.oe x) = algebraMap O A x) (hϖ₀ : algebraMap O A ϖ₀ = ϖ)
  (hϖ : ϖ ≠ 0) (hW : WeightsArePowersOfUnitParts D s A β W) (hP : Classicality.LocalDataAtPrime.Pts β η 𝔞)
  (hK : Ker A LB.IwahoriTorusMonoid ϖ (maximalIdeal A) A (CosetMonomialIndex LB s Finset.univ × Unit) (fun jb => monomialWeightedDegree₂ LB s Finset.univ jb.1) K)
  (hR : ∀ γ : LB.IwahoriTorusMonoid, Repr (algebraMap A A ϖ) (cosetMonomialValue LB s Finset.univ A) (ptAct γ.1) (W γ.1) (K γ))

include hK hϖ₀ in
theorem G1_null (δ : LC.IwahoriDominantMonoid LB.m) (j : LC.MonomialExponent LB.m) :
    IsNull (Ideal.span {ϖ}) (G1 (D := D) (s := s) (𝔞 := 𝔞) (ϖ := ϖ) δ j) := fun k =>
  (hK.lev (Classicality.LocalDataAtPrime.deg j + C * k)).subset fun y hy => by
    by_contra hn
    apply hy
    refine nsum_mem_pow (a0_null hϖ₀ δ j _) fun l => ?_
    by_cases h1 : Classicality.LocalDataAtPrime.deg l ≤ Classicality.LocalDataAtPrime.deg j + C * k
    · by_cases h3 : Res D s A l y = 0
      · rw [h3, mul_zero]; exact zero_mem _
      · exact absurd ((res_deg l y h3).trans h1) hn
    · exact Ideal.mul_mem_right _ _ (a0_mem hϖ₀ δ j l k h1)

include hK in
theorem G2_null (δ : LB.IwahoriTorusMonoid) (j : LC.MonomialExponent LB.m) : IsNull (Ideal.span {ϖ}) (G2 (D := D) (K := K) (ϖ := ϖ) δ j) :=
  fun k => (hK.lev (Classicality.LocalDataAtPrime.deg j + k)).subset fun y hy => by
    by_contra hn
    apply hy
    refine nsum_mem_pow (res_isNull hK j _) fun x => ?_
    by_cases h3 : Res D s A j x = 0
    · rw [h3, zero_mul]; exact zero_mem _
    · have h1 := res_deg j x h3
      exact Ideal.mul_mem_left _ _ (K_mem hK δ x y k (by simp at hn; omega))

include h hc hϖ₀ hϖ hW hP hK hR in
theorem G_eq (δ : LB.IwahoriTorusMonoid) (j : LC.MonomialExponent LB.m) :
    G1 (D := D) (𝔞 := 𝔞) (ϖ := ϖ) (D.φ δ) j = G2 (D := D) (K := K) (ϖ := ϖ) δ j := by
  have hϖ' : algebraMap O' A (D.oe ϖ₀) = ϖ := by rw [hc, hϖ₀]
  have h1 := G1_null (D := D) (𝔞 := 𝔞) hϖ₀ hK (D.φ δ) j
  have h2 := G2_null (D := D) hK δ j
  have key : (fun y => G1 (D := D) (𝔞 := 𝔞) (ϖ := ϖ) (D.φ δ) j y - G2 (D := D) (K := K) (ϖ := ϖ) δ j y) = 0 := by
    refine ids (D := D) hϖ hϖ' (h1.add (h2.mul_left (-1)) |>.mono fun k y hy => by
      simpa [sub_eq_add_neg] using hy) fun q => ?_
    obtain ⟨y', u, hd, hv⟩ := isLimSum_kernel_mul_monomial_eval hϖ₀ hP (D.φ δ) (rho D q)
    have hres : ∀ (q' : Pt LB s Finset.univ) l, ιf D s ϖ (fun y => cosetMonomialValue LB s Finset.univ A y.1 q') l =
        monomialValue₄ (yh (rho D q')) l := fun q' l => nsum_eq_of_isNull_of_isLimSum (res_isNull hK l _) (res_sum hc _ q' l)
    have V1 : adicSum₂ (Ideal.span {ϖ}) (fun y => G1 (D := D) (𝔞 := 𝔞) (ϖ := ϖ) (D.φ δ) j y *
        cosetMonomialValue LB s Finset.univ A y.1 q) = algebraMap O A (uP β u : O) * monomialValue₄ (yh y') j := by
      rw [← L1 hK hϖ₀, funext (hres q)]
      exact nsum_eq_of_isNull_of_isLimSum (a0_null hϖ₀ _ j _) (hv j)
    have V2 : adicSum₂ (Ideal.span {ϖ}) (fun y => G2 (D := D) (K := K) (ϖ := ϖ) δ j y *
        cosetMonomialValue LB s Finset.univ A y.1 q) = W δ.1 q () () * monomialValue₄ (yh (rho D (ptAct δ.1 q))) j := by
      rw [← L2 hK]
      have e1 : (fun x => adicSum₂ (Ideal.span {ϖ}) fun y => K δ x y * cosetMonomialValue LB s Finset.univ A y.1 q) =
          fun x => W δ.1 q () () * cosetMonomialValue LB s Finset.univ A x.1 (ptAct δ.1 q) :=
        funext fun x => nsum_eq_of_isNull_of_isLimSum (IsNull.mul_right' (rowNull' hK δ x) _) (isLimSum_kernel_mul_cosetMonomial_eval hR δ q x)
      rw [e1, ← hres, ιf, ιf, ← nsum_mul_left_of_isNull (res_isNull hK j _)]
      congr 1; funext x; ring
    have hy' := (dec_pt h δ q y' u hd).1
    have hw := W_dec h hW hc δ q y' u hd
    have s1 := isLimSum_nsum (IsNull.mul_right' h1 fun y => cosetMonomialValue LB s Finset.univ A y.1 q)
    have s2 := (isLimSum_nsum (IsNull.mul_right' h2 fun y => cosetMonomialValue LB s Finset.univ A y.1 q)).mul_left (-1)
    have := s1.add s2
    rw [V1, V2, hw, ← hy', neg_one_mul, add_neg_cancel] at this
    exact isLimSum_ext this fun y => by simp only [Pi.add_apply, Pi.zero_apply]; ring
  funext y
  exact sub_eq_zero.1 (congrFun key y)

end
end PhiModuleTheory.D.RadiusNullFamilies
end
end
section

noncomputable section
namespace PhiModuleTheory.D.RadiusCompositeKernel
open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.D.NullSectionSums PhiModuleTheory.D.TorusPointAction PhiModuleTheory.D.LowerFactorDecomposition PhiModuleTheory.D.CosetPointPairing PhiModuleTheory.D.RadiusWeightedDegree
  PhiModuleTheory.D.RadiusWeightBound PhiModuleTheory.D.IdentityTheoremByRadius PhiModuleTheory.D.BasePointEvaluation PhiModuleTheory.D.NullProductSums PhiModuleTheory.D.RadiusChangeMaps PhiModuleTheory.D.RadiusKernelRows IsLocalRing

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} [IsLocalRing O'] {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} {D : LocalDataDictionary O' LB LC} {s : ℕ}
  {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra O A] [Algebra O' A] {ϖ₀ : O} {ϖ : A}
  [IsAdicComplete (Ideal.span {ϖ}) A]
  {β : LC.Emb → Fin LB.m → ℤ} {C : ℕ}
  {𝔞 : Classicality.MonoidActionMatrices (PowerSeries O) (LC.IwahoriDominantMonoid LB.m) (LC.MonomialExponent LB.m) (PowerSeries.C ϖ₀) Classicality.LocalDataAtPrime.deg C}
  {W : LB.IntegralMatrix₂ → Pt LB s Finset.univ → Matrix Unit Unit A}
  {K : LB.IwahoriTorusMonoid → CosetMonomialIndex LB s Finset.univ × Unit → CosetMonomialIndex LB s Finset.univ × Unit → A}
  (h : Hyp LB s) (hc : ∀ x, algebraMap O' A (D.oe x) = algebraMap O A x) (hϖ₀ : algebraMap O A ϖ₀ = ϖ)
  (hϖ : ϖ ≠ 0) (hW : WeightsArePowersOfUnitParts D s A β W)
  (hK : Ker A LB.IwahoriTorusMonoid ϖ (maximalIdeal A) A (CosetMonomialIndex LB s Finset.univ × Unit) (fun jb => monomialWeightedDegree₂ LB s Finset.univ jb.1) K)
  (hR : ∀ γ : LB.IwahoriTorusMonoid, Repr (algebraMap A A ϖ) (cosetMonomialValue LB s Finset.univ A) (ptAct γ.1) (W γ.1) (K γ))

include hK 𝔞 in
theorem isNull_transitionMatrix_mul_restriction_mul (x : CosetMonomialIndex LB s Finset.univ × Unit) (μ : CosetMonomialIndex LB s Finset.univ × Unit → A) :
    IsNull (Ideal.span {ϖ}) (fun z : LC.MonomialExponent LB.m × (CosetMonomialIndex LB s Finset.univ × Unit) =>
      Tm D s A x z.1 * (Res D s A z.1 z.2 * μ z.2)) :=
  isNull_prod_of fun k => ⟨{j | Tm D s A x j ≠ 0}, {y | monomialWeightedDegree₂ LB s Finset.univ y.1 ≤ monomialWeightedDegree₂ LB s Finset.univ x.1},
    finite_support_transitionMatrix 𝔞 x, hK.lev _, fun j y hjy => by
      have h1 : Tm D s A x j ≠ 0 := fun h0 => hjy (by rw [h0, zero_mul]; exact zero_mem _)
      have h3 : Res D s A j y ≠ 0 := fun h0 => hjy (by rw [h0, zero_mul, mul_zero]; exact zero_mem _)
      exact ⟨h1, (res_deg j y h3).trans (T_deg x j h1)⟩⟩

def H (x y : CosetMonomialIndex LB s Finset.univ × Unit) : A := adicSum₂ (Ideal.span {ϖ}) fun j => Tm D s A x j * Res D s A j y

include hK 𝔞 in
theorem L4 (x : CosetMonomialIndex LB s Finset.univ × Unit) (μ : CosetMonomialIndex LB s Finset.univ × Unit → A) :
    ψf D s ϖ (ιf D s ϖ μ) x = adicSum₂ (Ideal.span {ϖ}) (fun y => H (D := D) (ϖ := ϖ) x y * μ y) := by
  have hF := isNull_transitionMatrix_mul_restriction_mul (D := D) (𝔞 := 𝔞) hK x μ
  have e1 : ∀ j, Tm D s A x j * ιf D s ϖ μ j =
      adicSum₂ (Ideal.span {ϖ}) fun y => Tm D s A x j * (Res D s A j y * μ y) := fun j =>
    (nsum_mul_left_of_isNull (res_isNull hK j μ) _).symm
  rw [ψf, funext e1, adicSum_adicSum_eq_prod hF, ← adicSum_adicSum_swap_eq_prod hF]
  congr 1
  funext y
  rw [H, ← adicSum_mul_right (isNull_transitionMatrix_mul 𝔞 x _)]
  congr 1
  funext j
  ring

include hK 𝔞 in
theorem H_null (x : CosetMonomialIndex LB s Finset.univ × Unit) : IsNull (Ideal.span {ϖ}) (H (D := D) (ϖ := ϖ) x) := fun k =>
  (hK.lev (monomialWeightedDegree₂ LB s Finset.univ x.1)).subset fun y hy => by
    by_contra hn
    apply hy
    refine nsum_mem_pow (isNull_transitionMatrix_mul 𝔞 x _) fun j => ?_
    by_cases h1 : Tm D s A x j = 0
    · rw [h1, zero_mul]; exact zero_mem _
    · by_cases h3 : Res D s A j y = 0
      · rw [h3, mul_zero]; exact zero_mem _
      · exact absurd ((res_deg j y h3).trans (T_deg x j h1)) hn

theorem tDl : ((⟨LB.t0, LB.t0_mem⟩ ^ s : LB.IwahoriTorusMonoid) : LB.IntegralMatrix₂) = DiagonalPow LB.ϖp (scaledReverseExponent LB.m s) := by
  rw [SubmonoidClass.coe_pow, TorusConjugationUnits.t0_pow]

include h hW in
theorem W_t (q : Pt LB s Finset.univ) : W (DiagonalPow LB.ϖp (scaledReverseExponent LB.m s)) q () () = 1 := by
  have := hW _ t_mem q (fun _ _ => 1) (fun _ i => scaledReverseExponent LB.m s i) fun e i => by
    rw [(ptAct_t (D := D) h q).2 e, DiagonalPow, diagonal_apply_eq]; simp
  rw [this]; simp

include h hc hϖ₀ hϖ hW hK hR 𝔞 in
theorem H_eq (x : CosetMonomialIndex LB s Finset.univ × Unit) :
    H (D := D) (ϖ := ϖ) x = K (⟨LB.t0, LB.t0_mem⟩ ^ s) x := by
  have hϖ' : algebraMap O' A (D.oe ϖ₀) = ϖ := by rw [hc, hϖ₀]
  have h1 := H_null (D := D) (𝔞 := 𝔞) hK x
  have h2 := rowNull' hK (⟨LB.t0, LB.t0_mem⟩ ^ s) x
  have key : (fun y => H (D := D) (ϖ := ϖ) x y - K (⟨LB.t0, LB.t0_mem⟩ ^ s) x y) = 0 := by
    refine ids (D := D) hϖ hϖ' (h1.add (h2.mul_left (-1)) |>.mono fun k y hy => by
      simpa [sub_eq_add_neg] using hy) fun q => ?_
    have V1 : adicSum₂ (Ideal.span {ϖ}) (fun y => H (D := D) (ϖ := ϖ) x y * cosetMonomialValue LB s Finset.univ A y.1 q) =
        cosetMonomialValue LB s Finset.univ A x.1 (ptAct (DiagonalPow LB.ϖp (scaledReverseExponent LB.m s)) q) := by
      rw [← L4 (𝔞 := 𝔞) hK, ψf, (ptAct_t (D := D) h q).1]
      have hres : ∀ l, ιf D s ϖ (fun y => cosetMonomialValue LB s Finset.univ A y.1 q) l = monomialValue₄ (yh (rho D q)) l :=
        fun l => nsum_eq_of_isNull_of_isLimSum (res_isNull hK l _) (res_sum hc _ q l)
      rw [funext hres]
      exact nsum_eq_of_isNull_of_isLimSum (isNull_transitionMatrix_mul 𝔞 x _) (T_sum hc _ (rho D q) x)
    have V2 := isLimSum_kernel_mul_cosetMonomial_eval hR (⟨LB.t0, LB.t0_mem⟩ ^ s) q x
    rw [tDl, W_t h hW q, one_mul] at V2
    have s1 := isLimSum_nsum (IsNull.mul_right' h1 fun y => cosetMonomialValue LB s Finset.univ A y.1 q)
    have := s1.add (V2.mul_left (-1))
    rw [V1, neg_one_mul, add_neg_cancel] at this
    exact isLimSum_ext this fun y => by simp only [Pi.add_apply]; ring
  funext y
  exact sub_eq_zero.1 (congrFun key y)

end
end PhiModuleTheory.D.RadiusCompositeKernel
end
end
section

noncomputable section
namespace PhiModuleTheory.D.RadiusTransferKernel
open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.D.NullSectionSums PhiModuleTheory.D.TorusPointAction PhiModuleTheory.D.LowerFactorDecomposition PhiModuleTheory.D.CosetPointPairing PhiModuleTheory.D.RadiusWeightedDegree
  PhiModuleTheory.D.RadiusWeightBound PhiModuleTheory.D.IdentityTheoremByRadius PhiModuleTheory.D.BasePointEvaluation PhiModuleTheory.D.NullProductSums PhiModuleTheory.D.RadiusChangeMaps PhiModuleTheory.D.RadiusKernelRows IsLocalRing

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} [IsLocalRing O'] {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} {D : LocalDataDictionary O' LB LC} {s : ℕ}
  {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra O A] [Algebra O' A] {ϖ₀ : O} {ϖ : A}
  [IsAdicComplete (Ideal.span {ϖ}) A]
  {C : ℕ} {𝔞 : Classicality.MonoidActionMatrices (PowerSeries O) (LC.IwahoriDominantMonoid LB.m) (LC.MonomialExponent LB.m) (PowerSeries.C ϖ₀) Classicality.LocalDataAtPrime.deg C}
  {K : LB.IwahoriTorusMonoid → CosetMonomialIndex LB s Finset.univ × Unit → CosetMonomialIndex LB s Finset.univ × Unit → A}
  (hϖ₀ : algebraMap O A ϖ₀ = ϖ)
  (hK : Ker A LB.IwahoriTorusMonoid ϖ (maximalIdeal A) A (CosetMonomialIndex LB s Finset.univ × Unit) (fun jb => monomialWeightedDegree₂ LB s Finset.univ jb.1) K)

variable (D s ϖ 𝔞) in
def B (δ : LC.IwahoriDominantMonoid LB.m) (y : CosetMonomialIndex LB s Finset.univ × Unit) (k : LC.MonomialExponent LB.m) : A :=
  adicSum₂ (Ideal.span {ϖ}) fun j => Tm D s A y j * a0 𝔞 δ j k

variable (D ϖ 𝔞 K) in
def Ψ (δ₁ : LB.IwahoriTorusMonoid) (δ : LC.IwahoriDominantMonoid LB.m) (x : CosetMonomialIndex LB s Finset.univ × Unit) (k : LC.MonomialExponent LB.m) : A :=
  adicSum₂ (Ideal.span {ϖ}) fun y => K δ₁ x y * B D s ϖ 𝔞 δ y k

include hϖ₀ in
theorem B_mem (δ : LC.IwahoriDominantMonoid LB.m) (y : CosetMonomialIndex LB s Finset.univ × Unit) (k : LC.MonomialExponent LB.m) (r : ℕ)
    (hk : ¬ Classicality.LocalDataAtPrime.deg k ≤ monomialWeightedDegree₂ LB s Finset.univ y.1 + C * r) : B D s ϖ 𝔞 δ y k ∈ Ideal.span {ϖ} ^ r :=
  nsum_mem_pow (isNull_transitionMatrix_mul 𝔞 y _) fun j => by
    by_cases h1 : Tm D s A y j = 0
    · rw [h1, zero_mul]; exact zero_mem _
    · exact Ideal.mul_mem_left _ _ (a0_mem hϖ₀ δ j k r fun h2 => hk (h2.trans (by
        have := T_deg y j h1; omega)))

include hϖ₀ in
theorem apply_nsum_kernel_mul_eq (δ : LC.IwahoriDominantMonoid LB.m) (y : CosetMonomialIndex LB s Finset.univ × Unit) (v : LC.MonomialExponent LB.m → A) :
    ψf D s ϖ (fun j => adicSum₂ (Ideal.span {ϖ}) fun k => a0 𝔞 δ j k * v k) y =
      adicSum₂ (Ideal.span {ϖ}) (fun k => B D s ϖ 𝔞 δ y k * v k) := by
  have hF : IsNull (Ideal.span {ϖ}) (fun z : LC.MonomialExponent LB.m × LC.MonomialExponent LB.m => Tm D s A y z.1 * (a0 𝔞 δ z.1 z.2 * v z.2)) :=
    isNull_prod_of fun r => ⟨{j | Tm D s A y j ≠ 0}, {k | Classicality.LocalDataAtPrime.deg k ≤ monomialWeightedDegree₂ LB s Finset.univ y.1 + C * r},
      finite_support_transitionMatrix 𝔞 y, 𝔞.fin _, fun j k hjk => by
        have h1 : Tm D s A y j ≠ 0 := fun h0 => hjk (by rw [h0, zero_mul]; exact zero_mem _)
        refine ⟨h1, ?_⟩
        by_contra h2
        exact hjk (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (a0_mem hϖ₀ δ j k r fun h3 => h2 (h3.trans (by
          have := T_deg y j h1; omega)))))⟩
  have e1 : ∀ j, Tm D s A y j * adicSum₂ (Ideal.span {ϖ}) (fun k => a0 𝔞 δ j k * v k) =
      adicSum₂ (Ideal.span {ϖ}) fun k => Tm D s A y j * (a0 𝔞 δ j k * v k) := fun j =>
    (nsum_mul_left_of_isNull (a0_null hϖ₀ δ j v) _).symm
  rw [ψf, funext e1, adicSum_adicSum_eq_prod hF, ← adicSum_adicSum_swap_eq_prod hF]
  congr 1
  funext k
  rw [B, ← adicSum_mul_right (isNull_transitionMatrix_mul 𝔞 y _)]
  congr 1
  funext j
  ring

include hϖ₀ hK in
theorem nsum_mul_nsum_eq_nsum_composite (δ₁ : LB.IwahoriTorusMonoid) (δ : LC.IwahoriDominantMonoid LB.m) (x : CosetMonomialIndex LB s Finset.univ × Unit) (v : LC.MonomialExponent LB.m → A) :
    adicSum₂ (Ideal.span {ϖ}) (fun y => K δ₁ x y * adicSum₂ (Ideal.span {ϖ}) fun k => B D s ϖ 𝔞 δ y k * v k) =
      adicSum₂ (Ideal.span {ϖ}) (fun k => Ψ D ϖ 𝔞 K δ₁ δ x k * v k) := by
  have hF : IsNull (Ideal.span {ϖ}) (fun z : (CosetMonomialIndex LB s Finset.univ × Unit) × LC.MonomialExponent LB.m =>
      K δ₁ x z.1 * (B D s ϖ 𝔞 δ z.1 z.2 * v z.2)) :=
    isNull_prod_of fun r => ⟨{y | monomialWeightedDegree₂ LB s Finset.univ y.1 ≤ monomialWeightedDegree₂ LB s Finset.univ x.1 + r},
      {k | Classicality.LocalDataAtPrime.deg k ≤ monomialWeightedDegree₂ LB s Finset.univ x.1 + r + C * r}, hK.lev _, 𝔞.fin _, fun y k hyk => by
        have h1 : monomialWeightedDegree₂ LB s Finset.univ y.1 ≤ monomialWeightedDegree₂ LB s Finset.univ x.1 + r := by
          by_contra h2
          exact hyk (Ideal.mul_mem_right _ _ (K_mem hK δ₁ x y r (by omega)))
        refine ⟨h1, ?_⟩
        by_contra h2
        exact hyk (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (B_mem hϖ₀ δ y k r fun h3 => h2 (by
          simp only [Set.mem_setOf_eq]; omega))))⟩
  have hB : ∀ y, IsNull (Ideal.span {ϖ}) (fun k => B D s ϖ 𝔞 δ y k * v k) := fun y r =>
    (𝔞.fin (monomialWeightedDegree₂ LB s Finset.univ y.1 + C * r)).subset fun k hk => by
      by_contra h2
      exact hk (Ideal.mul_mem_right _ _ (B_mem hϖ₀ δ y k r h2))
  have e1 : ∀ y, K δ₁ x y * adicSum₂ (Ideal.span {ϖ}) (fun k => B D s ϖ 𝔞 δ y k * v k) =
      adicSum₂ (Ideal.span {ϖ}) fun k => K δ₁ x y * (B D s ϖ 𝔞 δ y k * v k) := fun y =>
    (nsum_mul_left_of_isNull (hB y) _).symm
  rw [funext e1, adicSum_adicSum_eq_prod hF, ← adicSum_adicSum_swap_eq_prod hF]
  congr 1
  funext k
  rw [Ψ, ← adicSum_mul_right (IsNull.mul_right' (rowNull' hK δ₁ x) _)]
  congr 1
  funext y
  ring

include hϖ₀ hK in
theorem Ψ_null (δ₁ : LB.IwahoriTorusMonoid) (δ : LC.IwahoriDominantMonoid LB.m) (x : CosetMonomialIndex LB s Finset.univ × Unit) :
    IsNull (Ideal.span {ϖ}) (Ψ D ϖ 𝔞 K δ₁ δ x) := fun r =>
  (𝔞.fin (monomialWeightedDegree₂ LB s Finset.univ x.1 + r + C * r)).subset fun k hk => by
    by_contra h2
    apply hk
    refine nsum_mem_pow (IsNull.mul_right' (rowNull' hK δ₁ x) _) fun y => ?_
    by_cases h1 : monomialWeightedDegree₂ LB s Finset.univ y.1 ≤ monomialWeightedDegree₂ LB s Finset.univ x.1 + r
    · exact Ideal.mul_mem_left _ _ (B_mem hϖ₀ δ y k r fun h3 => h2 (by simp only [Set.mem_setOf_eq]; omega))
    · exact Ideal.mul_mem_right _ _ (K_mem hK δ₁ x y r (by omega))

end
end PhiModuleTheory.D.RadiusTransferKernel
end
end
section

noncomputable section
namespace PhiModuleTheory.D.RadiusTransferValue
open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.D.NullSectionSums PhiModuleTheory.D.TorusPointAction PhiModuleTheory.D.LowerFactorDecomposition PhiModuleTheory.D.CosetPointPairing PhiModuleTheory.D.RadiusWeightedDegree
  PhiModuleTheory.D.RadiusWeightBound PhiModuleTheory.D.IdentityTheoremByRadius PhiModuleTheory.D.BasePointEvaluation PhiModuleTheory.D.NullProductSums PhiModuleTheory.D.RadiusChangeMaps PhiModuleTheory.D.RadiusKernelRows PhiModuleTheory.D.RadiusTransferKernel IsLocalRing

theorem uP_mul {O : Type} {N : ℕ} [CommRing O] {Em : Type} [Fintype Em] (β : Em → Fin N → ℤ) (u v : Em → Fin N → Oˣ) :
    (∏ e, ∏ i, u e i ^ β e i) * (∏ e, ∏ i, v e i ^ β e i) = ∏ e, ∏ i, (u e i * v e i) ^ β e i := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_zpow _ _ _).symm

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} [IsLocalRing O'] {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} {D : LocalDataDictionary O' LB LC} {s : ℕ}
  {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] [Algebra O A] [Algebra O' A] {ϖ₀ : O} {ϖ : A}
  [IsAdicComplete (Ideal.span {ϖ}) A]
  {β η : LC.Emb → Fin LB.m → ℤ} {C : ℕ}
  {𝔞 : Classicality.MonoidActionMatrices (PowerSeries O) (LC.IwahoriDominantMonoid LB.m) (LC.MonomialExponent LB.m) (PowerSeries.C ϖ₀) Classicality.LocalDataAtPrime.deg C}
  {W : LB.IntegralMatrix₂ → Pt LB s Finset.univ → Matrix Unit Unit A}
  {K : LB.IwahoriTorusMonoid → CosetMonomialIndex LB s Finset.univ × Unit → CosetMonomialIndex LB s Finset.univ × Unit → A}
  (h : Hyp LB s) (hc : ∀ x, algebraMap O' A (D.oe x) = algebraMap O A x) (hϖ₀ : algebraMap O A ϖ₀ = ϖ)
  (hϖ : ϖ ≠ 0) (hW : WeightsArePowersOfUnitParts D s A β W) (hP : Classicality.LocalDataAtPrime.Pts β η 𝔞)
  (hK : Ker A LB.IwahoriTorusMonoid ϖ (maximalIdeal A) A (CosetMonomialIndex LB s Finset.univ × Unit) (fun jb => monomialWeightedDegree₂ LB s Finset.univ jb.1) K)
  (hR : ∀ γ : LB.IwahoriTorusMonoid, Repr (algebraMap A A ϖ) (cosetMonomialValue LB s Finset.univ A) (ptAct γ.1) (W γ.1) (K γ))

include h hc hϖ₀ hW hP hK hR in
theorem Ψ_val (δ₁ δ₂ : LB.IwahoriTorusMonoid) (x : CosetMonomialIndex LB s Finset.univ × Unit) (y₀ : LC.Var LB.m → O) :
    ∃ y₂ z₁ u₁ u₂, Classicality.LocalDataAtPrime.Dec (D.φ δ₂ : LC.G LB.m) y₀ y₂ u₂ ∧
      Classicality.LocalDataAtPrime.Dec (D.φ δ₁ : LC.G LB.m) (rho D (sig D s y₂)) z₁ u₁ ∧
      adicSum₂ (Ideal.span {ϖ}) (fun k => Ψ D ϖ 𝔞 K δ₁ (D.φ δ₂) x k * monomialValue₄ (yh y₀) k) =
        algebraMap O A ((uP β u₁ * uP β u₂ : Oˣ) : O) * cosetMonomialValue LB s Finset.univ A x.1 (ptAct δ₁.1 (sig D s y₂)) := by
  obtain ⟨y₂, u₂, hd2, hv2⟩ := isLimSum_kernel_mul_monomial_eval hϖ₀ hP (D.φ δ₂) y₀
  obtain ⟨z₁, u₁, hd1, -⟩ := isLimSum_kernel_mul_monomial_eval hϖ₀ hP (D.φ δ₁) (rho D (sig D s y₂))
  refine ⟨y₂, z₁, u₁, u₂, hd2, hd1, ?_⟩
  have e2 : ∀ j, adicSum₂ (Ideal.span {ϖ}) (fun k => a0 𝔞 (D.φ δ₂) j k * monomialValue₄ (yh y₀) k) =
      algebraMap O A (uP β u₂ : O) * monomialValue₄ (yh y₂) j := fun j =>
    nsum_eq_of_isNull_of_isLimSum (I := Ideal.span {ϖ}) (a0_null hϖ₀ _ j _) (hv2 j)
  have e3 : ∀ y, ψf D s ϖ (fun j => algebraMap O A (uP β u₂ : O) * monomialValue₄ (yh y₂) j) y =
      algebraMap O A (uP β u₂ : O) * cosetMonomialValue LB s Finset.univ A y.1 (sig D s y₂) := fun y => by
    rw [ψf, ← nsum_eq_of_isNull_of_isLimSum (isNull_transitionMatrix_mul 𝔞 y _) (T_sum hc (Ideal.span {ϖ}) y₂ y), ← nsum_mul_left_of_isNull (isNull_transitionMatrix_mul 𝔞 y _)]
    congr 1; funext j; ring
  have e5 : ∀ y, adicSum₂ (Ideal.span {ϖ}) (fun k => B D s ϖ 𝔞 (D.φ δ₂) y k * monomialValue₄ (yh y₀) k) =
      ψf D s ϖ (fun j => adicSum₂ (Ideal.span {ϖ}) fun k => a0 𝔞 (D.φ δ₂) j k * monomialValue₄ (yh y₀) k) y :=
    fun y => (apply_nsum_kernel_mul_eq hϖ₀ _ y _).symm
  rw [← nsum_mul_nsum_eq_nsum_composite hϖ₀ hK]
  simp only [e5, e2, e3]
  have e4 : ∀ y, K δ₁ x y * (algebraMap O A (uP β u₂ : O) * cosetMonomialValue LB s Finset.univ A y.1 (sig D s y₂)) =
      algebraMap O A (uP β u₂ : O) * (K δ₁ x y * cosetMonomialValue LB s Finset.univ A y.1 (sig D s y₂)) := fun y => by ring
  rw [funext e4, nsum_mul_left_of_isNull (IsNull.mul_right' (rowNull' hK δ₁ x) _),
    nsum_eq_of_isNull_of_isLimSum (IsNull.mul_right' (rowNull' hK δ₁ x) _) (isLimSum_kernel_mul_cosetMonomial_eval hR δ₁ (sig D s y₂) x), W_dec h hW hc δ₁ _ z₁ u₁ hd1,
    Units.val_mul, map_mul]
  ring

include h hc hϖ₀ hϖ hW hP hK hR in
theorem Ψ_eq (δ₁ δ₂ δ₃ δ₄ : LB.IwahoriTorusMonoid)
    (ht : δ₁ * (⟨LB.t0, LB.t0_mem⟩ ^ s : LB.IwahoriTorusMonoid) * δ₂ = δ₃ * (⟨LB.t0, LB.t0_mem⟩ ^ s : LB.IwahoriTorusMonoid) * δ₄)
    (x : CosetMonomialIndex LB s Finset.univ × Unit) :
    Ψ D ϖ 𝔞 K δ₁ (D.φ δ₂) x = Ψ D ϖ 𝔞 K δ₃ (D.φ δ₄) x := by
  have h1 := Ψ_null (D := D) (𝔞 := 𝔞) hϖ₀ hK δ₁ (D.φ δ₂) x
  have h3 := Ψ_null (D := D) (𝔞 := 𝔞) hϖ₀ hK δ₃ (D.φ δ₄) x
  have key : (fun k => Ψ D ϖ 𝔞 K δ₁ (D.φ δ₂) x k - Ψ D ϖ 𝔞 K δ₃ (D.φ δ₄) x k) = 0 := by
    refine id0 (LB := LB) hϖ hϖ₀ (h1.add (h3.mul_left (-1)) |>.mono fun k y hy => by
      simpa [sub_eq_add_neg] using hy) fun y₀ => ?_
    obtain ⟨y₂, z₁, u₁, u₂, hd2, hd1, V1⟩ := Ψ_val h hc hϖ₀ hW hP hK hR δ₁ δ₂ x y₀
    obtain ⟨y₄, z₃, u₃, u₄, hd4, hd3, V3⟩ := Ψ_val h hc hϖ₀ hW hP hK hR δ₃ δ₄ x y₀
    obtain ⟨hpt, hu⟩ := CosetPointPairing.pair_pt h δ₁ δ₂ δ₃ δ₄ ht y₀ y₂ y₄ z₁ z₃ u₁ u₂ u₃ u₄ hd2 hd4 hd1 hd3
    have hU : uP β u₁ * uP β u₂ = uP β u₃ * uP β u₄ := by
      rw [uP, uP, uP, uP, uP_mul, uP_mul]
      exact Finset.prod_congr rfl fun e _ => Finset.prod_congr rfl fun i _ => by rw [hu e i]
    have s1 := isLimSum_nsum (IsNull.mul_right' h1 fun k => monomialValue₄ (yh y₀) k)
    have s3 := (isLimSum_nsum (IsNull.mul_right' h3 fun k => monomialValue₄ (yh y₀) k)).mul_left (-1)
    have := s1.add s3
    rw [V1, V3, hU, hpt, neg_one_mul, add_neg_cancel] at this
    exact isLimSum_ext this fun k => by simp only [Pi.add_apply]; ring
  funext k
  exact sub_eq_zero.1 (congrFun key k)

end
end PhiModuleTheory.D.RadiusTransferValue
end
end
section

noncomputable section
namespace PhiModuleTheory.D.RadiusLinearMaps
open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.D.RadiusWeightedDegree PhiModuleTheory.D.RadiusWeightBound PhiModuleTheory.D.BasePointEvaluation PhiModuleTheory.D.RadiusChangeMaps IsLocalRing

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
  {O' : Subring E} {LB : LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime p O E} {D : LocalDataDictionary O' LB LC} {s : ℕ}
  {A : Type} [CommRing A] [IsLocalRing A] [Algebra O A] [Algebra O' A] {ϖ₀ : O} {ϖ : A}
  [IsAdicComplete (Ideal.span {ϖ}) A] {C : ℕ}
  {K : LB.IwahoriTorusMonoid → CosetMonomialIndex LB s Finset.univ × Unit → CosetMonomialIndex LB s Finset.univ × Unit → A}

variable (D) in
def Lι (hK : Ker A LB.IwahoriTorusMonoid ϖ (maximalIdeal A) A (CosetMonomialIndex LB s Finset.univ × Unit) (fun jb => monomialWeightedDegree₂ LB s Finset.univ jb.1) K) :
    (CosetMonomialIndex LB s Finset.univ × Unit → A) →ₗ[A] (↥(Set.univ : Set (LC.MonomialExponent LB.m)) → A) where
  toFun μ j := ιf D s ϖ μ j.1
  map_add' μ μ' := funext fun j => by
    have := nsum_add_of_isNull (res_isNull (D := D) hK j.1 μ) (res_isNull (D := D) hK j.1 μ')
    simp only [ιf, Pi.add_apply, mul_add]
    exact this
  map_smul' r μ := funext fun j => by
    simp only [ιf, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← nsum_mul_left_of_isNull (res_isNull (D := D) hK _ _)]
    congr 1; funext x; ring

variable (D s ϖ) in
def Lψ (𝔞 : Classicality.MonoidActionMatrices (PowerSeries O) (LC.IwahoriDominantMonoid LB.m) (LC.MonomialExponent LB.m) (PowerSeries.C ϖ₀) Classicality.LocalDataAtPrime.deg C) :
    (↥(Set.univ : Set (LC.MonomialExponent LB.m)) → A) →ₗ[A] (CosetMonomialIndex LB s Finset.univ × Unit → A) where
  toFun u x := ψf D s ϖ (fun j => u (emU j)) x
  map_add' u u' := funext fun x => by
    have := nsum_add_of_isNull (isNull_transitionMatrix_mul (D := D) (ϖ := ϖ) 𝔞 x fun j => u (emU j)) (isNull_transitionMatrix_mul (D := D) (ϖ := ϖ) 𝔞 x fun j => u' (emU j))
    simp only [ψf, Pi.add_apply, mul_add]
    exact this
  map_smul' r u := funext fun x => by
    simp only [ψf, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← nsum_mul_left_of_isNull (isNull_transitionMatrix_mul (D := D) 𝔞 _ _)]
    congr 1; funext j; ring

theorem ι_mem (hK : Ker A LB.IwahoriTorusMonoid ϖ (maximalIdeal A) A (CosetMonomialIndex LB s Finset.univ × Unit) (fun jb => monomialWeightedDegree₂ LB s Finset.univ jb.1) K)
    (hϖm : ϖ ∈ maximalIdeal A) (i : ℕ) (μ : CosetMonomialIndex LB s Finset.univ × Unit → A)
    (hμ : ∀ x, μ x ∈ Ideal.span {ϖ ^ (i - monomialWeightedDegree₂ LB s Finset.univ x.1)} ⊔ (maximalIdeal A ^ i).map (algebraMap A A))
    (j : LC.MonomialExponent LB.m) : ιf D s ϖ μ j ∈ maximalIdeal A ^ (i - Classicality.LocalDataAtPrime.deg j) := by
  classical
  set S := (res_null (D := D) hK j).toFinset
  rw [ιf, nsum_eq_sum_of_support_subset S fun x hx => by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hx; rw [hx, zero_mul]]
  refine Ideal.sum_mem _ fun x hx => Ideal.mul_mem_left _ _ ?_
  have hd : monomialWeightedDegree₂ LB s Finset.univ x.1 ≤ Classicality.LocalDataAtPrime.deg j := res_deg j x (by simpa [S] using hx)
  have h1 : Ideal.span {ϖ ^ (i - monomialWeightedDegree₂ LB s Finset.univ x.1)} ≤ maximalIdeal A ^ (i - Classicality.LocalDataAtPrime.deg j) := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow hϖm _)
  have h2 : (maximalIdeal A ^ i).map (algebraMap A A) ≤ maximalIdeal A ^ (i - Classicality.LocalDataAtPrime.deg j) := by
    rw [Algebra.algebraMap_self, Ideal.map_id]
    exact Ideal.pow_le_pow_right (by omega)
  exact sup_le h1 h2 (hμ x)

theorem ψ_mem (𝔞 : Classicality.MonoidActionMatrices (PowerSeries O) (LC.IwahoriDominantMonoid LB.m) (LC.MonomialExponent LB.m) (PowerSeries.C ϖ₀) Classicality.LocalDataAtPrime.deg C)
    (i : ℕ) (v : LC.MonomialExponent LB.m → A) (hv : ∀ j, v j ∈ maximalIdeal A ^ (((C + 1) * i - Classicality.LocalDataAtPrime.deg j) / C))
    (x : CosetMonomialIndex LB s Finset.univ × Unit) :
    ψf D s ϖ v x ∈ Ideal.span {ϖ ^ (i - monomialWeightedDegree₂ LB s Finset.univ x.1)} ⊔ (maximalIdeal A ^ i).map (algebraMap A A) := by
  classical
  by_cases hi : i ≤ monomialWeightedDegree₂ LB s Finset.univ x.1
  · refine Ideal.mem_sup_left ?_
    rw [Nat.sub_eq_zero_of_le hi, pow_zero, Ideal.span_singleton_one]
    exact Submodule.mem_top
  refine Ideal.mem_sup_right ?_
  rw [Algebra.algebraMap_self, Ideal.map_id]
  set S := (finite_support_transitionMatrix (D := D) (A := A) 𝔞 x).toFinset
  rw [ψf, nsum_eq_sum_of_support_subset S fun j hj => by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hj; rw [hj, zero_mul]]
  refine Ideal.sum_mem _ fun j hj => Ideal.mul_mem_left _ _ ?_
  have hd := T_deg x j (by simpa [S] using hj)
  refine Ideal.pow_le_pow_right ?_ (hv j)
  have hC := 𝔞.pos
  rw [Nat.le_div_iff_mul_le hC]
  have : (C + 1) * i - Classicality.LocalDataAtPrime.deg j ≥ C * i := by
    have : Classicality.LocalDataAtPrime.deg j ≤ i := by omega
    rw [Nat.add_mul, one_mul]; omega
  linarith [Nat.mul_comm i C]

end
end PhiModuleTheory.D.RadiusLinearMaps
end
end
section

noncomputable section
namespace PhiModuleTheory.D
open Matrix ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.CosetPointPairing PhiModuleTheory.D.BasePointEvaluation PhiModuleTheory.D.RadiusChangeMaps PhiModuleTheory.D.RadiusKernelRows PhiModuleTheory.D.RadiusCompositeKernel PhiModuleTheory.D.RadiusTransferKernel IsLocalRing

theorem radDOf : RadDOf := by
  intro p _ O E _ _ _ _ O' _ LB LC D s A _ _ _ _ _ ϖ₀ ϖ β η C 𝔞 W K M ε M₀ h hc hϖ₀ hdiv hϖm hϖ hcpl hW hP hK hR
    hε hM₀
  have := hcpl
  obtain ⟨e₀, hfil₀, hact₀⟩ := hM₀
  let ιL : M.X →ₗ[A] M₀.X := e₀.symm.toLinearMap ∘ₗ RadiusLinearMaps.Lι D hK ∘ₗ ε.toLinearMap
  let ψL : M₀.X →ₗ[A] M.X := ε.symm.toLinearMap ∘ₗ RadiusLinearMaps.Lψ D s ϖ 𝔞 ∘ₗ e₀.toLinearMap
  have hιe : ∀ v j, e₀ (ιL v) j = ιf D s ϖ (ε v) j.1 := fun v j => by
    simp only [ιL, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]; rfl
  have hψe : ∀ v x, ε (ψL v) x = ψf D s ϖ (fun j => e₀ v (BasePointEvaluation.emU j)) x := fun v x => by
    simp only [ψL, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]; rfl
  have hact : ∀ δ v x, ε (M.act δ v) x = adicSum₂ (Ideal.span {ϖ}) (fun y => K δ x y * ε v y) :=
    fun δ v x => hε.act δ v x
  have hact0 : ∀ (δ : LC.IwahoriDominantMonoid LB.m) v j, e₀ (M₀.act δ v) (BasePointEvaluation.emU j) =
      adicSum₂ (Ideal.span {ϖ}) (fun l => a0 𝔞 δ j l * e₀ v (BasePointEvaluation.emU l)) := fun δ v j =>
    (nsum_eq_of_isNull_of_isLimSum (a0_null hϖ₀ δ j _) (isLimSum_kernel_mul_act hϖ₀ e₀ hact₀ δ v j)).symm
  refine ⟨⟨ιL, fun δ v => ?_, fun i => ⟨i, fun v hv => ?_⟩⟩, ψL, fun i => ⟨(C + 1) * i, fun v hv => ?_⟩,
    fun v => ?_, fun δ₁ δ₂ δ₃ δ₄ ht v => ?_⟩
  ·
    show ιL (M.act δ v) = M₀.act (D.φ δ) (ιL v)
    refine e₀.injective (funext fun j => ?_)
    obtain ⟨j, hj⟩ := j
    change e₀ (ιL (M.act δ v)) (BasePointEvaluation.emU j) = e₀ (M₀.act (D.φ δ) (ιL v)) (BasePointEvaluation.emU j)
    rw [hιe, hact0]
    have e1 : (ε (M.act δ v)) = fun x => adicSum₂ (Ideal.span {ϖ}) (fun y => K δ x y * ε v y) := funext (hact δ v)
    have e2 : (fun l => a0 𝔞 (D.φ δ) j l * e₀ (ιL v) (BasePointEvaluation.emU l)) =
        fun l => a0 𝔞 (D.φ δ) j l * ιf D s ϖ (ε v) l := funext fun l => by rw [hιe]; rfl
    rw [e1, e2, L2 hK, L1 hK hϖ₀, RadiusNullFamilies.G_eq h hc hϖ₀ hϖ hW hP hK hR δ j]
    rfl
  ·
    refine (hfil₀ i _).2 fun j => ?_
    have := RadiusLinearMaps.ι_mem (D := D) hK hϖm i (ε v) (fun x => (hε.fil i v).1 hv x) j.1
    rw [← hιe] at this
    exact Ideal.pow_le_pow_right (Nat.div_le_self _ _) this
  ·
    refine (hε.fil i _).2 fun x => ?_
    convert RadiusLinearMaps.ψ_mem (D := D) (s := s) (ϖ := ϖ) 𝔞 i _ (fun j => (hfil₀ _ v).1 hv (BasePointEvaluation.emU j)) x using 1
    all_goals first | rfl | exact hψe v x
  ·
    refine ε.injective (funext fun x => (hψe _ x).trans ?_)
    rw [hact]
    show ψf D s ϖ (fun j => e₀ (ιL v) (BasePointEvaluation.emU j)) x = _
    have e1 : (fun j => e₀ (ιL v) (BasePointEvaluation.emU j)) = ιf D s ϖ (ε v) := funext fun j => hιe v _
    rw [e1, L4 (𝔞 := 𝔞) hK, H_eq (𝔞 := 𝔞) h hc hϖ₀ hϖ hW hK hR x]
  ·
    refine ε.injective (funext fun x => ?_)
    rw [hact, hact]
    have e1 : ∀ (δ : LB.IwahoriTorusMonoid) y, ε (ψL (M₀.act (D.φ δ) v)) y =
        adicSum₂ (Ideal.span {ϖ}) (fun k => B D s ϖ 𝔞 (D.φ δ) y k * e₀ v (BasePointEvaluation.emU k)) := fun δ y => by
      refine (hψe _ y).trans ?_
      rw [← apply_nsum_kernel_mul_eq hϖ₀]
      congr 1
      funext j
      exact hact0 (D.φ δ) v j
    change adicSum₂ (Ideal.span {ϖ}) (fun y => K δ₁ x y * ε (ψL (M₀.act (D.φ δ₂) v)) y) =
      adicSum₂ (Ideal.span {ϖ}) (fun y => K δ₃ x y * ε (ψL (M₀.act (D.φ δ₄) v)) y)
    simp only [e1]
    rw [nsum_mul_nsum_eq_nsum_composite hϖ₀ hK, nsum_mul_nsum_eq_nsum_composite hϖ₀ hK, RadiusTransferValue.Ψ_eq h hc hϖ₀ hϖ hW hP hK hR δ₁ δ₂ δ₃ δ₄ ht x]

end PhiModuleTheory.D
end
end
