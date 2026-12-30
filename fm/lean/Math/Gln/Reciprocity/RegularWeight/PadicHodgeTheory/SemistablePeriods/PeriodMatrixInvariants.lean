import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.IntegralFrobeniusEigenvalues
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TiltNorm
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Freeness
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.IdempotentInvariants
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Points
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilGroupDegrees
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.PeriodRingTensorProducts
section

open scoped Matrix Nat
open PadicHodge BreuilKisin

namespace SemistableCompatibility
noncomputable section
namespace NilpotentMatrixExponential
variable {R : Type} [CommRing R] {n : ℕ}

theorem nexp_eq_sum_range (M : Matrix (Fin n) (Fin n) R) (k : ℕ) (h : M ^ k = 0) :
    nilpotentExp M = ∑ i ∈ Finset.range k, Ring.inverse ((i ! : ℕ) : R) • M ^ i := by
  have h0 : nilpotencyClass M ≤ k := csInf_le' h
  rw [nilpotentExp, ← Finset.sum_range_add_sum_Ico _ h0, Finset.sum_eq_zero (s := Finset.Ico _ _), add_zero]
  intro i hi
  rw [pow_eq_zero_of_le (Finset.mem_Ico.1 hi).1 (pow_nilpotencyClass ⟨k, h⟩), smul_zero]

theorem nexp_zero_eq_one : nilpotentExp (0 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [nexp_eq_sum_range _ 1 (by simp)]
  simp

theorem nat_unit (h : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) (m : ℕ) (hm : m ≠ 0) : IsUnit (m : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have := h (k + 1)
  rw [Nat.factorial_succ, Nat.cast_mul] at this
  exact isUnit_of_mul_isUnit_left this

def qHom (h : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) : ℚ →+* R :=
  IsLocalization.lift (M := nonZeroDivisors ℤ) (g := Int.castRingHom R) fun y => by
    obtain ⟨y, hy⟩ := y
    have h0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
    obtain ⟨m, e | e⟩ := y.eq_nat_or_neg
    · subst e; simpa using nat_unit h m (by simpa using h0)
    · subst e; simpa using nat_unit h m (by simpa using h0)

theorem qHom_inv (h : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) (i : ℕ) :
    qHom h ((i ! : ℚ)⁻¹) = Ring.inverse ((i ! : ℕ) : R) := by
  obtain ⟨u, hu⟩ := h i
  have h1 : qHom h ((i ! : ℚ)⁻¹) * (u : R) = 1 := by
    rw [hu, ← map_natCast (qHom h), ← map_mul, inv_mul_cancel₀ (by exact_mod_cast i.factorial_ne_zero), map_one]
  rw [← hu, Ring.inverse_unit]
  calc qHom h ((i ! : ℚ)⁻¹) = qHom h ((i ! : ℚ)⁻¹) * ((u : R) * ((u⁻¹ : Rˣ) : R)) := by
        rw [Units.mul_inv, mul_one]
    _ = ((u⁻¹ : Rˣ) : R) := by rw [← mul_assoc, h1, one_mul]

theorem nexp_add_of_commute (M M' : Matrix (Fin n) (Fin n) R) (h : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R))
    (hM : IsNilpotent M) (hM' : IsNilpotent M') (hc : Commute M M') :
    nilpotentExp (M + M') = nilpotentExp M * nilpotentExp M' := by
  let _ : Algebra ℚ R := (qHom h).toAlgebra
  have key : ∀ X : Matrix (Fin n) (Fin n) R, IsNilpotent X → nilpotentExp X = IsNilpotent.exp X := fun X hX => by
    refine Finset.sum_congr rfl fun i _ => ?_
    ext a b
    simp only [Matrix.smul_apply, smul_eq_mul, Algebra.smul_def]
    rw [show algebraMap ℚ R = qHom h from rfl, qHom_inv]
  rw [key _ (hc.isNilpotent_add hM hM'), key _ hM, key _ hM', IsNilpotent.exp_add_of_commute hc hM hM']

theorem map_inv {R' : Type} [CommRing R'] (f : R →+* R') {a : R} (h : IsUnit a) :
    f (Ring.inverse a) = Ring.inverse (f a) := by
  obtain ⟨u, rfl⟩ := h
  rw [Ring.inverse_unit, show f u = (Units.map f.toMonoidHom u : R'ˣ) from rfl, Ring.inverse_unit]
  rfl

theorem nilpotentExp_map {R' : Type} [CommRing R'] (f : R →+* R') (M : Matrix (Fin n) (Fin n) R)
    (h : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) (hM : IsNilpotent M) : (nilpotentExp M).map f = nilpotentExp (M.map f) := by
  have e : ∀ i, (M.map f) ^ i = (M ^ i).map f := fun i => (map_pow f.mapMatrix M i).symm
  have h0 := pow_nilpotencyClass hM
  rw [nexp_eq_sum_range (M.map f) (nilpotencyClass M) (by rw [e, h0]; ext; simp), nilpotentExp]
  ext a b
  simp only [Matrix.map_apply, Matrix.sum_apply, map_sum, Matrix.smul_apply, smul_eq_mul, map_mul, e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_inv f (h i), map_natCast]

theorem nexp_mul_eq_mul_nexp_of_intertwine {d : ℕ} (M : Matrix (Fin n) (Fin n) R) (M' : Matrix (Fin d) (Fin d) R)
    (Y : Matrix (Fin n) (Fin d) R) (hM : IsNilpotent M) (hM' : IsNilpotent M') (h : M * Y = Y * M') :
    nilpotentExp M * Y = Y * nilpotentExp M' := by
  obtain ⟨k, hk⟩ := hM
  obtain ⟨l, hl⟩ := hM'
  have e : ∀ i : ℕ, M ^ i * Y = Y * M' ^ i := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h, Matrix.mul_assoc, ← pow_succ']
  rw [nexp_eq_sum_range M (k + l) (pow_eq_zero_of_le (by omega) hk), nexp_eq_sum_range M' (k + l) (pow_eq_zero_of_le (by omega) hl),
    Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_mul, e, Matrix.mul_smul]

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem fac_B (i : ℕ) : IsUnit ((i ! : ℕ) : BmaxPlusWithCoefficients p A) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨e, m, hm, hK⟩ := Nat.exists_eq_pow_mul_and_not_dvd i.factorial_ne_zero p hp.ne_one
  rw [hK, Nat.cast_mul, Nat.cast_pow]
  refine (PadicHodge.isUnit_p_bmaxPlusWithCoefficients.pow e).mul ?_
  have := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
      (hp.coprime_iff_not_dvd.2 hm))).map (W.zB p A)
  simpa using this

theorem fac_D (hA : Coef p A) (i : ℕ) : IsUnit ((i ! : ℕ) : BdRPlusWithCoefficients p A) := by
  simpa using (fac_B (p := p) (A := A) i).map (io hA)
end NilpotentMatrixExponential
end
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin

set_option linter.unusedSectionVars false
namespace SemistableCompatibility.PeriodRingCoefficientMap
noncomputable section
variable {p : ℕ} [Fact p.Prime]
abbrev zMap : ℤ_[p] →+* AmaxWithCoefficients p ℤ_[p] := (aM p ℤ_[p]).comp (aR p ℤ_[p])
abbrev coeffExtensionHom (T : Type) [CommRing T] [Algebra ℤ_[p] T] : AmaxWithCoefficients p ℤ_[p] →+* AmaxWithCoefficients p T := (mx (Algebra.ofId ℤ_[p] T)).M
abbrev coeffToAmax (T : Type) [CommRing T] [Algebra ℤ_[p] T] : T →+* AmaxWithCoefficients p T := (aM p T).comp (aR p T)

section
variable {T : Type} [CommRing T] [Algebra ℤ_[p] T]
theorem coeffToAmax_algebraMap (z : ℤ_[p]) : coeffToAmax (p := p) T (algebraMap ℤ_[p] T z) = coeffExtensionHom T (zMap z) := by
  simp only [coeffToAmax, coeffExtensionHom, zMap, RingHom.comp_apply, aM, Mor.M_alg, Mor.morphism_map_coeff]; rfl
theorem coeffToAmax_smul (z : ℤ_[p]) (y : T) : coeffToAmax (p := p) T (z • y) = coeffExtensionHom T (zMap z) * coeffToAmax T y := by
  rw [Algebra.smul_def, map_mul, coeffToAmax_algebraMap]
theorem coeffToAmax_mem_of_pow_dvd {k : ℕ} {a : T} (h : (p : T) ^ k ∣ a) : coeffToAmax (p := p) T a ∈ Ideal.span {(p : AmaxWithCoefficients p T) ^ k} := by
  obtain ⟨w, rfl⟩ := h
  rw [map_mul, map_pow, map_natCast]
  exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
end

section
variable {T A : Type} [CommRing T] [Algebra ℤ_[p] T] [CommRing A] [Algebra ℤ_[p] A] {d : ℕ}
  (e : Module.Basis (Fin d) ℤ_[p] T) (φ : T →ₗ[ℤ_[p]] A)
def ofBasisCoords (b : Fin d → AmaxWithCoefficients p ℤ_[p]) : AmaxWithCoefficients p T := ∑ i, coeffToAmax T (e i) * coeffExtensionHom T (b i)
def ofBasisCoordsVia (b : Fin d → AmaxWithCoefficients p ℤ_[p]) : AmaxWithCoefficients p A := ∑ i, coeffToAmax A (φ (e i)) * coeffExtensionHom A (b i)
theorem fwd_gen {ι : Type} [Fintype ι] (x : ι → T) (b : ι → AmaxWithCoefficients p ℤ_[p]) :
    ∑ s, coeffToAmax T (x s) * coeffExtensionHom T (b s) = ofBasisCoords e (fun i => ∑ s, zMap (e.repr (x s) i) * b s) := by
  simp only [ofBasisCoords, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_lhs => rw [← e.sum_repr (x s)]
  simp only [map_sum, coeffToAmax_smul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem ofBasisCoordsVia_sum {ι : Type} [Fintype ι] (x : ι → T) (b : ι → AmaxWithCoefficients p ℤ_[p]) :
    ofBasisCoordsVia e φ (fun i => ∑ s, zMap (e.repr (x s) i) * b s) = ∑ s, coeffToAmax A (φ (x s)) * coeffExtensionHom A (b s) := by
  simp only [ofBasisCoordsVia, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_rhs => rw [← e.sum_repr (x s)]
  simp only [map_sum, map_smul, coeffToAmax_smul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring
variable {e} (hS : BreuilKisin.T.FiniteFlatCoefficientCoordinates p T e)
include hS
def basisCoords (u : AmaxWithCoefficients p T) : Fin d → AmaxWithCoefficients p ℤ_[p] := (Equiv.ofBijective _ hS.M).symm u
theorem expand (u : AmaxWithCoefficients p T) : u = ∑ i, coeffToAmax T (e i) * coeffExtensionHom T (basisCoords hS u i) :=
  ((Equiv.ofBijective _ hS.M).apply_symm_apply u).symm
theorem eval_gen {ι : Type} [Fintype ι] (x : ι → T) (b : ι → AmaxWithCoefficients p ℤ_[p]) :
    ofBasisCoordsVia e φ (basisCoords hS (∑ s, coeffToAmax T (x s) * coeffExtensionHom T (b s))) = ∑ s, coeffToAmax A (φ (x s)) * coeffExtensionHom A (b s) := by
  rw [fwd_gen e, ← ofBasisCoordsVia_sum e φ]
  exact congrArg _ ((Equiv.ofBijective _ hS.M).symm_apply_apply _)
end

section
variable {T A : Type} [CommRing T] [Algebra ℤ_[p] T] [CommRing A] [Algebra ℤ_[p] A] {d : ℕ}
  {e : Module.Basis (Fin d) ℤ_[p] T} (φ : T →ₗ[ℤ_[p]] A) (hS : BreuilKisin.T.FiniteFlatCoefficientCoordinates p T e) (k : ℕ)
abbrev PPowIdeal (A : Type) [CommRing A] [Algebra ℤ_[p] A] : Ideal (AmaxWithCoefficients p A) := Ideal.span {(p : AmaxWithCoefficients p A) ^ k}
theorem one_eq : (1 : AmaxWithCoefficients p T) = ∑ _s : Fin 1, coeffToAmax T 1 * coeffExtensionHom T 1 := by simp
theorem add_eq (u v : AmaxWithCoefficients p T) : u + v = ∑ s : Fin d ⊕ Fin d, coeffToAmax T (Sum.elim e e s) *
    coeffExtensionHom T (Sum.elim (basisCoords hS u) (basisCoords hS v) s) := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  exact congrArg₂ (· + ·) (expand hS u) (expand hS v)
theorem mul_eq (u v : AmaxWithCoefficients p T) : u * v = ∑ q : Fin d × Fin d, coeffToAmax T (e q.1 * e q.2) *
    coeffExtensionHom T (basisCoords hS u q.1 * basisCoords hS v q.2) := by
  conv_lhs => rw [expand hS u, expand hS v]
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  simp only [map_mul]; ring
theorem ofBasisCoordsVia_mul (u v : AmaxWithCoefficients p T) : ofBasisCoordsVia e φ (basisCoords hS u) * ofBasisCoordsVia e φ (basisCoords hS v) =
    ∑ q : Fin d × Fin d, coeffToAmax A (φ (e q.1)) * coeffToAmax A (φ (e q.2)) * coeffExtensionHom A (basisCoords hS u q.1 * basisCoords hS v q.2) := by
  simp only [ofBasisCoordsVia]
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  simp only [map_mul]; ring
def inducedModPowHom (h1 : (p : A) ^ k ∣ φ 1 - 1) (h2 : ∀ x y, (p : A) ^ k ∣ φ (x * y) - φ x * φ y) :
    AmaxWithCoefficients p T →+* AmaxWithCoefficients p A ⧸ PPowIdeal k A :=
  RingHom.mk' ⟨⟨fun u => Ideal.Quotient.mk _ (ofBasisCoordsVia e φ (basisCoords hS u)), by
    show Ideal.Quotient.mk _ (ofBasisCoordsVia e φ (basisCoords hS 1)) = 1
    rw [one_eq, eval_gen, ← map_one (Ideal.Quotient.mk (PPowIdeal k A)), Ideal.Quotient.eq]
    have := coeffToAmax_mem_of_pow_dvd (p := p) h1
    rw [map_sub, map_one (coeffToAmax (p := p) A)] at this
    simpa using this⟩, fun u v => by
    simp only
    show Ideal.Quotient.mk _ (ofBasisCoordsVia e φ (basisCoords hS (u * v))) = Ideal.Quotient.mk _ (ofBasisCoordsVia e φ (basisCoords hS u)) * Ideal.Quotient.mk _ (ofBasisCoordsVia e φ (basisCoords hS v))
    rw [← map_mul, Ideal.Quotient.eq, ofBasisCoordsVia_mul, mul_eq hS u v, eval_gen, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun q _ => ?_
    have : coeffToAmax A (φ (e q.1 * e q.2)) * coeffExtensionHom A (basisCoords hS u q.1 * basisCoords hS v q.2) - coeffToAmax A (φ (e q.1)) *
        coeffToAmax A (φ (e q.2)) * coeffExtensionHom A (basisCoords hS u q.1 * basisCoords hS v q.2) = coeffToAmax A (φ (e q.1 * e q.2) -
          φ (e q.1) * φ (e q.2)) * coeffExtensionHom A (basisCoords hS u q.1 * basisCoords hS v q.2) := by
      simp only [map_sub, map_mul]; ring
    rw [this]
    exact Ideal.mul_mem_right _ _ (coeffToAmax_mem_of_pow_dvd (h2 _ _))⟩ fun u v => by
    show Ideal.Quotient.mk _ (ofBasisCoordsVia e φ (basisCoords hS (u + v))) = Ideal.Quotient.mk _ (ofBasisCoordsVia e φ (basisCoords hS u)) + Ideal.Quotient.mk _ (ofBasisCoordsVia e φ (basisCoords hS v))
    rw [← map_add, add_eq hS u v, eval_gen, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ofBasisCoordsVia]
variable (h1 : (p : A) ^ k ∣ φ 1 - 1) (h2 : ∀ x y, (p : A) ^ k ∣ φ (x * y) - φ x * φ y)
include h1 h2
theorem inducedModPowHom_mul (x : T) (b : AmaxWithCoefficients p ℤ_[p]) : inducedModPowHom φ hS k h1 h2 (coeffToAmax T x * coeffExtensionHom T b) =
    Ideal.Quotient.mk _ (coeffToAmax A (φ x) * coeffExtensionHom A b) := by
  have : coeffToAmax T x * coeffExtensionHom T b = ∑ _s : Fin 1, coeffToAmax T x * coeffExtensionHom T b := by simp
  change Ideal.Quotient.mk _ (ofBasisCoordsVia e φ (basisCoords hS _)) = _
  rw [this, eval_gen]; simp
omit h2 in
theorem mk_one : Ideal.Quotient.mk (PPowIdeal (p := p) k A) (coeffToAmax A (φ 1)) = 1 := by
  rw [← map_one (Ideal.Quotient.mk (PPowIdeal (p := p) k A)), Ideal.Quotient.eq, ← map_one (coeffToAmax (p := p) A), ← map_sub]
  exact coeffToAmax_mem_of_pow_dvd h1
theorem inducedModPowHom_coeffExtensionHom (b : AmaxWithCoefficients p ℤ_[p]) : inducedModPowHom φ hS k h1 h2 (coeffExtensionHom T b) = Ideal.Quotient.mk _ (coeffExtensionHom A b) := by
  have := inducedModPowHom_mul φ hS k h1 h2 1 b
  rw [map_one, one_mul, map_mul, mk_one φ k h1, one_mul] at this
  exact this
theorem inducedModPowHom_coeffToAmax (x : T) : inducedModPowHom φ hS k h1 h2 (coeffToAmax T x) = Ideal.Quotient.mk _ (coeffToAmax A (φ x)) := by
  have := inducedModPowHom_mul φ hS k h1 h2 x 1
  rw [map_one, mul_one, map_one, mul_one] at this
  exact this
end
end
end SemistableCompatibility.PeriodRingCoefficientMap
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.LimitsOfData Polynomial SemistableCompatibility.PeriodRingCoefficientMap

set_option linter.unusedSectionVars false
namespace SemistableCompatibility.MatrixPowerMinors
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def powMinor {R : Type} [CommRing R] {n s : ℕ} (M : Matrix (Fin n) (Fin n) R) (i : ℕ) (r c : Fin s → Fin n) : R :=
  ((M ^ i).submatrix r c).det
theorem powMinor_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {n s : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (i : ℕ) (r c : Fin s → Fin n) : powMinor (M.map f) i r c = f (powMinor M i r c) := by
  rw [powMinor, powMinor, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, ← RingHom.mapMatrix_apply,
    ← RingHom.mapMatrix_apply, map_pow]
theorem powMinor_smul {R : Type} [CommRing R] {n s : ℕ} (a : R) (M : Matrix (Fin n) (Fin n) R) (i : ℕ)
    (r c : Fin s → Fin n) : powMinor (a • M) i r c = (a ^ i) ^ s * powMinor M i r c := by
  rw [powMinor, powMinor, _root_.smul_pow, show (a ^ i • M ^ i).submatrix r c = a ^ i • (M ^ i).submatrix r c from rfl,
    Matrix.det_smul, Fintype.card_fin]

section
variable {T : Type} [CommRing T] [Algebra ℤ_[p] T]
theorem exists_eq_map_of_integral {f : SemistablePeriodRing₂ p T} (h : SmS 0 f) : ∃ g : (AmaxWithCoefficients p T)[X], f = g.map (mB p T) := by
  have : f ∈ Polynomial.lifts (mB p T) := (Polynomial.lifts_iff_coeff_lifts f).2 fun t => by
    obtain ⟨z, hz⟩ := h t
    exact ⟨z, by rw [hz, pow_zero, one_mul]⟩
  obtain ⟨g, hg⟩ := this
  exact ⟨g, hg.symm⟩
theorem coeff_mem_pPowIdeal_of_map {k : ℕ} (inj : Function.Injective (mB p T)) {g : (AmaxWithCoefficients p T)[X]} (h : SmS k (g.map (mB p T))) (t : ℕ) :
    g.coeff t ∈ PPowIdeal k T := by
  obtain ⟨z, hz⟩ := h t
  rw [coeff_map, ← map_natCast (mB p T), ← map_pow, ← map_mul] at hz
  rw [inj hz]
  exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
theorem small_map_of_coeff_mem {k : ℕ} {g : (AmaxWithCoefficients p T)[X]} (h : ∀ t, g.coeff t ∈ PPowIdeal k T) : SmS k (g.map (mB p T)) := fun t => by
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (h t)
  exact ⟨w, by rw [coeff_map, hw, map_mul, map_pow, map_natCast]⟩
theorem map_mk_eq {k : ℕ} {g g' : (AmaxWithCoefficients p T)[X]} (h : ∀ t, g.coeff t - g'.coeff t ∈ PPowIdeal k T) :
    g.map (Ideal.Quotient.mk (PPowIdeal k T)) = g'.map (Ideal.Quotient.mk (PPowIdeal k T)) := by
  ext t
  rw [coeff_map, coeff_map, Ideal.Quotient.eq]
  exact h t
theorem mem_of_map {k : ℕ} {g : (AmaxWithCoefficients p T)[X]} (h : g.map (Ideal.Quotient.mk (PPowIdeal k T)) = 0) (t : ℕ) :
    g.coeff t ∈ PPowIdeal k T := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, h, coeff_zero]
end

section
variable {S A : Type} [CommRing S] [Algebra ℤ_[p] S] [CommRing A] [Algebra ℤ_[p] A] {d d' n : ℕ}
theorem piBasis_repr (e : Module.Basis (Fin d) ℤ_[p] A) (v : Fin n → A) (i l) :
    (bb n e).repr v (finProdFinEquiv (i, l)) = e.repr (v i) l := by
  first
  | (simp only [bb, Module.Basis.repr_reindex_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply]; rfl)
  | (simp [bb, Pi.basis_repr, Module.Basis.smulTower'_repr]; done)
  | refine LinearMap.congr_fun ((bb n e).ext (f₁ := (bb n e).coord (finProdFinEquiv (i, l)))
      (f₂ := e.coord l ∘ₗ LinearMap.proj i) fun k => ?_) v
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective k
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, bb_finProdFinEquiv_eq_single]
    by_cases h : a = i
    · subst h; simp [Finsupp.single_apply]
    · simp [Finsupp.single_apply, h, Ne.symm h]
theorem gMt_app (e' : Module.Basis (Fin d') ℤ_[p] S) (e : Module.Basis (Fin d) ℤ_[p] A) (φ : S →ₗ[ℤ_[p]] A)
    (i l i' l') : gMt e' e n φ (finProdFinEquiv (i, l)) (finProdFinEquiv (i', l')) =
      if i' = i then e.repr (φ (e' l')) l else 0 := by
  rw [gMt, LinearMap.toMatrix_apply, bb_finProdFinEquiv_eq_single, piBasis_repr]
  simp only [LinearMap.compLeft_apply]
  split_ifs <;> simp_all
theorem gMt_mul {R κ : Type} [CommRing R] (z : ℤ_[p] →+* R) (e' : Module.Basis (Fin d') ℤ_[p] S)
    (e : Module.Basis (Fin d) ℤ_[p] A) (φ : S →ₗ[ℤ_[p]] A) (Y : Matrix (Fin (n * d')) κ R) (i l j) :
    ((gMt e' e n φ).map z * Y) (finProdFinEquiv (i, l)) j =
      ∑ l', z (e.repr (φ (e' l')) l) * Y (finProdFinEquiv (i, l')) j := by
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.map_apply, gMt_app]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · simp
end
end
end SemistableCompatibility.MatrixPowerMinors
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.LimitsOfData Polynomial SemistableCompatibility.PeriodPolynomialScalars SemistableCompatibility.PeriodRingCoefficientMap SemistableCompatibility.MatrixPowerMinors

set_option linter.unusedSectionVars false
namespace SemistableCompatibility.IntegralPolynomialBaseChange
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section
variable {T : Type} [CommRing T] [Algebra ℤ_[p] T]
theorem map_aM (x : T) (q : (AmaxWithCoefficients p ℤ_[p])[X]) : (C (coeffToAmax T x) * q.map (coeffExtensionHom T)).map (mB p T) =
    coeffToPolynomialPeriods p T x * xSp (Algebra.ofId ℤ_[p] T) (q.map (mB p ℤ_[p])) := by
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, xSp, coe_mapRingHom, Polynomial.map_map,
    show (mB p T).comp (coeffExtensionHom T) = ((mx (Algebra.ofId ℤ_[p] T)).B).comp (mB p ℤ_[p]) from
      RingHom.ext fun z => (Mor.B_alg _ z).symm]
  rfl
theorem small_zero_of_small {k : ℕ} {y : SemistablePeriodRing₂ p T} (h : SmS k y) : SmS 0 y := fun t => by
  obtain ⟨z, hz⟩ := h t
  exact ⟨(p : AmaxWithCoefficients p T) ^ k * z, by rw [hz, pow_zero, one_mul, map_mul, map_pow, map_natCast]⟩
theorem mem_C {k : ℕ} (a : AmaxWithCoefficients p T) {q : (AmaxWithCoefficients p ℤ_[p])[X]} (h : ∀ t, q.coeff t ∈ PPowIdeal (p := p) k ℤ_[p]) (t : ℕ) :
    (C a * q.map (coeffExtensionHom T)).coeff t ∈ PPowIdeal (p := p) k T := by
  rw [coeff_C_mul, coeff_map]
  refine Ideal.mul_mem_left _ _ ?_
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (h t)
  rw [hw, map_mul, map_pow, map_natCast]
  exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
end
theorem sum_basis_repr_mul {A : Type} [CommRing A] [Algebra ℤ_[p] A] {d : ℕ} (e : Module.Basis (Fin d) ℤ_[p] A) (v : A)
    (w : SemistablePeriodRing₂ p A) : ∑ l, coeffToPolynomialPeriods p A (e l) * (coeffToPolynomialPeriods p A (algebraMap ℤ_[p] A (e.repr v l)) * w) = coeffToPolynomialPeriods p A v * w := by
  conv_rhs => rw [← e.sum_repr v]
  simp only [map_sum, Finset.sum_mul, Algebra.smul_def, map_mul]
  exact Finset.sum_congr rfl fun l _ => by ring

section
variable {T A : Type} [CommRing T] [Algebra ℤ_[p] T] [CommRing A] [Algebra ℤ_[p] A] {n d d' k : ℕ}
  {eA : Module.Basis (Fin d) ℤ_[p] A} {eT : Module.Basis (Fin d') ℤ_[p] T} (φ : T →ₗ[ℤ_[p]] A)
  (hS : BreuilKisin.T.FiniteFlatCoefficientCoordinates p T eT) (h1 : (p : A) ^ k ∣ φ 1 - 1) (h2 : ∀ x y, (p : A) ^ k ∣ φ (x * y) - φ x * φ y)
include hS h1 h2
theorem map_psi (x : T) (q : (AmaxWithCoefficients p ℤ_[p])[X]) : (C (coeffToAmax T x) * q.map (coeffExtensionHom T)).map (inducedModPowHom φ hS k h1 h2) =
    (C (coeffToAmax A (φ x)) * q.map (coeffExtensionHom A)).map (Ideal.Quotient.mk (PPowIdeal k A)) := by
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, inducedModPowHom_coeffToAmax, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_map, show (inducedModPowHom φ hS k h1 h2).comp (coeffExtensionHom T) = (Ideal.Quotient.mk _).comp (coeffExtensionHom A) from
      RingHom.ext (inducedModPowHom_coeffExtensionHom φ hS k h1 h2)]
set_option maxHeartbeats 800000 in
theorem main (injT : Function.Injective (mB p T)) (injZ : Function.Injective (mB p ℤ_[p]))
    (X : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A)) (Xk : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p T))
    (M : Matrix (Fin (n * d)) (Fin n) (SemistablePeriodRing₂ p ℤ_[p])) (Y : Matrix (Fin (n * d')) (Fin n) (SemistablePeriodRing₂ p ℤ_[p]))
    (hX : ∀ i j, X i j = ∑ l, coeffToPolynomialPeriods p A (eA l) * xSp (Algebra.ofId ℤ_[p] A) (M (finProdFinEquiv (i, l)) j))
    (hXk : ∀ i j, Xk i j = ∑ l, coeffToPolynomialPeriods p T (eT l) * xSp (Algebra.ofId ℤ_[p] T) (Y (finProdFinEquiv (i, l)) j))
    (hY : ∀ a b, SmS 0 (Y a b)) (hMY : ∀ a b, SmS k ((M - (gMt eT eA n φ).map (coeffToPolynomialPeriods p ℤ_[p]) * Y) a b))
    {s : ℕ} (i : ℕ) (r c : Fin s → Fin n) (h : powMinor Xk i r c = 0) : SmS k (powMinor X i r c) := by
  choose Yh hYh using fun a b => exists_eq_map_of_integral (hY a b)
  choose Dh hDh using fun a b => exists_eq_map_of_integral (small_zero_of_small (hMY a b))
  have hDk : ∀ a b t, (Dh a b).coeff t ∈ PPowIdeal (p := p) k ℤ_[p] := fun a b t => coeff_mem_pPowIdeal_of_map injZ (hDh a b ▸ hMY a b) t
  have hM : ∀ a b, M a b = (Dh a b).map (mB p ℤ_[p]) + ((gMt eT eA n φ).map (coeffToPolynomialPeriods p ℤ_[p]) * Y) a b := fun a b => by
    rw [← hDh, Matrix.sub_apply, sub_add_cancel]
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix (Fin n) (Fin n) (AmaxWithCoefficients p A)[X], ∀ i j,
      Z i j = ∑ l, C (coeffToAmax A (φ (eT l))) * (Yh (finProdFinEquiv (i, l)) j).map (coeffExtensionHom A) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Xh, hXh⟩ : ∃ Xh : Matrix (Fin n) (Fin n) (AmaxWithCoefficients p A)[X], ∀ i j,
      Xh i j = ∑ l, C (coeffToAmax A (eA l)) * (Dh (finProdFinEquiv (i, l)) j).map (coeffExtensionHom A) + Z i j := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Xkh, hXkh⟩ : ∃ Xkh : Matrix (Fin n) (Fin n) (AmaxWithCoefficients p T)[X], ∀ i j,
      Xkh i j = ∑ l, C (coeffToAmax T (eT l)) * (Yh (finProdFinEquiv (i, l)) j).map (coeffExtensionHom T) := ⟨_, fun _ _ => rfl⟩
  have e1 : Xh.map (mapRingHom (mB p A)) = X := Matrix.ext fun i j => by
    rw [hX, Matrix.map_apply, coe_mapRingHom, hXh, Polynomial.map_add, Polynomial.map_sum]
    simp only [map_aM, hM, map_add, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [hZ, Polynomial.map_sum]
    simp only [map_aM, ← hYh, gMt_mul, map_sum, map_mul, baseChange_coeffToPolynomialPeriods, Algebra.ofId_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => (sum_basis_repr_mul eA _ _).symm
  have e2 : Xkh.map (mapRingHom (mB p T)) = Xk := Matrix.ext fun i j => by
    rw [hXk, Matrix.map_apply, coe_mapRingHom, hXkh, Polynomial.map_sum]
    simp only [map_aM, ← hYh]
  have e3 : Xh.map (mapRingHom (Ideal.Quotient.mk (PPowIdeal k A))) = Z.map (mapRingHom (Ideal.Quotient.mk _)) :=
    Matrix.ext fun i j => by
      simp only [Matrix.map_apply, coe_mapRingHom]
      refine map_mk_eq fun t => ?_
      rw [hXh, coeff_add, add_sub_cancel_right, finsetSum_coeff]
      exact Ideal.sum_mem _ fun l _ => mem_C _ (hDk _ _) t
  have e4 : Xkh.map (mapRingHom (inducedModPowHom φ hS k h1 h2)) = Z.map (mapRingHom (Ideal.Quotient.mk _)) :=
    Matrix.ext fun i j => by
      simp only [Matrix.map_apply, hXkh, hZ, coe_mapRingHom, Polynomial.map_sum, map_psi φ hS h1 h2]
  have z0 : powMinor Xkh i r c = 0 := Polynomial.map_injective _ injT (by
    rw [← coe_mapRingHom, ← powMinor_map, e2, h, map_zero])
  rw [← e1, powMinor_map, coe_mapRingHom]
  refine small_map_of_coeff_mem fun t => mem_of_map ?_ t
  rw [← coe_mapRingHom, ← powMinor_map, e3, ← e4, powMinor_map, z0, map_zero]
end
end
end SemistableCompatibility.IntegralPolynomialBaseChange
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.LimitsOfData Polynomial

set_option linter.unusedSectionVars false
namespace SemistableCompatibility.PeriodMatrixIntegrality
noncomputable section
variable {p : ℕ} [Fact p.Prime] {T : Type} [CommRing T] [Algebra ℤ_[p] T]
theorem integral_iff_mem_lifts (f : SemistablePeriodRing₂ p T) : SmS 0 f ↔ f ∈ Polynomial.lifts (mB p T) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  refine forall_congr' fun t => ⟨fun ⟨z, hz⟩ => ⟨z, by rw [hz, pow_zero, one_mul]⟩, fun ⟨z, hz⟩ => ⟨z, by
    rw [← hz, pow_zero, one_mul]⟩⟩
theorem aS_lifts (a : T) : coeffToPolynomialPeriods p T a ∈ Polynomial.lifts (mB p T) :=
  ⟨C (SemistableCompatibility.PeriodRingCoefficientMap.coeffToAmax (p := p) T a), by rw [coe_mapRingHom, Polynomial.map_C]; rfl⟩
theorem eq_zero_of_forall_pPowDivisible (hM : PadicHodge.T.AmaxCoefficientProperties p T) {y : SemistablePeriodRing₂ p T} (h : ∀ k, SmS k y) : y = 0 := by
  ext t
  rw [coeff_zero]
  obtain ⟨z, hz⟩ := h 0 t
  rw [hz, pow_zero, one_mul]
  have := hM.complete.toIsHausdorff
  have : z = 0 := haus_dvd (p : AmaxWithCoefficients p T) fun k => by
    obtain ⟨w, hw⟩ := h k t
    refine ⟨w, M_inj hM ?_⟩
    rw [map_mul, map_pow, map_natCast, ← hw, hz, pow_zero, one_mul]
  rw [this, map_zero]
theorem unit_p : IsUnit (p : SemistablePeriodRing₂ p T) := by
  have : IsUnit (algebraMap (AmaxWithCoefficients p T) (BmaxPlusWithCoefficients p T) (p : AmaxWithCoefficients p T)) :=
    IsLocalization.Away.algebraMap_isUnit (p : AmaxWithCoefficients p T)
  rw [map_natCast] at this
  simpa using this.map (C : BmaxPlusWithCoefficients p T →+* SemistablePeriodRing₂ p T)

section
open SemistableCompatibility.MatrixPowerMinors
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n d d' k : ℕ}
  {eA : Module.Basis (Fin d) ℤ_[p] A} {eT : Module.Basis (Fin d') ℤ_[p] T}
set_option maxHeartbeats 800000 in
theorem step (φ : T →ₗ[ℤ_[p]] A) (hS : BreuilKisin.T.FiniteFlatCoefficientCoordinates p T eT) (h1 : (p : A) ^ k ∣ φ 1 - 1)
    (h2 : ∀ x y, (p : A) ^ k ∣ φ (x * y) - φ x * φ y)
    (injT : Function.Injective (mB p T)) (injZ : Function.Injective (mB p ℤ_[p]))
    (rT : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p T) →+* Matrix (Fin (n * d')) (Fin (n * d')) (SemistablePeriodRing₂ p ℤ_[p]))
    (hr : ∀ (X : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p T)) i j, X i j = ∑ l, coeffToPolynomialPeriods p T (eT l) *
      xSp (Algebra.ofId ℤ_[p] T) ((rT X * (uM eT n).map (coeffToPolynomialPeriods p ℤ_[p])) (finProdFinEquiv (i, l)) j))
    (W : Matrix (Fin (n * d)) (Fin n) (SemistablePeriodRing₂ p ℤ_[p])) (ΘA : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A))
    (hΘ : ∀ i j, ΘA i j = ∑ l, coeffToPolynomialPeriods p A (eA l) * xSp (Algebra.ofId ℤ_[p] A) (W (finProdFinEquiv (i, l)) j))
    (J : Matrix (Fin n) (Fin n) ℤ) (Θk : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p T)) (hJ : RkLe J Θk) (c : ℕ)
    (hint : ∀ a b, SmS 0 ((p : SemistablePeriodRing₂ p ℤ_[p]) ^ c * rT Θk a b))
    (hcong : ∀ a b, SmS k ((p : SemistablePeriodRing₂ p ℤ_[p]) ^ c *
      (W - (gMt eT eA n φ).map (coeffToPolynomialPeriods p ℤ_[p]) * rT Θk * (uM eT n).map (coeffToPolynomialPeriods p ℤ_[p])) a b))
    (i : ℕ) (r r' : Fin (rkJ J i + 1) → Fin n) : SmS k (powMinor (((p : SemistablePeriodRing₂ p A) ^ c) • ΘA) i r r') := by
  refine SemistableCompatibility.IntegralPolynomialBaseChange.main (eA := eA) φ hS h1 h2 injT injZ _ (((p : SemistablePeriodRing₂ p T) ^ c) • Θk) (((p : SemistablePeriodRing₂ p ℤ_[p]) ^ c) • W)
    (((p : SemistablePeriodRing₂ p ℤ_[p]) ^ c) • (rT Θk * (uM eT n).map (coeffToPolynomialPeriods p ℤ_[p]))) (fun i j => ?_) (fun i j => ?_)
    (fun a b => ?_) (fun a b => ?_) i r r' ?_
  · simp only [Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast, hΘ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
  · simp only [Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast]
    rw [hr Θk i j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
  · rw [integral_iff_mem_lifts, ← Matrix.smul_mul, Matrix.mul_apply]
    exact Subsemiring.sum_mem _ fun s _ => Subsemiring.mul_mem _ ((integral_iff_mem_lifts _).1 (by
      simpa only [Matrix.smul_apply, smul_eq_mul] using hint a s)) (aS_lifts _)
  · have : ((p : SemistablePeriodRing₂ p ℤ_[p]) ^ c) • W - (gMt eT eA n φ).map (coeffToPolynomialPeriods p ℤ_[p]) *
        (((p : SemistablePeriodRing₂ p ℤ_[p]) ^ c) • (rT Θk * (uM eT n).map (coeffToPolynomialPeriods p ℤ_[p]))) = ((p : SemistablePeriodRing₂ p ℤ_[p]) ^ c) •
          (W - (gMt eT eA n φ).map (coeffToPolynomialPeriods p ℤ_[p]) * rT Θk * (uM eT n).map (coeffToPolynomialPeriods p ℤ_[p])) := by
      rw [Matrix.mul_smul, smul_sub, Matrix.mul_assoc]
    rw [this, Matrix.smul_apply, smul_eq_mul]
    exact hcong a b
  · rw [powMinor_smul]
    exact mul_eq_zero_of_right _ (hJ i r r')
end
end
end SemistableCompatibility.PeriodMatrixIntegrality
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.LimitsOfData Polynomial

namespace SemistableCompatibility
variable {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 1600000 in
theorem limJ : T.MonodromyLimitImplication p := by
  intro hI hO hL R A _ _ _ _ I f n h H ρ ho tw adm
  obtain ⟨K, _, rfl⟩ := (trans p).fixed H ho
  choose m₀ hm₀ using tw.powDvdOfMemIdeal
  let m : ℕ → ℕ := fun k => (Finset.range (k + 1)).sup m₀
  have hm : ∀ k, ∀ r ∈ I (m k), (p : A) ^ k ∣ f r := fun k r hr =>
    hm₀ k r (tw.anti (Finset.le_sup (f := m₀) (by simp)) hr)
  have le : ∀ k, I (m (k + 1)) ≤ I (m k) := fun k => tw.anti (Finset.sup_mono (by simp))
  obtain ⟨d, ⟨e⟩⟩ := exists_basis_of_isFiniteFlatAlgebra tw.ffA
  choose dk ek using fun k => exists_basis_of_isFiniteFlatAlgebra (tw.ff (m k))
  replace ek := fun k => (ek k).some
  obtain ⟨-, -, -, -, -, fin⟩ := PeriodPolynomialScalars.exists_restriction_of_scalars_polynomialPeriods hO (BreuilKisin.fn p _ tw.ffA).1 e (psh f.toRingHom ρ) K.fixingSubgroup h
  choose ρk rk r1 r2 r3 r4 using fun k => PeriodPolynomialScalars.exists_restriction_of_scalars_polynomialPeriods hO (BreuilKisin.fn p _ (tw.ff (m k))).1 (ek k)
    (psh (Ideal.Quotient.mk (I (m k))) ρ) K.fixingSubgroup h
  have sec : ∀ k, ∃ φ : (R ⧸ I (m k)) →ₗ[ℤ_[p]] A, ∀ r, (p : A) ^ k ∣ f r - φ (Ideal.Quotient.mk _ r) := fun k => by
    have := (tw.ff (m k)).2
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (Ideal.Quotient.mkₐ ℤ_[p] (I (m k))).toLinearMap
      LinearMap.id Ideal.Quotient.mk_surjective
    refine ⟨f.toLinearMap ∘ₗ s, fun r => ?_⟩
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← map_sub]
    exact hm k _ (Ideal.Quotient.eq.1 (LinearMap.congr_fun hs (Ideal.Quotient.mk _ r)).symm)
  choose φ hφ using sec
  have sur : ∀ k (v : Fin n → R ⧸ I (m k)), ∃ w : Fin n → R, v = Ideal.Quotient.mk _ ∘ w := fun k v => by
    choose w hw using fun i => Ideal.Quotient.mk_surjective (v i)
    exact ⟨w, funext fun i => (hw i).symm⟩
  choose P0 Q0 hP0 hPQ0 using fun k => adm (m k)
  obtain ⟨s, P, Q, c, h1, h2, h3⟩ := hL K h _ n (fun g => rM e (psh f.toRingHom ρ g).val) (uM e n) _ ρk
    (fun k => uM (ek k) n) (fun k => gMt (ek k) e n (φ k))
    (fun k => gMt (ek (k + 1)) (ek k) n (Ideal.Quotient.factorₐ ℤ_[p] (le k)).toLinearMap)
    (fun k => ⟨rk k (P0 k), rk k (Q0 k), (r2 k _ _ (hP0 k) (hPQ0 k)).1, (r2 k _ _ (hP0 k) (hPQ0 k)).2.1⟩)
    (fun k g _ => by
      simp only [r1, rM, gMt, ← LinearMap.toMatrix_comp]
      congr 1; refine LinearMap.ext fun v => funext fun i => ?_
      simp [Matrix.mulVec, dotProduct]) (fun k => by
      simp only [uM, gMt, ← LinearMap.toMatrix_comp]
      congr 1) (fun k => by
      simp only [gMt, ← LinearMap.toMatrix_comp]
      refine dvdMatrix_toMatrix_sub _ _ _ _ _ fun v i => ?_
      obtain ⟨w, rfl⟩ := sur _ v
      simpa using dvd_sub (hφ k (w i)) ((pow_dvd_pow _ k.le_succ).trans (hφ (k + 1) (w i)))) (fun k g _ => by
      simp only [r1, rM, gMt, ← LinearMap.toMatrix_comp]
      refine dvdMatrix_toMatrix_sub _ _ _ _ _ fun v i => ?_
      obtain ⟨w, rfl⟩ := sur _ v
      have := dvd_sub (hφ k (((ρ g).val *ᵥ w) i)) (Finset.dvd_sum fun j (_ : j ∈ Finset.univ) =>
        (hφ k (w j)).mul_left (f ((ρ g).val i j)))
      simpa [Matrix.mulVec, dotProduct, mul_sub] using this) (fun k => by
      simp only [uM, gMt, ← LinearMap.toMatrix_comp]
      refine dvdMatrix_toMatrix_sub _ _ _ _ _ fun v i => ?_
      simpa using hφ k (algebraMap _ _ (v i)))
  obtain ⟨P', Q', hinv, hpq, hθ⟩ := fin s P Q h1 h2
  refine ⟨⟨s, P', Q', hinv, hpq⟩, fun J hJ => ⟨s, P', Q', hinv, hpq, fun i r r' => ?_⟩⟩
  have hMA : PadicHodge.T.AmaxCoefficientProperties p A := PadicHodge.max (p := p) A (BreuilKisin.fn p _ tw.ffA).1
  have injZ : Function.Injective (mB p ℤ_[p]) := M_inj (PadicHodge.max (p := p) ℤ_[p] PadicHodge.G.coef_padicInt₂)
  have key : ∀ k, SmS k (MatrixPowerMinors.powMinor (((p : SemistablePeriodRing₂ p A) ^ c) • ((P'.map fun f => derivative f) * Q')) i r r') :=
      fun k => by
    obtain ⟨d2, P2, Q2, inv2, pq2, rk2⟩ := hJ (m k)
    have th := hI.theta _ K.fixingSubgroup n d2 h _ (P0 k) (Q0 k) P2 Q2 (tw.ff (m k)) ho (hP0 k) inv2 (hPQ0 k) pq2
    have hk : RkLe J ((P0 k).map (fun f => derivative f) * Q0 k) := by rw [th]; exact rk2
    obtain ⟨hint, hcong⟩ := h3 k (rk k (P0 k)) (rk k (Q0 k)) (r2 k _ _ (hP0 k) (hPQ0 k)).1
      (r2 k _ _ (hP0 k) (hPQ0 k)).2.1
    rw [← (r2 k _ _ (hP0 k) (hPQ0 k)).2.2] at hint hcong
    have f1 : (p : A) ^ k ∣ φ k 1 - 1 := by
      have := hφ k 1
      rw [map_one, map_one] at this
      exact dvd_sub_comm.1 this
    have f2 : ∀ x y, (p : A) ^ k ∣ φ k (x * y) - φ k x * φ k y := fun x y => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have e1 := hφ k (a * b)
      rw [map_mul, map_mul] at e1
      have : φ k (Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ b) - φ k (Ideal.Quotient.mk _ a) *
          φ k (Ideal.Quotient.mk _ b) = (f a - φ k (Ideal.Quotient.mk _ a)) * f b +
            φ k (Ideal.Quotient.mk _ a) * (f b - φ k (Ideal.Quotient.mk _ b)) -
              (f a * f b - φ k (Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ b)) := by ring
      rw [this]
      exact dvd_sub (dvd_add ((hφ k a).mul_right _) ((hφ k b).mul_left _)) e1
    exact PeriodMatrixIntegrality.step (φ k) ((BreuilKisin.fn p _ (tw.ff (m k))).2 _ (ek k)) f1 f2
      (M_inj (PadicHodge.max (p := p) _ (BreuilKisin.fn p _ (tw.ff (m k))).1)) injZ (rk k) (r3 k) _ _ hθ J _ hk c hint hcong i r r'
  have z := PeriodMatrixIntegrality.eq_zero_of_forall_pPowDivisible hMA key
  rw [MatrixPowerMinors.powMinor_smul] at z
  exact ((PeriodMatrixIntegrality.unit_p.pow _).pow _ |>.pow _).mul_right_eq_zero.1 z
end SemistableCompatibility
end
section

open IsLocalRing Ideal PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink BreuilKisin BreuilKisin.PointClosedness

namespace SemistableCompatibility.SemistableWeightBox
attribute [local instance] padicIntAlgebra₂
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
  {ρb : Rep n (kl p)} {P : Ideal Zb} {j : Qb →+* Qp p} {k : Fld}

theorem semistableWeights_congr₂ (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : SemistableCompatibility.T.SemistableRepLaws p) {H : Subgroup (Γ p)} {τ τ' : LRep p n} {S : Set ℤ}
    (e : ∀ g ∈ H, τ' g = τ g) (s : SWt H τ S) : SWt H τ' S := by
  have r := local_properties_restrict_iso hL (H := H) (ρ := τ) (ρ' := τ') s.1.1.1 le_rfl (X := 1) (by simpa using e)
  refine ⟨r.2.1 s.1, fun γ i hi => s.2 γ i ?_⟩
  have h1 := hL.hodgeTateOfDeRham _ _ _ (hN.dR _ _ _ s.1)
  obtain ⟨M, -, hM⟩ := h1.2 γ
  have hM' := ((r.2.2.2.1 h1).2 γ M).1 hM
  rw [← hM' i] at hi; rw [← hM i]; exact hi
theorem monodromyLe_congr (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {H : Subgroup (Γ p)} {τ τ' : LRep p n} (J : Matrix (Fin n) (Fin n) ℤ)
    (o : IsOpen (H : Set (Γ p))) (e : ∀ g ∈ H, τ' g = τ g) (s : LeL J H τ) : LeL J H τ' := by
  obtain ⟨r, N, w, hN⟩ := s
  exact ⟨r, N, (local_properties_restrict_iso hL (H := H) (ρ := τ) (ρ' := τ') o le_rfl (X := 1) (by simpa using e)).2.2.2.2 r N w, hN⟩

def InBoxWithMonodromy (z : FiniteExtensionPoint R) (ρ : Rep n R.R) (j : Qb →+* Qp p) (k : Fld) (P : Ideal Zb) (J : Matrix (Fin n) (Fin n) ℤ)
    (lo hi : ℤ) : Prop :=
  SWt (localGaloisComap j k P) (toL (psh z.x.toRingHom (rG j ρ))) (Set.Icc lo hi) ∧
    LeL J (localGaloisComap j k P) (toL (psh z.x.toRingHom (rG j ρ)))

theorem box_iff_inBoxWithMonodromy (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : SemistableCompatibility.T.SemistableRepLaws p) (a : LocalLiftingRing.At p k P) (z : FiniteExtensionPoint R) (hj : Ind j P)
    {J : Matrix (Fin n) (Fin n) ℤ} {lo hi : ℤ} {σ : Rep n (Ol p)}
    (e : LocalLiftingRing.IsPt (loc k P) ρ (z.pt : R.R →+* Ql p) σ) : IsSemistableInRangeMonodromyLe J lo hi k P σ ↔ InBoxWithMonodromy z ρ j k P J lo hi := by
  have := a.1
  have eq : ∀ g ∈ localGaloisComap j k P, toL (psh z.x.toRingHom (rG j ρ)) g = localPullbackRep j σ g := fun g hg => e _ hg
  rw [SemistableBoxLocal.monodromyBox_iff_weights_and_monodromyBound hL hN a hj]
  exact ⟨fun h => ⟨semistableWeights_congr₂ hL hN (fun g hg => eq g hg) h.1, monodromyLe_congr hL J (isOpen_localGaloisSubgroup hj k) eq h.2⟩,
    fun h => ⟨semistableWeights_congr₂ hL hN (fun g hg => (eq g hg).symm) h.1,
      monodromyLe_congr hL J (isOpen_localGaloisSubgroup hj k) (fun g hg => (eq g hg).symm) h.2⟩⟩

theorem mem_boxIdeal_iff (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hN : SemistableCompatibility.T.SemistableRepLaws p) (t : LocalLiftingRing.At p k P) (fd : FiniteDimensional ℚ_[p] E)
    (u : LocalLiftingRing.IsUniv E (loc k P) ρb R ρ) (hj : Ind j P) {J : Matrix (Fin n) (Fin n) ℤ} {lo hi : ℤ} {r : R.R} :
    r ∈ idS R ρ (loc k P) (IsSemistableInRangeMonodromyLe J lo hi k P) ↔ ∀ z : FiniteExtensionPoint R, InBoxWithMonodromy z ρ j k P J lo hi → z.x r = 0 := by
  rw [idS, mem_sInf]
  constructor
  · intro a z hz
    obtain ⟨σ, hσ⟩ := ((LocalLiftingRing.ptInt p E R z.pt fd).2.2 n _ ρb ρ u.1).1
    exact a ⟨z.pt, σ, hσ, (box_iff_inBoxWithMonodromy hL hN t z hj hσ).2 hz, z.ker.symm⟩
  · rintro a _ ⟨x, σ, hσ, s, rfl⟩
    obtain ⟨z, rfl⟩ := exists_finiteExtensionPoint_pt_eq t fd u x
    rw [z.ker]; exact a z ((box_iff_inBoxWithMonodromy hL hN t z hj hσ).1 s)
end SemistableCompatibility.SemistableWeightBox
end
section

open IsLocalRing Ideal PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink BreuilKisin BreuilKisin.PointClosedness

namespace SemistableCompatibility.SemistableBoxTwist
attribute [local instance] padicIntAlgebra₂
open SemistableCompatibility.SemistableWeightBox
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
  {ρb : Rep n (kl p)} {P : Ideal Zb} {j : Qb →+* Qp p} {k : Fld}

structure SemistablePeriodInputs (p : ℕ) [Fact p.Prime] : Prop where
  fn : BreuilKisin.T.Fn p
  sq : SemistableCompatibility.T.SqP p
  int : SemistableCompatibility.T.SemistableIntegralPeriods p
  ops : SemistableCompatibility.T.PeriodFormalOperations p
  lim : SemistableCompatibility.T.SemistableLimitMonodromyBound p
  tw : SemistableCompatibility.T.WdTw p
  law : SemistableCompatibility.T.SemistableRepLaws p

theorem toNat_eq {lo hi : ℤ} (h : lo ≤ hi) : (((hi - lo).toNat : ℕ) : ℤ) = hi - lo := Int.toNat_of_nonneg (by omega)

theorem isSemistableBoundedWeights_twist_of_weights_mem_Icc (X : SemistablePeriodInputs p) (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {F : PadicCoeffField p} (fd : FiniteDimensional ℚ_[p] F) {H : Subgroup (Γ p)}
    {J : Matrix (Fin n) (Fin n) ℤ} {lo hi : ℤ} (hlh : lo ≤ hi) {τ : Γ p → GL (Fin n) (OE F)}
    (r : IsRepL H (toL (tw lo τ))) (s : SWt H (toL τ) (Set.Icc lo hi)) (l : LeL J H (toL τ)) :
    IsSemistableBoundedWeights H (tw lo τ) (hi - lo).toNat ∧ IsSpannedByInvariantsMonodromyLe J H (tw lo τ) (hi - lo).toNat := by
  have e : ∀ g ∈ H, (toL (tw lo τ) g).val = ((epsL g ^ lo : (Qp p)ˣ) : Qp p) • (toL τ g).val :=
    fun g _ => toL_tw_val lo τ g
  have htw := hL.twist n H (toL τ) (toL (tw lo τ)) lo e
  have sw : SWt H (toL (tw lo τ)) (Set.Icc 0 ((hi - lo).toNat : ℕ)) := by
    refine ⟨htw.2.1 s.1, fun γ i hi' => ?_⟩
    rw [htw.2.2.2 γ i] at hi'
    have := s.2 γ _ hi'
    rw [toNat_eq hlh]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have ad := ((X.int F n _ H _ fd r).1).2 sw
  obtain ⟨r', w⟩ : ∃ r', IsWeilDeligneRepOf H (toL (tw lo τ)) r' _ := X.tw n H (toL τ) (toL (tw lo τ)) lo l.choose
    l.choose_spec.choose e l.choose_spec.choose_spec.1
  exact ⟨ad, ((X.int F n _ H _ fd r).2 J ad).2 ⟨r', _, w, l.choose_spec.choose_spec.2⟩⟩

theorem sWt_and_leL_of_twist (X : SemistablePeriodInputs p) (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {F : PadicCoeffField p} (fd : FiniteDimensional ℚ_[p] F) {H : Subgroup (Γ p)}
    {J : Matrix (Fin n) (Fin n) ℤ} {lo hi : ℤ} (hlh : lo ≤ hi) {τ : Γ p → GL (Fin n) (OE F)}
    (r : IsRepL H (toL (tw lo τ))) (ad : IsSemistableBoundedWeights H (tw lo τ) (hi - lo).toNat)
    (aj : IsSpannedByInvariantsMonodromyLe J H (tw lo τ) (hi - lo).toNat) :
    SWt H (toL τ) (Set.Icc lo hi) ∧ LeL J H (toL τ) := by
  have sw := ((X.int F n _ H _ fd r).1).1 ad
  obtain ⟨r', N, w, hN⟩ := ((X.int F n _ H _ fd r).2 J ad).1 aj
  have e : ∀ g ∈ H, (toL τ g).val = ((epsL g ^ (-lo) : (Qp p)ˣ) : Qp p) • (toL (tw lo τ) g).val := by
    intro g _
    have := toL_tw_val (-lo) (tw lo τ) g
    rw [show tw (-lo) (tw lo τ) = τ by
      have := tw_tw (-lo) τ; rwa [neg_neg] at this] at this
    exact this
  have tw' := hL.twist n H (toL (tw lo τ)) (toL τ) (-lo) e
  obtain ⟨r'', w'⟩ := X.tw n H (toL (tw lo τ)) (toL τ) (-lo) r' N e w
  refine ⟨⟨tw'.2.1 sw.1, fun γ i hi' => ?_⟩, ⟨r'', N, w', hN⟩⟩
  rw [tw'.2.2.2 γ i] at hi'
  have := sw.2 γ _ hi'
  rw [toNat_eq hlh] at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩
end SemistableCompatibility.SemistableBoxTwist
end
section

open IsLocalRing Ideal PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink BreuilKisin BreuilKisin.PointClosedness

namespace SemistableCompatibility.SemistableBoxTower
attribute [local instance] padicIntAlgebra₂
open SemistableCompatibility.SemistableWeightBox SemistableCompatibility.SemistableBoxTwist
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
  {ρb : Rep n (kl p)} {P : Ideal Zb} {j : Qb →+* Qp p} {k : Fld}

theorem tower (X : SemistablePeriodInputs p) (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (t : LocalLiftingRing.At p k P) (fd : FiniteDimensional ℚ_[p] E)
    (u : LocalLiftingRing.IsUniv E (loc k P) ρb R ρ) (hj : Ind j P) {J : Matrix (Fin n) (Fin n) ℤ} {lo hi : ℤ}
    (hlh : lo ≤ hi) {z₀ : FiniteExtensionPoint R} (h₀ : InBoxWithMonodromy z₀ ρ j k P J lo hi) : ∃ I : ℕ → Ideal R.R,
    (∀ m, IsSemistableBoundedWeights (localGaloisComap j k P) (psh (Ideal.Quotient.mk (I m)) (tw lo (rG j ρ))) (hi - lo).toNat) ∧
    (∀ m, IsSemistableBoundedWeights (localGaloisComap j k P) (psh (Ideal.Quotient.mk (I m)) (dualCyclotomicTwist (hi - lo).toNat (tw lo (rG j ρ))))
      (hi - lo).toNat) ∧
    (∀ m, IsSpannedByInvariantsMonodromyLe J (localGaloisComap j k P) (psh (Ideal.Quotient.mk (I m)) (tw lo (rG j ρ))) (hi - lo).toNat) ∧
    I 0 ≠ ⊤ ∧ ∀ (C : Type) [CommRing C] [Algebra ℤ_[p] C] (f : R.R →ₐ[ℤ_[p]] C), FF p C →
      (∀ r ∈ maximalIdeal R.R, ∃ m, (p : C) ∣ f.toRingHom r ^ m) →
      idS R ρ (loc k P) (IsSemistableInRangeMonodromyLe J lo hi k P) ≤ RingHom.ker f.toRingHom → Tower R.R C I f := by
  classical
  have := t.1
  let z : {z : FiniteExtensionPoint R // InBoxWithMonodromy z ρ j k P J lo hi} → FiniteExtensionPoint R := Subtype.val
  have n0 : RingHom.ker z₀.x ≠ ⊤ := RingHom.ker_ne_top _
  choose F hF' using chevalley_finset_inf_le_iInf_sup_pow R (fun i => RingHom.ker (z i).x) ⟨z₀, h₀⟩ n0
  obtain ⟨F', mo, m0, mF⟩ : ∃ F' : ℕ → Finset {z : FiniteExtensionPoint R // InBoxWithMonodromy z ρ j k P J lo hi},
      (∀ m m', m ≤ m' → F' m ⊆ F' m') ∧ ⟨z₀, h₀⟩ ∈ F' 0 ∧ ∀ N, F N ⊆ F' N :=
    ⟨fun m => insert ⟨z₀, h₀⟩ ((Finset.range (m + 1)).biUnion F), fun m m' e =>
      Finset.insert_subset_insert _ (Finset.biUnion_subset_biUnion_of_subset_left _
        (Finset.range_mono (by omega))), Finset.mem_insert_self _ _, fun N i hi =>
      Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨N, by simp, hi⟩)⟩
  let I := fun m => (F' m).inf fun i => RingHom.ker (z i).x
  have ff : ∀ m, FF p (R.R ⧸ I m) := fun m => isFiniteFlatAlgebra_quotient_inf_ker z _
  have rep : ∀ i, IsRepL (localGaloisComap j k P) (toL (tw lo (psh (z i).x.toRingHom (rG j ρ)))) := fun i =>
    FiniteExtensionPoint.rep (z i) hj t.1 u.1 lo
  have ad : ∀ i, IsSemistableBoundedWeights (localGaloisComap j k P) (psh (z i).x.toRingHom (tw lo (rG j ρ))) (hi - lo).toNat ∧
      IsSpannedByInvariantsMonodromyLe J (localGaloisComap j k P) (psh (z i).x.toRingHom (tw lo (rG j ρ))) (hi - lo).toNat := fun i => by
    rw [psh_tw _ (z i).x.commutes]
    exact isSemistableBoundedWeights_twist_of_weights_mem_Icc X hL (z i).fd hlh (rep i) i.2.1 i.2.2
  have q : ∀ m (c : ℤ_[p]), Ideal.Quotient.mk (I m) (algebraMap _ _ c) = algebraMap _ _ c :=
    fun _ _ => rfl
  have A1 : ∀ m, IsSemistableBoundedWeights (localGaloisComap j k P) (psh (Ideal.Quotient.mk (I m)) (tw lo (rG j ρ))) (hi - lo).toNat :=
    fun m => by
      refine X.sq _ n _ _ _ (ff m) ?_ (isOpen_localGaloisSubgroup hj k) ?_ ?_
      · refine ⟨fun c hc => by_contra fun c0 => ?_⟩
        obtain ⟨i, x, -, e⟩ := sep_inf z _ rfl c c0
        exact e (hc.map x).eq_zero
      · refine X.ops.pts _ n _ _ _ (ff m) fun c hc => ?_
        obtain ⟨i, x, e, e'⟩ := sep_inf z _ rfl c hc
        exact ⟨(z i).F, x, (z i).fd, e', by rw [psh_psh, e]; exact ⟨n, (ad i).1⟩⟩
      · refine X.ops.pts _ n _ _ _ (ff m) fun c hc => ?_
        obtain ⟨i, x, e, e'⟩ := sep_inf z _ rfl c hc
        refine ⟨(z i).F, x, (z i).fd, e', ?_⟩
        rw [psh_detTwist _ x.commutes, psh_psh, e]
        exact ⟨n, X.ops.dual _ n _ _ _ (coef_integers_of_finiteDimensional (z i).fd) (ad i).1⟩
  have AJ : ∀ m, IsSpannedByInvariantsMonodromyLe J (localGaloisComap j k P) (psh (Ideal.Quotient.mk (I m)) (tw lo (rG j ρ))) (hi - lo).toNat :=
    fun m => X.ops.ptsJ _ n _ _ _ J (ff m) (isOpen_localGaloisSubgroup hj k) fun c hc => by
      obtain ⟨i, x, e, e'⟩ := sep_inf z _ rfl c hc
      refine ⟨(z i).F, x, (z i).fd, e', ?_⟩
      rw [psh_psh, e]; exact ad i
  have an : Antitone I := fun m m' e r hr => Submodule.mem_finsetInf.2 fun i hi =>
    Submodule.mem_finsetInf.1 hr i (mo m m' e hi)
  have n1 : I 0 ≤ RingHom.ker z₀.x := fun r hr => Submodule.mem_finsetInf.1 hr ⟨z₀, h₀⟩ m0
  refine ⟨I, A1, fun m => ?_, AJ, ne_top_of_le_ne_top n0 n1,
    fun C _ _ f fC nil hf => ⟨an, ff, fC, fun b => ?_⟩⟩
  · rw [psh_detTwist _ (q m)]
    exact X.ops.dual _ n _ _ _ (X.fn _ (ff m)).1 (A1 m)
  · obtain ⟨N, hN⟩ := pow_dvd p _ _ nil b
    refine ⟨N, fun r hr => ?_⟩
    have h1 : I N ≤ (F N).inf fun i => RingHom.ker (z i).x := Finset.inf_mono (mF N)
    obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 (hF' N (h1 hr))
    have : f s = 0 := hf ((mem_boxIdeal_iff hL X.law t fd u hj).2 fun y hy => mem_iInf.1 hs ⟨y, hy⟩)
    rw [map_add, this, zero_add]
    exact hN N le_rfl w hw
end SemistableCompatibility.SemistableBoxTower
end
section

open IsLocalRing Ideal PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink BreuilKisin BreuilKisin.PointClosedness

namespace SemistableCompatibility.SemistableBoxClosed
attribute [local instance] padicIntAlgebra₂
open SemistableCompatibility.SemistableWeightBox SemistableCompatibility.SemistableBoxTwist SemistableCompatibility.SemistableBoxTower
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
  {ρb : Rep n (kl p)} {P : Ideal Zb} {j : Qb →+* Qp p} {k : Fld}

theorem closed (X : SemistablePeriodInputs p) (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (t : LocalLiftingRing.At p k P) (fd : FiniteDimensional ℚ_[p] E)
    (u : LocalLiftingRing.IsUniv E (loc k P) ρb R ρ) (hj : Ind j P) {J : Matrix (Fin n) (Fin n) ℤ} {lo hi : ℤ}
    (hlh : lo ≤ hi) (z : FiniteExtensionPoint R) (hz : idS R ρ (loc k P) (IsSemistableInRangeMonodromyLe J lo hi k P) ≤ RingHom.ker z.x) :
    InBoxWithMonodromy z ρ j k P J lo hi := by
  have := t.1
  by_cases e : ∃ z₀ : FiniteExtensionPoint R, InBoxWithMonodromy z₀ ρ j k P J lo hi
  swap
  · exact absurd (hz ((mem_boxIdeal_iff hL X.law t fd u hj (r := 1)).2 fun y hy => (e ⟨y, hy⟩).elim))
      ((ne_top_iff_one _).1 (RingHom.ker_ne_top _))
  obtain ⟨z₀, h₀⟩ := e
  obtain ⟨I, A1, A2, AJ, n0, tw'⟩ := tower X hL t fd u hj hlh h₀
  have w := tw' _ z.x (ffO z.fd) z.nil hz
  have o := isOpen_localGaloisSubgroup hj k
  have l1 := X.lim _ _ I z.x n _ _ _ o w A1
  have l2 := X.lim _ _ I z.x n _ _ _ o w A2
  have r := z.rep hj t.1 u.1 lo
  rw [← psh_tw _ z.x.commutes] at r
  have b2 : IsSpannedByInvariantPeriods (localGaloisComap j k P) (dualCyclotomicTwist (hi - lo).toNat (psh z.x.toRingHom (tw lo (rG j ρ)))) (hi - lo).toNat := by
    rw [← psh_detTwist _ z.x.commutes]; exact l2.1
  have ad := X.sq _ n _ _ _ (ffO z.fd) inferInstance o l1.1 b2
  have hb := sWt_and_leL_of_twist X hL z.fd hlh (τ := psh z.x.toRingHom (rG j ρ)) (by rwa [psh_tw _ z.x.commutes] at r)
    (by rwa [psh_tw _ z.x.commutes] at ad) (by
      have := l1.2 J AJ
      rwa [psh_tw _ z.x.commutes] at this)
  exact hb
end SemistableCompatibility.SemistableBoxClosed

namespace SemistableCompatibility
open SemistableCompatibility.SemistableWeightBox SemistableCompatibility.SemistableBoxTwist SemistableCompatibility.SemistableBoxTower SemistableCompatibility.SemistableBoxClosed
attribute [local instance] padicIntAlgebra₂
theorem semistable_bounded_monodromy_closed_of_laws (X : ∀ (p : ℕ) [Fact p.Prime], SemistablePeriodInputs p) : T.ClJ := by
  intro n p _ k P E ρb R ρ J lo hi hlh sit
  have hL := PadicHodge.local_admissibility_laws p
  obtain ⟨t, fd, L, u⟩ := sit
  have := t.1
  obtain ⟨j, hj⟩ := exists_ind t.2.1 t.2.2
  have m := fun r => mem_boxIdeal_iff (J := J) (lo := lo) (hi := hi) (r := r) hL (X p).law t fd u hj
  refine ⟨⟨(isRadical_iff_quotient_reduced _).1 fun r ⟨b, hb⟩ => (m r).2 fun z hz => ?_,
    fun r hr => (m r).2 fun z hz => ?_, fun x σ hσ => ?_⟩, fun j' hj' => ?_⟩
  · have := (m _).1 hb z hz
    rw [map_pow] at this
    exact eq_zero_of_pow_eq_zero this
  · have := (m _).1 hr z hz
    rw [map_mul, map_natCast] at this
    exact (coef_integers_of_finiteDimensional z.fd).1 _ this
  · obtain ⟨z, rfl⟩ := exists_finiteExtensionPoint_pt_eq t fd u x
    rw [box_iff_inBoxWithMonodromy hL (X p).law t z hj hσ, z.ker]
    exact ⟨SemistableBoxClosed.closed (X p) hL t fd u hj hlh z, fun s r hr => (m r).1 hr z s⟩
  · intro C _ _ f ff nil hf
    have m' := fun r => mem_boxIdeal_iff (J := J) (lo := lo) (hi := hi) (r := r) hL (X p).law t fd u hj'
    by_cases e : ∃ z₀ : FiniteExtensionPoint R, InBoxWithMonodromy z₀ ρ j' k P J lo hi
    · obtain ⟨z₀, h₀⟩ := e
      obtain ⟨I, A1, A2, AJ, -, w⟩ := tower (X p) hL t fd u hj' hlh h₀
      obtain ⟨f', rfl⟩ : ∃ f' : R.R →ₐ[ℤ_[p]] C, f'.toRingHom = f := ⟨⟨f, map_algebraMap_padicInt₃ f ((X p).fn C ff).1⟩, rfl⟩
      have w' := w C f' ff nil hf
      have l1 := (X p).lim _ _ I f' n _ _ _ (isOpen_localGaloisSubgroup hj' k) w' A1
      have l2 := (X p).lim _ _ I f' n _ _ _ (isOpen_localGaloisSubgroup hj' k) w' A2
      refine ⟨?_, ?_⟩
      · have := l1.2 J AJ
        rwa [psh_tw _ f'.commutes] at this
      · have := l2.1
        rwa [psh_detTwist _ f'.commutes, psh_tw _ f'.commutes] at this
    · have : f 1 = 0 := hf ((m' 1).2 fun y hy => (e ⟨y, hy⟩).elim)
      have hs := subsingleton_of_zero_eq_one (this.symm.trans (map_one f))
      have : Subsingleton (SemistablePeriodRing₂ p C) := by
        have := (aB (p := p) C).codomain_trivial
        infer_instance
      refine ⟨⟨0, 0, 0, fun _ _ => Subsingleton.elim _ _, Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩,
        ⟨0, 0, 0, fun _ _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
end SemistableCompatibility
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

namespace SemistableCompatibility.IdentityMatrixRankBound
variable {p : ℕ} [Fact p.Prime]
theorem rkJ_one (n i : ℕ) : rkJ (1 : Matrix (Fin n) (Fin n) ℤ) i = n := by
  simp [rkJ, Matrix.rank_one]

theorem rkLe_one {n : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    RkLe (1 : Matrix (Fin n) (Fin n) ℤ) M := by
  intro i r c
  have hc : n < rkJ (1 : Matrix (Fin n) (Fin n) ℤ) i + 1 := by rw [rkJ_one]; omega
  have hni : ¬ Function.Injective r := fun h => by
    have := Fintype.card_le_of_injective r h
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, r a = r b ∧ a ≠ b := by
    by_contra! h'
    exact hni fun a b e => h' a b e
  exact Matrix.det_zero_of_row_eq hne (funext fun x => by simp [Matrix.submatrix_apply, hab])
end SemistableCompatibility.IdentityMatrixRankBound

namespace SemistableCompatibility
open SemistableCompatibility.IdentityMatrixRankBound
theorem boxReg_of (hW : ∀ (p : ℕ) [Fact p.Prime], T.WeilDeligneLaws p) : T.BoxReg := fun n =>
  ⟨1, fun p _ lo hi k P σ => ⟨fun h => ⟨h, fun j hj => by
    obtain ⟨r, J₀, w⟩ := (hW p).ex n _ _ (localPullbackRep j σ) (h.1.2 j hj).1 le_rfl (h.1.2 j hj)
    exact ⟨r, _, w, rkLe_one _⟩⟩, fun h => h.1⟩⟩
end SemistableCompatibility
end
section

open Ideal
open scoped Nat
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin

namespace SemistableCompatibility
noncomputable section
namespace LogarithmCocycle
open PPowerRootsOfUnity CyclotomicCharacterNontrivial
variable {p : ℕ} [Fact p.Prime]

theorem logKummerCocycle_eq_kummerExponent_mul_t (A : Type) [CommRing A] [Algebra ℤ_[p] A] (g : Γ p) :
    logKummerCocycle A g = W.zB p A (padicKummerCocycle g) * tB p A := by
  rw [logKummerCocycle, log_teichmuller_kummer_eq_kummerExponent_mul_t, map_mul, map_mul, cM_alg, tB]; rfl

theorem nontrivial_bmaxPlus : Nontrivial (B0 p) := by
  have : CharZero (BdRPlus p) := (thD p).charZero
  exact (ιp (p := p)).domain_nontrivial
theorem eq_zero_of_map_padicInt_bmaxPlus_eq_zero {a : ℤ_[p]} (h : W.zB p ℤ_[p] a = 0) : a = 0 := by
  by_contra h0
  have := nontrivial_bmaxPlus (p := p)
  have h1 : IsUnit (W.zB p ℤ_[p] a) := isUnit_bmaxPlus_padicInt_of_ne_zero h0
  rw [h] at h1
  exact not_isUnit_zero h1
theorem kummerExponent_mul (g h : Γ p) : padicKummerCocycle (g * h) = padicKummerCocycle g + chi g * padicKummerCocycle h := by
  have h1 := logKummerCocycle_mul (p := p) (A := ℤ_[p]) g h
  rw [logKummerCocycle_eq_kummerExponent_mul_t, logKummerCocycle_eq_kummerExponent_mul_t, logKummerCocycle_eq_kummerExponent_mul_t, map_mul, W.σ_z, W.σ_t] at h1
  have h2 := eq_zero_of_t_mul_eq_zero₂ coef_padicInt₂ (W.zB p ℤ_[p] (padicKummerCocycle (g * h)) - W.zB p _ (padicKummerCocycle g) - W.zB p _ (padicKummerCocycle h) * W.zB p _ (chi g))
    (by linear_combination h1)
  refine sub_eq_zero.1 (eq_zero_of_map_padicInt_bmaxPlus_eq_zero ?_)
  simp only [map_sub, map_add, map_mul]
  linear_combination h2

theorem exists_degree_zero_kummerExponent_ne_zero {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) : ∃ g ∈ U, Deg g 0 0 ∧ padicKummerCocycle g ≠ 0 := by
  by_contra! hc
  obtain ⟨h, hh, h1⟩ := ex_chi hU
  have E : ∀ g ∈ U, (1 - chi h) * padicKummerCocycle g = padicKummerCocycle h * (1 - chi g) := fun g hg => by
    obtain ⟨k, hk⟩ : ∃ k, k = g * h * g⁻¹ * h⁻¹ := ⟨_, rfl⟩
    have e : g * h = k * (h * g) := by rw [hk]; group
    have kz : padicKummerCocycle k = 0 := hc k (hk ▸ mul_mem (mul_mem (mul_mem hg hh) (inv_mem hg)) (inv_mem hh))
      (hk ▸ deg_comm g h)
    have c1 : chi k = 1 := by
      have h2 := congrArg chi e
      rw [chi_mul, chi_mul, chi_mul] at h2
      have h3 : chi g * chi h ≠ 0 := mul_ne_zero (W.chi_ne g) (W.chi_ne h)
      exact (mul_right_cancel₀ h3 (by linear_combination -h2 : chi k * (chi g * chi h) = 1 * (chi g * chi h)))
    have h2 := congrArg padicKummerCocycle e
    rw [kummerExponent_mul, kummerExponent_mul, kummerExponent_mul, kz, c1] at h2
    linear_combination h2
  have h0 := eq_zero_of_invariant_of_add_mul_cK_eq_via_kummer (U := U) hU (b := W.bT p _ (W.zB p _ (1 - chi h)))
    (b' := W.bT p _ (W.zB p _ (padicKummerCocycle h) * tB p _))
    (fun g _ => by rw [W.σT_b, W.σ_z])
    (fun g hg => by
      have h2 := congrArg (W.zB p ℤ_[p]) (E g hg)
      simp only [map_mul] at h2
      rw [W.σT_b, ← map_mul, ← map_add, map_mul, W.σ_z, W.σ_t]
      refine congrArg _ ?_
      have h3 : cK g = W.zB p ℤ_[p] (padicKummerCocycle g) * tB p ℤ_[p] := logKummerCocycle_eq_kummerExponent_mul_t ℤ_[p] g
      rw [h3]
      simp only [map_sub, map_one] at h2 ⊢
      linear_combination tB p ℤ_[p] * h2)
  have h2 := eq_zero_of_map_padicInt_bmaxPlus_eq_zero (W.bT_injective coef_padicInt₂ (h0.trans (map_zero _).symm))
  exact h1 (sub_eq_zero.1 h2).symm

theorem c_ell (A : Type) [CommRing A] [Algebra ℤ_[p] A] (hA : Coef p A) (g : Γ p) :
    jD p A (ιp (cK g)) = iota p A (logKummerCocycle A g) := by
  have h1 := PadicHodge.nat.iota_x ℤ_[p] A (Algebra.ofId ℤ_[p] A) coef_padicInt₂ hA (cK g)
  rw [show (mx (Algebra.ofId ℤ_[p] A)).B (cK g) = logKummerCocycle A g from baseChange_logKummerCocycle _ g] at h1
  rw [h1, ← xD_jD_eq_jD (Algebra.ofId ℤ_[p] A), jD_iota_eq_io, coe_bmaxToDeRham_eq_iota]
end LogarithmCocycle

open LogarithmCocycle NilpotentMatrixExponential PPowerRootsOfUnity

variable (p : ℕ) [Fact p.Prime]

theorem nilpotentExp_laws : T.NilpotentExpLaws p where
  add _ _ _ M M' h hM hM' hc := nexp_add_of_commute M M' h hM hM' hc
  zero _ _ _ := nexp_zero_eq_one
  sum _ _ _ k M h := nexp_eq_sum_range M k h
  map _ _ _ _ f _ M h hM := nilpotentExp_map f M h hM
  expIntertwine _ _ _ _ M M' Y hM hM' h := nexp_mul_eq_mul_nexp_of_intertwine M M' Y hM hM' h
  facB _ _ _ i := ⟨fac_B i, fun hA => fac_D hA i⟩

theorem logCocycleLaws_holds₂ : T.LogCocycleLaws p where
  mul A _ _ g h := logKummerCocycle_mul g h
  phi A _ _ g := frobenius_logKummerCocycle g
  map A A' _ _ _ _ x g := baseChange_logKummerCocycle x g
  zt := ⟨padicKummerCocycle, fun A _ _ g => logKummerCocycle_eq_kummerExponent_mul_t A g, fun k => by
    obtain ⟨U, hU, h⟩ := CyclotomicCharacterNontrivial.ex_U (p := p) k
    exact ⟨U, hU, fun g hg => p_pow_dvd_kummerExponent_of_fixes_root (h g hg)⟩, fun _ hU => exists_degree_zero_kummerExponent_ne_zero hU⟩
  ell := by
    obtain ⟨l, l1, l2⟩ := PadicHodge.Z.ex_ell (p := p)
    refine ⟨l, ?_, fun A _ _ hA g => ?_⟩
    · have := l1 0
      simpa [sL, TruncatedLogSeries] using this
    · rw [jσ, l2, map_add, c_ell A hA]
end
end SemistableCompatibility
end
section

open scoped Matrix Nat
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods Polynomial SemistableCompatibility.SemiInvariantPeriodMatrix

namespace SemistableCompatibility.IteratedTaylorDegree
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}

theorem iter {P : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A)} {n0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (fN : P.map derivative = P * n0.map C) (k : ℕ) :
    P.map (⇑derivative)^[k] = P * (n0 ^ k).map C := by
  induction k with
  | zero => ext i j; simp
  | succ k ih =>
    have e : P.map (⇑derivative)^[k + 1] = (P.map (⇑derivative)^[k]).map derivative :=
      Matrix.ext fun i j => Function.iterate_succ_apply' _ _ _
    rw [e, ih, d_mulC, fN, pow_succ', Matrix.map_mul, Matrix.mul_assoc]

theorem deg_bd (P : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A)) : ∃ k, ∀ i j, (P i j).natDegree < k :=
  ⟨Finset.univ.sup (fun ij : Fin n × Fin n => (P ij.1 ij.2).natDegree) + 1, fun i j =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun ij : Fin n × Fin n => (P ij.1 ij.2).natDegree)
      (Finset.mem_univ (i, j)))⟩

theorem nil (hA : Coef p A) {c : ℕ} {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A)} {n0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (h : P * Q = tSp p A ^ c • (1 : Matrix (Fin n) (Fin n) _)) (fN : P.map derivative = P * n0.map C) {k : ℕ}
    (hk : ∀ i j, (P i j).natDegree < k) : n0 ^ k = 0 := by
  have ht := SemiInvariantPeriodMatrix.t_pow_mem_nonZeroDivisors₄ hA c
  have e : P * (n0 ^ k).map C = 0 := by
    rw [← iter fN k]; exact Matrix.ext fun i j => iterate_derivative_eq_zero (hk i j)
  have e2 : tSp p A ^ c • (n0 ^ k).map C = tSp p A ^ c • (0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)).map C := by
    rw [← Matrix.one_mul ((n0 ^ k).map C), ← Matrix.smul_mul, ← GaloisInvariantsOfPeriods.swap ht h, Matrix.mul_assoc, e]; simp
  exact SemiInvariantPeriodMatrix.C_inj (GaloisInvariantsOfPeriods.smul_cancel ht e2)

theorem coeff_m (hE : T.NilpotentExpLaws p) {P : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A)} {n0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (fN : P.map derivative = P * n0.map C) (a b : Fin n) (m : ℕ) :
    (P a b).coeff m = Ring.inverse ((m ! : ℕ) : BmaxPlusWithCoefficients p A) * ((P.map fun f => f.coeff 0) * n0 ^ m) a b := by
  have e := congrArg (fun M => (M a b).coeff 0) (iter fN m)
  simp only [Matrix.map_apply, coeff_iterate_derivative, Matrix.mul_apply, finsetSum_coeff, coeff_mul_C] at e
  rw [zero_add, Nat.descFactorial_self, nsmul_eq_mul] at e
  rw [Matrix.mul_apply]; simp only [Matrix.map_apply]
  rw [← e, ← mul_assoc, Ring.inverse_mul_cancel _ (hE.facB A m).1, one_mul]

theorem fac_S (hE : T.NilpotentExpLaws p) (i : ℕ) : IsUnit ((i ! : ℕ) : SemistablePeriodRing₂ p A) := by
  simpa using (hE.facB A i).1.map (C : BmaxPlusWithCoefficients p A →+* SemistablePeriodRing₂ p A)
theorem inv_S (hE : T.NilpotentExpLaws p) (i : ℕ) :
    Ring.inverse ((i ! : ℕ) : SemistablePeriodRing₂ p A) = C (Ring.inverse ((i ! : ℕ) : BmaxPlusWithCoefficients p A)) := by
  rw [NilpotentMatrixExponential.map_inv C (hE.facB A i).1, map_natCast]
theorem powC (n0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (i : ℕ) : (n0.map C) ^ i = (n0 ^ i).map C :=
  (map_pow (C : BmaxPlusWithCoefficients p A →+* SemistablePeriodRing₂ p A).mapMatrix n0 i).symm

theorem taylor (hE : T.NilpotentExpLaws p) {P : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A)} {n0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (fN : P.map derivative = P * n0.map C) {k : ℕ} (hk : ∀ i j, (P i j).natDegree < k) :
    P = (P.map fun f => C (f.coeff 0)) * ∑ i ∈ Finset.range k,
      Ring.inverse ((i ! : ℕ) : SemistablePeriodRing₂ p A) • ((X : SemistablePeriodRing₂ p A) • n0.map C) ^ i := by
  have hT : ∀ i, (P.map fun f => C (f.coeff 0)) * (Ring.inverse ((i ! : ℕ) : SemistablePeriodRing₂ p A) •
      ((X : SemistablePeriodRing₂ p A) • n0.map C) ^ i) = Matrix.of fun a b =>
        C (Ring.inverse ((i ! : ℕ) : BmaxPlusWithCoefficients p A) * ((P.map fun f => f.coeff 0) * n0 ^ i) a b) * X ^ i := fun i => by
    rw [_root_.smul_pow, powC, inv_S hE, Matrix.mul_smul, Matrix.mul_smul]
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [Matrix.mul_sum, Finset.sum_congr rfl fun i _ => hT i]
  ext a b m
  rw [Matrix.sum_apply, finsetSum_coeff]
  simp only [Matrix.of_apply, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hm
  · exact coeff_m hE fN a b m
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hk a b) (not_lt.1 (Finset.mem_range.not.1 hm)))
end
end SemistableCompatibility.IteratedTaylorDegree
end
section

open scoped Matrix Nat
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods Polynomial SemistableCompatibility.SemiInvariantPeriodMatrix SemistableCompatibility.IteratedTaylorDegree

namespace SemistableCompatibility.MonodromyExponential
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n m : ℕ}

section gen
variable {R : Type} [CommRing R]
theorem ex_comm (hE : T.NilpotentExpLaws p) (hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) {U V : Matrix (Fin n) (Fin n) R}
    (hU : IsNilpotent U) (hV : IsNilpotent V) (hc : Commute U V) : nilpotentExp U * nilpotentExp V = nilpotentExp V * nilpotentExp U := by
  rw [← hE.add R n U V hf hU hV hc, add_comm, hE.add R n V U hf hV hU hc.symm]
theorem ex_inv (hE : T.NilpotentExpLaws p) (hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) {U : Matrix (Fin n) (Fin n) R}
    (hU : IsNilpotent U) : nilpotentExp U * nilpotentExp (-U) = 1 := by
  rw [← hE.add R n U (-U) hf hU hU.neg (Commute.neg_right (Commute.refl U)), add_neg_cancel, hE.zero]
end gen

theorem isNilpotent_smul_map_C {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (hN : IsNilpotent N) (s : SemistablePeriodRing₂ p A) :
    IsNilpotent (s • N.map C) := by
  obtain ⟨k, hk⟩ := hN
  exact ⟨k, by rw [_root_.smul_pow, powC, hk]; simp⟩
theorem commute_smul_map_C (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) (s s' : SemistablePeriodRing₂ p A) : Commute (s • N.map C) (s' • N.map C) :=
  ((Commute.refl _).smul_left s).smul_right s'

theorem map_gSp_nexp (hE : T.NilpotentExpLaws p) (g : Γ p) {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (hN : IsNilpotent N)
    (hg : N.map (gB A g) = N) :
    (nilpotentExp ((X : SemistablePeriodRing₂ p A) • N.map C)).map (galoisActionPolynomial A g) = nilpotentExp ((X : SemistablePeriodRing₂ p A) • N.map C) * nilpotentExp (C (logKummerCocycle A g) • N.map C) := by
  rw [hE.map _ _ (galoisActionPolynomial A g) n _ (fac_S hE) (isNilpotent_smul_map_C hN X)]
  have e : ((X : SemistablePeriodRing₂ p A) • N.map C).map (galoisActionPolynomial A g) = (X : SemistablePeriodRing₂ p A) • N.map C + C (logKummerCocycle A g) • N.map C := by
    refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun hg i) j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, gSp_X, gSp_C] at this ⊢
    rw [this]; ring
  rw [e, hE.add _ _ _ _ (fac_S hE) (isNilpotent_smul_map_C hN X) (isNilpotent_smul_map_C hN _) (commute_smul_map_C N _ _)]

theorem rexp_map_C_eq_nilpotentExp (hE : T.NilpotentExpLaws p) (g : Γ p) {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (hN : IsNilpotent N) :
    (rexp N g).map C = nilpotentExp (C (logKummerCocycle A g) • N.map C) := by
  have hN' : IsNilpotent (logKummerCocycle A g • N) := by
    obtain ⟨k, hk⟩ := hN; exact ⟨k, by rw [_root_.smul_pow, hk, smul_zero]⟩
  rw [rexp, hE.map _ _ C n _ (fun i => (hE.facB A i).1) hN']
  congr 1; ext i j; simp

theorem ofN (hE : T.NilpotentExpLaws p) (H : Subgroup (Γ p)) (d : ℕ) (ρ : Γ p → GL (Fin n) A)
    (P : Matrix (Fin n) (Fin d) (BmaxPlusWithCoefficients p A)) (N : Matrix (Fin d) (Fin d) (BmaxPlusWithCoefficients p A)) (hN : IsNilpotent N)
    (hg : ∀ g ∈ H, N.map (gB A g) = N) (hP : ∀ g ∈ H, (ρ g).val.map (aB A) * P.map (gB A g) = P * rexp N g) :
    HasInvariantPeriodColumns H ρ (P.map C * nilpotentExp (-((X : SemistablePeriodRing₂ p A) • N.map C))) := fun g hg' => by
  have e1 : -((X : SemistablePeriodRing₂ p A) • N.map C) = (X : SemistablePeriodRing₂ p A) • (-N).map C := Matrix.ext fun i j => by simp
  have hg2 : (-N).map (gB A g) = -N := Matrix.ext fun i j => by
    have := congrFun (congrFun (hg g hg') i) j
    simp only [Matrix.map_apply, Matrix.neg_apply, map_neg] at this ⊢
    rw [this]
  have hPg : (P.map C).map (galoisActionPolynomial A g) = (P.map (gB A g)).map C := Matrix.ext fun i j => gSp_C g _
  have hρP : (ρ g).val.map (coeffToPolynomialPeriods p A) * (P.map (gB A g)).map C =
      P.map C * nilpotentExp ((-C (logKummerCocycle A g)) • (-N).map C) := by
    have e2 := congrArg (fun M => M.map (C : BmaxPlusWithCoefficients p A →+* SemistablePeriodRing₂ p A)) (hP g hg')
    simp only [Matrix.map_mul] at e2
    have e3 : (ρ g).val.map (coeffToPolynomialPeriods p A) * (P.map (gB A g)).map C =
        (((ρ g).val.map (aB A) * P.map (gB A g) : Matrix (Fin n) (Fin d) (BmaxPlusWithCoefficients p A))).map C :=
      Matrix.map_mul.symm
    rw [e3, e2, rexp_map_C_eq_nilpotentExp hE g hN]
    congr 2
    exact Matrix.ext fun i j => by simp
  have hcomm : nilpotentExp ((-C (logKummerCocycle A g)) • (-N).map C) * nilpotentExp ((X : SemistablePeriodRing₂ p A) • (-N).map C) =
      nilpotentExp ((X : SemistablePeriodRing₂ p A) • (-N).map C) * nilpotentExp ((-C (logKummerCocycle A g)) • (-N).map C) :=
    ex_comm hE (fac_S hE) (isNilpotent_smul_map_C hN.neg (-C (logKummerCocycle A g))) (isNilpotent_smul_map_C hN.neg (X : SemistablePeriodRing₂ p A)) (commute_smul_map_C (-N) (-C (logKummerCocycle A g)) X)
  have hinv : nilpotentExp ((-C (logKummerCocycle A g)) • (-N).map C) * nilpotentExp (C (logKummerCocycle A g) • (-N).map C) = 1 := by
    have := ex_inv hE (fac_S hE) (isNilpotent_smul_map_C hN.neg (-C (logKummerCocycle A g)))
    rw [show -((-C (logKummerCocycle A g)) • (-N).map C) = C (logKummerCocycle A g) • (-N).map C by rw [neg_smul, neg_neg]] at this
    exact this
  show (ρ g).val.map (coeffToPolynomialPeriods p A) * (P.map C * nilpotentExp (-((X : SemistablePeriodRing₂ p A) • N.map C))).map (galoisActionPolynomial A g) =
    P.map C * nilpotentExp (-((X : SemistablePeriodRing₂ p A) • N.map C))
  rw [e1, Matrix.map_mul, hPg, map_gSp_nexp hE g hN.neg hg2, ← Matrix.mul_assoc, hρP, Matrix.mul_assoc,
    ← Matrix.mul_assoc (nilpotentExp _) (nilpotentExp _), hcomm, Matrix.mul_assoc (nilpotentExp _), hinv, Matrix.mul_one]
end
end SemistableCompatibility.MonodromyExponential
end
section

open scoped Matrix Nat
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods Polynomial SemistableCompatibility.SemiInvariantPeriodMatrix SemistableCompatibility.IteratedTaylorDegree SemistableCompatibility.MonodromyExponential

namespace SemistableCompatibility.GaloisFrobeniusCompat
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mul_nilpotentExp_cancel (hE : T.NilpotentExpLaws p) {R : Type} [CommRing R] (hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) {n m : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (hM : IsNilpotent M) {X0 Y0 : Matrix (Fin m) (Fin n) R}
    (h : X0 * nilpotentExp M = Y0 * nilpotentExp M) : X0 = Y0 := by
  have e := congrArg (· * nilpotentExp (-M)) h
  simp only [Matrix.mul_assoc, ex_inv hE hf hM, Matrix.mul_one] at e
  exact e

variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}

theorem gal (hE : T.NilpotentExpLaws p) {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) A} {P0 n0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (hn : IsNilpotent n0) (hfix : ∀ g ∈ H, n0.map (gB A g) = n0)
    (h1 : HasInvariantPeriodColumns H ρ (P0.map C * nilpotentExp ((X : SemistablePeriodRing₂ p A) • n0.map C))) :
    ∀ g ∈ H, (ρ g).val.map (aB A) * P0.map (gB A g) = P0 * rexp (-n0) g := fun g hg => by
  have key := h1 g hg
  have hPg : (P0.map C).map (galoisActionPolynomial A g) = (P0.map (gB A g)).map C := Matrix.ext fun i j => gSp_C g _
  rw [Matrix.map_mul, hPg, map_gSp_nexp hE g hn (hfix g hg)] at key
  have hV := isNilpotent_smul_map_C hn (C (logKummerCocycle A g))
  have hM := isNilpotent_smul_map_C hn (X : SemistablePeriodRing₂ p A)
  have k2 : (ρ g).val.map (coeffToPolynomialPeriods p A) * (P0.map (gB A g)).map C * nilpotentExp ((X : SemistablePeriodRing₂ p A) • n0.map C) =
      P0.map C * nilpotentExp (-(C (logKummerCocycle A g) • n0.map C)) * nilpotentExp ((X : SemistablePeriodRing₂ p A) • n0.map C) := by
    calc _ = (ρ g).val.map (coeffToPolynomialPeriods p A) * (P0.map (gB A g)).map C * nilpotentExp ((X : SemistablePeriodRing₂ p A) • n0.map C) *
          (nilpotentExp (C (logKummerCocycle A g) • n0.map C) * nilpotentExp (-(C (logKummerCocycle A g) • n0.map C))) := by
            rw [ex_inv hE (fac_S hE) hV, Matrix.mul_one]
      _ = P0.map C * nilpotentExp ((X : SemistablePeriodRing₂ p A) • n0.map C) * nilpotentExp (-(C (logKummerCocycle A g) • n0.map C)) := by
            rw [← key]; simp only [Matrix.mul_assoc]
      _ = _ := by
            rw [Matrix.mul_assoc, ex_comm hE (fac_S hE) hM hV.neg (commute_smul_map_C n0 _ _).neg_right, ← Matrix.mul_assoc]
  have k3 := mul_nilpotentExp_cancel hE (fac_S hE) hM k2
  refine SemiInvariantPeriodMatrix.C_inj ?_
  have e3 : (((ρ g).val.map (aB A) * P0.map (gB A g) : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A))).map C =
      (ρ g).val.map (coeffToPolynomialPeriods p A) * (P0.map (gB A g)).map C := Matrix.map_mul
  have e4 : ((P0 * rexp (-n0) g : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A))).map C =
      P0.map C * (rexp (-n0) g).map C := Matrix.map_mul
  rw [e3, e4, rexp_map_C_eq_nilpotentExp hE g hn.neg, k3]
  congr 2
  exact Matrix.ext fun i j => by simp

theorem phi (hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (K : PadicCoeffField p) (n c : ℕ)
    (ρ : Γ p → GL (Fin n) A) (P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A)), FF p A → FiniteDimensional ℚ_[p] K →
    HasInvariantPeriodColumns K.fixingSubgroup ρ P → P * Q = tSp p A ^ c • (1 : Matrix (Fin n) (Fin n) _) →
    ∃ (a : GL (Fin n) (BmaxPlusWithCoefficients p A)) (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)), P.map (fSp p A) = P * a.val.map C ∧
      (P.map fun f => derivative f) = -(P * N.map C) ∧ IsNilpotent N ∧
      N * a.val = (p : BmaxPlusWithCoefficients p A) • (a.val * N.map (fB A)) ∧
      (∀ i j, a.val i j ∈ K0 A K ∧ a⁻¹.val i j ∈ K0 A K ∧ N i j ∈ K0 A K) ∧
      P = (P.map fun f => C (f.coeff 0)) * nilpotentExp (-((X : SemistablePeriodRing₂ p A) • N.map C)) ∧
      ∀ g ∈ K.fixingSubgroup, (ρ g).val.map (aB A) * (P.map fun f => f.coeff 0).map (gB A g) =
        (P.map fun f => f.coeff 0) * rexp N g := by
  intro A _ _ K n c ρ P Q hF hK h1 h
  obtain ⟨a0, b0, n0, hK0, fA, hab, fN⟩ := SemiInvariantPeriodMatrix.per hC hF h1 h
  have hA := (BreuilKisin.fn p A hF).1
  have ht := SemiInvariantPeriodMatrix.t_pow_mem_nonZeroDivisors₄ hA c
  obtain ⟨k, hk⟩ := deg_bd P
  have hnil := nil hA h fN hk
  have hI := BreuilKisin.iv' p A K hF hK
  have hpc : IsUnit ((p : BmaxPlusWithCoefficients p A) ^ c) := (PadicHodge.isUnit_p_bmaxPlusWithCoefficients (A := A)).pow c
  have h' : a0 * (Ring.inverse ((p : BmaxPlusWithCoefficients p A) ^ c) • b0) = 1 := by
    rw [Matrix.mul_smul, hab, smul_smul, Ring.inverse_mul_cancel _ hpc, one_smul]
  let a : GL (Fin n) (BmaxPlusWithCoefficients p A) := ⟨a0, _, h', mul_eq_one_comm.1 h'⟩
  have hmC : ∀ M : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A), (-M).map C = -(M.map C) := fun M =>
    Matrix.ext fun i j => by simp
  have l1 : (P.map (fSp p A)).map derivative =
      (p : SemistablePeriodRing₂ p A) • (P * ((a0 * n0.map (fB A) : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A))).map C) := by
    have e : (P.map (fSp p A)).map derivative = (p : SemistablePeriodRing₂ p A) • (P.map derivative).map (fSp p A) :=
      Matrix.ext fun i j => derivative_fSp _
    have e2 : (n0.map C).map (fSp p A) = (n0.map (fB A)).map C := Matrix.ext fun i j => fSp_C _
    rw [e, fN, Matrix.map_mul, fA, e2, Matrix.mul_assoc, ← Matrix.map_mul]
  have l2 : (P * a0.map C).map derivative = P * ((n0 * a0 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A))).map C := by
    rw [d_mulC, fN, Matrix.mul_assoc, ← Matrix.map_mul]
  have l3 : n0 * a0 = (p : BmaxPlusWithCoefficients p A) • (a0 * n0.map (fB A)) := by
    refine SemiInvariantPeriodMatrix.C_inj (GaloisInvariantsOfPeriods.left_cancel ht h ?_)
    have hsC : ∀ M : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A), ((p : BmaxPlusWithCoefficients p A) • M).map C = (p : SemistablePeriodRing₂ p A) • M.map C :=
      fun M => Matrix.ext fun i j => by simp
    rw [← l2, ← fA, l1, hsC, Matrix.mul_smul]
  have e1 : -((X : SemistablePeriodRing₂ p A) • (-n0).map C) = (X : SemistablePeriodRing₂ p A) • n0.map C := by rw [hmC, smul_neg, neg_neg]
  have hpow : ((X : SemistablePeriodRing₂ p A) • n0.map C) ^ k = 0 := by rw [_root_.smul_pow, powC, hnil]; simp
  have e6 : P = (P.map fun f => C (f.coeff 0)) * nilpotentExp (-((X : SemistablePeriodRing₂ p A) • (-n0).map C)) := by
    rw [e1, hE.sum _ n k _ hpow]
    exact taylor hE fN hk
  refine ⟨a, -n0, fA, ?_, (show IsNilpotent n0 from ⟨k, hnil⟩).neg, ?_, fun i j => ⟨(hK0 i j).1, ?_, ?_⟩, e6, ?_⟩
  · show P.map derivative = _
    rw [fN, hmC, Matrix.mul_neg, neg_neg]
  · show -n0 * a0 = (p : BmaxPlusWithCoefficients p A) • (a0 * (-n0).map (fB A))
    rw [Matrix.neg_mul, l3, show (-n0).map (fB A) = -(n0.map (fB A)) from Matrix.ext fun i j => by simp,
      Matrix.mul_neg, smul_neg]
  · refine mem_KS_of_p_pow_mul_mem (c := c) ?_
    show (p : BmaxPlusWithCoefficients p A) ^ c * (Ring.inverse ((p : BmaxPlusWithCoefficients p A) ^ c) * b0 i j) ∈ CoefficientUnramifiedSubring A K
    rw [← mul_assoc, Ring.mul_inverse_cancel _ hpc, one_mul]
    exact (hK0 i j).2.1
  · exact (CoefficientUnramifiedSubring A K).neg_mem (hK0 i j).2.2
  · have hfix : ∀ g ∈ K.fixingSubgroup, n0.map (gB A g) = n0 := fun g hg =>
      Matrix.ext fun i j => (hI.fix _ (hK0 i j).2.2).2.2 g hg
    have h1' : HasInvariantPeriodColumns K.fixingSubgroup ρ ((P.map fun f => f.coeff 0).map C * nilpotentExp ((X : SemistablePeriodRing₂ p A) • n0.map C)) := by
      have e7 := e6
      rw [e1] at e7
      rw [show (P.map fun f => f.coeff 0).map C = (P.map fun f => C (f.coeff 0)) from rfl, ← e7]
      exact h1
    exact GaloisFrobeniusCompat.gal hE ⟨k, hnil⟩ hfix h1'
end
end SemistableCompatibility.GaloisFrobeniusCompat
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W BreuilKisin BreuilKisin.GaloisInvariantsOfPeriods Polynomial SemistableCompatibility.SemiInvariantPeriodMatrix

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace PeriodMatrixDerivativeIndependence

theorem theta (hC : T.LogCocycleLaws p) : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] (H : Subgroup (Γ p)) (n d' h : ℕ)
    (ρ : Γ p → GL (Fin n) A) (P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p A))
    (P' : Matrix (Fin n) (Fin d') (SemistablePeriodRing₂ p A)) (Q' : Matrix (Fin d') (Fin n) (SemistablePeriodRing₂ p A)), FF p A →
    IsOpen (H : Set (Γ p)) → HasInvariantPeriodColumns H ρ P → HasInvariantPeriodColumns H ρ P' → P * Q = tSp p A ^ h • (1 : Matrix (Fin n) (Fin n) _) →
    P' * Q' = tSp p A ^ h • (1 : Matrix (Fin n) (Fin n) _) →
    (P.map fun f => derivative f : Matrix (Fin n) (Fin n) _) * Q =
      (P'.map fun f => derivative f : Matrix (Fin n) (Fin d') _) * Q' := by
  intro A _ _ H n d' h ρ P Q P' Q' hF hH h1 h2 e e'
  obtain ⟨K, hK, hle, -⟩ := BreuilKisin.ART.ex_N hH
  have hA := (BreuilKisin.fn p A hF).1
  have ht := SemiInvariantPeriodMatrix.t_pow_mem_nonZeroDivisors₄ hA h
  obtain ⟨m, -, hm⟩ := semi_mat hC hF (K := K) (Q * P') fun g hg =>
    GaloisInvariantsOfPeriods.quot_semi ht (galoisActionPolynomial A g) e (g_t g h) (h1 g (hle hg)) (by rw [one_smul]; exact h2 g (hle hg))
  have eP : P' = P * m.map C := GaloisInvariantsOfPeriods.smul_cancel ht (by
    rw [← Matrix.mul_smul, ← hm, ← Matrix.mul_assoc, e, Matrix.smul_mul, Matrix.one_mul])
  have eQ : m.map C * Q' = Q := GaloisInvariantsOfPeriods.left_cancel ht e (by rw [← Matrix.mul_assoc, ← eP, e', e])
  show P.map derivative * Q = P'.map derivative * Q'
  rw [eP, d_mulC, Matrix.mul_assoc, eQ]
end PeriodMatrixDerivativeIndependence

theorem ivP (hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) : T.PeriodInvariants₂ p where
  inv := fun A _ _ K d b hF hK h => by
    have := hK
    exact SemiInvariantPeriodPolynomials.inv hC hF d b h
  phi := GaloisFrobeniusCompat.phi hE hC
  ofN := fun A _ _ H n d ρ P N hN hg hP => MonodromyExponential.ofN hE H d ρ P N hN hg hP
  theta := PeriodMatrixDerivativeIndependence.theta hC
end
end SemistableCompatibility
end
