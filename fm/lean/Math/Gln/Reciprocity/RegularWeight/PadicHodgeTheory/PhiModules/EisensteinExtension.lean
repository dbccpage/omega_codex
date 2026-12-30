import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenTraceBound
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PhiModules.AbstractAnnuli
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
section

open Polynomial

namespace PhiModuleTheory.C.EisensteinRamifiedExtension
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

theorem eis_irr {e : ℕ} (he : 0 < e) :
    Irreducible (X ^ e - C (p : ℚ_[p]) : ℚ_[p][X]) := by
  have hp : (p : ℕ).Prime := Fact.out
  have hM : (X ^ e - C (p : ℤ_[p]) : ℤ_[p][X]).Monic := monic_X_pow_sub_C _ he.ne'
  have hI : Ideal.IsPrime (Ideal.span {(p : ℤ_[p])}) :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2 PadicInt.prime_p
  have hE : (X ^ e - C (p : ℤ_[p]) : ℤ_[p][X]).IsEisensteinAt (Ideal.span {(p : ℤ_[p])}) := by
    refine hM.isEisensteinAt_of_mem_of_notMem hI.ne_top ?_ ?_
    · intro n hn
      rw [natDegree_X_pow_sub_C] at hn
      rw [coeff_sub, coeff_X_pow, if_neg hn.ne, coeff_C]
      split_ifs
      · simp
      · simp
    · rw [coeff_sub, coeff_X_pow, if_neg he.ne, coeff_C_zero, zero_sub, neg_mem_iff, pow_two,
        Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton]
      intro h
      have h2 : (p : ℤ_[p]) * p ∣ p * 1 := by simpa using h
      rw [mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)] at h2
      exact PadicInt.prime_p.not_isUnit (isUnit_of_dvd_one h2)
  have hirr := hE.irreducible hI hM.isPrimitive (by rw [natDegree_X_pow_sub_C]; exact he)
  have := (hM.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[p])).1 hirr
  simpa using this

theorem exists_field_root_prime (e : ℕ) (he : 0 < e) : ∃ (E : PadicCoeffField p) (ϖ : OE E), PhiModuleTheory.I.IsRootOfPrimeExtension p E e ϖ := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qp p) he
  have hn : ‖w‖ ≤ 1 := by
    have h1 : ‖w‖ ^ e ≤ 1 := by
      rw [← norm_pow, hw]; exact (natCast_mem (OE (⊥ : PadicCoeffField p)) p).2
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) he.ne').1 h1
  have hmem : w ∈ (IntermediateField.adjoin ℚ_[p] {w} : PadicCoeffField p) :=
    IntermediateField.subset_adjoin _ _ rfl
  refine ⟨IntermediateField.adjoin ℚ_[p] {w}, ⟨w, hmem, hn⟩, he, Subtype.ext (by simpa using hw),
    rfl, ?_⟩
  have hmin : (X ^ e - C (p : ℚ_[p]) : ℚ_[p][X]) = minpoly ℚ_[p] w :=
    minpoly.eq_of_irreducible_of_monic (eis_irr he) (by simp [hw]) (monic_X_pow_sub_C _ he.ne')
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral w), ← hmin,
    natDegree_X_pow_sub_C]

end PhiModuleTheory.C.EisensteinRamifiedExtension
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C.RowEigenvectorStep
open Matrix
variable {p : ℕ} {F : Type} [NormedField F]

theorem uniformizerPow_zero_eq_one (A : AnnulusRings p F) : A.pw 0 = 1 := by simp [AnnulusRings.pw]
theorem uniformizerPow_add₂ (A : AnnulusRings p F) (a b : ℤ) : A.pw (a + b) = A.pw a * A.pw b := by
  simp [AnnulusRings.pw, _root_.zpow_add, map_mul]
theorem pw_neg_mul_pw_eq_one (A : AnnulusRings p F) (a : ℤ) : A.pw (-a) * A.pw a = 1 := by
  rw [← uniformizerPow_add₂, neg_add_cancel, uniformizerPow_zero_eq_one]
theorem uniformizerPow_pow₂ (A : AnnulusRings p F) (a : ℤ) (N : ℕ) : A.pw a ^ N = A.pw (a * N) := by
  induction N with
  | zero => simp [uniformizerPow_zero_eq_one]
  | succ N ih => rw [pow_succ, ih, ← uniformizerPow_add₂]; congr 1; push_cast; ring

section ext
variable {A A' : AnnulusRings p F} {m : ℕ} (X : RootExtensionData A A' m)
theorem frobenius_extensionMap (f : A.B) : A'.fa (X.β f) = X.β1 (A.fa f) := by
  change A'.φ (A'.a2 (X.β f)) = X.β1 (A.φ (A.a2 f))
  rw [X.a2, X.φ]
theorem extension_uniformizerPow_one : X.β1 (A.pw 1) = A'.pw m := by
  have h := X.a1 (A.π : A.B)
  rw [X.π, map_pow] at h
  simp only [AnnulusRings.pw, zpow_one, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
  exact h.symm
end ext

noncomputable def latMat (A : AnnulusRings p F) {n : ℕ} (u : A.B1) (S S' : Matrix (Fin n) (Fin n) A.B) :
    Matrix (Fin n) (Fin n) A.B1 := u • (S'.map A.a1 * S.map A.fa)

section mat
variable {A : AnnulusRings p F} {n h : ℕ} {t : A.B} {S S' : Matrix (Fin n) (Fin n) A.B}

theorem map_hom {R T : Type} [CommRing R] [CommRing T] (f : R →+* T)
    {M N : Matrix (Fin n) (Fin n) R} {c : R} (e : M * N = c • 1) :
    M.map f * N.map f = f c • 1 := by
  have := congrArg (fun Z => Z.map f) e
  simp only [Matrix.map_mul] at this
  rw [this]
  ext i j
  simp [Matrix.one_apply]
  split_ifs <;> simp

theorem det_units {R : Type} [CommRing R] {M N : Matrix (Fin n) (Fin n) R} {c : R}
    (e : M * N = c • 1) (hc : IsUnit c) : IsUnit M.det ∧ IsUnit N.det := by
  have d := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at d
  have hu : IsUnit (M.det * N.det) := d ▸ hc.pow _
  exact ⟨isUnit_of_mul_isUnit_left hu, isUnit_of_mul_isUnit_right hu⟩

theorem uniformizerPow_isUnit (A : AnnulusRings p F) (a : ℤ) : IsUnit (A.pw a) :=
  IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact pw_neg_mul_pw_eq_one A a)

theorem isUnit_frobenius_pow (ht : A.fa t = A.pw 1 * A.a1 t) (hu : IsUnit (A.a1 t)) :
    IsUnit (A.fa (t ^ h)) := by
  rw [map_pow, ht]; exact ((uniformizerPow_isUnit A 1).mul hu).pow _

theorem latMat_unit {v : A.B1} (hv : v * A.a1 t ^ h = 1) (ht : A.fa t = A.pw 1 * A.a1 t)
    (hu : IsUnit (A.a1 t)) (hS : S * S' = t ^ h • 1) : IsUnit (latMat A v S S').det := by
  have c1 := det_units (map_hom A.a1 hS) (by rw [map_pow]; exact hu.pow _)
  have c2 := det_units (map_hom A.fa hS) (isUnit_frobenius_pow ht hu)
  rw [latMat, Matrix.det_smul, Matrix.det_mul]
  exact ((IsUnit.of_mul_eq_one _ hv).pow _).mul (c1.2.mul c2.1)

theorem latMat_mul {v : A.B1} (hv : v * A.a1 t ^ h = 1) (hS : S * S' = t ^ h • 1) :
    S.map A.a1 * latMat A v S S' = S.map A.fa := by
  have c1 := map_hom A.a1 hS
  rw [latMat, Matrix.mul_smul, ← Matrix.mul_assoc, c1, map_pow, Matrix.smul_mul, Matrix.one_mul,
    smul_smul, hv, one_smul]

variable {A' : AnnulusRings p F} {m : ℕ} (X : RootExtensionData A A' m)

theorem row_eig {R : Type} [CommRing R] {Y Y' Z' D : Matrix (Fin n) (Fin n) R} {c w : R}
    (hc : IsUnit c) (e1 : Y * Y' = c • 1) (e2 : (Y * D) * Z' = (w * c) • 1) : D * Z' = w • Y' := by
  obtain ⟨c', hc'⟩ := hc.exists_left_inv
  have e3 : (c' • Y') * Y = 1 := mul_eq_one_comm.1 (show Y * (c' • Y') = 1 by
    rw [Matrix.mul_smul, e1, smul_smul, hc', one_smul])
  calc D * Z' = ((c' • Y') * Y) * (D * Z') := by rw [e3, Matrix.one_mul]
    _ = (c' • Y') * ((Y * D) * Z') := by simp only [Matrix.mul_assoc]
    _ = w • Y' := by
      rw [e2, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        show w * c * c' = w by linear_combination w * hc']

theorem step (ht : A.fa t = A.pw 1 * A.a1 t) (hu : IsUnit (A.a1 t)) (hS : S * S' = t ^ h • 1)
    {v : A.B1} (hv : v * A.a1 t ^ h = 1) (k : Fin n → ℤ) (U : Matrix (Fin n) (Fin n) A'.B)
    (hU : IsUnit U.det)
    (hH : A'.Homo (Matrix.diagonal fun i => A'.pw (-k i)) ((latMat A v S S').map X.β1) U) :
    ∃ S1' : Matrix (Fin n) (Fin n) A'.B, (S.map X.β * U) * S1' = X.β t ^ h • 1 ∧
      A'.fa (X.β t) = A'.pw m * A'.a1 (X.β t) ∧ IsUnit (A'.a1 (X.β t)) ∧
      (∀ i j, A'.fa ((S.map X.β * U) i j) = A'.pw (-k j) * A'.a1 ((S.map X.β * U) i j)) ∧
      ∀ i j, A'.fa (S1' i j) = A'.pw (k i + m * h) * A'.a1 (S1' i j) := by
  have hB := map_hom X.β hS
  have hta : A'.fa (X.β t) = A'.pw m * A'.a1 (X.β t) := by
    rw [frobenius_extensionMap, ht, map_mul, extension_uniformizerPow_one, X.a1]
  have htu : IsUnit (A'.a1 (X.β t)) := by rw [X.a1]; exact hu.map _
  have e0 : (S.map X.β).map A'.a1 = (S.map A.a1).map X.β1 := by
    ext i j; simp [X.a1]
  have e1 : (S.map X.β).map A'.fa = (S.map A.fa).map X.β1 := by
    ext i j; simp [frobenius_extensionMap]
  have hm := congrArg (fun Z => Z.map X.β1) (latMat_mul hv hS)
  simp only [Matrix.map_mul] at hm
  have e2 : (S.map X.β * U).map A'.fa =
      (S.map X.β * U).map A'.a1 * Matrix.diagonal fun i => A'.pw (-k i) := by
    rw [Matrix.map_mul, Matrix.map_mul, e1, e0, ← hm, Matrix.mul_assoc, hH, Matrix.mul_assoc]
  have hUU : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv _ hU
  have hS1 : (S.map X.β * U) * (U⁻¹ * S'.map X.β) = X.β t ^ h • 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU, Matrix.one_mul, hB, map_pow]
  refine ⟨U⁻¹ * S'.map X.β, hS1, hta, htu, fun i j => ?_, fun i j => ?_⟩
  · have := congrFun (congrFun e2 i) j
    rw [Matrix.mul_diagonal] at this
    simpa [mul_comm] using this
  · have b1 := map_hom A'.a1 hS1
    have b2 := map_hom A'.fa hS1
    rw [e2, map_pow, hta, mul_pow, uniformizerPow_pow₂] at b2
    rw [map_pow] at b1
    have r := row_eig (htu.pow h) b1 b2
    have q := congrFun (congrFun r i) j
    rw [Matrix.diagonal_mul] at q
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at q
    have q2 := congrArg (fun z => A'.pw (k i) * z) q
    simp only [← mul_assoc, ← uniformizerPow_add₂] at q2
    simpa [add_comm, uniformizerPow_zero_eq_one] using q2
end mat

end PhiModuleTheory.C.RowEigenvectorStep
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C.PeriodRingEigenvectorStatements
open PadicHodge
variable {p : ℕ} [Fact p.Prime]


variable (p) in
def Bundle : Prop := ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [IsAlgClosed F]
  [CharP F p], T.AnnulusIndexTheory p F ∧ T.TBase p F ∧ T.TIo p F ∧ T.TKap p F ∧ T.CoordinateExtension p F ∧ T.AnnulusPeriodComparison p F ∧
    T.ModificationAtXi p F ∧ T.TTn p F ∧ T.RootExtensionExists p F ∧ T.AbstractPeriodExists p F

theorem coefficientRing_integers (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : Coef p (OE E) :=
  (PadicHodge.nat.fin E inferInstance).1

section
variable {F : Type} [NontriviallyNormedField F] {al : Fl p →+* F} {A : AnnulusRings p F}
  {j : Ainf p →+* A.B} {ι : A.B →+* BdRPlus p}

theorem base_ioc (hB : IsBase al A j) (hI : IsBdRPlusEmbedding (A := A) j ι) (C : Type) [CommRing C]
    [Algebra ℤ_[p] C] : IsDeRhamMap al A C (p : C) ((jD p C).comp ι) where
  π := by
    have h : (A.π : A.B) = p := by simpa [hB.e] using A.hp.symm
    simp [h, map_natCast]
  tm x := by
    rw [RingHom.comp_apply, ← hB.tm, hI.1, jD_aD_eq_rD_iR]
  cont κ m := by
    obtain ⟨ε, h0, h⟩ := hI.2 κ m
    refine ⟨ε, h0, fun f hf => ?_⟩
    obtain ⟨r, d, e⟩ := h f hf
    refine ⟨iR p C r, jD p C d, ?_⟩
    simp only [RingHom.comp_apply, e, map_add, map_mul, map_pow, map_natCast, jD_aD_eq_rD_iR, xiD]

variable {A' : AnnulusRings p F} {m : ℕ}

theorem setup (hX : T.CoordinateExtension p F) (hK : T.TKap p F) (hR : T.AnnulusPeriodComparison p F) (hal : IsTilt al)
    (hB : IsBase al A j) (hI : IsBdRPlusEmbedding (A := A) j ι) (X : RootExtensionData A A' m) (E : PadicCoeffField p)
    [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hϖ : ϖ ^ m = (p : OE E)) :
    ∃ ι' : A'.B →+* BdRPlusWithCoefficients p (OE E), ι'.comp X.β = (jD p _).comp ι ∧ IsDeRhamMap al A' (OE E) ϖ ι' ∧
      PositiveSlopeEigenvectorsMem A' (OE E) ϖ ι' := by
  have hC := coefficientRing_integers E
  obtain ⟨h1, h2⟩ := hX al A A' m X (OE E) (p : OE E) ϖ hϖ
  have hκ := h1 (hK al A j (OE E) hal hB hC)
  obtain ⟨ι', hi, hc⟩ := h2 _ (base_ioc hB hI (OE E))
  exact ⟨ι', hc, hi, hR al A' (OE E) ϖ ι' hal hC hκ hi⟩
end

section tau
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem p_unit (C : Type) [CommRing C] [Algebra ℤ_[p] C] : IsUnit (p : BmaxPlusWithCoefficients p C) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (S := BmaxPlusWithCoefficients p C) (p : AmaxWithCoefficients p C)

omit [FiniteDimensional ℚ_[p] E] in
theorem a_unit {a : OE E} (ha : a ≠ 0) : IsUnit (rB p _ (aR p _ a)) := by
  have hx : (⟨a, a.2.1⟩ : E) ≠ 0 := fun h => ha (Subtype.ext (congrArg (Subtype.val : E → Qp p) h))
  obtain ⟨k, b, e⟩ := G.exists_OE_coe_eq_pow_mul (⟨a, a.2.1⟩ : E)⁻¹
  have e2 : b * a = (p : OE E) ^ k := Subtype.ext (by
    have hx' : (a : Qp p) ≠ 0 := fun h => ha (Subtype.ext h)
    simp only [MulMemClass.coe_mul, e, SubmonoidClass.coe_pow, IntermediateField.coe_inv]
    simp [hx'])
  have e3 := congrArg (fun z => rB p _ (aR p _ z)) e2
  simp only [map_mul, map_pow, map_natCast] at e3
  exact isUnit_of_mul_isUnit_right (e3 ▸ (p_unit _).pow k)

theorem iota_hom : ∃ jo : BmaxPlusWithCoefficients p (OE E) →+* BdRPlusWithCoefficients p (OE E), ⇑jo = iota p _ :=
  let ⟨jo, _, h⟩ := (PadicHodge.drs (OE E) (coefficientRing_integers E)).iota
  ⟨jo, h⟩

theorem xi_ne (σ : Sg E) : xiD p (OE E) ≠ 0 := fun h => G.xB_ne_zero (p := p) (by
  rw [← G.deRhamProj_xi σ, h, map_zero])

theorem eig_t (σ : Sg E) (x : BmaxPlusWithCoefficients p (OE E)) (h1 : (mφ p _).B x = (p : BmaxPlusWithCoefficients p _) * x)
    (h2 : Associated (iota p _ x) (xiD p _)) :
    ∃ u : (BmaxPlusWithCoefficients p (OE E))ˣ, x = tB p (OE E) * (u : BmaxPlusWithCoefficients p (OE E)) := by
  obtain ⟨a, c, e⟩ := (PadicHodge.fs (OE E) (coefficientRing_integers E)).fs2 1 x (by simpa using h1)
    (by simpa using h2.symm.dvd)
  obtain ⟨jo, hjo⟩ := iota_hom (E := E)
  have hx : x ≠ 0 := by
    rintro rfl
    have h3 : iota p (OE E) 0 = 0 := by rw [← hjo, map_zero]
    rw [h3] at h2
    exact xi_ne σ (h2.symm.eq_zero_iff.2 rfl)
  have ha : a ≠ 0 := by
    rintro rfl
    simp only [map_zero, mul_zero] at e
    exact hx (((p_unit (p := p) (OE E)).pow c).mul_right_eq_zero.1 e)
  obtain ⟨w, hw⟩ := a_unit ha
  obtain ⟨v, hv⟩ := (p_unit (p := p) (OE E)).pow c
  refine ⟨v⁻¹ * w, ?_⟩
  rw [← hv, pow_one, ← hw] at e
  rw [Units.val_mul, ← mul_assoc, mul_comm (tB p _), mul_assoc, ← e, Units.inv_mul_cancel_left]
end tau

end PhiModuleTheory.C.PeriodRingEigenvectorStatements
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C.TwistedEigenvectorLift
open PadicHodge PhiModuleTheory.C.RowEigenvectorStep PhiModuleTheory.C.PeriodRingEigenvectorStatements
variable {p : ℕ} [Fact p.Prime]

section twist
variable {F : Type} [NormedField F] {A : AnnulusRings p F} {t x : A.B} {m N : ℕ}
omit [Fact p.Prime] in
theorem twist_eig (ht : A.fa t = A.pw m * A.a1 t) {c : ℤ} (hx : A.fa x = A.pw c * A.a1 x) {d : ℕ}
    (hd : (d : ℤ) = m * N + c) : A.fa (t ^ N * x) = A.pw d * A.a1 (t ^ N * x) := by
  rw [map_mul, map_pow, ht, hx, mul_pow, uniformizerPow_pow₂, map_mul, map_pow, hd, uniformizerPow_add₂]
  ring
end twist

theorem lift_mul {R : Type} [CommRing R] (P0 : Subring R) {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) P0} {c : P0}
    (h : M.map P0.subtype * N.map P0.subtype = (c : R) • 1) : M * N = c • 1 := by
  refine Matrix.map_injective (f := P0.subtype) Subtype.val_injective ?_
  change (M * N).map P0.subtype = (c • (1 : Matrix (Fin n) (Fin n) P0)).map P0.subtype
  rw [Matrix.map_mul, h]
  ext i j
  simp [Matrix.one_apply]
  split_ifs <;> simp

variable {F : Type} [NontriviallyNormedField F] {A' : AnnulusRings p F} {E : PadicCoeffField p}
  [FiniteDimensional ℚ_[p] E] {ϖ : OE E} {n m h : ℕ}

theorem fin_step (hm : 0 < m) (hϖ : ϖ ^ m = (p : OE E)) (σ : Sg E)
    {ι' : A'.B →+* BdRPlusWithCoefficients p (OE E)} (hb : PositiveSlopeEigenvectorsMem A' (OE E) ϖ ι') {t' : A'.B}
    (ht : A'.fa t' = A'.pw m * A'.a1 t') (hxi : Associated (ι' t') (xiD p _))
    {S1 S1' : Matrix (Fin n) (Fin n) A'.B} (hS : S1 * S1' = t' ^ h • 1) (k : Fin n → ℤ)
    (h1 : ∀ i j, A'.fa (S1 i j) = A'.pw (-k j) * A'.a1 (S1 i j))
    (h2 : ∀ i j, A'.fa (S1' i j) = A'.pw (k i + m * h) * A'.a1 (S1' i j)) :
    ∃ (d : Fin n → ℕ) (M c : ℕ) (P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))) (v : BdRPlusWithCoefficients p (OE E)),
      IsUnit v ∧ P * Q = tB p (OE E) ^ M • (1 : Matrix (Fin n) (Fin n) _) ∧
      P.map (mφ p (OE E)).B = P * Matrix.diagonal (fun i => rB p _ (aR p _ ϖ) ^ d i) ∧
      P.map (iota p _) = iota p _ (tB p (OE E)) ^ c • (v • S1.map ι') := by
  obtain ⟨P0, κ, hκ⟩ := hb
  obtain ⟨jo, hjo⟩ := iota_hom (E := E)
  set N : ℕ := (∑ i, (k i).natAbs) + 1 with hNdef
  have hN : ∀ i, ((k i).natAbs : ℤ) < N := fun i => by
    have := Finset.single_le_sum (f := fun i => (k i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  have hmN : (N : ℤ) ≤ m * N := by
    have : (1 : ℤ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hd : ∀ j, 0 < (m : ℤ) * N + -k j := fun j => by have := hN j; omega
  have hd' : ∀ i, 0 < (m : ℤ) * N + (k i + m * h) := fun i => by
    have := hN i
    have : (0 : ℤ) ≤ m * h := by positivity
    omega
  let d : Fin n → ℕ := fun j => ((m : ℤ) * N + -k j).toNat
  let d' : Fin n → ℕ := fun i => ((m : ℤ) * N + (k i + m * h)).toNat
  have ed : ∀ j, (d j : ℤ) = m * N + -k j := fun j => Int.toNat_of_nonneg (hd j).le
  have ed' : ∀ i, (d' i : ℤ) = m * N + (k i + m * h) := fun i => Int.toNat_of_nonneg (hd' i).le
  have pd : ∀ j, 0 < d j := fun j => by have := ed j; have := hd j; omega
  have pd' : ∀ i, 0 < d' i := fun i => by have := ed' i; have := hd' i; omega
  choose mf φf ιf using fun i j => hκ (d j) (t' ^ N * S1 i j) (pd j) (twist_eig ht (h1 i j) (ed j))
  choose mg _ _ using fun i j => hκ (d' i) (t' ^ N * S1' i j) (pd' i) (twist_eig ht (h2 i j) (ed' i))
  obtain ⟨mt, φt, ιt⟩ := hκ m t' hm ht
  let Pm : Matrix (Fin n) (Fin n) P0 := fun i j => ⟨_, mf i j⟩
  let Qm : Matrix (Fin n) (Fin n) P0 := fun i j => ⟨_, mg i j⟩
  let Tt : P0 := ⟨t', mt⟩
  have hPQ : Pm * Qm = (Tt ^ (N + N + h)) • 1 := lift_mul P0 (by
    have a1 : Pm.map P0.subtype = t' ^ N • S1 := by ext i j; rfl
    have a2 : Qm.map P0.subtype = t' ^ N • S1' := by ext i j; rfl
    rw [a1, a2, Matrix.smul_mul, Matrix.mul_smul, hS, smul_smul, smul_smul]
    congr 1
    simp only [SubmonoidClass.coe_pow, Tt]
    ring)
  have e := map_hom κ hPQ
  have hpw : rB p _ (aR p _ ϖ) ^ m = (p : BmaxPlusWithCoefficients p (OE E)) := by
    rw [← map_pow, ← map_pow, hϖ, map_natCast, map_natCast]
  obtain ⟨u, hu⟩ := eig_t σ (κ Tt) (by rw [← hpw]; exact φt) (by
    change Associated (iota p _ (κ ⟨t', mt⟩)) _
    rw [ιt]; exact hxi)
  have hit : ι' t' = iota p _ (tB p (OE E)) * jo u := by
    rw [← ιt, ← hjo]
    change jo (κ Tt) = _
    rw [hu, map_mul]
  refine ⟨d, N + N + h, N, Pm.map κ, ((u⁻¹ ^ (N + N + h) : (BmaxPlusWithCoefficients p (OE E))ˣ) : BmaxPlusWithCoefficients p (OE E)) • Qm.map κ,
    jo u ^ N, (u.isUnit.map jo).pow N, ?_, ?_, ?_⟩
  · rw [Matrix.mul_smul, e, map_pow, hu, smul_smul]
    congr 1
    rw [mul_pow, mul_comm, mul_assoc, ← Units.val_pow_eq_pow_val u, ← Units.val_mul, inv_pow,
      mul_inv_cancel, Units.val_one, mul_one]
  · ext i j
    rw [Matrix.mul_diagonal]
    exact (φf i j).trans (mul_comm _ _)
  · ext i j
    change iota p _ (κ ⟨_, mf i j⟩) = iota p _ (tB p (OE E)) ^ N * (jo u ^ N * ι' (S1 i j))
    rw [ιf, map_mul, map_pow, hit, mul_pow, mul_assoc]

end PhiModuleTheory.C.TwistedEigenvectorLift
end
section

open scoped Matrix BigOperators

namespace PhiModuleTheory.C
open PadicHodge PhiModuleTheory.C.RowEigenvectorStep PhiModuleTheory.C.PeriodRingEigenvectorStatements PhiModuleTheory.C.TwistedEigenvectorLift
variable (p : ℕ) [Fact p.Prime]

theorem curve_modifications_of_tilt_of_bundle (h0 : T.TTilt p) (hs : Bundle p) : PhiModuleTheory.I.LatticeModificationClassification p := by
  obtain ⟨F, i1, i2, i3, i4, al, hal⟩ := h0
  obtain ⟨-, hBase, hIo, hKap, hBrX, hBrid, hMod, hTn, -, -⟩ := hs F
  obtain ⟨A, j, hB⟩ := hBase al hal
  obtain ⟨ι, hI⟩ := hIo al A j hal hB
  obtain ⟨t, ht, hu, hxi, hG⟩ := hMod al A j ι hal hB hI
  intro n h G G' hGG
  obtain ⟨S, S', γ, hS, hSm⟩ := hG n h G G' hGG
  obtain ⟨v, hv⟩ : ∃ v, v * A.a1 t ^ h = 1 := (hu.pow h).exists_left_inv
  obtain ⟨m, A', X, k, U, hU, hH⟩ := hTn n A (latMat A v S S') (latMat_unit hv ht hu hS)
  obtain ⟨E, ϖ, hR⟩ := EisensteinRamifiedExtension.exists_field_root_prime (p := p) m X.hm
  have : FiniteDimensional ℚ_[p] E := Module.finite_of_finrank_pos (hR.2.2.2 ▸ X.hm)
  obtain ⟨ι', hc, -, hb⟩ := setup hBrX hKap hBrid hal hB hI X E ϖ hR.2.1
  obtain ⟨S1', a1, a2, -, a4, a5⟩ := step X ht hu hS hv k U hU hH
  have hcc : ∀ f, ι' (X.β f) = jD p _ (ι f) := fun f => RingHom.congr_fun hc f
  have hxi' : Associated (ι' (X.β t)) (xiD p (OE E)) := by
    rw [hcc]
    have h9 := hxi.map (jD p (OE E))
    rwa [jD_aD_eq_rD_iR] at h9
  obtain ⟨d, M, c, P, Q, w, hw, e1, e2, e3⟩ :=
    fin_step X.hm hR.2.1 (E.val : Sg E) hb a2 hxi' a1 k a4 a5
  have hq : IsUnit (γ.val.map (jD p (OE E)) * U.map ι') :=
    (γ.isUnit.map (jD p (OE E)).mapMatrix).mul
      (((Matrix.isUnit_iff_isUnit_det _).2 hU).map ι'.mapMatrix)
  have hM : IsUnit (w • (γ.val.map (jD p (OE E)) * U.map ι')) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
    exact (hw.pow _).mul ((Matrix.isUnit_iff_isUnit_det _).1 hq)
  obtain ⟨γ', hγ⟩ := hM
  refine ⟨E, m, ϖ, d, M, c, P, Q, γ', hR, e1, e2, ?_⟩
  have e5 : (S.map X.β).map ι' = (G * γ.val).map (jD p (OE E)) := by
    rw [← hSm]; ext i j; simp [hcc]
  rw [e3, hγ, Matrix.map_mul, e5, Matrix.map_mul, Matrix.mul_smul, Matrix.mul_assoc]

end PhiModuleTheory.C
end
section

open scoped BigOperators

namespace PhiModuleTheory.C.ComponentwiseAssociated
open PadicHodge PadicHodge.G
variable {p : ℕ} [Fact p.Prime]

theorem coe_pow' (w : Qp p) (e : ℕ) : (((w ^ e : Qp p)) : ℂ_[p]) = (w : ℂ_[p]) ^ e := by
  simp [PadicComplex.coe_eq]

theorem assoc_one {w : Qp p} {e : ℕ} (he : 0 < e) (hw : w ^ e = (p : Qp p)) {y : Fl p}
    (hy : (y.untilt : ℂ_[p]) = w) : Associated (fD p w - aD p (tm y)) (xiBdRPlus p) := by
  have hs : (w : ℂ_[p]) ^ e = (p : ℂ_[p]) := by
    rw [← coe_pow', hw]; simp [PadicComplex.coe_eq]
  have hp0 : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hs0 : (w : ℂ_[p]) ≠ 0 := fun h => hp0 (by rw [← hs, h, zero_pow he.ne'])
  have hz : Associated ((p : Ainf p) - tm (y ^ e)) (xi p) := by
    refine xi_gen _ ?_ ?_
    · refine Subtype.ext ?_
      simp [hs, hy]
    · rw [map_sub, c0_p, coeffZero_teichmuller, zero_sub, tiltNorm_neg, tiltNorm_pow₃, nF, hy, ← norm_pow, hs]
  have hg := (Commute.all (fD p w) (aD p (tm y))).mul_geom_sum₂ e
  have ha : fD p w ^ e = (p : BdRPlus p) := by rw [← map_pow, hw, map_natCast]
  have hb : aD p (tm y) ^ e = aD p (tm (y ^ e)) := by
    rw [← map_pow, ← map_pow]
  rw [ha, hb] at hg
  set c := ∑ i ∈ Finset.range e, fD p w ^ i * aD p (tm y) ^ (e - 1 - i) with hcdef
  have hc : IsUnit c := (D_unit c).2 (by
    have h1 : thD p (aD p (tm y)) = w := by rw [thetaBdR_ainfToBdRPlus, theta_teichmuller_eq_untilt₂]; exact hy
    rw [hcdef, map_sum]
    have h2 : ∀ i ∈ Finset.range e, thD p (fD p w ^ i * aD p (tm y) ^ (e - 1 - i)) =
        (w : ℂ_[p]) ^ (e - 1) := fun i hi => by
      rw [map_mul, map_pow, map_pow, thetaBdR_algClosureToBdRPlus, h1, ← pow_add]
      congr 1
      have := Finset.mem_range.1 hi
      omega
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast he.ne') (pow_ne_zero _ hs0))
  have h3 : Associated (fD p w - aD p (tm y)) ((fD p w - aD p (tm y)) * c) :=
    (associated_mul_unit_left _ c hc).symm
  refine h3.trans ?_
  rw [hg]
  have := hz.map (aD p)
  simpa [map_sub, map_natCast] using this

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem assoc_comp {x y : BdRPlusWithCoefficients p (OE E)} (h : ∀ τ : Sg E, Associated (piD τ x) (piD τ y)) :
    Associated x y := by
  choose u hu using h
  obtain ⟨v, hv⟩ := deRhamProj_bijective.2 fun τ : Sg E => ((u τ : (BdRPlus p)ˣ) : BdRPlus p)
  obtain ⟨v', hv'⟩ := deRhamProj_bijective.2 fun τ : Sg E => (((u τ)⁻¹ : (BdRPlus p)ˣ) : BdRPlus p)
  have hv1 : ∀ τ : Sg E, piD τ v = u τ := fun τ => congrFun hv τ
  have hv2 : ∀ τ : Sg E, piD τ v' = ((u τ)⁻¹ : (BdRPlus p)ˣ) := fun τ => congrFun hv' τ
  have e1 : v * v' = 1 := deRhamProj_ext fun τ => by rw [map_mul, hv1, hv2, map_one, Units.mul_inv]
  refine ⟨⟨v, v', e1, by rw [mul_comm]; exact e1⟩, deRhamProj_ext fun τ => ?_⟩
  rw [Units.val_mk, map_mul, hv1, hu]

omit [FiniteDimensional ℚ_[p] E] in
theorem embedding_ext_of_generator {ϖ : OE E} (hE : E = IntermediateField.adjoin ℚ_[p] {(ϖ : Qp p)}) {σ τ : Sg E}
    (h : σ (toE E ϖ) = τ (toE E ϖ)) : σ = τ := by
  have key : ∀ x (hx : x ∈ IntermediateField.adjoin ℚ_[p] {(ϖ : Qp p)}),
      ∃ h : x ∈ E, σ ⟨x, h⟩ = τ ⟨x, h⟩ := by
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ⟨ϖ.2.1, h⟩
    | algebraMap x => exact ⟨E.algebraMap_mem x, (σ.commutes x).trans (τ.commutes x).symm⟩
    | add x y _ _ a b =>
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      exact ⟨add_mem a1 b1, by
        have := congrArg₂ (· + ·) a2 b2
        simp only [← map_add] at this
        exact this⟩
    | inv x _ a =>
      obtain ⟨a1, a2⟩ := a
      exact ⟨inv_mem a1, by
        have := congrArg (·⁻¹) a2
        simp only [← map_inv₀] at this
        exact this⟩
    | mul x y _ _ a b =>
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      exact ⟨mul_mem a1 b1, by
        have := congrArg₂ (· * ·) a2 b2
        simp only [← map_mul] at this
        exact this⟩
  refine AlgHom.ext fun x => ?_
  exact (key x.1 ((SetLike.ext_iff.1 hE _).1 x.2)).2

end PhiModuleTheory.C.ComponentwiseAssociated
end
section

open scoped BigOperators

namespace PhiModuleTheory.C
open PadicHodge PadicHodge.G PhiModuleTheory.C.PeriodRingEigenvectorStatements PhiModuleTheory.C.ComponentwiseAssociated

namespace RootPowerAssociates
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem pow_lt_and_lt_of_cube_eq_sq {r ρ : ℝ} (h0 : 0 < r) (h1 : r < 1) (hρ0 : 0 < ρ) (hρ : ρ ^ 3 = r ^ 2) (hp : 2 ≤ p) :
    ρ ^ p < r ∧ r < ρ := by
  constructor
  · refine lt_of_pow_lt_pow_left₀ 3 h0.le ?_
    have e : (ρ ^ p) ^ 3 = r ^ (2 * p) := by rw [← pow_mul, mul_comm, pow_mul, hρ, ← pow_mul]
    rw [e]
    exact pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega)
  · refine lt_of_pow_lt_pow_left₀ 3 hρ0.le ?_
    rw [hρ]
    exact pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega)

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {e : ℕ} {ϖ : OE E}

omit [FiniteDimensional ℚ_[p] E] in
theorem root_pow (hR : PhiModuleTheory.I.IsRootOfPrimeExtension p E e ϖ) (σ : Sg E) : σ (toE E ϖ) ^ e = (p : Qp p) := by
  rw [← map_pow, ← map_pow, hR.2.1, map_natCast, map_natCast]

theorem assoc_w (hR : PhiModuleTheory.I.IsRootOfPrimeExtension p E e ϖ) (σ : Sg E) {y : Fl p}
    (hy : (y.untilt : ℂ_[p]) = (σ (toE E ϖ) : Qp p)) :
    Associated (coeffAinfToBdRPlus p _ (aR p _ ϖ) - coeffAinfToBdRPlus p _ (iR p _ (tm y)))
      (eS E σ * xiD p _ + (1 - eS E σ)) := by
  refine assoc_comp fun τ => ?_
  have hj : piD τ (coeffAinfToBdRPlus p _ (iR p _ (tm y))) = aD p (tm y) := by rw [← jD_aD_eq_rD_iR, deRhamProj_inclusion]
  rw [map_sub, deRhamProj_coeff, hj, map_add, map_mul, map_sub, map_one, deRhamProj_embeddingIdempotent, deRhamProj_xi]
  by_cases h : τ = σ
  · subst h
    simpa using assoc_one hR.1 (root_pow hR τ) hy
  · rw [if_neg h, zero_mul, zero_add, sub_zero, associated_one_iff_isUnit, G.D_unit, map_sub,
      thetaBdR_algClosureToBdRPlus, thetaBdR_ainfToBdRPlus, theta_teichmuller_eq_untilt₂, hy, sub_ne_zero]
    exact fun e1 => h (embedding_ext_of_generator hR.2.2.1 (coe_inj e1))
end RootPowerAssociates

open RootPowerAssociates
variable (p : ℕ) [Fact p.Prime]

theorem lt0 (h0 : T.TTilt p) (hs : Bundle p) : PhiModuleTheory.I.LubinTatePeriodExists p := by
  intro E _ e ϖ hR σ
  obtain ⟨F, i1, i2, i3, i4, al, hal⟩ := h0
  obtain ⟨-, hBase, hIo, hKap, hBrX, hBrid, -, -, hEx, hLT⟩ := hs F
  obtain ⟨A, j, hB⟩ := hBase al hal
  obtain ⟨ι, hI⟩ := hIo al A j hal hB
  obtain ⟨A', ⟨X⟩⟩ := hEx A e hR.1
  obtain ⟨ι', -, hjo, P0, κ, hκ⟩ := setup hBrX hKap hBrid hal hB hI X E ϖ hR.2.1
  have hw := root_pow hR σ
  generalize hwd : σ (toE E ϖ) = w at hw
  have hpc : ((p : Qp p) : ℂ_[p]) = (p : ℂ_[p]) := by simp [PadicComplex.coe_eq]
  have hre : ‖(w : ℂ_[p])‖ ^ e = ‖(p : ℂ_[p])‖ := by rw [← norm_pow, ← coe_pow', hw, hpc]
  have he : e ≠ 0 := hR.1.ne'
  have hr1 : ‖(w : ℂ_[p])‖ < 1 :=
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) he).1 (hre ▸ norm_p_lt)
  have hr0 : 0 < ‖(w : ℂ_[p])‖ := by
    refine (norm_nonneg _).lt_of_ne fun h => ?_
    rw [← h, zero_pow he] at hre
    exact (norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℂ_[p]) ≠ 0)).ne hre
  obtain ⟨y, hy⟩ := PadicHodge.fl1.surj (⟨(w : ℂ_[p]), (mem_padicComplexInt_iff_norm_le_one₃ _).2 hr1.le⟩ : PadicComplexIntegers₃ p)
  have hy' : (y.untilt : ℂ_[p]) = w := congrArg Subtype.val hy
  have hx : ‖al y‖ = ‖(w : ℂ_[p])‖ := (hal.1 y).trans (by rw [nF, hy'])
  have hρ : A'.ρ ^ 3 = ‖(w : ℂ_[p])‖ ^ 2 := by
    refine (pow_left_inj₀ (pow_nonneg A'.ρ0.le _) (pow_nonneg hr0.le _) he).1 ?_
    rw [← pow_mul, mul_comm, pow_mul, X.hρ, hB.ρ, ← hre, ← pow_mul, mul_comm, pow_mul]
  obtain ⟨b1, b2⟩ := pow_lt_and_lt_of_cube_eq_sq hr0 hr1 A'.ρ0 hρ (Fact.out : p.Prime).two_le
  obtain ⟨-, u, hu⟩ := hLT A' (al y) (hx ▸ b1) (hx ▸ b2)
  obtain ⟨mf, φf, ιf⟩ := hκ 1 ((u : A'.B) * ((A'.π : A'.B) - A'.tm (al y))) one_pos
    (by rw [Nat.cast_one]; exact hu)
  refine ⟨κ ⟨_, mf⟩, φf, ?_⟩
  rw [ιf, map_mul, map_sub, hjo.π, hjo.tm]
  exact (associated_unit_mul_left _ _ (u.isUnit.map ι')).trans
    (assoc_w hR σ (hwd ▸ hy'))

end PhiModuleTheory.C
end
