import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.MaxToDeRham
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.DeformedFamily
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.SmoothElements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Freeness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.TensorWithLattice
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
section

open scoped Matrix
open Matrix PadicHodge BreuilKisin Polynomial

namespace SemistableCompatibility
namespace LinearPathDeterminant
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section path
variable {T : Type} [CommRing T] {n : ℕ}
def linearPathMatrix (c : Matrix (Fin n) (Fin n) T) : Matrix (Fin n) (Fin n) T[X] := 1 + (X : T[X]) • (c - 1).map C

theorem linearPathMatrix_map_eval {T' : Type} [CommRing T'] (f : T →+* T') (y : T') (c : Matrix (Fin n) (Fin n) T) :
    (linearPathMatrix c).map (eval₂RingHom f y) = 1 + y • (c.map f - 1) := by
  ext i j
  by_cases h : i = j <;> simp [linearPathMatrix, h, one_apply] <;> ring

theorem det_eval {T' : Type} [CommRing T'] (f : T →+* T') (y : T') (c : Matrix (Fin n) (Fin n) T) :
    (linearPathMatrix c).det.eval₂ f y = (1 + y • (c.map f - 1)).det := by
  rw [← linearPathMatrix_map_eval, ← coe_eval₂RingHom, RingHom.map_det]; rfl

theorem linearPathMatrix_map_mapRingHom (f : T →+* T) (c : Matrix (Fin n) (Fin n) T) : (linearPathMatrix c).map (mapRingHom f) = linearPathMatrix (c.map f) := by
  ext i j
  by_cases h : i = j <;> simp [linearPathMatrix, h, one_apply]

theorem linearPathMatrix_conj (U : GL (Fin n) T) (c : Matrix (Fin n) (Fin n) T) :
    linearPathMatrix (U⁻¹.val * c * U.val) = U⁻¹.val.map C * linearPathMatrix c * U.val.map C := by
  have e1 : U⁻¹.val * c * U.val - 1 = U⁻¹.val * (c - 1) * U.val := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.inv_mul]
  have e2 : U⁻¹.val.map C * U.val.map C = (1 : Matrix (Fin n) (Fin n) T[X]) := by
    rw [← Matrix.map_mul, Units.inv_mul]; simp
  rw [linearPathMatrix, linearPathMatrix, e1, Matrix.map_mul, Matrix.map_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, e2,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

theorem det_conj (U : GL (Fin n) T[X]) (M : Matrix (Fin n) (Fin n) T[X]) :
    (U⁻¹.val * M * U.val).det = M.det := by
  rw [det_mul, det_mul, mul_comm (det _) M.det, mul_assoc, ← det_mul, Units.inv_mul, det_one, mul_one]

def glCst (U : GL (Fin n) T) : GL (Fin n) T[X] := Matrix.GeneralLinearGroup.map C U
end path

section phi
variable {R : Type} [CommRing R] [Algebra ℤ_[p] R] {n : ℕ}

theorem det_phi (c A0 : GL (Fin n) (BmaxPlusWithCoefficients p R)) (hc : c.val * A0.val = A0.val * c.val.map (fB R)) :
    (linearPathMatrix c.val).det.map (fB R) = (linearPathMatrix c.val).det := by
  have e1 : c.val.map (fB R) = A0⁻¹.val * c.val * A0.val := by
    rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [← coe_mapRingHom, RingHom.map_det, RingHom.mapMatrix_apply, linearPathMatrix_map_mapRingHom, e1, linearPathMatrix_conj, det_mul, det_mul,
    mul_comm (det _) (det (linearPathMatrix c.val)), mul_assoc, ← det_mul, ← Matrix.map_mul, Units.inv_mul]
  simp

theorem ex_D0 (hR : Coef p R) (D : (BmaxPlusWithCoefficients p R)[X]) (hD : D.map (fB R) = D) :
    ∃ (c : ℕ) (D₀ : R[X]), ∀ k, (p : BmaxPlusWithCoefficients p R) ^ c * D.coeff k = aB R (D₀.coeff k) := by
  classical
  have fix : ∀ k, (mφ p R).B (D.coeff k) = (p : BmaxPlusWithCoefficients p R) ^ 0 * D.coeff k := fun k => by
    rw [pow_zero, one_mul]
    have := congrArg (fun q => q.coeff k) hD
    simpa [coeff_map] using this
  choose a c hac using fun k => PadicHodge.fs2 hR 0 (D.coeff k) (fix k) (by rw [pow_zero]; exact one_dvd _)
  set d := D.natDegree
  set C₀ := ∑ k ∈ Finset.range (d + 1), c k
  refine ⟨C₀, ∑ k ∈ Finset.range (d + 1), monomial k ((p : R) ^ (C₀ - c k) * a k), fun k => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases hk : k < d + 1
  · rw [Finset.sum_eq_single k (fun j _ hj => if_neg hj) (fun h => absurd (Finset.mem_range.2 hk) h), if_pos rfl]
    have hle : c k ≤ C₀ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hk)
    have e := hac k
    rw [pow_zero, one_mul] at e
    rw [map_mul, map_pow, map_natCast, ← Nat.sub_add_cancel hle, pow_add, mul_assoc, e, Nat.add_sub_cancel]
    rfl
  · rw [Finset.sum_eq_zero fun j hj => if_neg (fun h => hk (by rw [← h]; exact Finset.mem_range.1 hj)),
      coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, map_zero]
end phi

section eval
variable {R : Type} [CommRing R] [Algebra ℤ_[p] R] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n : ℕ}

theorem det_rel (c : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p R)) (C₀ : ℕ) (D₀ : R[X])
    (hD : ∀ k, (p : BmaxPlusWithCoefficients p R) ^ C₀ * (linearPathMatrix c).det.coeff k = aB R (D₀.coeff k)) (o : R →ₐ[ℤ_[p]] A) (s : A) :
    (p : BmaxPlusWithCoefficients p A) ^ C₀ * (1 + aB (p := p) A s • (c.map (mx o).B - 1)).det = aB A ((D₀.map o).eval s) := by
  rw [← det_eval, eval_map]
  set m := (linearPathMatrix c).det.natDegree + D₀.natDegree + 1
  rw [eval₂_eq_sum_range' _ (show (linearPathMatrix c).det.natDegree < m by omega),
    eval₂_eq_sum_range' _ (show D₀.natDegree < m by omega), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, ← mul_assoc, ← map_natCast (mx o).B, ← map_pow, ← map_mul, hD, BreuilKisin.DeformedFamilies.baseChange_coefficient]
  rfl
end eval
end
end LinearPathDeterminant
end SemistableCompatibility
end
section

open scoped Matrix
open Matrix PadicHodge BreuilKisin Polynomial

namespace SemistableCompatibility
namespace PathDeterminantUnits
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open LinearPathDeterminant RootsScalingFieldAdjunction

theorem lead_dvd (F : PadicCoeffField p) (l : OE F) (hl : l ≠ 0) : ∃ (k : ℕ) (y : OE F), l * y = (p : OE F) ^ k := by
  have h0 : (l : Qp p) ≠ 0 := fun h => hl (Subtype.ext h)
  obtain ⟨M, hM⟩ := ex_scale (p := p) (l : Qp p)⁻¹
  refine ⟨M, ⟨(p : Qp p) ^ M * (l : Qp p)⁻¹, mul_mem (pow_mem (IntermediateField.natCast_mem _ _) _)
    (inv_mem l.2.1), hM M le_rfl⟩, Subtype.ext ?_⟩
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
  field_simp
  norm_cast

theorem prod_dvd {A : Type} [CommRing A] (R : Multiset (Qp p)) (f : Qp p → A) (K : ℕ)
    (h : ∀ z ∈ R, ∃ w : A, w * f z = (p : A) ^ K) :
    ∃ W : A, W * (R.map f).prod = (p : A) ^ (K * Multiset.card R) := by
  induction R using Multiset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | cons z R ih =>
    obtain ⟨W, hW⟩ := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    obtain ⟨w, hw⟩ := h z (Multiset.mem_cons_self _ _)
    refine ⟨w * W, ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_add, mul_one, pow_add]
    rw [← hw, ← hW]; ring

theorem scaled_det_eq_prod_roots (F F₂ : PadicCoeffField p) (hF : F ≤ F₂) (D₀ : (OE F)[X]) (M : ℕ) (z' : Qp p → OE F₂)
    (hz' : ∀ z ∈ (D₀.map (OE F).val.toRingHom).roots, (z' z : Qp p) = (p : Qp p) ^ M * z) :
    C ((p : OE F₂) ^ (M * Multiset.card (D₀.map (OE F).val.toRingHom).roots)) * D₀.map (inc hF).toRingHom =
      C (inc hF D₀.leadingCoeff) * ((D₀.map (OE F).val.toRingHom).roots.map
        fun z => C ((p : OE F₂) ^ M) * X - C (z' z)).prod := by
  set P := D₀.map (OE F).val.toRingHom with hP
  have fac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := P))
  have hl : P.leadingCoeff = (D₀.leadingCoeff : Qp p) :=
    leadingCoeff_map_of_injective Subtype.val_injective D₀
  apply Polynomial.map_injective (OE F₂).val.toRingHom Subtype.val_injective
  have e1 : ((OE F₂).val.toRingHom).comp (inc hF).toRingHom = (OE F).val.toRingHom := RingHom.ext fun _ => rfl
  rw [Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, Polynomial.map_map, e1, ← hP,
    Polynomial.map_multiset_prod, Multiset.map_map]
  have e2 : ∀ z ∈ P.roots, (Polynomial.map (OE F₂).val.toRingHom ∘ fun z => C ((p : OE F₂) ^ M) * X - C (z' z)) z =
      C ((p : Qp p) ^ M) * (X - C z) := fun z hz => by
    simp only [Function.comp, Polynomial.map_sub, Polynomial.map_mul, map_C, map_X]
    rw [mul_sub, ← C_mul, ← hz' z hz]; rfl
  rw [Multiset.map_congr rfl e2, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
  set d := Multiset.card P.roots with hd
  conv_lhs => rw [← fac]
  rw [hl]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, map_natCast, Subalgebra.coe_val]
  have : (inc hF D₀.leadingCoeff : Qp p) = (D₀.leadingCoeff : Qp p) := rfl
  rw [this, pow_mul]
  ring

theorem ex_dom (F : PadicCoeffField p) [FiniteDimensional ℚ_[p] F] {n : ℕ} (c A0 : GL (Fin n) (BmaxPlusWithCoefficients p (OE F)))
    (hc : c.val * A0.val = A0.val * c.val.map (fB _)) :
    ∃ (F₂ : PadicCoeffField p) (hF : F ≤ F₂) (_ : FiniteDimensional ℚ_[p] F₂) (A : Type) (_ : CommRing A)
      (_ : Algebra ℤ_[p] A) (S : Dom F₂ A),
      IsUnit (1 + aB (p := p) A S.s • (c.val.map (mx (S.o.comp (inc hF))).B - 1)).det := by
  classical
  have hR : Coef p (OE F) := integers_isCoefficientRing F
  obtain ⟨C₀, D₀, hD0⟩ := ex_D0 hR _ (det_phi c A0 hc)
  have inj := BreuilKisin.CoefficientPeriodRings.aB_inj (p := p) hR
  have : Nontrivial (BmaxPlusWithCoefficients p (OE F)) := inj.nontrivial
  have d0 : (linearPathMatrix c.val).det.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]
    show eval₂ (RingHom.id _) 0 _ = 1
    rw [det_eval]; simp
  have e0 : D₀.coeff 0 = (p : OE F) ^ C₀ := inj (by rw [← hD0 0, d0, mul_one, map_pow, map_natCast])
  have r1 := det_rel c.val C₀ D₀ hD0 (AlgHom.id ℤ_[p] (OE F)) 1
  have cid : c.val.map (mx (AlgHom.id ℤ_[p] (OE F))).B = c.val := by ext; exact coeffMap_id_apply _
  rw [cid, map_one, one_smul, add_sub_cancel] at r1
  have e1 : D₀.eval 1 ≠ 0 := fun h => by
    have u : IsUnit ((p : BmaxPlusWithCoefficients p (OE F)) ^ C₀ * c.val.det) :=
      (isUnit_p_bmaxPlusWithCoefficients.pow C₀).mul ((Matrix.isUnit_iff_isUnit_det _).1 c.isUnit)
    rw [r1] at u
    have : (D₀.map (AlgHom.id ℤ_[p] (OE F)).toRingHom) = D₀ := by ext; simp
    simp only [AlgHom.toRingHom_eq_coe] at this
    rw [this, h, map_zero] at u
    exact not_isUnit_zero u
  set v : OE F →+* Qp p := (OE F).val.toRingHom with hv
  set P := D₀.map v with hP
  have P0v : P.eval 0 ≠ 0 := by
    rw [hP, eval_zero_map, ← coeff_zero_eq_eval_zero, e0]
    simp [hv]; exact fun h => absurd h (Fact.out : p.Prime).ne_zero
  have P1v : P.eval 1 ≠ 0 := by
    rw [hP, eval_one_map]; exact fun h => e1 (Subtype.val_injective h)
  have P0 : P ≠ 0 := fun h => P0v (by rw [h, eval_zero])
  set Z := P.roots.toFinset with hZ
  have rt : ∀ z ∈ Z, z ≠ 0 ∧ 1 - z ≠ 0 := fun z hz => by
    rw [Multiset.mem_toFinset, mem_roots P0, IsRoot.def] at hz
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h] at hz; exact P0v hz
    · rw [show z = 1 by linear_combination -h] at hz; exact P1v hz
  have hF : F ≤ adjF F Z := le_adjoinFinset F Z
  have fd : FiniteDimensional ℚ_[p] (adjF F Z) := finiteDimensional_adjoinFinset F Z
  obtain ⟨N, hN⟩ := ex_low_fin Z rt
  obtain ⟨A, _, _, S, hS⟩ := PadicHodge.exists_swissCheese_domain (adjF F Z) Z N fun z hz => ⟨mem_adjoinFinset F hz, (hN z hz).1, (hN z hz).2⟩
  obtain ⟨M, hM⟩ := ex_scale_fin (p := p) fun z : Z => (z : Qp p)
  let z' : Qp p → OE (adjF F Z) := fun z => if h : z ∈ Z then
    ⟨(p : Qp p) ^ M * z, mul_mem (pow_mem (IntermediateField.natCast_mem _ _) _) (mem_adjoinFinset F h), hM ⟨z, h⟩⟩ else 0
  have hz' : ∀ z ∈ Z, (z' z : Qp p) = (p : Qp p) ^ M * z := fun z hz => by simp [z', hz]
  refine ⟨adjF F Z, hF, fd, A, inferInstance, inferInstance, S, ?_⟩
  obtain ⟨W₁, hW₁⟩ := prod_dvd P.roots (fun z => (p : A) ^ M * S.s - S.o (z' z)) (N + M) fun z hz =>
    hS z (Multiset.mem_toFinset.2 hz) M (z' z) (hz' z (Multiset.mem_toFinset.2 hz))
  have l0 : D₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun h => e1 (by rw [h, eval_zero])
  obtain ⟨k, y, hy⟩ := lead_dvd F _ l0
  have I := congrArg (fun q => (q.map S.o.toRingHom).eval S.s)
    (scaled_det_eq_prod_roots F (adjF F Z) hF D₀ M z' fun z hz => hz' z (Multiset.mem_toFinset.2 hz))
  simp only [Polynomial.map_mul, map_C, eval_mul, eval_C, Polynomial.map_map, Polynomial.map_multiset_prod,
    Multiset.map_map, eval_multiset_prod] at I
  have hI : (p : A) ^ (M * Multiset.card P.roots) * (D₀.map (↑(S.o.comp (inc hF)) : OE F →+* A)).eval S.s =
      S.o (inc hF D₀.leadingCoeff) * (P.roots.map fun z => (p : A) ^ M * S.s - S.o (z' z)).prod := by
    convert I using 3 <;> first | rfl | simp [Function.comp_def, hP, hv]
  have rel := det_rel c.val C₀ D₀ hD0 (S.o.comp (inc hF)) S.s
  set e := (D₀.map (↑(S.o.comp (inc hF)) : OE F →+* A)).eval S.s with he
  have key : S.o (inc hF y) * W₁ * ((p : A) ^ (M * Multiset.card P.roots) * e) =
      (p : A) ^ (k + (N + M) * Multiset.card P.roots) := by
    rw [hI, pow_add, ← hW₁]
    have : S.o (inc hF D₀.leadingCoeff) * S.o (inc hF y) = (p : A) ^ k := by
      rw [← map_mul, ← map_mul, hy, map_pow, map_pow, map_natCast, map_natCast]
    rw [← this]; ring
  have u : IsUnit (aB (p := p) A (S.o (inc hF y) * W₁) * (p : BmaxPlusWithCoefficients p A) ^ (M * Multiset.card P.roots) *
      ((p : BmaxPlusWithCoefficients p A) ^ C₀ * (1 + aB (p := p) A S.s • (c.val.map (mx (S.o.comp (inc hF))).B - 1)).det)) := by
    rw [rel, ← map_natCast (aB (p := p) A), ← map_pow, ← map_mul, ← map_mul, mul_assoc, key, map_pow, map_natCast]
    exact isUnit_p_bmaxPlusWithCoefficients.pow _
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right u)
end
end PathDeterminantUnits
end SemistableCompatibility
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z BreuilKisin Polynomial

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace AttachedChangeOfDatum

theorem isMon_of_eq {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} {lam : Sg E → Fin n → ℕ} {A : Type}
    [CommRing A] [Algebra ℤ_[p] A] {o : OE E →ₐ[ℤ_[p]] A} {δ δ' : Dat lam o} {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (a : δ'.A0 = δ.A0) (hm : IsMon δ N) : IsMon δ' N :=
  ⟨hm.nil, hm.sm, by rw [a]; exact hm.rel⟩

theorem map_coefficient_change_comp {A A' A'' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
    [CommRing A''] [Algebra ℤ_[p] A''] (x : A →ₐ[ℤ_[p]] A') (y : A' →ₐ[ℤ_[p]] A'') {n : ℕ}
    (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)) : (N.map (mx x).B).map (mx y).B = N.map (mx (y.comp x)).B := by
  rw [Matrix.map_map]
  congr 1; funext z; exact mx_B_mx_B_eq_comp _ _ z


set_option maxHeartbeats 800000 in
theorem one (hAN : T.AttachedDatumLaws p) (hMo : T.MonodromyTypeBasicLaws p) {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {h : E ≤ E'} {n : ℕ}
    {lam : Sg E → Fin n → ℕ} (hE : FiniteDimensional ℚ_[p] E') (δ δ' : Dat lam (inc h))
    (N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E'))) (J : Matrix (Fin n) (Fin n) ℤ)
    (u u' : GL (Fin n) (BdRPlusWithCoefficients p (OE E'))) (a : δ'.A0 = δ.A0) (b : δ'.γ = δ.γ * u)
    (c : Del lam (inc h) * u.val = u'.val * Del lam (inc h)) (hm : IsMon δ N) (ht : TyN J N) (ρ : LRep p n)
    (ha : IsAttachedWithMonodromy J δ N ρ) : IsAttachedWithMonodromy J δ' N ρ := by
  have B := PadicHodge.bas p
  have hA := (B.N.fin E' hE).1
  let L : GL (Fin n) (BdRPlusWithCoefficients p (OE E')) → Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p (OE E'))[X] :=
    fun v => (1 - X : (BdRPlusWithCoefficients p (OE E'))[X]) • (1 : Matrix _ _ _) + (X : (BdRPlusWithCoefficients p (OE E'))[X]) • v.val.map C
  have ev : ∀ {T : Type} [CommRing T] (f : BdRPlusWithCoefficients p (OE E') →+* T) (s : T) v,
      (L v).det.eval₂ f s = ((1 - s) • (1 : Matrix _ _ _) + s • v.val.map f).det := fun f s v => by
    rw [← coe_eval₂RingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases e : i = j <;> simp [L, e] <;> ring
  obtain ⟨A, _, _, S, hu⟩ := B.U E' ((L u).det * (L u').det) hE
    (by rw [eval_mul, eval, eval, ev, ev]; simp)
    (by rw [eval_mul, eval, eval, ev, ev]
        simp only [sub_self, zero_smul, one_smul, zero_add]
        exact (Matrix.isUnits_det_units u).mul (Matrix.isUnits_det_units u'))
  rw [eval₂_mul, ev, ev, IsUnit.mul_iff, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.isUnit_iff_isUnit_det] at hu
  obtain ⟨⟨w, hw⟩, w', hw'⟩ := hu
  obtain ⟨δA, o1, -⟩ := (B.L _ E n lam _ δ hA).map A S.o (S.res h).o S.coef rfl
  let δs : Dat lam (S.res h).o := { δA with
    γ := δA.γ * w
    M := δA.M * w'
    lat := by
      have := congrArg (·.map (xD S.o)) c
      simp only [Matrix.map_mul, Dat.map_xD_Del_eq_Del_comp] at this
      rw [Units.val_mul, ← Matrix.mul_assoc, δA.lat, Units.val_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        hw, hw', Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
      exact congrArg (fun Y => δA.M.val * (_ + _ • Y)) this }
  let NA := N.map (mx S.o).B
  have monA : IsMon δs NA := hMo.map E n lam (OE E') A (inc h) (S.res h).o S.o δ δs N (by
    change δA.A0.val = _; exact o1.2.1) hm
  have tyA : TyN J NA := hMo.tymap n (OE E') A S.o J N ht
  have key : ∀ (x : S.X) (δ₁ : Dat lam (inc h)), δ₁.A0 = δ.A0 →
      δs.γ.val.map (xD (S.pt x)) = δ₁.γ.val.map (xD (inc (S.le x))) →
      ∃ d, Over ((S.res h).pt x) δs d ∧
        (IsAttachedWithMonodromy J δ₁ N ρ ↔ IsAttachedWithMonodromy J (o := inc ((S.res h).le x)) d (NA.map (mx ((S.res h).pt x)).B) ρ) :=
    fun x δ₁ a e => by
    have hx := (B.N.fin _ (S.fin x)).1
    obtain ⟨d1, b1, -⟩ := (B.L _ E n lam _ δ₁ hA).map _ (inc (S.le x)) (inc (h.trans (S.le x))) hx rfl
    obtain ⟨d2, b2, -⟩ := (B.L _ E n lam _ δs S.coef).map _ (S.pt x) (inc (h.trans (S.le x))) hx
      ((S.res h).pt_o x)
    have e1 : d2.A0 = d1.A0 := Units.ext (by
      rw [b1.2.1, b2.2.1, a, ← S.pt_o x]
      change δA.A0.val.map _ = _
      rw [o1.2.1, Matrix.map_map]
      congr 1; funext y; exact mx_B_mx_B_eq_comp _ _ y)
    have e2 : d2.γ = d1.γ := Units.ext (by rw [b1.2.2, b2.2.2, e])
    have eN : NA.map (mx ((S.res h).pt x)).B = N.map (mx (inc (S.le x))).B := by
      change (N.map (mx S.o).B).map (mx (S.pt x)).B = _
      rw [AttachedChangeOfDatum.map_coefficient_change_comp, S.pt_o x]
    have ex := hAN.ext E E' (S.fld x) h (S.le x) n lam δ₁ d1 N J (S.fin x) (AttachedChangeOfDatum.isMon_of_eq a hm) ht b1 ρ
    rw [eN]
    exact ⟨d2, b2, ex.trans
      ⟨fun k => hAN.congr E (S.fld x) (h.trans (S.le x)) n lam d1 d2 _ J ρ e1 e2 k,
       fun k => hAN.congr E (S.fld x) (h.trans (S.le x)) n lam d2 d1 _ J ρ e1.symm e2.symm k⟩⟩
  have pt : ∀ x, δs.γ.val.map (xD (S.pt x)) = δ.γ.val.map (xD (inc (S.le x))) *
      ((1 - xD (S.pt x) S.sD) • (1 : Matrix _ _ _) + xD (S.pt x) S.sD • u.val.map (xD (inc (S.le x)))) :=
    fun x => by
    change (δA.γ.val * w.val).map _ = _
    rw [Matrix.map_mul, o1.2.2, hw, ← S.pt_o x]
    congr 1
    · ext i j; exact xD_xD_eq_comp _ _ _
    · ext i j
      by_cases e : i = j <;> simp [e, xD_xD_eq_comp, Dom.sD]
  obtain ⟨d0, p0, q0⟩ := key S.x0 δ rfl (by rw [pt, S.sD_pt, S.s0]; simp)
  obtain ⟨d1, p1, q1⟩ := key S.x1 δ' a (by
    rw [pt, S.sD_pt, S.s1, b, Units.val_mul, Matrix.map_mul, map_one, map_one, sub_self, zero_smul,
      one_smul, zero_add])
  exact q1.2 (hAN.fam E n lam A (S.res h) δs NA J S.x0 S.x1 d0 d1 monA tyA p0 p1 ρ (q0.1 ha))

end AttachedChangeOfDatum

theorem attLat (hAN : T.AttachedDatumLaws p) (hMo : T.MonodromyTypeBasicLaws p) : T.AttachedSameLattice p := by
  intro E E' _ h n lam δ N J u u' hE c hm ht
  let δ' : Dat lam (inc h) := { δ with
    γ := δ.γ * u
    M := δ.M * u'
    lat := by
      rw [Units.val_mul, ← Matrix.mul_assoc, δ.lat, Units.val_mul, Matrix.mul_assoc, c, Matrix.mul_assoc] }
  have c' : Del lam (inc h) * u⁻¹.val = u'⁻¹.val * Del lam (inc h) := calc
    Del lam (inc h) * u⁻¹.val = u'⁻¹.val * (u'.val * Del lam (inc h)) * u⁻¹.val := by
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    _ = u'⁻¹.val * (Del lam (inc h) * u.val) * u⁻¹.val := by rw [c]
    _ = u'⁻¹.val * Del lam (inc h) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  refine ⟨δ', rfl, rfl, fun ρ => ⟨AttachedChangeOfDatum.one hAN hMo hE δ δ' N J u u' rfl rfl c hm ht ρ,
    AttachedChangeOfDatum.one hAN hMo hE δ' δ N J u⁻¹ u'⁻¹ rfl ?_ c' (AttachedChangeOfDatum.isMon_of_eq (δ := δ) (δ' := δ') rfl hm) ht ρ⟩⟩
  show δ.γ = δ.γ * u * u⁻¹
  rw [mul_inv_cancel_right]

end
end SemistableCompatibility
end
