import Gln.PCurvature.GrothendieckKatz.Line.Laurent

noncomputable section

open Polynomial
open scoped PowerSeries RatFunc
open scoped Matrix

namespace GrothendieckKatz

namespace Rigidity

section Field

variable {K L : Type} [Field K] [Field L] [Algebra K L] {F : IntermediateField K L} {y : L}

theorem exists_separating_map (hy : y ∉ F) :
    ∃ φ : L →+ L, φ y ≠ 0 ∧ (∀ v ∈ F, φ v = 0) ∧ ∀ u, ∀ v ∈ F, φ (u * v) = φ u * v := by
  have hy' : y ∉ LinearMap.range (Algebra.linearMap F L) := by
    rintro ⟨v, rfl⟩
    exact hy v.2
  obtain ⟨φ, hφy, hφ⟩ := Submodule.exists_le_ker_of_notMem hy'
  refine ⟨(Algebra.linearMap F L ∘ₗ φ).toAddMonoidHom, fun h => hφy (Subtype.ext h),
    fun v hv => congrArg Subtype.val (LinearMap.mem_ker.1 (hφ ⟨⟨v, hv⟩, rfl⟩)), fun u v hv => ?_⟩
  rw [mul_comm u v, mul_comm _ v]
  exact congrArg Subtype.val (φ.map_smul (⟨v, hv⟩ : F) u)

theorem exists_derivation_aeval (D : Derivation ℤ L L) (hF : ∀ c ∈ F, D c ∈ F) (y : L) (P : F[X]) :
    ∃ Q : F[X], (∀ i, (Q.coeff i : L) = D (P.coeff i)) ∧
      D (aeval y P) = aeval y Q + D y * aeval y (derivative P) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ h₁ h₂ =>
    obtain ⟨Q₁, c₁, e₁⟩ := h₁
    obtain ⟨Q₂, c₂, e₂⟩ := h₂
    refine ⟨Q₁ + Q₂, fun i => by simp [c₁, c₂], ?_⟩
    simp only [map_add, e₁, e₂]
    ring
  | monomial n c =>
    refine ⟨monomial n ⟨D c, hF c c.2⟩, fun i => ?_, ?_⟩
    · by_cases h : n = i <;> simp [coeff_monomial, h]
    · rw [derivative_monomial, aeval_monomial, aeval_monomial, aeval_monomial,
        (algebraMap F L).map_mul, map_natCast, D.leibniz, D.leibniz_pow]
      simp only [IntermediateField.algebraMap_apply, smul_eq_mul, nsmul_eq_mul]
      ring

theorem derivation_minpoly_coeff (D : Derivation ℤ L L) (hF : ∀ c ∈ F, D c ∈ F)
    (hy : IsIntegral F y) (hDy : D y ∈ F) {n : ℕ} (hn : (minpoly F y).natDegree = n + 1) :
    D ((minpoly F y).coeff n) + D y * (n + 1) = 0 := by
  obtain ⟨Q, hQ, e⟩ := exists_derivation_aeval D hF y (minpoly F y)
  have htop : (minpoly F y).coeff (n + 1) = 1 := hn ▸ (minpoly.monic hy).coeff_natDegree
  have hhigh (i : ℕ) (hi : n + 1 < i) : (minpoly F y).coeff i = 0 :=
    coeff_eq_zero_of_natDegree_lt (hn.trans_lt hi)
  have hzero : Q + C (⟨D y, hDy⟩ : F) * derivative (minpoly F y) = 0 := by
    refine eq_zero_of_dvd_of_degree_lt (minpoly.dvd F y (by simpa using e.symm)) ?_
    rw [degree_eq_natDegree (minpoly.ne_zero hy), degree_lt_iff_coeff_zero, hn]
    intro i hi
    have hQi : Q.coeff i = 0 := by
      rcases hi.eq_or_lt with rfl | h
      · simpa [htop] using hQ (n + 1)
      · simpa [hhigh i h] using hQ i
    simp [coeff_derivative, hQi, hhigh (i + 1) (by omega)]
  simpa [coeff_derivative, htop, hQ] using congrArg (fun P : F[X] => (P.coeff n : L)) hzero

theorem mem_of_derivation_mem [CharZero L] {D : L → L} (hadd : ∀ u v, D (u + v) = D u + D v)
    (hmul : ∀ u v, D (u * v) = u * D v + v * D u) (hF : ∀ c ∈ F, D c ∈ F)
    (hconst : ∀ c, D c = 0 → c ∈ F) (hy : IsAlgebraic K y) (hDy : D y ∈ F) : y ∈ F := by
  obtain ⟨δ, rfl⟩ : ∃ δ : Derivation ℤ L L, ⇑δ = D :=
    ⟨Derivation.mk' (AddMonoidHom.mk' D hadd).toIntLinearMap hmul, rfl⟩
  have hint : IsIntegral F y := hy.isIntegral.tower_top
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (minpoly.natDegree_pos hint).ne'
  have hsum : ((minpoly F y).coeff n : L) + y * (n + 1) ∈ F :=
    hconst _ (by simpa [mul_comm] using derivation_minpoly_coeff δ hF hint hDy hn)
  rw [← mul_div_cancel_right₀ y (Nat.cast_add_one_ne_zero n)]
  exact div_mem ((add_mem_cancel_left ((minpoly F y).coeff n).2).1 hsum)
    (add_mem (natCast_mem F n) (one_mem F))

end Field

variable {k R : Type} [Field k] [CommRing R] [Algebra k R]
  {F : IntermediateField (RatFunc k) (LaurentSeries k)} {I J : Ideal R} {f g : R⟦X⟧}

section Laurent

theorem coe_polynomial_mem (P : k[X]) : ((P : k⟦X⟧) : LaurentSeries k) ∈ F := by
  rw [RatFunc.coe_coe]
  exact F.algebraMap_mem _

theorem isAlgebraic_coe {y : k⟦X⟧} (hy : IsAlgebraic k[X] y) :
    IsAlgebraic (RatFunc k) (y : LaurentSeries k) := by
  refine hy.ringHom_of_comp_eq (algebraMap k[X] (RatFunc k)) (HahnSeries.ofPowerSeries ℤ k)
    (RatFunc.algebraMap_injective k) (RingHom.ext fun P => ?_)
  have e : algebraMap k[X] k⟦X⟧ P = P := by simp [PowerSeries.algebraMap_apply']
  exact (RatFunc.coe_coe P).symm.trans (congrArg (HahnSeries.ofPowerSeries ℤ k) e.symm)

variable [CharZero k] {y : LaurentSeries k}

theorem mem_of_laurent_derivative_eq_zero (hy : LaurentSeries.derivative k y = 0) : y ∈ F := by
  have e : y = HahnSeries.C (y.coeff 0) := by
    ext m
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simpa [hm] using congrArg (fun z : LaurentSeries k => z.coeff (m - 1)) hy
  rw [e, ← PowerSeries.coe_C, ← Polynomial.coe_C]
  exact coe_polynomial_mem _

theorem mem_of_laurent_derivative_mem [FiniteDimensional (RatFunc k) F]
    (hy : IsAlgebraic (RatFunc k) y) (hDy : LaurentSeries.derivative k y ∈ F) : y ∈ F :=
  have : CharZero (LaurentSeries k) :=
    charZero_of_injective_algebraMap (algebraMap k (LaurentSeries k)).injective
  mem_of_derivation_mem (D := fun z : LaurentSeries k => LaurentSeries.derivative k z)
    (fun _ _ => map_add _ _ _) laurent_derivative_mul (fun _ => laurent_derivative_mem F)
    (fun _ => mem_of_laurent_derivative_eq_zero) hy hDy

end Laurent

section Component

variable (ℓ : R →ₗ[k] k)

theorem coeff_component (f : R⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m (component ℓ f) = ℓ (PowerSeries.coeff m f) :=
  PowerSeries.coeff_mk _ _

theorem component_add (f g : R⟦X⟧) : component ℓ (f + g) = component ℓ f + component ℓ g := by
  ext m
  simp [coeff_component]

theorem component_neg (f : R⟦X⟧) : component ℓ (-f) = -component ℓ f := by
  ext m
  simp [coeff_component]

theorem component_C_mul (r : R) (f : R⟦X⟧) :
    component ℓ (PowerSeries.C r * f) = component (ℓ ∘ₗ LinearMap.mulLeft k r) f := by
  ext m
  simp [coeff_component]

theorem component_derivative (f : R⟦X⟧) : component ℓ (PowerSeries.derivative (R := R) f) =
    PowerSeries.derivative (R := k) (component ℓ f) := by
  ext m
  simp only [coeff_component, PowerSeries.coeff_derivative, ← Nat.cast_succ, ← nsmul_eq_mul',
    map_nsmul]

theorem component_polynomial_mem (P : R[X]) : (component ℓ (P : R⟦X⟧) : LaurentSeries k) ∈ F := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [Polynomial.coe_add, component_add, PowerSeries.coe_add]
    exact add_mem hP hQ
  | monomial n r =>
    have e : component ℓ ((monomial n r : R[X]) : R⟦X⟧) = ((monomial n (ℓ r) : k[X]) : k⟦X⟧) := by
      ext m
      simp only [coeff_component, coeff_coe, coeff_monomial, apply_ite ℓ, map_zero]
    rw [e]
    exact coe_polynomial_mem _

theorem component_C_mem (r : R) : (component ℓ (PowerSeries.C r) : LaurentSeries k) ∈ F := by
  simpa only [Polynomial.coe_C] using component_polynomial_mem (F := F) ℓ (C r)

theorem component_mul {n : ℕ} {b : Fin n → R} {c : Fin n → R →ₗ[k] k}
    (hb : ∀ r, r - ∑ i, c i r • b i ∈ I) (f g : R⟦X⟧)
    (hℓ : ∀ r ∈ I, ∀ m, ℓ (r * PowerSeries.coeff m g) = 0) :
    (component ℓ (f * g) : LaurentSeries k) = ∑ i, (component (c i) f : LaurentSeries k) *
      (component ℓ (PowerSeries.C (b i) * g) : LaurentSeries k) := by
  suffices e : component ℓ (f * g) =
      ∑ i, component (c i) f * component ℓ (PowerSeries.C (b i) * g) by
    simp only [e, map_sum, map_mul]
  ext m
  simp only [map_sum, PowerSeries.coeff_mul m, coeff_component, PowerSeries.coeff_C_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simpa [sub_mul, Finset.sum_mul, sub_eq_zero] using hℓ _ (hb (PowerSeries.coeff p.1 f)) p.2

end Component

def seriesIdeal (I : Ideal R) : Ideal R⟦X⟧ :=
  RingHom.ker (PowerSeries.map (Ideal.Quotient.mk I))

theorem mem_seriesIdeal : f ∈ seriesIdeal I ↔ ∀ m, PowerSeries.coeff m f ∈ I := by
  simp [seriesIdeal, PowerSeries.ext_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem derivative_mem_seriesIdeal (hf : f ∈ seriesIdeal I) :
    PowerSeries.derivative (R := R) f ∈ seriesIdeal I := by
  refine mem_seriesIdeal.2 fun m => ?_
  rw [PowerSeries.coeff_derivative]
  exact I.mul_mem_right _ (mem_seriesIdeal.1 hf _)

variable (F) in
def ComponentsIn (I : Ideal R) (f : R⟦X⟧) : Prop :=
  ∀ ℓ : R →ₗ[k] k, (∀ r ∈ I, ℓ r = 0) → (component ℓ f : LaurentSeries k) ∈ F

theorem ComponentsIn.C_mul (hf : ComponentsIn F I f) (r : R) :
    ComponentsIn F I (PowerSeries.C r * f) := fun ℓ hℓ => by
  rw [component_C_mul]
  exact hf _ fun s hs => hℓ _ (I.mul_mem_left r hs)

theorem ComponentsIn.derivative [CharZero k] [FiniteDimensional (RatFunc k) F]
    (hf : ComponentsIn F I f) : ComponentsIn F I (PowerSeries.derivative (R := R) f) := by
  intro ℓ hℓ
  rw [component_derivative, ← laurent_derivative_coe]
  exact laurent_derivative_mem F (hf ℓ hℓ)

theorem ComponentsIn.of_derivative [CharZero k] [FiniteDimensional (RatFunc k) F]
    (halg : ComponentsIn (algebraicClosure (RatFunc k) (LaurentSeries k)) I f)
    (hf : ComponentsIn F I (PowerSeries.derivative (R := R) f)) : ComponentsIn F I f := by
  refine fun ℓ hℓ => mem_of_laurent_derivative_mem (mem_algebraicClosure_iff.1 (halg ℓ hℓ)) ?_
  rw [laurent_derivative_coe, ← component_derivative]
  exact hf ℓ hℓ

section FiniteCodimension

variable [Module.Finite k (R ⧸ I)]

variable (k I) in
theorem exists_coordinates : ∃ (n : ℕ) (b : Fin n → R) (c : Fin n → R →ₗ[k] k),
    (∀ r, r - ∑ i, c i r • b i ∈ I) ∧ ∀ i, ∀ r ∈ I, c i r = 0 := by
  have e := Module.finBasis k (R ⧸ I)
  choose b hb using fun i => Ideal.Quotient.mkₐ_surjective k I (e i)
  refine ⟨_, b, fun i => e.coord i ∘ₗ (Ideal.Quotient.mkₐ k I).toLinearMap, fun r => ?_,
    fun i r hr => by simp [Ideal.Quotient.eq_zero_iff_mem.2 hr]⟩
  rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk k, map_sum]
  simp only [map_smul, hb]
  exact (e.sum_repr _).symm

theorem ComponentsIn.mul (hf : ComponentsIn F I f) (hg : ComponentsIn F J g)
    (h : ∀ r ∈ I, ∀ m, r * PowerSeries.coeff m g ∈ J) : ComponentsIn F J (f * g) := by
  intro ℓ hℓ
  obtain ⟨n, b, c, hb, hc⟩ := exists_coordinates k I
  rw [component_mul ℓ hb f g fun r hr m => hℓ _ (h r hr m)]
  exact sum_mem fun i _ => mul_mem (hf _ (hc i)) (hg.C_mul _ ℓ hℓ)

theorem ComponentsIn.exists_lift (hf : ComponentsIn F I f) (J : Ideal R) :
    ∃ g, ComponentsIn F J g ∧ f - g ∈ seriesIdeal I := by
  obtain ⟨n, b, c, hb, hc⟩ := exists_coordinates k I
  let p : R →ₗ[k] R := ∑ i, (c i).smulRight (b i)
  refine ⟨PowerSeries.mk fun m => p (PowerSeries.coeff m f), fun ℓ _ => ?_,
    mem_seriesIdeal.2 fun m => by simpa [p] using hb (PowerSeries.coeff m f)⟩
  simpa only [component, PowerSeries.coeff_mk, LinearMap.comp_apply] using
    hf (ℓ ∘ₗ p) fun r hr => by simp [p, hc _ r hr]

variable (F I) in
def componentRing : Subring R⟦X⟧ where
  carrier := {f | ComponentsIn F I f}
  zero_mem' ℓ _ := by simpa only [map_zero] using component_C_mem (F := F) ℓ 0
  one_mem' ℓ _ := by simpa only [map_one] using component_C_mem (F := F) ℓ 1
  add_mem' hf hg ℓ hℓ := by
    rw [component_add, PowerSeries.coe_add]
    exact add_mem (hf ℓ hℓ) (hg ℓ hℓ)
  neg_mem' hf ℓ hℓ := by
    rw [component_neg, PowerSeries.coe_neg]
    exact neg_mem (hf ℓ hℓ)
  mul_mem' hf hg := ComponentsIn.mul (I := I) hf hg fun _ hr _ => I.mul_mem_right _ hr

theorem ComponentsIn.of_mul_eq_one (hf : ComponentsIn F I f) (hgf : g * f = 1) :
    ComponentsIn F I g := by
  intro ℓ hℓ
  by_contra hg
  obtain ⟨φ, hφg, hφF, hφ⟩ := exists_separating_map hg
  obtain ⟨n, b, c, hb, -⟩ := exists_coordinates k I
  have hmul (h : R⟦X⟧) := component_mul ℓ hb g h fun r hr _ => hℓ _ (I.mul_mem_right _ hr)
  have hcancel (h : R⟦X⟧) : g * (h * f) = h := by rw [mul_left_comm, hgf, mul_one]
  let u (i : Fin n) : LaurentSeries k := component (c i) g
  let v (h : R⟦X⟧) : LaurentSeries k := component ℓ h
  have key (h : R⟦X⟧) (hh : ComponentsIn F I h) :
      φ (v (g * h)) = ∑ i, φ (u i) * v (PowerSeries.C (b i) * h) :=
    (congrArg φ (hmul h)).trans <| (map_sum φ _ _).trans <|
      Finset.sum_congr rfl fun i _ => hφ _ _ (hh.C_mul _ ℓ hℓ)
  apply hφg
  calc φ (v g) = ∑ i, φ (u i) * v (g * (PowerSeries.C (b i) * f)) := by
        simpa only [hcancel, mul_one] using key 1 (componentRing F I).one_mem
    _ = ∑ i, φ (u i) * ∑ j, u j * v (PowerSeries.C (b j) * (PowerSeries.C (b i) * f)) :=
        Finset.sum_congr rfl fun i _ => congrArg (φ (u i) * ·) (hmul _)
    _ = ∑ j, u j * φ (v (g * (PowerSeries.C (b j) * f))) := by
        simp only [key _ (hf.C_mul _), Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_left_comm]
    _ = 0 := Finset.sum_eq_zero fun j _ => by
        rw [hcancel]
        exact mul_eq_zero_of_right _ (hφF _ (component_C_mem ℓ _))

theorem mem_componentRing_of_isRationalSeries (hf : IsRationalSeries f) :
    f ∈ componentRing F I := by
  obtain ⟨q, P, hq, e⟩ := hf
  have hpoly (Q : R[X]) : ComponentsIn F I (Q : R⟦X⟧) := fun ℓ _ => component_polynomial_mem ℓ Q
  have hunit : IsUnit (q : R⟦X⟧) := PowerSeries.isUnit_iff_constantCoeff.2 (by simpa using hq)
  obtain ⟨g, hg⟩ := hunit.exists_left_inv
  rw [← one_mul f, ← hg, mul_assoc, e]
  exact (componentRing F I).mul_mem ((hpoly q).of_mul_eq_one hg) (hpoly P)

theorem exists_field_componentsIn {σ : Type} [Finite σ] (f : σ → R⟦X⟧)
    (halg : ∀ s, ComponentsIn (algebraicClosure (RatFunc k) (LaurentSeries k)) I (f s)) :
    ∃ F : IntermediateField (RatFunc k) (LaurentSeries k), FiniteDimensional (RatFunc k) F ∧
      ∀ s, ComponentsIn F I (f s) := by
  obtain ⟨n, b, c, hb, hc⟩ := exists_coordinates k I
  let u (p : Fin n × σ) : LaurentSeries k := component (c p.1) (f p.2)
  refine ⟨IntermediateField.adjoin (RatFunc k) (Set.range u),
    IntermediateField.finiteDimensional_adjoin ?_, fun s ℓ hℓ => ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact (mem_algebraicClosure_iff.1 (halg p.2 _ (hc p.1))).isIntegral
  · rw [← mul_one (f s), component_mul ℓ hb _ _ fun r hr _ => hℓ _ (I.mul_mem_right _ hr)]
    simp only [mul_one]
    exact sum_mem fun i _ =>
      mul_mem (IntermediateField.subset_adjoin _ _ ⟨(i, s), rfl⟩) (component_C_mem ℓ _)

end FiniteCodimension

section Matrix

variable {ι : Type} [Fintype ι] {a E Z : Matrix ι ι R⟦X⟧}

theorem mul_apply_mem_seriesIdeal (hE : ∀ i j, E i j ∈ seriesIdeal I) (i j : ι) :
    (E * Z) i j ∈ seriesIdeal I := by
  rw [Matrix.mul_apply]
  exact sum_mem fun l _ => Ideal.mul_mem_right _ _ (hE i l)

theorem mul_apply_mem {S : Subring R⟦X⟧} (hE : ∀ i j, E i j ∈ S) (hZ : ∀ i j, Z i j ∈ S)
    (i j : ι) : (E * Z) i j ∈ S := by
  rw [Matrix.mul_apply]
  exact sum_mem fun l _ => mul_mem (hE i l) (hZ l j)

variable [Module.Finite k (R ⧸ I)] [Module.Finite k (R ⧸ J)]

theorem mul_apply_mem_of_mul_le (hIJ : I * I ≤ J) (hEI : ∀ i j, E i j ∈ seriesIdeal I)
    (hE : ∀ i j, E i j ∈ componentRing F J) (hZ : ∀ i j, Z i j ∈ componentRing F I) (i j : ι) :
    (E * Z) i j ∈ componentRing F J := by
  rw [Matrix.mul_apply]
  refine sum_mem fun l _ => ?_
  rw [mul_comm]
  exact ComponentsIn.mul (I := I) (hZ l j) (hE i l) fun r hr m =>
    hIJ (Ideal.mul_mem_mul hr (mem_seriesIdeal.1 (hEI i l) m))

variable [DecidableEq ι]

theorem inv_apply_mem (hdet : IsUnit Z.det) (hZ : ∀ i j, Z i j ∈ componentRing F I) (i j : ι) :
    Z⁻¹ i j ∈ componentRing F I := by
  obtain ⟨Y, rfl⟩ : ∃ Y, (componentRing F I).subtype.mapMatrix Y = Z :=
    ⟨Matrix.of fun i j => ⟨Z i j, hZ i j⟩, rfl⟩
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, ← RingHom.map_adjugate]
  refine mul_mem (ComponentsIn.of_mul_eq_one ?_ (Ring.inverse_mul_cancel _ hdet)) (Y.adjugate i j).2
  rw [← RingHom.map_det]
  exact Y.det.2

theorem map_derivative_mul_inv (hdet : IsUnit Z.det)
    (hZ : Z.map (PowerSeries.derivative (R := R)) = Z * a) :
    (E * Z⁻¹).map (PowerSeries.derivative (R := R)) =
      (E.map (PowerSeries.derivative (R := R)) - E * a) * Z⁻¹ := by
  generalize PowerSeries.derivative (R := R) = D at hZ ⊢
  obtain ⟨T, rfl⟩ : ∃ T, T * Z = E := ⟨_, Matrix.nonsing_inv_mul_cancel_right Z E hdet⟩
  have leibniz : (T * Z).map D = T * Z.map D + T.map D * Z := Matrix.ext fun i j => by
    simp [Matrix.mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]
  rw [leibniz, hZ, Matrix.mul_assoc T Z a, add_sub_cancel_left,
    Matrix.mul_nonsing_inv_cancel_right _ _ hdet, Matrix.mul_nonsing_inv_cancel_right _ _ hdet]

theorem mem_componentRing_of_mul_le [CharZero k] [FiniteDimensional (RatFunc k) F]
    (hIJ : I * I ≤ J) (ha : ∀ i j, IsRationalSeries (a i j)) (hdet : IsUnit Z.det)
    (hZ : Z.map (PowerSeries.derivative (R := R)) = Z * a)
    (halg : ∀ i j, Z i j ∈ componentRing (algebraicClosure (RatFunc k) (LaurentSeries k)) J)
    (hI : ∀ i j, Z i j ∈ componentRing F I) (i j : ι) : Z i j ∈ componentRing F J := by
  obtain ⟨Y, hY, hZY⟩ : ∃ Y : Matrix ι ι R⟦X⟧,
      (∀ i j, Y i j ∈ componentRing F J) ∧ ∀ i j, (Z - Y) i j ∈ seriesIdeal I := by
    choose Y hY hZY using fun i j => ComponentsIn.exists_lift (hI i j) J
    exact ⟨Matrix.of Y, hY, hZY⟩
  have hderiv (i j : ι) :
      ((Z - Y) * Z⁻¹).map (PowerSeries.derivative (R := R)) i j ∈ componentRing F J := by
    rw [map_derivative_mul_inv hdet hZ]
    refine mul_apply_mem_of_mul_le hIJ (fun i j => ?_) (fun i j => ?_) (inv_apply_mem hdet hI) i j
    · exact sub_mem (derivative_mem_seriesIdeal (hZY i j)) (mul_apply_mem_seriesIdeal hZY i j)
    · rw [Matrix.map_sub _ (map_sub _), hZ, Matrix.sub_mul, sub_sub_sub_cancel_left]
      exact sub_mem (mul_apply_mem hY (fun i j => mem_componentRing_of_isRationalSeries (ha i j))
        i j) (ComponentsIn.derivative (hY i j))
  have hZYalg (i j : ι) :
      (Z - Y) i j ∈ componentRing (algebraicClosure (RatFunc k) (LaurentSeries k)) J :=
    sub_mem (halg i j) fun ℓ hℓ => le_algebraicClosure _ _ F (hY i j ℓ hℓ)
  have hquot (i j : ι) : ((Z - Y) * Z⁻¹) i j ∈ componentRing F J :=
    ComponentsIn.of_derivative (mul_apply_mem hZYalg (inv_apply_mem hdet halg) i j) (hderiv i j)
  have h := mul_apply_mem_of_mul_le hIJ (mul_apply_mem_seriesIdeal hZY) hquot hI i j
  rw [Matrix.nonsing_inv_mul_cancel_right _ _ hdet] at h
  simpa using add_mem h (hY i j)

end Matrix

end Rigidity

open Rigidity in
theorem exists_field_of_components {k R : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R]
    {ι : Type} [Fintype ι] [DecidableEq ι] (𝔪 : Ideal R)
    (hfin : ∀ N : ℕ, Module.Finite k (R ⧸ 𝔪 ^ N))
    {a Z : Matrix ι ι R⟦X⟧} (ha : ∀ i j, IsRationalSeries (a i j)) (hdet : IsUnit Z.det)
    (hZ : Z.map (PowerSeries.derivative (R := R)) = Z * a)
    (halg : ∀ (N : ℕ) (ℓ : R →ₗ[k] k), (∀ r ∈ 𝔪 ^ N, ℓ r = 0) →
      ∀ i j, IsAlgebraic k[X] (component ℓ (Z i j))) :
    ∃ F : IntermediateField (RatFunc k) (LaurentSeries k), FiniteDimensional (RatFunc k) F ∧
      ∀ (N : ℕ) (ℓ : R →ₗ[k] k), (∀ r ∈ 𝔪 ^ N, ℓ r = 0) →
        ∀ i j, (component ℓ (Z i j) : LaurentSeries k) ∈ F := by
  have hclosure (N : ℕ) (i j : ι) :
      ComponentsIn (algebraicClosure (RatFunc k) (LaurentSeries k)) (𝔪 ^ N) (Z i j) :=
    fun ℓ hℓ => mem_algebraicClosure_iff.2 (Rigidity.isAlgebraic_coe (halg N ℓ hℓ i j))
  obtain ⟨F, hF, hbase⟩ :=
    exists_field_componentsIn (fun p : ι × ι => Z p.1 p.2) fun p => hclosure 1 p.1 p.2
  have hall (N : ℕ) : ∀ i j, Z i j ∈ componentRing F (𝔪 ^ (N + 1)) := by
    induction N with
    | zero => exact fun i j => hbase (i, j)
    | succ N ih =>
      refine mem_componentRing_of_mul_le ?_ ha hdet hZ (hclosure _) ih
      rw [← pow_add]
      exact Ideal.pow_le_pow_right (by omega)
  exact ⟨F, hF, fun N ℓ hℓ i j =>
    hall N i j ℓ fun r hr => hℓ r (Ideal.pow_le_pow_right N.le_succ hr)⟩

end GrothendieckKatz
