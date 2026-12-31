import Gln.GaussianModel.Ramanujan.FormalSchemes.Defs

set_option linter.unusedSectionVars false

namespace RamanujanBound.Formal

variable (k : Type*) [Field k] {p d : ℕ} [hp : Fact p.Prime] [CharP k p] {R S : Type*} [CommRing R] [CommRing S] [Algebra k R]
  {y z : Fin d → R}

namespace Chart

include k in
variable (p R) in
theorem exists_frobenius_pow (j : ℕ) : ∃ F : R →+* R, ∀ a, a ^ p ^ j = F a := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · exact ⟨.id R, fun _ => Subsingleton.elim ..⟩
  have := charP_of_injective_algebraMap (algebraMap k R).injective p
  exact ⟨iterateFrobenius R p j, fun _ => rfl⟩

include k in
variable (p R) in
theorem exists_frobenius : ∃ F : R →+* R, ∀ a, a ^ p = F a := by simpa using exists_frobenius_pow k p R 1

variable {k} in
theorem pow_mem_of_sum_mem (D : Fin d → Derivation k R R) (dual : ∀ i j, D i (z j) = if j = i then 1 else 0) {J : Ideal R}
    (hJ : ∀ i, ∀ f ∈ J, D i f ∈ J) {c : (Fin d → Fin p) → R} (h : ∑ α, c α ^ p * ∏ i, z i ^ (α i : ℕ) ∈ J) (α) : c α ^ p ∈ J := by
  have euler (a : R) (β : Fin d → ℕ) (i) : z i * D i (a ^ p * ∏ j, z j ^ β j) = (β i : k) • (a ^ p * ∏ j, z j ^ β j) := by
    have A : D i (∏ j ∈ Finset.univ.erase i, z j ^ β j) = 0 :=
      Finset.prod_induction _ (D i · = 0) (by simp +contextual) (by simp) (by simp +contextual [dual])
    have B : D i (a ^ p) = 0 := by rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Derivation.leibniz, Derivation.leibniz, A, B, Nat.cast_smul_eq_nsmul]
    cases β i <;> simp [dual]
    ring
  have sep (s : Finset _) : α ∉ s → ∃ w : _ → k, w α ≠ 0 ∧ (∀ β ∈ s, w β = 0) ∧ ∑ β, w β • (c β ^ p * ∏ i, z i ^ (β i : ℕ)) ∈ J := by
    induction s using Finset.induction with
    | empty => exact fun _ => ⟨1, by simpa using h⟩
    | insert β s _ ih =>
      intro n
      rw [Finset.mem_insert, not_or] at n
      obtain ⟨w, ne, e, m⟩ := ih n.2
      obtain ⟨i, n⟩ := Function.ne_iff.1 n.1
      refine ⟨fun γ => w γ * ((γ i : ℕ) - (β i : ℕ)), mul_ne_zero ne (sub_ne_zero.2 fun e => n ?_), by simp +contextual [e], ?_⟩
      · exact Fin.ext (CharP.natCast_injOn_Iio k p (α i).2 (β i).2 e)
      convert sub_mem (J.mul_mem_left (z i) (hJ i _ m)) (J.smul_of_tower_mem ((β i : ℕ) : k) m) using 1
      simp only [map_sum, Derivation.map_smul, Finset.mul_sum, mul_smul_comm, euler, Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by module
  obtain ⟨w, ne, e, m⟩ := sep {α}ᶜ (by simp)
  rw [Fintype.sum_eq_single α fun β n => by simp [e β (by simpa)]] at m
  have m := J.smul_of_tower_mem (w α)⁻¹ m
  rw [inv_smul_smul₀ ne] at m
  suffices ∀ β : Fin d → ℕ, (∀ i, β i < p) → c α ^ p * ∏ j, z j ^ β j ∈ J → c α ^ p ∈ J from this _ (fun i => (α i).2) m
  intro β lt m
  induction β using WellFoundedLT.induction with | _ β ih
  by_cases e : β = 0
  · simpa [e] using m
  obtain ⟨i, ne⟩ := Function.ne_iff.1 e
  obtain ⟨γ, rfl⟩ := exists_add_of_le (a := Pi.single i 1) (b := β) fun j => by by_cases e : j = i <;> simp_all [Nat.one_le_iff_ne_zero]
  refine ih γ (Pi.lt_def.2 ⟨le_add_self, i, by simp⟩) (fun j => le_add_self.trans_lt (lt j)) ?_
  have e : c α ^ p * ∏ j, z j ^ (Pi.single i 1 + γ : _ → ℕ) j = z i * (c α ^ p * ∏ j, z j ^ γ j) := by
    simp [pow_add, Finset.prod_mul_distrib, Pi.single_apply, mul_left_comm, -ite_mul]
  have ne : ((1 + γ i : ℕ) : k) ≠ 0 := (CharP.cast_eq_zero_iff k p _).not.2 (Nat.not_dvd_of_pos_of_lt (by simp) (by simpa using lt i))
  convert J.smul_of_tower_mem ((1 + γ i : ℕ) : k)⁻¹ (hJ i _ m) using 1
  rw [eq_inv_smul_iff₀ ne, e, Derivation.leibniz, smul_eq_mul, euler, dual]
  simp [add_smul, add_comm]

variable {k} in
theorem derivation_mem (D : Derivation k R R) (s : Set R) {f : R} (m : f ∈ Ideal.span ((· ^ p) '' s)) : D f ∈ Ideal.span ((· ^ p) '' s) := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨a, -, rfl⟩ := m; rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul k]; simp
  | zero => simp
  | add _ _ _ _ a b => simpa using add_mem a b
  | smul a _ m b => simpa using add_mem (Ideal.mul_mem_left _ a b) (Ideal.mul_mem_right (D a) _ m)

end Chart

namespace IsPBasis

theorem eq_zero (h : IsPBasis p y) {c : (Fin d → Fin p) → R} (e : ∑ α, c α ^ p * ∏ i, y i ^ (α i : ℕ) = 0) : c = 0 :=
  h.1 (e.trans (by simp [hp.out.ne_zero]))

theorem isReduced (h : IsPBasis p y) : IsReduced R := (isReduced_iff_pow_one_lt p hp.out.one_lt).2 fun a e =>
  congrFun (h.eq_zero (c := fun _ => a) (by simp [e])) 0

theorem map (h : IsPBasis p y) (e : R ≃+* S) : IsPBasis p fun i => e (y i) := by
  simpa [IsPBasis, Function.comp_def] using e.bijective.comp (h.comp e.symm.bijective.comp_left)

include k in
theorem pow (h : IsPBasis p y) (j : ℕ) : IsPBasis (p ^ j) y := by
  induction j with
  | zero => show IsPBasis 1 y; simpa [IsPBasis] using (Equiv.funUnique (Fin d → Fin 1) R).bijective
  | succ j ih =>
    obtain ⟨F, hF⟩ := Chart.exists_frobenius k p R
    let e : (Fin d → Fin p) × (Fin d → Fin (p ^ j)) ≃ (Fin d → Fin (p ^ j * p)) :=
      (Equiv.prodComm ..).trans ((Equiv.arrowProdEquivProdArrow ..).symm.trans (.piCongrRight fun _ => finProdFinEquiv))
    have he (α β i) : (e (α, β) i : ℕ) = α i + β i * p := by simp [e, mul_comm]
    show Function.Bijective fun f : (Fin d → Fin (p ^ j * p)) → R => ∑ α, f α ^ (p ^ j * p) * ∏ i, y i ^ (α i : ℕ)
    convert h.comp (ih.comp_left.comp ((e.symm.arrowCongr (.refl R)).trans (.curry ..)).bijective) with f
    simp [← e.sum_comp, Fintype.sum_prod_type, he, pow_add, pow_mul, hF, Finset.sum_mul, Finset.prod_mul_distrib]
    congr! 2
    ring

include k in
theorem localization (h : IsPBasis p y) (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] :
    IsPBasis p fun i => algebraMap R S (y i) := by
  let _ := ((algebraMap R S).comp (algebraMap k R)).toAlgebra
  obtain ⟨F, hF⟩ := Chart.exists_frobenius k p S
  refine ⟨fun a b e => ?_, fun a => ?_⟩
  · obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite M (a - b)
    choose c hc using hs
    obtain ⟨t, e⟩ := (IsLocalization.map_eq_zero_iff M S (∑ α, c α ^ p * ∏ i, y i ^ (α i : ℕ))).1 <| by
      simp only [hF] at e
      simp [hc, hF, Algebra.smul_def, mul_assoc, ← Finset.mul_sum, sub_mul, e]
    have := h.eq_zero (c := fun α => t * c α) <| by
      simp only [mul_pow, mul_assoc, ← Finset.mul_sum]
      rw [← pow_sub_one_mul hp.out.ne_zero, mul_assoc, e, mul_zero]
    ext α
    have := (IsLocalization.map_eq_zero_iff M S _).2 ⟨t, congrFun this α⟩
    rw [hc, Algebra.smul_def, (IsLocalization.map_units S s).mul_right_eq_zero] at this
    exact sub_eq_zero.1 this
  · obtain ⟨⟨r, s⟩, e⟩ := IsLocalization.surj M a
    obtain ⟨c, hc⟩ := h.2 (r * s ^ (p - 1))
    refine ⟨fun α => IsLocalization.mk' S (c α) s, ((IsLocalization.map_units S s).pow p).mul_left_cancel ?_⟩
    simp only [Finset.mul_sum, ← mul_assoc, ← mul_pow, IsLocalization.mk'_spec']
    simpa [← e, mul_assoc, mul_pow_sub_one hp.out.ne_zero, mul_comm _ a] using congrArg (algebraMap R S) hc

open MvPolynomial in
theorem exists_ringHom (h : IsPBasis p y) {F : R →+* R} (hF : ∀ a, a ^ p = F a) (f : R →+* S) (z : Fin d → S) (hz : ∀ i, f (y i) = z i ^ p) :
    ∃ g : R →+* S, (∀ a, g (a ^ p) = f a) ∧ ∀ i, g (y i) = z i := by
  let u := eval₂Hom F y
  let v := eval₂Hom f z
  have key (q) : ∃ c : (Fin d → Fin p) → R, u q = ∑ α, F (c α) * ∏ i, y i ^ (α i : ℕ) ∧ v q = ∑ α, f (c α) * ∏ i, z i ^ (α i : ℕ) := by
    induction q using MvPolynomial.induction_on' with
    | add a b ha hb =>
      obtain ⟨c, e, e'⟩ := ha
      obtain ⟨c', E, E'⟩ := hb
      exact ⟨c + c', by simp only [map_add, e, e', E, E', Pi.add_apply, add_mul, Finset.sum_add_distrib, and_self]⟩
    | monomial β a =>
      let γ (i) : Fin p := ⟨β i % p, Nat.mod_lt _ hp.out.pos⟩
      use fun α => if α = γ then a * ∏ i, y i ^ (β i / p) else 0
      simp [u, v, apply_ite f, apply_ite F, hz, ← hF (y _), mul_assoc, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add, γ, Nat.div_add_mod]
  have su : Function.Surjective u := fun a => by
    obtain ⟨c, rfl⟩ := h.2 a
    exact ⟨∑ α, C (c α) * ∏ i, X i ^ (α i : ℕ), by simp [u, hF]⟩
  have le : RingHom.ker u ≤ RingHom.ker v := fun q (m : u q = 0) => by
    obtain ⟨c, e, e'⟩ := key q
    obtain rfl : c = 0 := h.eq_zero (by simpa only [hF] using e.symm.trans m)
    simp [e']
  have e := u.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv su) ⟨v, le⟩
  exact ⟨u.liftOfSurjective su ⟨v, le⟩, fun a => by simpa [u, v, hF] using e (C a), fun i => by simpa [u, v] using e (X i)⟩

variable [PerfectField k]

theorem existsUnique_lift (h : IsPBasis p y) [Algebra k S] {N : Ideal S} (hN : N ^ 2 = ⊥) (φ : R →ₐ[k] S ⧸ N) (z : Fin d → S)
    (hz : ∀ i, φ (y i) = z i) : ∃! g : R →ₐ[k] S, (∀ a, φ a = g a) ∧ ∀ i, g (y i) = z i := by
  obtain ⟨F, hF⟩ := Chart.exists_frobenius k p R
  obtain ⟨G, hG⟩ := Chart.exists_frobenius k p S
  obtain ⟨fr, e⟩ : ∃ fr : S ⧸ N →+* S, ∀ a : S, fr a = a ^ p :=
    ⟨Ideal.Quotient.lift N G fun a m => hG a ▸ pow_eq_zero_of_le hp.out.two_le (hN.le (Ideal.pow_mem_pow m 2)), fun a => (hG a).symm⟩
  obtain ⟨g, hg, gy⟩ := h.exists_ringHom hF (fr.comp φ) z (by simp [hz, e])
  replace hg (a) : g a ^ p = fr (φ a) := by simpa using hg a
  refine ⟨⟨g, fun c => ?_⟩, ⟨fun a => ?_, gy⟩, fun g' ⟨A, B⟩ => AlgHom.ext fun a => ?_⟩
  · obtain ⟨c, rfl⟩ := surjective_frobenius k p c
    simpa [frobenius_def, hg] using e (algebraMap k S c)
  · obtain ⟨c, rfl⟩ := h.2 a
    have (b : S ⧸ N) : Ideal.Quotient.mk N (fr b) = b ^ p := by obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b; simp [e]
    simp [hg, gy, hz, this]
  · obtain ⟨c, rfl⟩ := h.2 a
    simp [hg, gy, A, B, e]

theorem formallyEtale (h : IsPBasis p y) : (MvPolynomial.aeval (R := k) y).toRingHom.FormallyEtale := by
  let P := MvPolynomial (Fin d) k
  let _ := (MvPolynomial.aeval (R := k) y).toAlgebra
  have hy (i) : y i = algebraMap P R (.X i) := (MvPolynomial.aeval_X (R := k) y i).symm
  refine Algebra.FormallyEtale.iff_comp_bijective.2 fun B _ _ N hN => (Function.bijective_iff_existsUnique _).2 fun φ => ?_
  let _ := ((algebraMap P B).comp (algebraMap k P)).toAlgebra
  have : IsScalarTower k P B := .of_algebraMap_eq' rfl
  obtain ⟨g, ⟨e, gy⟩, u⟩ := h.existsUnique_lift k hN (φ.restrictScalars k) (fun i => algebraMap P B (.X i)) fun i => hy i ▸ φ.commutes _
  have : g.comp (MvPolynomial.aeval y) = IsScalarTower.toAlgHom k P B := MvPolynomial.algHom_ext fun i =>
    (congrArg g (hy i).symm).trans (gy i)
  refine ⟨⟨g, AlgHom.congr_fun this⟩, AlgHom.ext fun a => (e a).symm, fun g' e => AlgHom.ext fun a => ?_⟩
  exact AlgHom.congr_fun (u (g'.restrictScalars k) ⟨fun a => (AlgHom.congr_fun e a).symm, fun i => hy i ▸ g'.commutes _⟩) a

theorem formallySmooth (h : IsPBasis p y) : Algebra.FormallySmooth k R := by
  let _ := (MvPolynomial.aeval (R := k) y).toAlgebra
  have : Algebra.FormallyEtale _ R := h.formallyEtale k
  exact .comp k (MvPolynomial (Fin d) k) R

theorem exists_lift (h : IsPBasis p y) [Algebra k S] {N : Ideal S} [IsAdicComplete N S] (φ : R →ₐ[k] S ⧸ N) (z : Fin d → S)
    (hz : ∀ i, φ (y i) = z i) : ∃ g : R →ₐ[k] S, (∀ a, φ a = g a) ∧ ∀ i, g (y i) = z i := by
  let _ := (MvPolynomial.aeval (R := k) y).toAlgebra
  let _ := (MvPolynomial.aeval (R := k) z).toAlgebra
  have : Algebra.FormallyEtale _ R := h.formallyEtale k
  have e : φ.comp (MvPolynomial.aeval y) = (Ideal.Quotient.mkₐ k N).comp (MvPolynomial.aeval z) := MvPolynomial.algHom_ext (by simpa using hz)
  obtain ⟨g, e⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := MvPolynomial (Fin d) k) (I := N) (A := R) ⟨φ, AlgHom.congr_fun e⟩
  exact ⟨g.restrictScalars k, fun a => (AlgHom.congr_fun e a).symm, fun i => by simpa [RingHom.algebraMap_toAlgebra] using g.commutes (.X i)⟩

open KaehlerDifferential in
theorem exists_kaehler (h : IsPBasis p y) : ∃ b : Module.Basis (Fin d) R Ω[R⁄k], ∀ i, b i = D k R (y i) := by
  let _ := (MvPolynomial.aeval (R := k) y).toAlgebra
  have : Algebra.FormallyEtale _ R := h.formallyEtale k
  exact ⟨((mvPolynomialBasis k (Fin d)).baseChange R).map (tensorKaehlerEquivOfFormallyEtale k _ R), by simp [RingHom.algebraMap_toAlgebra]⟩

noncomputable def kaehler (h : IsPBasis p y) : Module.Basis (Fin d) R Ω[R⁄k] := (h.exists_kaehler k).choose

@[simp] theorem kaehler_apply (h : IsPBasis p y) (i : Fin d) : h.kaehler k i = KaehlerDifferential.D k R (y i) := (h.exists_kaehler k).choose_spec i

noncomputable def deriv (h : IsPBasis p y) (i : Fin d) : Derivation k R R := ((h.kaehler k).coord i).compDer (KaehlerDifferential.D k R)

theorem deriv_apply (h : IsPBasis p y) (i : Fin d) (f : R) : h.deriv k i f = (h.kaehler k).repr (KaehlerDifferential.D k R f) i := rfl

@[simp] theorem deriv_self (h : IsPBasis p y) (i j : Fin d) : h.deriv k i (y j) = if j = i then 1 else 0 := by
  rw [deriv_apply, ← h.kaehler_apply k, Module.Basis.repr_self_apply]

theorem eq_sum (h : IsPBasis p y) {M : Type*} [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M] (D : Derivation k R M) (f : R) :
    D f = ∑ i, h.deriv k i f • D (y i) := by
  rw [← D.liftKaehlerDifferential_comp_D, ← (h.kaehler k).sum_repr (KaehlerDifferential.D k R f), map_sum]
  simp [deriv_apply]

theorem iff_det (h : IsPBasis p y) : IsPBasis p z ↔ IsUnit (Matrix.of fun i j => h.deriv k j (z i)).det := by
  refine ⟨fun h' => Matrix.isUnit_det_of_right_inverse (B := .of fun i j => h'.deriv k j (y i)) (Matrix.ext fun i j => ?_), fun u => ?_⟩
  · exact (h.eq_sum k (h'.deriv k j) (z i)).symm.trans (h'.deriv_self k j i)
  obtain ⟨B, e⟩ := ((Matrix.isUnit_iff_isUnit_det _).2 u).exists_right_inv
  have dual (i j) : (∑ l, B l i • h.deriv k l) (z j) = if j = i then 1 else 0 := by
    rw [← Matrix.one_apply, ← e, ← Derivation.coeFnAddMonoidHom_apply, map_sum]
    simp [Matrix.mul_apply, mul_comm]
  choose (C : Matrix _ _ R) hC using fun β : Fin d → Fin p => h.2 (∏ i, z i ^ (β i : ℕ))
  obtain ⟨F, hF⟩ := Chart.exists_frobenius k p R
  have e (v : _ → R) : ∑ β : Fin d → Fin p, v β ^ p * ∏ i, z i ^ (β i : ℕ) = ∑ α, Matrix.vecMul v C α ^ p * ∏ i, y i ^ (α i : ℕ) := by
    simp only [← hC, hF, Matrix.vecMul, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  suffices IsUnit (Matrix.of C) by
    simp only [IsPBasis, e]
    exact h.comp ⟨Matrix.vecMul_injective_of_isUnit this, Matrix.vecMul_surjective_iff_isUnit.2 this⟩
  refine (Matrix.isUnit_iff_isUnit_det _).2 (by_contra fun n => ?_)
  obtain ⟨M, mx, m⟩ := exists_max_ideal_of_mem_nonunits n
  rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det, ← Matrix.exists_vecMul_eq_zero_iff] at m
  obtain ⟨v, ne, m⟩ := m
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left v
  have le : Ideal.span ((· ^ p) '' M) ≤ M := Ideal.span_le.2 (Set.forall_mem_image.2 fun a m => M.pow_mem_of_mem m _ hp.out.pos)
  refine ne (funext fun β => Ideal.Quotient.eq_zero_iff_mem.2 (mx.isPrime.mem_of_pow_mem p (le ?_)))
  refine Chart.pow_mem_of_sum_mem _ dual (fun _ _ => Chart.derivation_mem _ _) ?_ β
  rw [e]
  refine sum_mem fun α _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, Ideal.Quotient.eq_zero_iff_mem.1 ?_, rfl⟩)
  exact (RingHom.map_vecMul ..).trans (congrFun m α)

end IsPBasis

end RamanujanBound.Formal
