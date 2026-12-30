import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.RepresentationVirtualLattice
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Adic

noncomputable section
namespace ShtukaTheory.Shtuka
open Module Adic TensorProduct

variable {R O M M' : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']

theorem exists_not_pow_dvd {d : R} (hd : ∀ x, d * x = 0 → x = 0) {ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ ∣ L R) :
    ∃ n, ¬ (ℓ : R) ^ n ∣ d := by
  by_contra! all
  obtain ⟨m, hm⟩ := id h
  obtain ⟨a, b, hab⟩ : IsCoprime (ℓ : R) m := (Nat.coprime_of_squarefree_mul (hm ▸ squarefree)).cast
  have hL (n : ℕ) : (L R : R) ^ n = (m : R) ^ n * ℓ ^ n := by rw [hm]; push_cast; ring
  let x (n : ℕ) : R := ∏ k ∈ .range n, (1 - (a * ℓ) ^ (k + 1))
  have hx (n) : (m : R) ^ n ∣ x n := by
    simpa using Finset.prod_dvd_prod_of_dvd (s := .range n) (fun _ => (m : R)) (fun k => 1 - (a * ℓ) ^ (k + 1))
      fun k _ => .trans ⟨b, by linear_combination -hab⟩ (one_sub_dvd_one_sub_pow _ _)
  have mod (n : ℕ) (u v : R) : u ≡ v [SMOD (Ideal.span {(L R : R)} ^ n • ⊤ : Submodule R R)] ↔ (L R : R) ^ n ∣ u - v := by
    simp [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  obtain ⟨y, hy⟩ := (Adic.complete (R := R)).toIsPrecomplete.prec (f := x) fun {n k} le => (mod ..).2 <| by
    induction k, le using Nat.le_induction with
    | base => simp
    | succ k le ih =>
      rw [← sub_add_sub_cancel _ (x k)]
      refine ih.add ((pow_dvd_pow _ le).trans ?_)
      rw [hL, show x k - x (k + 1) = x k * (ℓ ^ k * (a ^ (k + 1) * ℓ)) by simp only [x, Finset.prod_range_succ]; ring]
      exact mul_dvd_mul (hx k) (dvd_mul_right _ _)
  simp only [mod] at hy
  have zero : y = 0 := hd y <| eq_zero_of_dvd fun n => by
    rw [hL, mul_comm]
    exact mul_dvd_mul (all n) ((dvd_sub_right (hx n)).1 ((Dvd.intro _ (hL n).symm).trans (hy n)))
  have : (ℓ : R) ∣ 1 - a * ℓ := (Nat.cast_dvd_cast h).trans (by simpa [zero, x] using hy 1)
  exact hℓ.coprime_iff_not_dvd.1 (isUnit_natCast.1 (isUnit_of_dvd_one ((dvd_sub_left (dvd_mul_left _ _)).1 this))) h

theorem exists_dvd_pow {d : R} (hd : ∀ x, d * x = 0 → x = 0) : ∃ n, d ∣ (L R : R) ^ n := by
  obtain ⟨n, hn⟩ : ∃ n, ∀ ℓ ∈ (L R).primeFactors, ¬ (ℓ : R) ^ n ∣ d := by
    refine ((Filter.eventually_all_finset (l := .atTop) _).2 fun ℓ h => ?_).exists
    obtain ⟨n, hn⟩ := exists_not_pow_dvd hd (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h)
    exact (Filter.eventually_ge_atTop n).mono fun k le e => hn ((pow_dvd_pow _ le).trans e)
  obtain ⟨y, hy⟩ := dvd_sub_val (n + 1) d
  generalize (toZMod (n + 1) d).val = k at hy
  obtain ⟨c, hc⟩ : k.gcd (L R ^ (n + 1)) ∣ L R ^ n := (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun p j hp h => by
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    have pL : p ∣ L R := hp.dvd_of_dvd_pow (((dvd_pow_self p hj).trans h).trans (Nat.gcd_dvd_right _ _))
    refine pow_dvd_pow_of_dvd_of_le pL (not_lt.1 fun lt => hn p (Nat.mem_primeFactors.2 ⟨hp, pL, L_ne_zero R⟩) ?_)
    rw [sub_eq_iff_eq_add.1 hy]
    exact ((pow_dvd_pow_of_dvd_of_le (Nat.cast_dvd_cast pL) n.le_succ).mul_right _).add
      (mod_cast Nat.cast_dvd_cast (α := R) (((pow_dvd_pow p lt.le).trans h).trans (Nat.gcd_dvd_left _ _)))
  have e := congrArg (Int.cast : ℤ → R) (Nat.gcd_eq_gcd_ab k (L R ^ (n + 1)))
  have hc := congrArg (Nat.cast : ℕ → R) hc
  generalize Nat.gcdA _ _ = u, Nat.gcdB _ _ = v at e
  push_cast at e hc
  exact ⟨n, (isUnit_one_add (c * (u * y - v) : R)).dvd_mul_right.1 ⟨c * u, by linear_combination hc + c * e - c * u * hy⟩⟩

theorem exists_pow_mem_range [Free R M] [Module.Finite R M] (e : M' ≃ₗ[R] M) {f : M →ₗ[R] M'} (hf : Function.Injective f) :
    ∃ n, ∀ y, ∃ x, f x = (L R : R) ^ n • y := by
  classical
  let b := Free.chooseBasis R M
  let b' := b.map e.symm
  let A := LinearMap.toMatrix b b' f
  have hA (v) : b'.equivFun (f (b.equivFun.symm v)) = A.mulVec v := by
    rw [Basis.equivFun_apply, ← LinearMap.toMatrix_mulVec_repr b, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have inj : Function.Injective A.mulVec := fun v w h =>
    b.equivFun.symm.injective (hf (b'.equivFun.injective (by rw [hA, hA, h])))
  have reg : A.det ∈ nonZeroDivisors R := by
    rw [← Matrix.nonsingular_iff_det_mem_nonZeroDivisors]
    exact .of_linearIndependent_col (Matrix.mulVec_injective_iff.1 inj)
  obtain ⟨n, c, hc⟩ := exists_dvd_pow reg.1
  refine ⟨n, fun y => ⟨b.equivFun.symm (c • A.adjugate.mulVec (b'.equivFun y)), b'.equivFun.injective ?_⟩⟩
  rw [hA, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
    map_smul, hc, mul_comm, mul_smul]

theorem exists_coords [Free R M] [Module.Finite R M] {g : Fin (finrank R M) → M} {e : ℕ}
    (h : mults R M e ≤ .span R (.range g)) : ∃ c : M →ₗ[R] Fin (finrank R M) → R,
      (∀ x, ∑ j, c x j • g j = (L R : R) ^ e • x) ∧ ∀ a : _ → R, c (∑ j, a j • g j) = (L R : R) ^ e • a := by
  let b := finBasis R M
  let T := Fintype.linearCombination R g
  choose a ha using fun k => (Submodule.mem_span_range_iff_exists_fun R).1 (h (smul_mem_mults (n := e) (b k)))
  let c := b.constr R a
  have Tc : T ∘ₗ c = (L R : R) ^ e • .id := b.ext fun k => by
    rw [LinearMap.comp_apply, b.constr_basis]; exact ha k
  have cT : c ∘ₗ T = (L R : R) ^ e • .id := by
    let p := Pi.basisFun R (Fin (finrank R M))
    have m := congrArg (LinearMap.toMatrix b b) Tc
    rw [LinearMap.toMatrix_comp b p b, map_smul, LinearMap.toMatrix_id] at m
    have d := congrArg Matrix.det m
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, ← pow_mul] at d
    apply (LinearMap.toMatrix p p).injective
    rw [LinearMap.toMatrix_comp p b p, map_smul, LinearMap.toMatrix_id]
    apply (Matrix.isRegular_of_isLeftRegular_det (d ▸ isRegular_pow R _ : IsRegular (_ * _)).of_mul_left.left).left
    simp only [← mul_assoc, m, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  exact ⟨c, fun x => congr($Tc x), fun a => congr($cT a)⟩

theorem exists_row {ι : Type} [Fintype ι] {g : ι → M} {e : ℕ} (h : mults R M e ≤ .span R (.range g)) {z : M} {j : ι}
    (hz : z - g j ∈ mults R M (e + 1)) : ∃ a : ι → R, z = g j + (L R : R) • ∑ k, a k • g k := by
  obtain ⟨y, hy⟩ := (mem_mults ..).1 hz
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (h (smul_mem_mults (n := e) y))
  exact ⟨a, by rw [ha, smul_smul, ← pow_succ', hy, add_sub_cancel]⟩

theorem exists_isUnit_add {a u b : R} (h : a * u + b = 1) : ∃ t, IsUnit (a + t * b) := by
  have : IsReduced (ZMod (L R ^ 1)) := isReduced_zmod.2 (.inl (by simpa using squarefree))
  let f := toZMod (R := R) 1
  obtain ⟨e, idem, he⟩ := (IsArtinianRing.isSemisimpleRing_of_isReduced _).ideal_eq_span_idempotent (.span {f a})
  obtain ⟨c, hc⟩ : e ∣ f a := Ideal.mem_span_singleton.1 (he ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨d, hd⟩ : f a ∣ e := Ideal.mem_span_singleton.1 (he ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨t, ht⟩ := toZMod_surjective R 1 (1 - e)
  refine ⟨t, Adic.isUnit_iff.2 (.of_mul_eq_one (d * e + 1 - e) ?_)⟩
  have h : f b = 1 - f a * f u := by rw [eq_sub_of_add_eq' h]; simp
  have idem : e * e = e := idem
  have ae : f a * e = f a := by linear_combination (e - 1) * hc + c * idem
  rw [map_add, map_mul, ht]
  change (f a + (1 - e) * f b) * _ = 1
  rw [show (1 - e) * f b = 1 - e by linear_combination (1 - e) * h + f u * ae]
  linear_combination -e * hd - ae + (2 - d) * idem

theorem exists_basis_of_form {ι : Type} (b : Basis ι R M) (j : ι) {g : M} {l : M →ₗ[R] R} (h : l g = 1) :
    ∃ b' : Basis ι R M, b' j = g := by
  obtain ⟨t, ht⟩ := exists_isUnit_add (add_sub_cancel (b.coord j g * l (b j)) 1)
  obtain ⟨u, hu⟩ := ht.exists_right_inv
  obtain ⟨f, f1, fg⟩ : ∃ f : M →ₗ[R] R, f (b j) = 1 ∧ f g * u = 1 :=
    ⟨b.coord j + t • (l - l (b j) • b.coord j), by simp, by rw [← hu]; simp [h, mul_comm]⟩
  refine ⟨b.map (.ofLinearMap (.id + f.smulRight (g - b j)) (.id - u • f.smulRight (g - b j)) ?_ ?_),
    show b j + f (b j) • (g - b j) = g by simp [f1]⟩ <;>
    ext x <;> simp [f1] <;> linear_combination (norm := module) (-f x * fg) • (g - b j)

variable [Free R O] [Module.Finite R O]

omit [Adic R] [Module.Finite R O] in
variable (R) in
theorem exists_form_unit [Nontrivial O] {g : O} (h : IsUnit g) : ∃ l : O →ₗ[R] R, l g = 1 := by
  let b := Free.chooseBasis R O
  obtain ⟨j⟩ := b.index_nonempty
  exact ⟨b.coord j ∘ₗ .mulLeft R (b j * ↑h.unit⁻¹), by simp⟩

variable (R) in
theorem exists_basis_unit {g : O} (h : IsUnit g) (j : Fin (finrank R O)) : ∃ b : Basis (Fin (finrank R O)) R O, b j = g := by
  have : Nontrivial O := nontrivial_of_finrank_pos (R := R) j.pos
  obtain ⟨l, hl⟩ := exists_form_unit R h
  exact exists_basis_of_form (finBasis R O) j hl

omit [Module.Finite R O] in
variable (R M) in
theorem exists_retraction [Nontrivial O] {g : O} (h : IsUnit g) (n : ℕ) :
    ∃ r : Res R (O ⊗[R] M) n →+ Res R M n, ∀ x, r (Res.map n (TensorProduct.mk R O M g) x) = x := by
  obtain ⟨l, hl⟩ := exists_form_unit R h
  exact ⟨Res.map n (contr M l), Res.mk_surjective.forall.2 fun x => by rw [Res.map_mk, Res.map_mk]; simp [hl]⟩

variable {tr : O →ₗ[R] R}

theorem _root_.ShtukaTheory.IsTrace.exists_formAt (h : IsTrace tr) : ∃ e : ℕ, ∀ l : O →ₗ[R] R, ∃ z, formAt tr z = (L R : R) ^ e • l := by
  classical
  refine exists_pow_mem_range (Free.chooseBasis R O).toDualEquiv.symm (f := (LinearMap.mul R O).flip.compr₂ tr) ?_
  exact (injective_iff_map_eq_zero _).2 fun z e => h.nondeg z fun y => (h.comm z y).trans congr($e y)

theorem _root_.ShtukaTheory.IsTrace.exists_casimir (h : IsTrace tr) :
    ∃ (c : O ⊗[R] O) (m : ℤ), m ≠ 0 ∧ ∀ z, contr O (formAt tr z) c = m • z := by
  obtain ⟨e, he⟩ := h.exists_formAt
  let b := finBasis R O
  choose d hd using fun k => he (b.coord k)
  refine ⟨∑ k, d k ⊗ₜ b k, L R ^ e, pow_ne_zero _ (mod_cast L_ne_zero R), fun z => ?_⟩
  have this (k) : tr (d k * z) = (L R : R) ^ e * b.repr z k := (h.comm _ _).trans congr($(hd k) z)
  simp only [map_sum, contr_tmul, formAt_apply, this, mul_smul, ← Finset.smul_sum, b.sum_repr]
  rw [← Int.cast_smul_eq_zsmul R]; simp

end ShtukaTheory.Shtuka
