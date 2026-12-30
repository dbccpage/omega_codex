import Gln.GaussianModel.Varieties.Fibre.Cubic.TwistInvariance
import Gln.GaussianModel.Varieties.WeilCohomology.EllipticCurve
import Gln.GaussianModel.Cohomology.Variety.Conormal

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Fibre
open RamanujanBound RamanujanBound.Variety MvPolynomial GaussianCohomology GaussianCohomology.Cubic Function
open Weil (weierstrass)

theorem polynomial_eq : weierstrass.toProjective.polynomial = X 1 ^ 2 * X 2 - (X 0 ^ 3 + X 2 ^ 3) := by
  simp [weierstrass, WeierstrassCurve.Projective.polynomial]

theorem prime_polynomial : Prime weierstrass.toProjective.polynomial := by
  have p : Prime (X 1 : MvPolynomial (Fin 2) Qbar) := X_prime
  have e : finSuccEquiv Qbar 2 weierstrass.toProjective.polynomial = -(Polynomial.X ^ 3 - .C (X 1 * (X 0 ^ 2 - X 1 ^ 2))) := by
    rw [polynomial_eq, show (1 : Fin 3) = Fin.succ 0 from rfl, show (2 : Fin 3) = Fin.succ 1 from rfl]
    simp only [map_sub, map_add, map_mul, map_pow, finSuccEquiv_X_succ, finSuccEquiv_X_zero]; ring
  rw [← MulEquiv.prime_iff (finSuccEquiv Qbar 2), e]
  have m := Polynomial.monic_X_pow_sub_C (X 1 * (X 0 ^ 2 - X 1 ^ 2) : MvPolynomial (Fin 2) Qbar) three_ne_zero
  have d := Polynomial.degree_X_pow_sub_C three_pos (X 1 * (X 0 ^ 2 - X 1 ^ 2) : MvPolynomial (Fin 2) Qbar)
  have P := (Ideal.span_singleton_prime p.ne_zero).2 p
  refine (UniqueFactorizationMonoid.irreducible_iff_prime.1 <| Polynomial.irreducible_of_eisenstein_criterion P (m.symm ▸ P.one_notMem) (fun n l => ?_) (by rw [d]; simp) (fun h => ?_) m.isPrimitive).neg
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right (Nat.cast_lt.1 (l.trans_eq d)).ne, Polynomial.coeff_C]
    split_ifs <;> simp [Ideal.mem_span_singleton]
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right (by simp), Polynomial.coeff_C_zero, zero_sub, neg_mem_iff, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, sq, mul_dvd_mul_iff_left p.ne_zero] at h
    simpa using map_dvd (MvPolynomial.eval (R := Qbar) ![1, 0]) h

set_option maxHeartbeats 800000 in
theorem isCubic_of {σ : Type} {x : (cubic weierstrass).System σ} {a : σ → Fin 3} {y z : σ} (hd : x.deg = (1 : ℤ)) (hv : ∀ j, x.val j = res _ (X (a j)))
    (s : Surjective a) (hy : ∀ j, a j = 1 ↔ j = y) (hz : a z = 2) : IsCubic x y z := by
  set r := res weierstrass
  have ey : x.val y = r (X 1) := by rw [hv, (hy y).2 rfl]
  have ez : x.val z = r (X 2) := by rw [hv, hz]
  have eq : r (X 1) ^ 2 * r (X 2) - (r (X 0) ^ 3 + r (X 2) ^ 3) = 0 := by simpa using (res_eq_zero _).2 polynomial_eq.dvd
  have cube : r (X 2) ∣ r (X 0) ^ 3 := ⟨r (X 1) ^ 2 - r (X 2) ^ 2, by linear_combination -eq⟩
  let P : ℤ → Submodule Qbar (MvPolynomial (Fin 3) Qbar) := (space Qbar (Fin 3)).deg
  have deg (b : ℤ) : (cubic weierstrass).deg (b • x.deg) = (P b).map r.toLinearMap := by rw [hd]; exact congrArg (cubic weierstrass).deg (mul_one b)
  have mem (i) (n : i ≠ 1) : r (X i) ∈ Fibre.origin x y := by obtain ⟨j, rfl⟩ := s i; exact Ideal.subset_span ⟨j, mt (hy j).2 n, hv j⟩
  refine ⟨(Ideal.Quotient.isDomain_iff_prime _).2 ((Ideal.span_singleton_prime prime_polynomial.ne_zero).2 prime_polynomial), fun h => ?_, fun {j} n => ?_,
    fun {f} ⟨g, e⟩ => ?_, fun {b} l => ?_, fun {b} l => ?_, fun {n f} h => ?_, ⟨(originCoords _).eval, by simp [ey, r], ?_, fun n f h => ?_⟩, ?_⟩
  · simpa [polynomial_eq] using map_dvd (MvPolynomial.eval (R := Qbar) ![0, 1, 1]) ((res_eq_zero _).1 (ez.symm.trans h))
  · obtain e | e : a j = 0 ∨ a j = 2 := by have := mt (hy j).1 n; omega
    all_goals rw [ez, hv, e]
    exacts [cube, dvd_pow_self _ three_ne_zero]
  · obtain ⟨f, rfl⟩ := res_surjective _ f
    obtain ⟨g, rfl⟩ := res_surjective _ g
    let c := aeval (R := Qbar) (S₁ := MvPolynomial (Fin 3) Qbar) ![X 0, X 1, 0]
    obtain ⟨w, hw⟩ : X 0 ^ 3 ∣ c f := X_prime.pow_dvd_of_dvd_mul_left (a := X 1) 3 (by simp) <| by
      have := map_dvd c ((res_eq_zero weierstrass (p := X 1 * f - X 2 * g)).1 (by simpa [sub_eq_zero, ey, ez] using e))
      rw [map_sub c (X 1 * f), map_mul c (X 1), map_mul c (X 2)] at this
      simpa [polynomial_eq, c] using this
    have : ((Ideal.Quotient.mkₐ Qbar (.span {r (X 2)})).comp r).comp c = (Ideal.Quotient.mkₐ Qbar _).comp r := algHom_ext fun i => by fin_cases i <;> simp [c]
    rw [ez, ← Ideal.Quotient.eq_zero_iff_dvd]
    exact (AlgHom.congr_fun this f).symm.trans ((Ideal.Quotient.eq_zero_iff_dvd _ (r (c f))).2 (by simpa [hw] using cube.mul_right (r w)))
  · rw [deg, show P b = ⊥ from (Shift.spaceVariables Qbar (Fin 3)).neg (g := fun _ => b) (j := ()) l, Submodule.map_bot]
  · have (b : ℤ) : FiniteDimensional Qbar (P b) := (space Qbar (Fin 3)).O.finite_deg b
    have c (m : ℤ) (l : 0 ≤ m) : 2 * (Module.finrank Qbar (P m) : ℤ) = (m + 2) * (m + 1) := by
      have := Ring.descPochhammer_eq_factorial_smul_choose (m + 2) 2
      rw [← show (space Qbar (Fin 3)).O.euler m = Module.finrank Qbar (P m) from (space_good Qbar (Fin 3) (by simp; omega)).euler, space_euler Qbar (r := 2) (by simp)]
      simp [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub] at this ⊢
      linarith
    let u : (space Qbar (Fin 3)).O.twist (-3 : ℤ) ⟶ (space Qbar (Fin 3)).O :=
      ⟨.lsmul _ _ (form weierstrass).val, fun {g _} h => Variety.mul_mem _ (form weierstrass).mem h (add_add_neg_cancel'_right (G := ℤ) 3 g)⟩
    have k : (r.toLinearMap ∘ₗ (P b).subtype).ker.map (P b).subtype = (P (b + -3)).map (u.hom.restrictScalars Qbar) := by
      rw [LinearMap.ker_comp, Submodule.map_comap_subtype]
      refine le_antisymm (fun f h => ?_) (Submodule.map_le_iff_le_comap.2 fun f h => ⟨u.map_mem h, (res_eq_zero _).2 (dvd_mul_right ..)⟩)
      obtain ⟨g, rfl⟩ := (res_eq_zero _).1 h.2
      exact ⟨_, ((space Qbar (Fin 3)).O.twist (-3 : ℤ)).proj_mem b g, (Mod.proj_hom u b g).symm.trans (Mod.proj_of_mem _ h.1)⟩
    have := (r.toLinearMap ∘ₗ (P b).subtype).finrank_range_add_finrank_ker
    rw [LinearMap.range_comp, Submodule.range_subtype, ← deg, ← Submodule.finrank_map_subtype_eq (P b), k,
      ← (Submodule.equivMapOfInjective _ (mul_right_injective₀ prime_polynomial.ne_zero) _).finrank_eq] at this
    zify at this
    exact mul_left_cancel₀ two_ne_zero (by rw [eq_sub_of_add_eq this, mul_sub, c b (by omega)]; exact (congrArg _ (c (b + -3) (by omega))).trans (by ring))
  · obtain ⟨f, hf, rfl⟩ := (deg n).le h
    have := Ideal.mem_map_of_mem r ((mem_pow_idealOfVars_iff n f).2 fun d m => by
      have : Finsupp.weight (fun _ => (1 : ℤ)) d = n := hf (mem_support_iff.1 m)
      zify; simp [← this, Finsupp.weight_eq_sum, Finsupp.degree_eq_sum])
    rwa [Ideal.map_pow, Ideal.map_span, ← Set.range_comp, ← s.range_comp, show (r ∘ X) ∘ a = x.val from (funext hv).symm] at this
  · refine Ideal.span_le.2 (Set.image_subset_iff.2 fun j n => ?_)
    obtain e | e : a j = 0 ∨ a j = 2 := by have := mt (hy j).1 n; omega
    all_goals simp [hv, e, r]
  · obtain ⟨f, m, rfl⟩ := (deg n).le h
    clear h
    induction m using IsWeightedHomogeneous.induction_on with
    | zero => simp
    | add _ _ _ _ p q => simpa [add_smul, add_sub_add_comm] using add_mem p q
    | monomial d c e =>
      replace e : (d 0 + d 1 + d 2 : ℤ) = n := by simpa [Finsupp.weight_eq_sum, Fin.sum_univ_three] using show Finsupp.weight (fun _ => (1 : ℤ)) d = n from e
      have p := Ideal.Quotient.eq_zero_iff_mem.2 (mem 0 (by simp))
      have q := Ideal.Quotient.eq_zero_iff_mem.2 (mem 2 (by simp))
      rw [← Ideal.Quotient.eq, AlgHom.toLinearMap_apply, originCoords_res, monomial_eq, Finsupp.prod_pow, Fin.prod_univ_three]
      by_cases d0 : d 0 = 0 <;> by_cases d2 : d 2 = 0 <;> simp [p, q, d0, d2, Algebra.smul_def]
      rw [ey, show d 1 = n by omega]
  · obtain ⟨D, e, val⟩ := exists_vectorField weierstrass
    refine ⟨D.val, fun g f h => (e.trans hd.symm) ▸ D.mem h, fun φ n => ?_⟩
    have m (i) : r (X i) ∈ (cubic weierstrass).deg x.deg := hd ▸ (coord _ i).mem
    have d (i) : D.val (r (X i)) = ![2 * r (X 1) * r (X 2), 3 * r (X 0) ^ 2, 0] i := by
      rw [val, bracket_apply, WeierstrassCurve.Projective.polynomialX, WeierstrassCurve.Projective.polynomialY, polynomial_eq]
      fin_cases i <;> simp [r, map_ofNat]; ring
    rw [ez] at n
    by_cases c : φ (r (X 0)) = 0
    · refine ⟨_, m 0, c, fun h => ?_⟩
      replace h : φ (r (X 1)) = 0 := by simpa [d, n, map_ofNat] using h
      simpa [c, h, n] using congrArg φ eq
    · exact ⟨φ (r (X 2)) • r (X 1) - φ (r (X 1)) • r (X 2), sub_mem (Submodule.smul_mem _ _ (m 1)) (Submodule.smul_mem _ _ (m 2)),
        by simp [mul_comm], by simp [d, n, c, map_ofNat]⟩

theorem exists_isCubic : ∃ y z, IsCubic (Embedded.axes (X := cubic weierstrass) inferInstance fun _ => 1) y z := by
  let S := Weil.curve.blocks false
  let f (i : Fin 3) : Fin (S.width + 1) := Fin.succ (Fintype.equivFin (∀ i, (S.factor i).Var) fun _ => i)
  have e (i) : S.axis (f i) () = i := congr_fun (Equiv.symm_apply_apply (Fintype.equivFin _) _) ()
  refine ⟨f 1, f 2, isCubic_of (a := (S.axis · ())) rfl (fun j => ?_) (fun i => ⟨_, e i⟩) (fun j => ⟨?_, fun h => h ▸ e 1⟩) (e 2)⟩
  · exact congrArg (res _) (show renameEquiv _ _ (S.axes Qbar _ j) = _ by simp [Blocks.axes]; rfl)
  · refine Fin.cases (fun h => absurd (show (0 : Fin 3) = 1 from h) (by simp)) (fun j h => congrArg Fin.succ ?_) j
    exact (Equiv.symm_apply_eq _).1 (funext fun _ => h)

end GaussianVarieties.Fibre
