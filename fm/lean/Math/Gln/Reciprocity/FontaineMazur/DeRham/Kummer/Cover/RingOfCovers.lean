import Mathlib

open Polynomial

namespace FontaineMazurTheory.DeRham.Kummer

class MonicsSplit (R : Type) [CommRing R] : Prop where
  splits : ∀ {P : R[X]}, P.Monic → P.Splits

variable {R S : Type} [CommRing R] [CommRing S]

instance monicsSplit_integralClosure (K : Type) [Field K] [IsAlgClosed K] [Algebra R K] :
    MonicsSplit (integralClosure R K) where
  splits {P} monic := by
    refine Splits.of_splits_map_of_injective (i := algebraMap _ K) Subtype.val_injective
      (IsAlgClosed.splits _) fun a ha => ⟨⟨a, ?_⟩, rfl⟩
    exact isIntegral_trans (A := integralClosure R K) a ⟨P, monic, by
      simpa [eval_map] using (isRoot_of_mem_roots ha).eq_zero⟩

variable (R) in
theorem exists_monicsSplit [IsDomain R] : ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S),
    IsDomain S ∧ Algebra.IsIntegral R S ∧ FaithfulSMul R S ∧ MonicsSplit S := by
  refine ⟨integralClosure R (AlgebraicClosure (FractionRing R)), inferInstance, inferInstance,
    inferInstance, inferInstance, ?_, inferInstance⟩
  refine (faithfulSMul_iff_algebraMap_injective ..).2 fun a b h => ?_
  exact IsFractionRing.injective R (FractionRing R)
    ((algebraMap _ (AlgebraicClosure (FractionRing R))).injective (congrArg Subtype.val h))

namespace MonicsSplit

variable [MonicsSplit R]

theorem exists_root {P : R[X]} (monic : P.Monic) (pos : P.natDegree ≠ 0) : ∃ a, P.eval a = 0 :=
  (splits monic).exists_eval_eq_zero (degree_ne_of_natDegree_ne pos)

theorem exists_pow_eq [Nontrivial R] (a : R) {n : ℕ} (ne : n ≠ 0) : ∃ b, b ^ n = a := by
  simpa [sub_eq_zero] using exists_root (monic_X_pow_sub_C a ne) (by rwa [natDegree_X_pow_sub_C])

instance quotient (I : Ideal R) : MonicsSplit (R ⧸ I) where
  splits {P} monic := by
    obtain ⟨Q, rfl, -, h⟩ := lifts_and_natDegree_eq_and_monic
      (mem_lifts_of_surjective Ideal.Quotient.mk_surjective P) monic
    exact (splits h).map _

theorem dvd_coeff [Nontrivial R] {P : R[X]} {d : R} (h : ∀ a, d ∣ P.eval a) : C d ∣ P := by
  let π := Ideal.Quotient.mk (Ideal.span {d})
  have root (a) : (P.map π).eval (π a) = 0 := by
    rw [eval_map_apply]; exact (Ideal.Quotient.eq_zero_iff_dvd ..).2 (h a)
  have key (n : ℕ) : ∃ G : R[X], G.Monic ∧ G.natDegree = n + 1 ∧ G.map π ∣ P.map π := by
    induction n with
    | zero => exact ⟨X - C 0, monic_X_sub_C 0, by simp, by simpa using dvd_iff_isRoot.2 (root 0)⟩
    | succ n ih =>
      obtain ⟨G, monic, deg, Q, e⟩ := ih
      obtain ⟨a, ha⟩ := exists_root (P := G - C 1) (monic.sub_of_left (degree_lt_degree (by simp [deg])))
        (by rw [natDegree_sub_C]; omega)
      rw [eval_sub, eval_C, sub_eq_zero] at ha
      refine ⟨G * (X - C a), monic.mul (monic_X_sub_C a),
        by rw [monic.natDegree_mul (monic_X_sub_C a), deg, natDegree_X_sub_C], ?_⟩
      have := root a
      rw [e, eval_mul, eval_map_apply, ha, map_one, one_mul] at this
      simpa [e] using mul_dvd_mul_left (G.map π) (dvd_iff_isRoot.2 this)
  have zero : P.map π = 0 := by
    nontriviality R ⧸ Ideal.span {d}
    obtain ⟨G, monic, deg, dvd⟩ := key (P.map π).natDegree
    by_contra ne
    exact (monic.map π).not_dvd_of_natDegree_lt ne (by rw [monic.natDegree_map, deg]; omega) dvd
  exact (C_dvd_iff_dvd_coeff ..).2 fun i => (Ideal.Quotient.eq_zero_iff_dvd ..).1 <| by
    simpa using congrArg (coeff · i) zero

variable [IsDomain R]

theorem exists_eq_of_root [IsDomain S] {P : R[X]} (monic : P.Monic) {j : R →+* S} {y : S}
    (root : P.eval₂ j y = 0) : ∃ a, j a = y := by
  rw [(splits monic).eq_prod_roots_of_monic monic] at root
  simp only [eval₂_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map, Multiset.mem_map,
    Function.comp, eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero] at root
  exact root.imp fun _ h => h.2.symm

theorem pow_dvd_coeff {P : R[X]} (monic : P.Monic) {d : R} (h : ∀ a, P.eval a = 0 → d ∣ a) (i : ℕ) :
    d ^ (P.natDegree - i) ∣ P.coeff i := by
  have key (m : Multiset R) (h : ∀ a ∈ m, d ∣ a) : ∃ Q : R[X], (m.map (X - C ·)).prod = Q.scaleRoots d := by
    induction m using Multiset.induction with
    | empty => exact ⟨1, by simp⟩
    | cons a m ih =>
      obtain ⟨Q, e⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
      obtain ⟨b, rfl⟩ := h a (Multiset.mem_cons_self ..)
      refine ⟨(X + C (-b)) * Q, ?_⟩
      rw [mul_scaleRoots_of_noZeroDivisors, X_add_C_scaleRoots, ← e]
      simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_neg]
      ring
  obtain ⟨Q, e⟩ := key P.roots fun a ha => h a (isRoot_of_mem_roots ha)
  rw [← (splits monic).eq_prod_roots_of_monic monic] at e
  simp [e]

theorem dvd_of_root {P : R[X]} (monic : P.Monic) {d a : R} (ne : d ≠ 0) (root : P.eval a = 0)
    (h : ∀ i, d ^ (P.natDegree - i) ∣ P.coeff i) : d ∣ a := by
  choose q hq using h
  let Q : R[X] := X ^ P.natDegree + ∑ i : Fin P.natDegree, C (q i) * X ^ (i : ℕ)
  have hQ : Q.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  let j := algebraMap R (FractionRing R)
  have hd : j d ≠ 0 := by simpa [j] using ne
  obtain ⟨y, hy⟩ : ∃ y, j a = j d * y := ⟨j a / j d, by field_simp⟩
  have : Q.eval₂ j y = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero P.natDegree hd)
    rw [← map_zero j, ← root, eval_eq_sum_range (p := P), Finset.sum_range_succ, Finset.sum_range,
      monic.coeff_natDegree, add_comm]
    simp only [Q, eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow, mul_add,
      Finset.mul_sum, map_add, map_sum, map_mul, map_pow, hy, one_mul, mul_pow, hq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_sub_mul_pow (j d) i.2.le]
    ring
  obtain ⟨b, rfl⟩ := exists_eq_of_root hQ this
  exact ⟨b, IsFractionRing.injective R (FractionRing R) (by rw [map_mul]; exact hy)⟩

theorem exists_point {B : Type} [CommRing B] [Algebra R B] [Algebra R S] (f : B →ₐ[R] S)
    (int : f.toRingHom.IsIntegral) (φ : B →ₐ[R] R) (ker : ∀ b, f b = 0 → φ b = 0) :
    ∃ s : S →ₐ[R] R, ∀ b, s (f b) = φ b := by
  let _ := f.toRingHom.toAlgebra
  have : Algebra.IsIntegral B S := ⟨int⟩
  have := RingHom.ker_isPrime φ
  obtain ⟨q, -, prime, above⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ) (⊥ : Ideal S)
    fun b hb => ker b hb
  have mem (b) : f b ∈ q ↔ φ b = 0 := SetLike.ext_iff.1 above b
  have comm (b) : Ideal.Quotient.mk q (f b) = algebraMap R _ (φ b) :=
    Ideal.Quotient.eq.2 <| by simpa using (mem (b - algebraMap R B (φ b))).2 (by simp)
  have inj : Function.Injective (algebraMap R (S ⧸ q)) := (injective_iff_map_eq_zero _).2 fun a ha => by
    simpa using (mem (algebraMap R B a)).1 (by rw [f.commutes]; exact Ideal.Quotient.eq_zero_iff_mem.1 ha)
  have surj : Function.Surjective (algebraMap R (S ⧸ q)) := fun y => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨P, monic, root⟩ := int y
    have m := monic.map φ.toRingHom
    have : (P.map φ.toRingHom).eval₂ (algebraMap R _) (Ideal.Quotient.mk q y) = 0 := by
      rw [← map_zero (Ideal.Quotient.mk q), ← root, hom_eval₂, eval₂_map]
      congr 1
      exact RingHom.ext fun b => (comm b).symm
    exact exists_eq_of_root m this
  let e := AlgEquiv.ofBijective (Algebra.ofId R (S ⧸ q)) ⟨inj, surj⟩
  exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ R q), fun b => e.symm_apply_eq.2 (comm b)⟩

theorem dvd_of_forall_point [IsIntegrallyClosed R] [IsDomain S] [MonicsSplit S] [Algebra R S]
    [Algebra R[X] S] [IsScalarTower R R[X] S] [Algebra.IsIntegral R[X] S] [FaithfulSMul R[X] S] {d : R}
    (ne : d ≠ 0) {f : S} (h : ∀ s : S →ₐ[R] R, d ∣ s f) : algebraMap R S d ∣ f := by
  have int : IsIntegral R[X] f := Algebra.IsIntegral.isIntegral f
  have monic := minpoly.monic int
  rw [IsScalarTower.algebraMap_apply R R[X] S]
  refine dvd_of_root (monic.map (algebraMap R[X] S)) (by simpa using ne) (by simp) fun i => ?_
  rw [monic.natDegree_map, coeff_map, ← map_pow, ← map_pow]
  refine _root_.map_dvd _ (dvd_coeff fun a => ?_)
  have := pow_dvd_coeff (monic.map (evalRingHom a)) (d := d) (fun b hb => ?_) i
  · simpa [monic.natDegree_map] using this
  obtain ⟨s, hs⟩ := exists_point ((aeval (R := R[X]) f).restrictScalars R)
    (.tower_top C _ <| by
      convert Algebra.IsIntegral.isIntegral (R := R[X]) (A := S) |> id (α := (algebraMap R[X] S).IsIntegral)
      exact RingHom.ext fun _ => aeval_C _ _)
    (aevalTower (aeval a) b) fun P hP => by
      obtain ⟨Q, rfl⟩ := minpoly.isIntegrallyClosed_dvd int hP
      rw [eval_map] at hb
      rw [map_mul]
      exact mul_eq_zero_of_left hb _
  have e : s f = b := by simpa using hs X
  exact e ▸ h s

theorem exists_idempotent [IsLocalRing R] [Algebra R S] [Algebra R[X] S] [IsScalarTower R R[X] S]
    [Algebra.IsIntegral R[X] S] {d f : S} (h : d ∣ f * (f - 1)) (n : ℕ) :
    ∃ e : S, d ^ n * algebraMap R[X] S X ∣ e * (e - 1) ∧ f ∣ e ∧ f - 1 ∣ e - 1 := by
  obtain ⟨P, monic, root⟩ := Algebra.IsIntegral.isIntegral (R := R[X]) f
  have m := monic.map constantCoeff
  have dvd : algebraMap R[X] S X ∣ aeval f (P.map constantCoeff) := by
    rw [← Ideal.Quotient.eq_zero_iff_dvd, ← map_zero (Ideal.Quotient.mk _), ← root, aeval_def,
      eval₂_map, hom_eval₂, hom_eval₂]
    congr 1
    refine ringHom_ext (fun a => ?_) (.trans (by simp) (Ideal.Quotient.mk_singleton_self _).symm)
    simp only [RingHom.comp_apply, constantCoeff_apply, coeff_C_zero]
    exact congrArg _ (IsScalarTower.algebraMap_apply R R[X] S a)
  classical
  let r := (P.map constantCoeff).roots
  let p (m : Multiset R) : R[X] := (m.map (X - C ·)).prod
  have cop : IsCoprime (p (0 ::ₘ r.filter (¬IsUnit ·))) (p (1 ::ₘ r.filter IsUnit)) := by
    refine Multiset.prod_induction (IsCoprime · _) _ (fun _ _ => .mul_left) isCoprime_one_left <|
      Multiset.forall_mem_map_iff.2 fun a ha => ?_
    refine Multiset.prod_induction (IsCoprime _) _ (fun _ _ => .mul_right) isCoprime_one_right <|
      Multiset.forall_mem_map_iff.2 fun b hb => (isCoprime_X_sub_C_of_isUnit_sub ?_).symm
    have ha : ¬IsUnit a := by aesop
    have hb : IsUnit (b - a + a) := by aesop
    exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hb).resolve_right ha
  have e : P.map constantCoeff = p (r.filter IsUnit) * p (r.filter (¬IsUnit ·)) := by
    simp only [p, ← Multiset.prod_add, ← Multiset.map_add, Multiset.filter_add_not]
    exact (splits m).eq_prod_roots_of_monic m
  have cons (a m) : aeval f (p (a ::ₘ m)) = (f - algebraMap R S a) * aeval f (p m) := by simp [p]
  replace cop : IsCoprime (aeval f _) (aeval f _) := cop.map (aeval f).toRingHom
  rw [cons, cons, map_zero, sub_zero, map_one] at cop
  rw [e, map_mul] at dvd
  generalize aeval f (p (r.filter IsUnit)) = v at *
  generalize aeval f (p (r.filter (¬IsUnit ·))) = u at *
  obtain ⟨a, b, one⟩ := cop.pow (m := n + 1) (n := n + 1)
  have sub : a * (f * u) ^ (n + 1) - 1 = -b * ((f - 1) * v) ^ (n + 1) := by linear_combination one
  refine ⟨a * (f * u) ^ (n + 1), ?_, ((dvd_mul_right ..).pow n.succ_ne_zero).mul_left _,
    sub ▸ ((dvd_mul_right ..).pow n.succ_ne_zero).mul_left _⟩
  refine (mul_dvd_mul (pow_dvd_pow_of_dvd h n) dvd).trans ⟨-a * b * f * (f - 1) * (u * v) ^ n, ?_⟩
  rw [sub]
  simp only [mul_pow]
  ring

end MonicsSplit

end FontaineMazurTheory.DeRham.Kummer
