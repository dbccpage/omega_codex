import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.CharacteristicPolynomial

noncomputable section
namespace ShtukaTheory.Speed
open Polynomial Module

section Act
variable {A E : Type*} [Ring A] [Ring E]

structure IsAct (f : A → E) : Prop where
  one : f 1 = 1
  add (a b) : f (a + b) = f a + f b
  mul {a b} : Commute a b → f (a * b) = f a * f b

variable {f : A → E}

theorem IsAct.zsmul (h : IsAct f) (n : ℤ) (a) : f (n • a) = n • f a := map_zsmul (AddMonoidHom.mk' f h.add) n a
theorem IsAct.int (h : IsAct f) (n : ℤ) : f n = n := by simpa [h.one] using h.zsmul n 1
theorem IsAct.nat (h : IsAct f) (n : ℕ) : f n = n := by simpa using h.int n
theorem IsAct.zero (h : IsAct f) : f 0 = 0 := by simpa using h.int 0

theorem IsAct.pow (h : IsAct f) (a) (n : ℕ) : f (a ^ n) = f a ^ n := by
  induction n with
  | zero => simpa using h.one
  | succ n ih => rw [pow_succ, h.mul (.pow_self a n), ih, pow_succ]

theorem IsAct.aeval (h : IsAct f) (a) (p : ℤ[X]) : f (aeval a p) = aeval (f a) p := by
  induction p using Polynomial.induction_on' with
  | add p q x y => simp only [map_add, h.add, x, y]
  | monomial n c => simp only [aeval_monomial, ← Algebra.smul_def, h.zsmul, h.pow]

theorem IsAct.commute (h : IsAct f) {a b} (c : Commute a b) : Commute (f a) (f b) := by
  rw [commute_iff_eq, ← h.mul c, ← h.mul c.symm, c]

theorem IsAct.comp {B : Type*} [Ring B] {g : E → B} (k : IsAct g) (h : IsAct f) : IsAct fun a => g (f a) :=
  ⟨by rw [h.one, k.one], fun _ _ => by rw [h.add, k.add], fun c => by rw [h.mul c, k.mul (h.commute c)]⟩

theorem isAct_hom (g : A →+* E) : IsAct g := ⟨g.map_one, g.map_add, fun _ => g.map_mul _ _⟩

theorem commute_aeval {a b : A} (c : Commute a b) (p : ℤ[X]) : Commute a (aeval b p) :=
  Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℤ b) c

def satur (B : Subring A) : Subring A where
  carrier := {a | ∃ m : ℤ, m ≠ 0 ∧ m • a ∈ B}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  neg_mem' := fun ⟨m, h, k⟩ => ⟨m, h, by rw [smul_neg]; exact neg_mem k⟩
  add_mem' := fun ⟨m, h, k⟩ ⟨m', h', k'⟩ => ⟨m * m', mul_ne_zero h h', by
    rw [smul_add, mul_smul, mul_smul, smul_comm]; exact add_mem (zsmul_mem k _) (zsmul_mem k' _)⟩
  mul_mem' := fun ⟨m, h, k⟩ ⟨m', h', k'⟩ => ⟨m * m', mul_ne_zero h h', by
    rw [mul_smul_mul_comm]; exact mul_mem k k'⟩

theorem le_satur (B : Subring A) : B ≤ satur B := fun _ h => ⟨1, one_ne_zero, by simpa⟩

theorem aeval_mem {B : Subring A} {a : A} (h : a ∈ B) (p : ℤ[X]) : aeval a p ∈ B := by
  rw [aeval_eq_sum_range]; exact sum_mem fun _ _ => zsmul_mem (pow_mem h _) _

theorem mem_satur {B : Subring A} {F F' : A} {q : ℕ} (hq : q ≠ 0) (e : F * F' = q) (hF : F ∈ B) {p : ℤ[X]} (hp : p ≠ 0)
    (z : aeval F p = 0) : F' ∈ satur B := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  have k : aeval F (p.divX * C (q : ℤ)) + p.coeff 0 • F' = 0 := by
    have := congrArg (aeval F · * F') p.divX_mul_X_add
    simpa [z, add_mul, mul_assoc, e] using this
  by_cases c : p.coeff 0 = 0
  · have d : p.divX ≠ 0 := fun d => hp (by rw [← p.divX_mul_X_add, d, c]; simp)
    have q0 : (q : ℤ) ≠ 0 := by simpa
    refine ih _ ?_ (mul_ne_zero d (C_ne_zero.2 q0)) (by simpa [c] using k) rfl
    have : p.natDegree ≠ 0 := fun h => hp (by rw [eq_C_of_natDegree_eq_zero h, c, C_0])
    rw [natDegree_mul_C q0, natDegree_divX_eq_natDegree_tsub_one]
    omega
  · exact ⟨_, c, eq_neg_of_add_eq_zero_right k ▸ neg_mem (aeval_mem hF _)⟩

theorem mul_divX {s : A} {h : ℤ[X]} (e : aeval s h = 0) : s * aeval s h.divX = -(h.coeff 0 : A) := by
  have := congrArg (aeval s) h.X_mul_divX_add
  exact eq_neg_of_add_eq_zero_left (by simpa [e] using this)

end Act

variable {R O : Type} [CommRing R] [Ring O] [Algebra R O]

theorem isAct_left : IsAct (LinearMap.mulLeft R : O → End R O) := isAct_hom (Algebra.lmul R O).toRingHom

theorem isAct_right : IsAct (LinearMap.mulRight R : O → End R O) :=
  ⟨by ext; simp, fun _ _ => by ext; simp [mul_add], fun c => by ext; simp [mul_assoc, c.eq]⟩

theorem biTrace_zsmul (c : ℤ) (b b' : O) : biTrace R (c • b) (c • b') = c ^ 2 * biTrace R b b' := by
  rw [biTrace, isAct_left.zsmul, isAct_right.zsmul, smul_mul_smul_comm, map_zsmul, zsmul_eq_mul, sq, Int.cast_mul]; rfl

theorem biTrace_map (e : O ≃ₐ[R] O) (b b' : O) : biTrace R (e b) (e b') = biTrace R b b' := by
  rw [biTrace, biTrace, ← LinearMap.trace_conj' (LinearMap.mulLeft R b * _) e.toLinearEquiv]
  congr 1
  ext z
  simp [LinearEquiv.conj_apply]

variable {C q t : ℕ} {F F' : O}

theorem Ordinary.map (h : Ordinary R C q F F' t) (e : O ≃ₐ[R] O) : Ordinary R C q (e F) (e F') t := by
  have a (x p) : aeval (R := ℤ) (e x) p = e (aeval x p) := ((isAct_hom e.toRingHom).aeval x p).symm
  refine ⟨h.prime, by rw [← map_mul, h.mul, map_natCast], by rw [← map_mul, h.mul', map_natCast], ?_, ?_, h.type_le, ?_⟩
  · simpa [a] using h.semisimple
  · simpa only [← map_pow, biTrace_map] using h.rational
  · simpa only [← map_add, a, ← map_mul, biTrace_map, EmbeddingLike.map_eq_zero_iff] using h.poly

theorem Ordinary.mono (h : Ordinary R C q F F' t) {C' : ℕ} (le : C ≤ C') : Ordinary R C' q F F' t :=
  { h with poly := h.poly.imp fun _ ⟨a, b, c, d⟩ => ⟨a, b.trans le,
      fun k => (c k).trans (pow_le_pow_right₀ (by exact_mod_cast h.prime.one_le) le), d⟩ }

structure UnitRoots (C q : ℕ) (F F' : O) : Prop where
  prime : q.Prime
  mul : F * F' = q
  mul' : F' * F = q
  semisimple : ∃ p : ℤ[X], (p.map (Int.castRingHom ℚ)).Separable ∧ aeval F p = 0
  poly : ∃ h : ℤ[X], h.Monic ∧ h.natDegree ≤ C ∧ (∀ k, |h.coeff k| ≤ q ^ C) ∧ ¬ (q : ℤ) ∣ h.coeff 0 ∧ aeval (F + F') h = 0

theorem UnitRoots.ordinary_of_simple [CharZero R] (h : UnitRoots C q F F') {tr : O →ₗ[R] R} {g : ℕ}
    (rk : finrank R O = 4 * g ^ 2) (one : tr 1 = 2 * g) (bi : ∀ b b', biTrace R b b' = tr b * tr b')
    (int : ∀ k : ℕ, ∃ n : ℤ, tr (F * (F + F') ^ k) = n ∧ tr (F' * (F + F') ^ k) = n)
    (rat : ∀ k : ℕ, IsRat (tr (F ^ k))) : Ordinary R C q F F' (g ^ 2) := by
  refine ⟨h.prime, h.mul, h.mul', h.semisimple, fun m n => bi _ _ ▸ (rat m).mul (rat n), by omega, ?_⟩
  obtain ⟨p, a, b, c, d, e⟩ := h.poly
  obtain ⟨n, x, y⟩ : ∃ n : ℤ, tr (F * aeval (F + F') p.divX) = n ∧ tr (F' * aeval (F + F') p.divX) = n := by
    choose n x y using int
    refine ⟨∑ k ∈ .range (p.divX.natDegree + 1), p.divX.coeff k * n k, ?_⟩
    simp only [aeval_eq_sum_range, Finset.mul_sum, map_sum, mul_smul_comm, map_zsmul, x, y]
    simp
  have k : n + n = -p.coeff 0 * (2 * g) := Int.cast_injective (α := R) <| by
    have := congrArg tr (mul_divX e)
    rw [add_mul, map_add, x, y, map_neg, ← zsmul_one (R := O), map_zsmul, one] at this
    simpa using this
  obtain rfl : n = -p.coeff 0 * g := by linarith
  exact ⟨p, a, b, c, d, e, _, .refl _, by rw [bi, x, y]; push_cast; ring, by rw [bi, x, y]; push_cast; ring⟩

theorem unitRoots_of_quadratic {a : ℤ} (hq : q.Prime) (e : F * (a - F) = q) (le : |a| ≤ q) (nd : ¬ (q : ℤ) ∣ a) :
    UnitRoots 1 q F (a - F) := by
  have q1 : (1 : ℤ) ≤ q := by exact_mod_cast hq.one_le
  refine ⟨hq, e, ?_, ⟨X * (Polynomial.C a - X) - Polynomial.C (q : ℤ), ?_, by simp [e]⟩, X - Polynomial.C a,
    monic_X_sub_C a, natDegree_X_sub_C_le a, fun k => ?_, by simpa, by simp⟩
  · rw [← e, sub_mul, mul_sub, Int.cast_comm]
  · have d : (a : ℚ) ^ 2 - 4 * q ≠ 0 := fun d => nd <| (Nat.prime_iff_prime_int.1 hq).dvd_of_dvd_pow (n := 2)
      ⟨4, Int.cast_injective (α := ℚ) (by push_cast; linarith)⟩
    obtain ⟨c, hc⟩ := d.isUnit.exists_left_inv
    have := congrArg Polynomial.C hc
    refine ⟨Polynomial.C c * 4, Polynomial.C c * ((a : ℚ[X]) - 2 * X), ?_⟩
    simp [map_ofNat] at this ⊢
    linear_combination this
  · rw [coeff_sub, coeff_X, coeff_C]
    rcases k with _ | _ | k <;> simp [le, q1]

theorem ordinary_of_quadratic [CharZero R] {tr : O →ₗ[R] R} {a : ℤ} (hq : q.Prime) (rk : finrank R O = 4) (one : tr 1 = 2)
    (bi : ∀ b b', biTrace R b b' = tr b * tr b') (ha : tr F = a) (e : F * (a - F) = q) (le : |a| ≤ q) (nd : ¬ (q : ℤ) ∣ a) :
    Ordinary R 1 q F (a - F) 1 := by
  have sm (n : ℤ) (z : O) : tr (z * n) = tr z * n := by rw [← zsmul_eq_mul', map_zsmul, zsmul_eq_mul']
  have sq : F * F = F * a - q := by rw [← e]; noncomm_ring
  refine (unitRoots_of_quadratic hq e le nd).ordinary_of_simple (g := 1) (tr := tr) rk (by simpa) bi
    (fun k => ⟨a * a ^ k, ?_⟩) ?_
  · rw [add_sub_cancel, ← Int.cast_pow, sm, sm, map_sub, ha, ← one_mul (a : O), sm, one]
    push_cast; constructor <;> ring
  · intro k
    induction k using Nat.twoStepInduction with
    | zero => simpa [one] using IsRat.int (R := R) 2
    | one => simpa [ha] using IsRat.int (R := R) a
    | more k x y =>
      have : F ^ (k + 2) = F ^ (k + 1) * a + F ^ k * (-q : ℤ) := by
        rw [pow_add, pow_two, sq, pow_succ]; push_cast; noncomm_ring
      rw [this, map_add, sm, sm]
      exact (y.mul (.int _)).add (x.mul (.int _))

theorem closure_four {E : Type*} [Ring E] {x : Fin 4 → E} (c : ∀ j k, Commute (x j) (x k)) (f : E →+ R)
    (h : ∀ a b c d : ℕ, IsRat (f (x 0 ^ a * x 1 ^ b * (x 2 ^ c * x 3 ^ d)))) {z : E}
    (hz : z ∈ satur (Subring.closure (.range x))) : IsRat (f z) := by
  obtain ⟨m, hm, hz⟩ := hz
  refine .of_mul hm ?_
  rw [← zsmul_eq_mul, ← map_zsmul]
  refine AddSubgroup.closure_induction (p := fun z _ => IsRat (f z)) (fun z hz => ?_) (by simpa using IsRat.int (R := R) 0)
    (fun _ _ _ _ a b => by simpa using a.add b) (fun _ _ a => by simpa using (IsRat.int (-1)).mul a)
    (Subring.mem_closure_iff.1 hz)
  have := Submonoid.isMulCommutative_closure (M := E) (s := .range x) (by rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩; intros; exact c j k)
  let y (k) : Submonoid.closure (.range x) := ⟨x k, Submonoid.subset_closure ⟨k, rfl⟩⟩
  have m : (⟨z, hz⟩ : Submonoid.closure (.range x)) ∈ Submonoid.closure (.range y) := by
    have k : z ∈ (Submonoid.closure (.range y)).map (Submonoid.subtype _) := by
      rw [MonoidHom.map_mclosure, ← Set.range_comp]; exact hz
    obtain ⟨_, k, rfl⟩ := k
    exact k
  let _ : CommMonoid (Submonoid.closure (.range x)) := { mul_comm := this.is_comm.comm }
  obtain ⟨n, e⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 m
  replace e := congrArg Subtype.val e
  simp [Fin.prod_univ_four, y] at e
  rw [e, mul_assoc]
  exact h ..

theorem exists_ring {A E : Type} [CommRing A] [Ring E] [Algebra A E] (s : Set E) (c : ∀ x ∈ s, ∀ y ∈ s, Commute x y) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra A S) (π : S →ₐ[A] E), Function.Injective π ∧ s ⊆ .range π ∧
      ∀ P : S → Prop, (∀ x, π x ∈ s → P x) → (∀ m, P (algebraMap A S m)) →
        (∀ x y, P x → P y → P (x + y) ∧ P (x * y)) → ∀ x, P x := by
  have : IsMulCommutative (Algebra.adjoin A s) := Algebra.isMulCommutative_adjoin A fun x a y b => by intros; exact c x a y b
  let _ : CommRing (Algebra.adjoin A s) := { mul_comm := this.is_comm.comm }
  exact ⟨Algebra.adjoin A s, _, inferInstance, Subalgebra.val _, Subtype.val_injective,
    fun x h => ⟨⟨x, Algebra.subset_adjoin h⟩, rfl⟩, fun P u v w x => Algebra.adjoin_induction (p := fun x h => P ⟨x, h⟩)
      (fun _ h => u _ h) v (fun _ _ _ _ a b => (w _ _ a b).1) (fun _ _ _ _ a b => (w _ _ a b).2) x.2⟩

theorem isIntegral_of_add_mul {T B : Type} [CommRing T] [CommRing B] [Algebra T B] {u v : B} (s q : T)
    (a : algebraMap T B s = u + v) (m : algebraMap T B q = u * v) : IsIntegral T u := by
  refine ⟨X ^ 2 - Polynomial.C s * X + Polynomial.C q, by monicity!, ?_⟩
  simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow, a, m]; ring

theorem isIntegral_of_add_comm {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {u v : B} {q : A}
    (uv : u * v = algebraMap A B q) (h : IsIntegral A (u + v)) : IsIntegral A u :=
  isIntegral_trans u (isIntegral_of_add_mul (T := integralClosure A B) (v := v) ⟨u + v, h⟩ (algebraMap A _ q) rfl uv.symm)

theorem isIntegral_of_add {A E : Type} [CommRing A] [Ring E] [Algebra A E] {x y : E} {q : A} (c : Commute x y)
    (e : x * y = algebraMap A E q) (h : IsIntegral A (x + y)) : IsIntegral A x := by
  obtain ⟨S, _, _, π, inj, sub, -⟩ := exists_ring (A := A) {x, y} (by
    rintro _ (rfl | rfl) _ (rfl | rfl); exacts [rfl, c, c.symm, rfl])
  obtain ⟨u, rfl⟩ := sub (.inl rfl)
  obtain ⟨v, rfl⟩ := sub (.inr rfl)
  exact (isIntegral_of_add_comm (v := v) (q := q) (inj (by rwa [map_mul, π.commutes]))
    ((isIntegral_algHom_iff π inj).1 (by rwa [map_add]))).map π

variable [IsDomain R] [CharZero R] [Free R O] [Module.Finite R O]

omit [CharZero R] in
theorem biTrace_comm {tr : O →ₗ[R] R} (comm : ∀ x y, tr (x * y) = tr (y * x)) (nondeg : ∀ x, (∀ y, tr (x * y) = 0) → x = 0)
    (b b' : O) : biTrace R b b' = biTrace R b' b := by
  let e := Module.finBasis R O
  let B : O →ₗ[R] Dual R O := (LinearMap.mul R O).compr₂ tr
  let G : End R O := e.toDualEquiv.symm.toLinearMap ∘ₗ B
  have inj : Function.Injective G := e.toDualEquiv.symm.injective.comp <|
    (injective_iff_map_eq_zero B).2 fun x z => nondeg x (LinearMap.congr_fun z)
  have det : (LinearMap.toMatrix e e G).det ≠ 0 := by
    rw [LinearMap.det_toMatrix, Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]; exact inj
  rw [biTrace, biTrace, ← LinearMap.trace_transpose' (LinearMap.mulLeft R b' * _), ← LinearMap.trace_conj' _ e.toDualEquiv.symm]
  generalize hu : LinearMap.mulLeft R b * _ = u
  generalize hv : e.toDualEquiv.symm.conj _ = v
  have k : G * u = v * G := by
    subst hu hv
    refine LinearMap.ext fun x => congrArg e.toDualEquiv.symm (LinearMap.ext fun y => ?_)
    simp [G, B, Dual.transpose_apply, mul_assoc, comm b]
  replace k := congrArg (fun f => ((LinearMap.toMatrix e e G).adjugate * LinearMap.toMatrix e e f).trace) k
  simp only [LinearMap.toMatrix_mul, ← mul_assoc] at k
  rw [Matrix.trace_mul_cycle _ (LinearMap.toMatrix e e v), Matrix.adjugate_mul, Matrix.mul_adjugate] at k
  rw [LinearMap.trace_eq_matrix_trace R e, LinearMap.trace_eq_matrix_trace R e]
  exact mul_left_cancel₀ det (by simpa only [smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul] using k)

theorem UnitRoots.exists_ordinary (h : UnitRoots C q F F') {tr : O →ₗ[R] R} (comm : ∀ x y, tr (x * y) = tr (y * x))
    (nondeg : ∀ x, (∀ y, tr (x * y) = 0) → x = 0) (rat : ∀ m n : ℕ, IsRat (biTrace R (F ^ m) (F ^ n)))
    (lt : 2 * finrank R O < q) : ∃ t, Ordinary R C q F F' t := by
  obtain ⟨p, mon, dg, co, nd, z⟩ := h.poly
  obtain ⟨c, w, hc⟩ := ((Nat.prime_iff_prime_int.1 h.prime).coprime_iff_not_dvd.2 nd).symm
  have cm : Commute F F' := h.mul.trans h.mul'.symm
  let l : Bool → O → End R O := (cond · (LinearMap.mulLeft R) (LinearMap.mulRight R))
  have act (k) : IsAct (l k) := by cases k; exacts [isAct_right, isAct_left]
  let B := Subring.closure {x | ∃ k, x = l k F ∨ x = l k F'}
  have : IsMulCommutative B := Subring.isMulCommutative_closure <| by
    have key (j k) {a b : O} (c : Commute a b) : Commute (l j a) (l k b) := by
      cases j <;> cases k
      exacts [(act false).commute c, (LinearMap.commute_mulLeft_right _ _).symm, LinearMap.commute_mulLeft_right _ _,
        (act true).commute c]
    rintro _ ⟨j, rfl | rfl⟩ _ ⟨k, rfl | rfl⟩ <;> intros
    exacts [key j k rfl, key j k cm, key j k cm.symm, key j k rfl]
  let _ : CommRing B := open scoped IsMulCommutative in inferInstance
  let x (k) : B := ⟨l k F, Subring.subset_closure ⟨k, .inl rfl⟩⟩
  let y (k) : B := ⟨l k F', Subring.subset_closure ⟨k, .inr rfl⟩⟩
  have xy (k) : l k F * l k F' = q := by rw [← (act k).mul cm, h.mul, (act k).nat]
  have zz (k) : aeval (l k F + l k F') p = 0 := by rw [← (act k).add, ← (act k).aeval, z, (act k).zero]
  have int (A : B) : IsIntegral ℤ A.1 := by
    have iff (A : B) := isIntegral_algHom_iff (x := A) B.subtype.toIntAlgHom Subtype.val_injective
    refine Subring.closure_induction (p := fun A _ => IsIntegral ℤ A) ?_ isIntegral_zero isIntegral_one
      (fun a b u v i j => (iff (⟨a, u⟩ + ⟨b, v⟩)).2 (.add ((iff ⟨a, u⟩).1 i) ((iff ⟨b, v⟩).1 j))) (fun _ _ i => i.neg)
      (fun a b u v i j => (iff (⟨a, u⟩ * ⟨b, v⟩)).2 (.mul ((iff ⟨a, u⟩).1 i) ((iff ⟨b, v⟩).1 j))) A.2
    rintro _ ⟨k, rfl | rfl⟩
    · exact isIntegral_of_add (q := (q : ℤ)) ((act k).commute cm) (by simp [xy]) ⟨p, mon, zz k⟩
    · exact isIntegral_of_add (q := (q : ℤ)) ((act k).commute cm).symm (by simp [← ((act k).commute cm).eq, xy])
        ⟨p, mon, add_comm (l k F) _ ▸ zz k⟩
  have ra (A : B) : IsRat (LinearMap.trace R O A) := by
    let g : Fin 4 → B := ![x true, x false, 1, 1]
    refine closure_four (x := fun k => (g k).1) (fun j k => congrArg Subtype.val (mul_comm (g j) (g k)))
      (LinearMap.trace R O).toAddMonoidHom (fun a b _ _ => by simpa [g, x, l, biTrace] using rat a b)
      (Subring.closure_le.2 ?_ A.2)
    have m (k) : l k F ∈ Subring.closure (.range fun k => (g k).1) := Subring.subset_closure (by
      cases k; exacts [⟨1, rfl⟩, ⟨0, rfl⟩])
    obtain ⟨s, sep, e⟩ := h.semisimple
    rintro _ ⟨k, rfl | rfl⟩
    · exact le_satur _ (m k)
    · exact mem_satur h.prime.ne_zero (xy k) (m k) (p := s) (fun z => sep.ne_zero (by simp [z]))
        (by rw [← (act k).aeval, e, (act k).zero])
  let g := Ideal.Quotient.mk (Ideal.span {(q : B)})
  have key {A : B} (i : g A * g A = g A) : ∃ k ≤ finrank R O, ∃ n : ℤ, LinearMap.trace R O A = n ∧ n ≡ k [ZMOD q] := by
    obtain ⟨D, e⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 ((map_mul g _ _).trans i))
    obtain ⟨χ, ch⟩ := exists_isChar (int A) fun n => ra (A ^ n)
    exact ⟨_, (ones_le h.prime ch.monic).trans ch.natDegree.le, ch.trace_ones h.prime (int D) (congrArg Subtype.val e)⟩
  let D (k) : B := aeval (x k + y k) p.divX
  have val (k) (p : ℤ[X]) : (aeval (x k + y k) p).1 = aeval (l k F + l k F') p := (isAct_hom B.subtype).aeval _ p
  have rel (k) : ∃ e, e * e = e ∧ g (x k * D k) * -c = e ∧ g (y k * D k) * -c = 1 - e := by
    have q0 : (q : B ⧸ Ideal.span {(q : B)}) = 0 := (map_natCast g q).symm.trans (Ideal.Quotient.mk_singleton_self _)
    have a := congrArg g (mul_divX (s := x k + y k) (h := p) (Subtype.ext ((val k p).trans (zz k))))
    have b := congrArg g (show x k * y k = q from Subtype.ext (xy k))
    have d := congrArg (Int.cast (R := B ⧸ Ideal.span {(q : B)})) hc
    simp only [map_mul, map_add, map_neg, map_intCast, map_natCast, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_one, q0] at a b d ⊢
    have s : g (y k) * g (D k) * -c = 1 - g (x k) * g (D k) * -c := by linear_combination d - c * a
    exact ⟨_, by linear_combination (g (x k) * g (D k) * -c) * s - (g (D k) * c) ^ 2 * b, rfl, s⟩
  obtain ⟨e, ee, e1, e2⟩ := rel true
  obtain ⟨f, ff, f1, f2⟩ := rel false
  let A := y true * D true * (x false * D false)
  let A' := x true * D true * (y false * D false)
  have vx (k) : (x k * D k).1 = l k (F * aeval (F + F') p.divX) := by
    rw [(act k).mul (commute_aeval (.add_right rfl cm) _), (act k).aeval, (act k).add, ← val]; rfl
  have vy (k) : (y k * D k).1 = l k (F' * aeval (F + F') p.divX) := by
    rw [(act k).mul (commute_aeval (.add_right cm.symm rfl) _), (act k).aeval, (act k).add, ← val]; rfl
  have tA : biTrace R (F' * aeval (F + F') p.divX) (F * aeval (F + F') p.divX) = LinearMap.trace R O A := by
    rw [Subring.coe_mul, vx, vy]; rfl
  have tA' : LinearMap.trace R O A' = LinearMap.trace R O A := by
    rw [← tA, biTrace_comm comm nondeg, Subring.coe_mul, vx, vy]; rfl
  have gA : g (c ^ 2 • A) = (1 - e) * f := by rw [← e2, ← f1, map_zsmul, map_mul, zsmul_eq_mul]; push_cast; ring
  have gA' : g (c ^ 2 • A') = e * (1 - f) := by rw [← f2, ← e1, map_zsmul, map_mul, zsmul_eq_mul]; push_cast; ring
  obtain ⟨χ, ch⟩ := exists_isChar (int A) fun n => ra (A ^ n)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, LinearMap.trace R O A = n := ⟨_, ch.trace⟩
  obtain ⟨t, tl, n₁, a₁, b₁⟩ := key (A := c ^ 2 • A) (by rw [gA]; linear_combination f * f * ee + (1 - e) * ff)
  obtain ⟨k, kl, n₂, a₂, b₂⟩ := key (A := c ^ 2 • A + c ^ 2 • A') (by
    rw [map_add, gA, gA']; linear_combination (1 - 2 * f) ^ 2 * ee + ff)
  simp only [Subring.coe_add, AddSubgroupClass.coe_zsmul, map_add, map_zsmul, tA', hn] at a₁ a₂
  obtain rfl : c ^ 2 * n = n₁ := Int.cast_injective (α := R) (by simpa using a₁)
  obtain rfl : c ^ 2 * n + c ^ 2 * n = n₂ := Int.cast_injective (α := R) (by simpa using a₂)
  have := Int.eq_zero_of_abs_lt_dvd ((b₁.add b₁).symm.trans b₂).dvd (abs_lt.2 (by omega))
  refine ⟨t, h.prime, h.mul, h.mul', h.semisimple, rat, by omega, p, mon, dg, co, nd, z, n, ?_, tA.trans hn,
    (biTrace_comm comm nondeg _ _).trans (tA.trans hn)⟩
  obtain ⟨v, hv⟩ := b₁.dvd
  exact Int.modEq_of_dvd ⟨v * p.coeff 0 ^ 2 - n * w * (c * p.coeff 0 + 1), by
    linear_combination p.coeff 0 ^ 2 * hv + n * (c * p.coeff 0 + 1) * hc⟩

end ShtukaTheory.Speed
