import Gln.GaussianModel.Varieties.Defs

noncomputable section
namespace GaussianVarieties.Weil
open MvPolynomial

variable {A B ι : Type} [CommRing A] [CommRing B]

theorem aeval_smul [Algebra A B] {f : MvPolynomial ι A} {n : ℕ} (h : f.IsHomogeneous n) (c : B) (x : ι → B) : aeval (c * x ·) f = c ^ n * aeval x f := by
  rw [f.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d m => ?_
  simp [aeval_monomial, mul_pow, ← h (mem_support_iff.1 m), Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_left_comm]

theorem map_aeval_int {_ : Algebra ℤ A} [Algebra ℤ B] {G : Type} [FunLike G A B] [RingHomClass G A B] (φ : G) (x : ι → A) (f : MvPolynomial ι ℤ) : φ (aeval x f) = aeval (φ <| x ·) f := by
  induction f using MvPolynomial.induction_on <;> simp_all

theorem derivation_aeval [Fintype ι] [Algebra A B] (D : Derivation A B B) (x : ι → B) (f : MvPolynomial ι A) :
    D (aeval x f) = ∑ i, D (x i) * aeval x (pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on <;> simp_all [mul_add, Finset.sum_add_distrib, Pi.single_apply, apply_ite (aeval x), Finset.mul_sum, mul_left_comm, mul_comm, add_comm]

def cell {P Q : Factor} : P.Var × Q.Var ≃ Fin (P.d + Q.d + ((P.d + P.c) * (Q.d + Q.c) + (P.c + Q.c)) + 1) := Fintype.equivFinOfCardEq (by simp; ring)

variable (P Q : Factor)

structure IsSegre (z : P.Var → Q.Var → B) : Prop where
  minor (i j k l) : z i j * z k l = z i l * z k j
  col (l) : ∀ f ∈ P.eqs, aeval (z · l) f = 0
  row (k) : ∀ f ∈ Q.eqs, aeval (z k) f = 0

def equation (z : P.Var → Q.Var → B) : (P.Var × Q.Var) × P.Var × Q.Var ⊕ Q.Var × P.eqs ⊕ P.Var × Q.eqs → B
  | .inl ((i, j), k, l) => z i j * z k l - z i l * z k j
  | .inr (.inl (l, f)) => aeval (z · l) f.1
  | .inr (.inr (k, f)) => aeval (z k) f.1

variable {P Q}

theorem equation_eq_zero {z : P.Var → Q.Var → B} : (∀ e, equation P Q z e = 0) ↔ IsSegre P Q z := by
  simpa [equation, sub_eq_zero] using ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

theorem map_equation {G : Type} [FunLike G A B] [RingHomClass G A B] (φ : G) (z e) : φ (equation P Q z e) = equation P Q (fun i j => φ (z i j)) e := by
  obtain _ | _ | _ := e <;> simp [equation, map_aeval_int φ]

theorem aeval_mul_eq_zero_of_mem_eqs {f} (m : f ∈ P.eqs) {x : P.Var → B} (h : aeval x f = 0) (c : B) : aeval (c * x ·) f = 0 := by
  rw [aeval_smul (P.homogeneous m).choose_spec, h, mul_zero]

theorem isSegre_mul {x : P.Var → B} {y : Q.Var → B} (a : ∀ f ∈ P.eqs, aeval x f = 0) (b : ∀ f ∈ Q.eqs, aeval y f = 0) : IsSegre P Q (x · * y ·) :=
  ⟨fun _ _ _ _ => by ring, fun l f m => by simpa only [mul_comm] using aeval_mul_eq_zero_of_mem_eqs m (a f m) (y l), fun _ f m => aeval_mul_eq_zero_of_mem_eqs m (b f m) _⟩

theorem exists_jacobian (x : P.Var → Qbar) {k} (n : x k ≠ 0) (z : ∀ f ∈ P.eqs, aeval x f = 0) : ∃ f : Fin P.c → P.eqs,
    (∀ c : _ → Qbar, (∀ j ≠ k, ∑ i, c i * aeval x (pderiv j (map (algebraMap ℤ ℚ) (f i).1)) = 0) → ∀ i, c i = 0) ∧
    ∀ g ∈ P.eqs, ∃ u : MvPolynomial _ ℚ, aeval x u ≠ 0 ∧ ∀ (B : Type) [CommRing B] [Algebra ℚ B] (y : _ → B), (∀ i, aeval y (f i).1 = 0) → aeval y u * aeval y g = 0 := by
  have e {B : Type} [CommRing B] [Algebra ℚ B] (y : P.Var → B) (f) : aeval y (map (Int.castRingHom ℚ) f) = aeval y f := aeval_map_algebraMap ..
  obtain ⟨f, m, li, gen⟩ := P.smooth.jacobian x (fun o => n congr($o k)) (by simpa only [Set.forall_mem_image, e])
  choose g m h using m
  obtain rfl := funext h
  refine ⟨fun i => ⟨_, m i⟩, fun c h => Fintype.linearIndependent_iff.1 li c (funext fun j => ?_), fun f m => (gen _ ⟨f, m, rfl⟩).imp fun u h => ⟨h.1, fun B _ _ y z => ?_⟩⟩
  · obtain rfl | o := eq_or_ne j k
    swap; · simpa using h j o
    have : ∑ j, x j * ∑ i, c i * aeval x (pderiv j (map (algebraMap ℤ ℚ) (g i))) = 0 := by
      simp only [Finset.mul_sum, mul_left_comm (x _)]
      refine Finset.sum_comm.trans (Finset.sum_eq_zero fun i _ => ?_)
      simpa [(e ..).trans (z _ (m i)), Finset.mul_sum] using congr(c i * aeval x $(((P.homogeneous (m i)).choose_spec.map (Int.castRingHom ℚ)).sum_X_mul_pderiv))
    rw [Fintype.sum_eq_single j fun k o => by rw [h k o, mul_zero]] at this
    simpa [n] using this
  · simpa only [RingHom.mem_ker, map_mul, e] using (Ideal.span_le (I := RingHom.ker (aeval y))).2 (Set.range_subset_iff.2 fun i => (e ..).trans (z i)) h.2

theorem smooth_segre : GaussianCohomology.Weil.SmoothEquations (k := ℚ) (.range (equation P Q fun i j => X (cell (i, j)))) ((P.d + P.c) * (Q.d + Q.c) + (P.c + Q.c)) := by
  refine ⟨Set.forall_mem_range.2 ?_, fun x n z => ?_⟩
  · rintro (_ | ⟨_, f⟩ | ⟨_, f⟩)
    · exact ⟨_, ((isHomogeneous_X ..).mul (isHomogeneous_X ..)).sub ((isHomogeneous_X ..).mul (isHomogeneous_X ..))⟩
    all_goals exact ⟨_, (Factor.homogeneous _ f.2).choose_spec.aeval _ fun _ => isHomogeneous_X ..⟩
  replace z : IsSegre P Q fun i j => x (cell (i, j)) := by simpa only [Set.forall_mem_range, map_equation, aeval_X, equation_eq_zero] using z
  obtain ⟨⟨k, l⟩, n : _ ≠ (0 : Qbar)⟩ := cell.surjective.exists.1 (Function.ne_iff.1 n)
  obtain ⟨f, fi, fg⟩ := exists_jacobian (fun i => x (cell (i, l))) n (z.col l)
  obtain ⟨g, gi, gg⟩ := exists_jacobian (fun j => x (cell (k, j))) n (z.row k)
  let e : Fin ((P.d + P.c) * (Q.d + Q.c) + (P.c + Q.c)) ≃ Fin (P.d + P.c) × Fin (Q.d + Q.c) ⊕ Fin P.c ⊕ Fin Q.c := Fintype.equivOfCardEq (by simp)
  let t := (equation P Q fun i j => (X (cell (i, j)) : MvPolynomial _ ℚ)) ∘
    Sum.map (fun p : _ × _ => ((k.succAbove p.1, l.succAbove p.2), k, l)) (Sum.map (fun i => (l, f i)) fun i => (k, g i))
  refine ⟨t ∘ e, fun _ => ⟨_, rfl⟩, .comp (v := fun i j => aeval x (pderiv j (t i))) (Fintype.linearIndependent_iff.2 fun c h => ?_) e e.injective, ?_⟩
  · replace h (i j) := congrFun h (cell (i, j))
    simp only [t, equation, Finset.sum_apply, Fintype.sum_sum_type, Function.comp, Sum.map_inl, Sum.map_inr, ← aeval_map_algebraMap ℚ _ (Subtype.val _), Pi.add_apply,
      Pi.smul_apply, derivation_aeval, map_sum, map_mul, comp_aeval_apply, aeval_X] at h
    have a (p) : c (.inl p) = 0 := by
      simpa [Pi.single_apply, apply_ite (aeval x), ← Prod.ext_iff, n] using h (k.succAbove p.1) (l.succAbove p.2)
    rintro (p | i | i)
    · exact a p
    · exact fi (c <| .inr <| .inl ·) (fun j o => by simpa [a, Pi.single_apply, o.symm] using h j l) i
    · exact gi (c <| .inr <| .inr ·) (fun j o => by simpa [a, Pi.single_apply, o.symm] using h k j) i
  rw [e.surjective.range_comp, Set.forall_mem_range]
  obtain ⟨B, _, _, q, ker⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℚ B) (q : _ →ₐ[ℚ] B), ∀ a, a ∈ Ideal.span (.range t) ↔ q a = 0 :=
    ⟨_, _, _, Ideal.Quotient.mkₐ ℚ _, fun _ => Ideal.Quotient.eq_zero_iff_mem.symm⟩
  have o (i) := (map_equation ..).symm.trans ((ker _).1 (Ideal.subset_span ⟨i, rfl⟩))
  obtain ⟨y, hy⟩ : ∃ y : _ → _ → B, ∀ i j, q (X (cell (i, j))) = y i j := ⟨_, fun _ _ => rfl⟩
  simp only [ker, map_mul, map_equation, hy] at o ⊢
  have m (i j) : y k l * y i j = y k j * y i l := by
    cases i using k.succAboveCases; · ring
    cases j using l.succAboveCases; · ring
    next i j => have : _ - _ = _ := o (.inl (i, j)); linear_combination this
  rintro (⟨⟨i, j⟩, a, b⟩ | ⟨j, p⟩ | ⟨i, p⟩)
  · refine ⟨X (cell (k, l)) ^ 2, by simpa, ?_⟩
    rw [map_pow, hy, equation]; linear_combination congr($(m i j) * $(m a b) - $(m i b) * $(m a j))
  all_goals obtain ⟨d, h⟩ := Factor.homogeneous _ p.2
  · obtain ⟨u, a, b⟩ := fg p p.2
    refine ⟨aeval (fun i => X (cell (i, l))) u * X (cell (k, l)) ^ d, by simpa only [map_mul, map_pow, comp_aeval_apply, aeval_X] using mul_ne_zero a (pow_ne_zero _ n), ?_⟩
    simp only [map_mul, map_pow, comp_aeval_apply, hy, equation, mul_assoc, ← aeval_smul h, m]
    rw [aeval_smul h, mul_left_comm, b _ _ fun i => o (.inr (.inl i)), mul_zero]
  · obtain ⟨u, a, b⟩ := gg p p.2
    refine ⟨aeval (fun j => X (cell (k, j))) u * X (cell (k, l)) ^ d, by simpa only [map_mul, map_pow, comp_aeval_apply, aeval_X] using mul_ne_zero a (pow_ne_zero _ n), ?_⟩
    simp only [map_mul, map_pow, comp_aeval_apply, hy, equation, mul_assoc, ← aeval_smul h, fun j => (m i j).trans (mul_comm ..)]
    rw [aeval_smul h, mul_left_comm, b _ _ fun i => o (.inr (.inr i)), mul_zero]

abbrev rational (s : Set (MvPolynomial ι ℤ)) : Ideal (MvPolynomial ι ℚ) := .span (map (Int.castRingHom ℚ) '' s)

theorem aeval_rat [Algebra ℤ B] [Algebra ℚ B] (y : ι → B) (f) : aeval y (map (Int.castRingHom ℚ) f) = aeval y f := by
  induction f using MvPolynomial.induction_on <;> simp_all

attribute [local instance] gradedAlgebra algebraMvPolynomial in
theorem exists_equations [Finite ι] [Algebra ℚ B] (y : ι → B) (reg : ∀ j b, y j * b = 0 → b = 0) {s : Set (MvPolynomial ι ℤ)} (fin : s.Finite)
    (sub : s ⊆ {f | (∃ n, f.IsHomogeneous n) ∧ aeval y f = 0}) :
    ∃ t ⊇ s, t.Finite ∧ t ⊆ {f | (∃ n, f.IsHomogeneous n) ∧ aeval y f = 0} ∧ ∀ j f, X j * f ∈ rational t → f ∈ rational t := by
  obtain ⟨t, m, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
    (IsNoetherian.noetherian (Ideal.span {f : MvPolynomial ι ℤ | (∃ n, f.IsHomogeneous n) ∧ aeval y f = 0}))
  replace m := Set.union_subset sub m
  refine ⟨s ∪ t, by simp, fin.union t.finite_toSet, m, fun j f h => f.sum_homogeneousComponent ▸ sum_mem fun n _ => ?_⟩
  have := Ideal.homogeneous_span (homogeneousSubmodule ι ℚ) _ (Set.forall_mem_image.2 fun _ h => (m h).1.imp fun _ h => h.map (Int.castRingHom ℚ)) (1 + n) h
  rw [DirectSum.coe_decompose_mul_add_of_left_mem (homogeneousSubmodule ι ℚ) (isHomogeneous_X ℚ j)] at this
  have z : aeval y (homogeneousComponent n f) = 0 := reg j _ <| by
    simpa [← decomposition.decompose'_apply] using (Ideal.span_le (I := RingHom.ker (aeval y))).2 (Set.forall_mem_image.2 fun _ h => (aeval_rat ..).trans (m h).2) this
  obtain ⟨⟨g, _, c, o, rfl⟩, k : _ * map (Int.castRingHom ℚ) (C c) = map (Int.castRingHom ℚ) g⟩ :=
    IsLocalization.surj ((nonZeroDivisors ℤ).map (C (σ := ι))) (homogeneousComponent n f)
  rw [map_C] at k
  rw [← Ideal.mul_unit_mem_iff_mem _ (.map C (Ne.isUnit (a := Int.castRingHom ℚ c) (by simpa using o))), k, rational, ← Ideal.map_span]
  exact Ideal.mem_map_of_mem _ (Ideal.span_mono Set.subset_union_right (e.le (Ideal.subset_span
    ⟨⟨_, .of_map (f := Int.castRingHom ℚ) Int.cast_injective (k ▸ (homogeneousComponent_isHomogeneous n f).mul (isHomogeneous_C ..))⟩,
      by rw [← aeval_rat, ← k, map_mul, z, zero_mul]⟩)))

open TensorProduct in
theorem tmul_regular [Algebra ℚ A] [Algebra ℚ B] {x : A} {y : B} (a : ∀ a, x * a = 0 → a = 0) (b : ∀ b, y * b = 0 → b = 0) (c) : x ⊗ₜ[ℚ] y * c = 0 → c = 0 := by
  have := map_injective_of_flat_flat (LinearMap.mulLeft ℚ x) (.mulLeft ℚ y) ((injective_iff_map_eq_zero _).2 a) ((injective_iff_map_eq_zero _).2 b)
  rw [← LinearMap.mulLeft_tmul, injective_iff_map_eq_zero] at this; exact this c

theorem exists_ring (P : Factor) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℚ A) (x : P.Var → A), (∀ f ∈ P.eqs, aeval x f = 0) ∧ (∀ j a, x j * a = 0 → a = 0) ∧
    ∀ (B : Type) [CommRing B] [Algebra ℚ B] (y : _ → B), (∀ f ∈ P.eqs, aeval y f = 0) → ∃ φ : A →ₐ[ℚ] B, ∀ j, φ (x j) = y j :=
  ⟨_, _, inferInstance, fun j => Ideal.Quotient.mk (rational P.eqs) (X j), fun f m => by
    rw [← map_aeval_int, ← aeval_rat, aeval_X_left_apply, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span ⟨f, m, rfl⟩,
    fun j => Ideal.Quotient.mk_surjective.forall.2 (by simpa only [← map_mul, Ideal.Quotient.eq_zero_iff_mem] using P.regular j), fun B _ _ y h =>
    ⟨Ideal.Quotient.liftₐ _ (aeval y) ((Ideal.span_le (I := RingHom.ker (aeval y))).2 (Set.forall_mem_image.2 fun f m => (aeval_rat ..).trans (h f m))), aeval_X y⟩⟩

variable (P Q) in
theorem exists_segre : ∃ t ⊇ .range (equation P Q fun i j => X (cell (i, j))), t.Finite ∧ (∀ j f, X j * f ∈ rational t → f ∈ rational t) ∧
    ∀ f ∈ t, ∃ n, f.IsHomogeneous n ∧ ∀ (B : Type) [CommRing B] [Algebra ℚ B] (z : _ → B), IsSegre P Q (fun i j => z (cell (i, j))) → ∀ k, z k ^ n * aeval z f = 0 := by
  obtain ⟨⟨A, _, _, x, a, r, p⟩, B, _, _, y, b, s, q⟩ := And.intro (exists_ring P) (exists_ring Q)
  have := P.finite.to_subtype; have := Q.finite.to_subtype
  obtain ⟨t, sub, fin, h, reg⟩ := exists_equations (fun k => x (cell.symm k).1 ⊗ₜ[ℚ] y (cell.symm k).2) (fun _ => tmul_regular (r _) (s _))
    (Set.finite_range (equation P Q fun i j => X (cell (i, j)))) <| Set.range_subset_iff.2 fun e =>
      ⟨(smooth_segre.homogeneous _ ⟨e, rfl⟩).imp fun _ h => .of_map (f := Int.castRingHom ℚ) Int.cast_injective (by simpa only [map_equation, map_X]), by
        simpa [map_equation] using equation_eq_zero.2 (isSegre_mul (x := (Algebra.TensorProduct.includeLeftRingHom <| x ·))
          (y := (Algebra.TensorProduct.includeRight (R := ℚ) <| y ·)) (fun f m => by rw [← map_aeval_int, a f m, map_zero]) fun f m => by rw [← map_aeval_int, b f m, map_zero]) e⟩
  refine ⟨t, sub, fin, reg, fun f m => (h m).1.imp fun n d => ⟨d, fun C _ _ z s => cell.surjective.forall.2 fun (k, l) => ?_⟩⟩
  obtain ⟨⟨φ, p⟩, ψ, q⟩ := And.intro (p C _ (s.col l)) (q C _ (s.row k))
  simpa [p, q, ← s.minor _ _ k l, ← aeval_smul d, mul_comm (z (cell (k, l)))]
    using (map_aeval_int ..).symm.trans (congrArg (Algebra.TensorProduct.productMap φ ψ) (h m).2)

variable (P Q) in
abbrev segre : Factor where
  d := P.d + Q.d
  c := (P.d + P.c) * (Q.d + Q.c) + (P.c + Q.c)
  eqs := (exists_segre P Q).choose
  finite := (exists_segre P Q).choose_spec.2.1
  regular := (exists_segre P Q).choose_spec.2.2.1
  smooth := by
    obtain ⟨sub, -, -, h⟩ := (exists_segre P Q).choose_spec
    replace sub := Set.image_mono (f := map (Int.castRingHom ℚ)) sub
    simp only [← Set.range_comp, Function.comp_def, map_equation, map_X] at sub
    refine ⟨Set.forall_mem_image.2 fun f m => (h f m).imp fun _ h => h.1.map _, fun x n z =>
      (smooth_segre.jacobian x n fun f m => z f (sub m)).imp fun t ⟨m, li, gen⟩ => ⟨fun i => sub (m i), li, Set.forall_mem_image.2 fun f m => ?_⟩⟩
    obtain ⟨⟨d, -, h⟩, k, n⟩ := And.intro (h f m) (Function.ne_iff.1 n)
    let q := Ideal.Quotient.mk (.span (.range (equation P Q fun i j => (X (cell (i, j)) : MvPolynomial _ ℚ))))
    have := h _ (q <| X ·) (equation_eq_zero.1 fun e => (map_equation q ..).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨e, rfl⟩))) k
    rw [← map_aeval_int, ← aeval_rat, aeval_X_left_apply, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at this
    obtain ⟨u, a, b⟩ := Submodule.span_induction (p := fun g _ => ∃ u, aeval x u ≠ 0 ∧ u * g ∈ Ideal.span (.range t)) gen ⟨1, by simp⟩
      (fun _ _ _ _ ⟨u, a, b⟩ ⟨v, c, d⟩ => ⟨u * v, by simp [a, c], by convert add_mem (Ideal.mul_mem_left _ v b) (Ideal.mul_mem_left _ u d) using 1; ring⟩)
      (fun r _ _ ⟨u, a, b⟩ => ⟨u, a, mul_left_comm r u _ ▸ Ideal.mul_mem_left _ r b⟩) this
    exact ⟨u * X k ^ d, by simpa only [map_mul, map_pow, aeval_X] using mul_ne_zero a (pow_ne_zero d n), by rwa [mul_assoc]⟩

theorem segre_equations_vanish_iff_isSegre {z : _ → Qbar} (n : ∃ k, z k ≠ 0) : (∀ f ∈ (segre P Q).eqs, aeval z f = 0) ↔ IsSegre P Q fun i j => z (cell (i, j)) :=
  have ⟨sub, _, _, h⟩ := (exists_segre P Q).choose_spec
  ⟨fun h => equation_eq_zero.1 fun e => by simpa only [map_equation, aeval_X] using h _ (sub ⟨e, rfl⟩),
    fun s f m => eq_zero_of_ne_zero_of_mul_left_eq_zero (pow_ne_zero _ n.choose_spec) ((h f m).choose_spec.2 _ z s _)⟩

end GaussianVarieties.Weil
