import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.ReducedNorm
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

namespace SteinbergRankThree

open Function Module Matrix
open scoped MatrixGroups

section
variable {K : Type} [Field K]

@[elab_as_elim] theorem SL3.induction {P : SL(3, K) → Prop} (transvection : ∀ i j (h : i ≠ j) a, P (.transvection h a))
    (mul : ∀ a b, P a → P b → P (a * b)) (g) : P g := by
  refine SpecialLinearGroup.diagonal_transvection_induction' P g (fun i j h c z => ?_) transvection mul
  convert mul _ _ (mul _ _ (mul _ _ (transvection i j h c) (transvection j i h.symm (-c⁻¹))) (transvection i j h (c - 1)))
    (mul _ _ (transvection j i h.symm 1) (transvection i j h (-1))) using 1
  refine Matrix.SpecialLinearGroup.ext _ _ fun a b => ?_
  repeat rw [Matrix.SpecialLinearGroup.coe_mul]
  simp only [SpecialLinearGroup.transvection, SpecialLinearGroup.diag2n, Matrix.transvection, mul_add, add_mul, one_mul,
    mul_one, single_mul_single_same, single_mul_single_of_ne _ _ _ _ h, single_mul_single_of_ne _ _ _ _ h.symm, add_zero, zero_add, zero_mul, mul_zero]
  simp only [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply, diagonal_apply]
  have := mul_inv_cancel₀ z
  by_cases p : i = a <;> by_cases q : j = a <;> by_cases r : i = b <;> by_cases s : j = b <;> grind

theorem SL3.map_eq_one {A : Type*} [CommGroup A] (χ : SL(3, K) →* A) (g) : χ g = 1 := by
  induction g using SL3.induction with
  | mul => simp [*]
  | transvection i j h a =>
    obtain ⟨k, p, q⟩ : ∃ k, i ≠ k ∧ k ≠ j := by clear h; revert i j; decide
    have : (.transvection p a * .transvection q 1 : SL(3, K)) = .transvection h a * (.transvection q 1 * .transvection p a) := Subtype.ext <| by
      repeat rw [Matrix.SpecialLinearGroup.coe_mul]
      simp only [SpecialLinearGroup.transvection, Matrix.transvection, mul_add, add_mul, one_mul, mul_one,
        single_mul_single_same, single_mul_single_of_ne _ _ _ _ h.symm, single_mul_single_of_ne _ _ _ _ q.symm, add_zero]
      abel
    simpa [mul_comm (χ (.transvection q 1))] using congrArg χ this

end

variable [Datum] {R K : Type} [CommRing R] [Algebra E R] [Field K] [Algebra E K]

theorem exists_divisionReducedTrace_eq_sum : ∃ a : Fin 9 → D, ∀ x, algebraMap E D (divisionReducedTrace x) = ∑ i, a i * x * basisD i := by
  choose c h using fun i => exists_eq_divisionReducedTrace (basisD.coord i)
  simp only [Basis.coord_apply] at h
  have d (z : D) : ∑ i, divisionReducedTrace (z * basisD i) • c i = z := sub_eq_zero.1 <| eq_zero_of_divisionReducedTrace fun y => by
    rw [sub_mul, map_sub, sub_eq_zero]
    conv_rhs => rw [← basisD.sum_repr y, Finset.mul_sum]
    simp [Finset.sum_mul, ← h, mul_comm]
  let T : D →ₗ[E] D := ∑ i, LinearMap.mulLeftRight E (c i, basisD i)
  have t (x) : T x = ∑ i, c i * x * basisD i := by simp [T]
  have u := trace_unique T fun x y => by
    simp only [t, ← mul_assoc]
    conv_lhs => enter [2, i]; rw [mul_assoc, ← basisD.sum_repr (y * basisD i), Finset.mul_sum]
    conv_rhs => enter [2, j]; rw [← d (c j * y), Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_comm]; simp [h, mul_assoc]
  have z : T 1 ≠ 0 := fun e => by simpa [t, ← h] using congrArg divisionReducedTrace e
  refine ⟨fun i => (3 : E) • ((T 1)⁻¹ * c i), fun x => ?_⟩
  rw [Algebra.algebraMap_eq_smul_one]
  conv_lhs => rw [← inv_mul_cancel₀ z, ← mul_smul_comm, ← u, t x]
  simp [Finset.mul_sum, Finset.smul_sum, mul_assoc]

theorem exists_sum_mul_mul (f : D →ₗ[E] D) : ∃ a : Fin 9 → D, ∀ x, f x = ∑ i, a i * x * basisD i := by
  obtain ⟨a, e⟩ := exists_divisionReducedTrace_eq_sum
  choose c h using fun i => exists_eq_divisionReducedTrace (basisD.coord i)
  simp only [Basis.coord_apply] at h
  refine ⟨fun i => ∑ j, f (basisD j) * a i * c j, fun x => ?_⟩
  conv_lhs => rw [← basisD.sum_repr x, map_sum]
  simp only [map_smul]
  simp only [Algebra.smul_def, Algebra.commutes]
  simp only [h, e, Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

namespace Alg

theorem exists_sum_mul_mul (f : Alg R →ₗ[R] Alg R) : ∃ a : Fin 9 → Alg R, ∀ x, f x = ∑ i, a i * x * of R (basisD i) := by
  choose a h using fun j => SteinbergRankThree.exists_sum_mul_mul (Algebra.linearMap E D ∘ₗ basisD.coord j)
  have e (j) (x : Alg R) : algebraMap R _ ((basis R).repr x j) = ∑ i, of R (a j i) * x * of R (basisD i) := by
    induction x using induction with
    | add => simp [mul_add, add_mul, Finset.sum_add_distrib, *]
    | smul r x =>
      have := congrArg (of R) (h j x)
      simp only [LinearMap.comp_apply, Basis.coord_apply, Algebra.linearMap_apply, of_algebraMap, map_sum, map_mul] at this
      simp only [map_smul, Finsupp.smul_apply, repr_of, mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, ← this]; simp [Algebra.smul_def]
  refine ⟨fun i => ∑ j, f (basis R j) * of R (a j i), fun x => ?_⟩
  conv_lhs => rw [← (basis R).sum_repr x, map_sum]
  simp only [map_smul]
  simp only [Algebra.smul_def, Algebra.commutes]
  simp only [e, Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

theorem exists_eq_algebraMap {x : Alg R} (h : ∀ d, of R d * x = x * of R d) : ∃ r, x = algebraMap R _ r := by
  obtain ⟨a, e⟩ := exists_sum_mul_mul (Algebra.linearMap R (Alg R) ∘ₗ (algebraMap E R 3⁻¹ • trd))
  have o := e 1
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, reducedTrace_one₂, smul_eq_mul, Algebra.linearMap_apply, mul_one] at o
  rw [algebraMap_inv_mul 3, map_one] at o
  exact ⟨_, ((e x).trans (by simp only [mul_assoc, ← h]; simp only [← mul_assoc, ← Finset.sum_mul, ← o, one_mul])).symm⟩

theorem exists_eq_reducedTrace (f : Alg R →ₗ[R] R) : ∃ c, ∀ x, f x = trd (c * x) := by
  choose c h using exists_repr_eq
  refine ⟨∑ i, f (basis R i) • of R (c i), fun x => ?_⟩
  conv_lhs => rw [← (basis R).sum_repr x, map_sum]
  simp [Finset.sum_mul, h, reducedTrace_comm x, mul_comm]

@[simp] theorem finrank_eq : finrank K (Alg K) = 9 := by simp [finrank_eq_card_basis (basis K)]

instance instNontrivial [Nontrivial R] : Nontrivial (Alg R) := (basis R).repr.toEquiv.nontrivial

theorem bijective (ρ : Alg K →ₐ[K] M3 K) : Bijective ρ :=
  have i : Injective ρ := injective ρ.toRingHom (.id K) ρ.commutes injective_id
  ⟨i, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ρ.toLinearMap) (by simp [finrank_matrix])).1 i⟩

theorem bijective_of : Bijective (of E) := ⟨(of E).injective, fun x => by
  induction x using induction with
  | add _ _ a b => exact (of E).range.add_mem a b
  | smul r x => exact ⟨r • x, of_smul r x⟩⟩

instance : IsSimpleRing (Alg K) := .of_eq_bot_or_eq_top fun I => or_iff_not_imp_left.2 fun h => by
  obtain ⟨x, m, z : x ≠ 0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 h)
  obtain ⟨f, e⟩ := Projective.exists_dual_eq_one K z
  obtain ⟨a, s⟩ := exists_sum_mul_mul (Algebra.linearMap K (Alg K) ∘ₗ f)
  rw [← I.one_mem_iff, ← map_one (algebraMap K (Alg K)), ← e]
  exact (congrArg (· ∈ I) (s x)).mpr (sum_mem fun i _ => I.mul_mem_right _ _ (I.mul_mem_left _ _ m))

theorem nonempty_algEquiv {x : Alg K} (h : x ≠ 0) (n : reducedNorm₂ x = 0) : Nonempty (Alg K ≃ₐ[K] M3 K) := by
  have := IsArtinianRing.of_finite K (Alg K)
  obtain ⟨m, _, A, _, _, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite K (Alg K)
  have d := e.toLinearEquiv.finrank_eq
  simp only [finrank_eq, finrank_matrix, Fintype.card_fin] at d
  have : m ≤ 3 := Nat.mul_self_le_mul_self_iff.1 (Nat.le_of_dvd (by simp) ⟨_, d⟩)
  obtain rfl | rfl : m = 1 ∨ m = 3 := by interval_cases m <;> omega
  · refine absurd n (isUnit_reducedNorm.2 ?_).ne_zero
    have s : e x = scalar _ (e x 0 0) := by ext i j; simp [Subsingleton.elim i 0, Subsingleton.elim j 0]
    rw [← isUnit_map_iff e, s]
    exact (Ne.isUnit fun z => h (e.injective (by rw [s, z, map_zero, map_zero]))).map _
  · exact ⟨e.trans (AlgEquiv.ofBijective (Algebra.ofId K A) (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 (by omega))).symm.mapMatrix⟩

theorem reducedTrace_sq (x : Alg R) : trd (x ^ 2) = trd x ^ 2 - 2 * reducedMiddleCoeff x := by
  rw [reducedMiddleCoeff]; linear_combination (trd x ^ 2 - trd (x ^ 2)) * algebraMap_inv_mul (R := R) 2

theorem reducedTrace_adj (x : Alg R) : trd x.adj = reducedMiddleCoeff x := by simp only [adj, map_add, map_sub, map_smul, reducedTrace_sq, reducedTrace_one₂, smul_eq_mul]; ring

section Division
variable [IsDomain (Alg K)] {x y : Alg K}

theorem eq_zero_of_quadratic (h : ∀ r, x ≠ algebraMap K _ r) {a b c : K} (e : a • x ^ 2 + b • x + c • 1 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have lin {b c : K} (e : b • x + c • 1 = 0) : b = 0 ∧ c = 0 := by
    obtain rfl | z := eq_or_ne b 0
    · simpa using e
    · refine (h (-c / b) (smul_right_injective _ z ?_)).elim
      simp only [Algebra.algebraMap_eq_smul_one, smul_smul, mul_div_cancel₀ _ z]; linear_combination (norm := module) e
  obtain rfl | z := eq_or_ne a 0
  · exact ⟨rfl, lin (by simpa using e)⟩
  have e' : a • x ^ 3 + b • x ^ 2 + c • x = 0 := by simpa [add_mul, ← pow_succ, ← sq] using congrArg (· * x) e
  rw [cube, Algebra.algebraMap_eq_smul_one] at e'
  have p := (lin (b := a * c - a ^ 2 * reducedMiddleCoeff x - (a * trd x + b) * b) (c := a ^ 2 * reducedNorm₂ x - (a * trd x + b) * c)
    (by linear_combination (norm := module) a • e' - (a * trd x + b) • e)).1
  have q := congrArg trd e
  simp only [map_add, map_smul, reducedTrace_sq, reducedTrace_one₂, smul_eq_mul, map_zero] at q
  have r : (a * trd x + b) * (a * trd x + 2 * b) = -(a * c) := by linear_combination a * q - 2 * p
  have : (a • x + -(a * trd x + b) • 1) * (a • x + (a * trd x + 2 * b) • 1) = 0 := by
    simp only [add_mul (a • x), mul_add (_ : Alg K), smul_mul_smul_comm, ← sq x, mul_one, one_mul]
    linear_combination (norm := module) a • e - r • (1 : Alg K)
  exact ((mul_eq_zero.1 this).elim (fun e => z (lin e).1) fun e => z (lin e).1).elim

theorem isConj_of_eq (t : trd x = trd y) (s : reducedMiddleCoeff x = reducedMiddleCoeff y) (n : reducedNorm₂ x = reducedNorm₂ y) : IsConj x y := by
  have := charZero_of_injective_algebraMap (algebraMap E K).injective
  have cx := cube x
  have cy := cube y
  rw [← t, ← s, ← n] at cy
  rw [Algebra.algebraMap_eq_smul_one] at cx cy
  by_cases! h : ∃ r, x = algebraMap K _ r
  · obtain ⟨r, rfl⟩ := h
    have q := reducedTrace_sq (algebraMap K (Alg K) r)
    rw [← map_pow, reducedTrace_algebraMap₂, reducedTrace_algebraMap₂] at q
    rw [reducedTrace_algebraMap₂, reducedNorm_algebraMap₄, show reducedMiddleCoeff (algebraMap K (Alg K) r) = 3 * r ^ 2 by linear_combination q / 2] at cy
    have : (y - r • 1) ^ 3 = 0 := by
      simp only [pow_three, sq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at cy ⊢
      linear_combination (norm := module) cy
    rw [sub_eq_zero.1 (eq_zero_of_pow_eq_zero this), Algebra.algebraMap_eq_smul_one]
  let S (u : Alg K) := y.adj * u + (y - trd x • 1) * (u * x) + u * x ^ 2
  obtain ⟨u, z⟩ : ∃ u, S u ≠ 0 := by
    by_contra! z
    obtain ⟨a, e⟩ := exists_sum_mul_mul (Algebra.linearMap K (Alg K) ∘ₗ trd)
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one] at e
    refine three_ne_zero (eq_zero_of_quadratic (a := 3) (b := -2 * trd x) (c := reducedMiddleCoeff x) h (eq_zero_of_reducedTrace fun d => ?_)).1
    have : y.adj * (trd (of K d) • 1) + (y - trd x • 1) * (trd (x * of K d) • 1) + trd (x ^ 2 * of K d) • 1 =
        ∑ i, S (a i) * of K d * of K (basisD i) := by
      rw [e (of K d), e (x * _), e (x ^ 2 * _)]; simp only [S, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    have := congrArg trd this
    simp [z, reducedTrace_adj, ← t, ← s, add_mul] at this ⊢
    linear_combination this
  refine ⟨(IsUnit.of_mul_eq_one _ (FiniteDimensional.exists_mul_eq_one K z).choose_spec).unit, ?_⟩
  have a := congrArg (u * ·) cx
  have b := congrArg (· * u) cy
  simp only [SemiconjBy, IsUnit.unit_spec, S, adj, ← t, ← s, pow_three, sq, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, mul_assoc] at a b ⊢
  linear_combination (norm := module) a - b

theorem exists_pure (h : ∀ r, x ≠ algebraMap K _ r) : ∃ c ≠ 0, trd c = 0 ∧ reducedMiddleCoeff c = 0 ∧ trd (c * x) = 0 ∧ reducedMiddleCoeff (c * x) = 0 := by
  have U {z : Alg K} (n : z ≠ 0) : IsUnit z := .of_mul_eq_one _ (FiniteDimensional.exists_mul_eq_one K n).choose_spec
  have I (u : (Alg K)ˣ) (e : trd u⁻¹.1 = 0) : reducedMiddleCoeff u.1 = 0 := by
    rw [← reducedTrace_adj, (Units.eq_mul_inv_iff_mul_eq u).2 (adj_mul u.1), ← Algebra.smul_def, map_smul, e, smul_zero]
  obtain ⟨d, n⟩ := not_forall.1 (mt exists_eq_algebraMap (not_exists.2 h))
  obtain ⟨c, e⟩ := U (sub_ne_zero.2 n)
  obtain ⟨x, rfl⟩ := U (z := x) (by simpa using h 0)
  let F := Fintype.linearCombination K ![x.1 ^ 2, x.1, 1]
  obtain ⟨a, m, z⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt
    (f := (trd ∘ₗ .mulLeft K c⁻¹.1 ∘ₗ F).prod (trd ∘ₗ .mulLeft K (x⁻¹.1 * c⁻¹.1) ∘ₗ F)) (by simp))
  have v : F a = a 0 • x.1 ^ 2 + a 1 • x.1 + a 2 • 1 := by simp [F, Fintype.linearCombination_apply, Fin.sum_univ_three]
  obtain ⟨f, hf⟩ := U (z := F a) fun k => z (by have := eq_zero_of_quadratic h (v ▸ k); ext i; fin_cases i <;> simp [this])
  have k : Commute x.1 f⁻¹.1 := .units_inv_right (by simp [Commute, SemiconjBy, hf, v, mul_add, add_mul, sq, mul_assoc])
  have T {g : Alg K} (k : Commute x.1 g) : trd (g * c.1) = 0 := by
    rw [e, mul_sub, map_sub, ← mul_assoc, reducedTrace_comm, ← mul_assoc, k.eq, mul_assoc, sub_self]
  obtain ⟨m₁, m₂⟩ := Prod.ext_iff.1 m
  refine ⟨(f⁻¹ * c).1, Units.ne_zero _, T k, I _ (by simpa [hf] using m₁), ?_, I (f⁻¹ * c * x) (by simpa [hf, mul_assoc] using m₂)⟩
  rw [reducedTrace_comm, Units.val_mul, ← mul_assoc]; exact T (.mul_right rfl k)

end Division

theorem mem_commutator {x : (Alg K)ˣ} (h : reducedNorm₂ x.1 = 1) : x ∈ commutator (Alg K)ˣ := by
  rw [← Abelianization.ker_of, MonoidHom.mem_ker]
  by_cases! z : ∃ y : Alg K, y ≠ 0 ∧ reducedNorm₂ y = 0
  · obtain ⟨y, z, n⟩ := z
    obtain ⟨e⟩ := nonempty_algEquiv z n
    refine .trans (congrArg _ (Units.ext (e.symm_apply_apply x.1).symm))
      (SL3.map_eq_one (Abelianization.of.comp ((Units.map e.symm.toMonoidHom).comp SpecialLinearGroup.toGL))
        ⟨e x, (det_eq_reducedNorm e.toRingHom (.id K) e.commutes x).trans h⟩)
  have : NoZeroDivisors (Alg K) := ⟨fun {a b} e => by by_contra! n; exact mul_ne_zero (z a n.1) (z b n.2) (by rw [← map_mul, e, reducedNorm_zero₂])⟩
  have := NoZeroDivisors.to_isDomain (Alg K)
  have main {x : (Alg K)ˣ} (h : reducedNorm₂ x.1 = 1) (n : ∀ r, x.1 ≠ algebraMap K _ r) : Abelianization.of x = 1 := by
    obtain ⟨c, o, t, s, t', s'⟩ := exists_pure n
    obtain ⟨c, rfl⟩ := isUnit_reducedNorm.1 (z c o).isUnit
    obtain ⟨u, e⟩ := isConj_of_eq (t.trans t'.symm) (s.trans s'.symm) (by simp [h])
    have := congrArg Abelianization.of (Units.ext e : u * c = c * x * u)
    simpa [mul_comm (Abelianization.of u)] using this
  by_cases! n : ∀ r, x.1 ≠ algebraMap K _ r
  · exact main h n
  obtain ⟨r, e⟩ := n
  obtain ⟨y, n⟩ : ∃ y : Alg K, ∀ r, y ≠ algebraMap K _ r := by
    by_contra! s
    simpa using LinearMap.finrank_le_finrank_of_surjective (f := Algebra.linearMap K (Alg K)) fun y => (s y).imp fun _ => Eq.symm
  obtain ⟨c, o, t, s, -⟩ := exists_pure n
  obtain ⟨c, rfl⟩ := isUnit_reducedNorm.1 (z c o).isUnit
  have k : c.1 * x = r • c.1 := by rw [e, Algebra.smul_def, Algebra.commutes]
  obtain ⟨u, e⟩ := isConj_of_eq (x := c.1) (y := c.1 * x) (by simp [k, t]) (by rw [s, k, reducedMiddleCoeff, smul_pow]; simp [reducedTrace_sq, t, s]) (by simp [h])
  have := congrArg Abelianization.of (Units.ext e : u * c = c * x * u)
  simpa [mul_comm (Abelianization.of u)] using this

end Alg

noncomputable def Alg.equivD : D ≃ₐ[E] Alg E := .ofBijective (⟨of E, of_algebraMap⟩ : D →ₐ[E] Alg E) bijective_of

instance : IsDomain (Alg E) := Alg.equivD.symm.toMulEquiv.isDomain D

theorem mem_commutatorD {x : Dˣ} (h : divisionReducedNorm x = 1) : x ∈ commutator Dˣ := by
  have := Abelianization.commutator_subset_ker (Abelianization.of.comp (Units.map Alg.equivD.symm.toMonoidHom))
    (Alg.mem_commutator (x := Units.map Alg.equivD.toMonoidHom x) h)
  rw [← Abelianization.ker_of]
  exact (congrArg _ (Units.ext (Alg.equivD.symm_apply_apply x.1).symm)).trans this

theorem exists_notMem_bot_subalgebra : ∃ x : D, x ∉ (⊥ : Subalgebra E D) := by
  by_contra! s
  simpa [finrank_D] using LinearMap.finrank_le_finrank_of_surjective (f := Algebra.linearMap E D) s

theorem exists_pure : ∃ c : D, c ≠ 0 ∧ divisionReducedTrace c = 0 ∧ reducedSecondCoeffBase c = 0 := by
  obtain ⟨x, h⟩ := exists_notMem_bot_subalgebra
  obtain ⟨c, z, t, s, -⟩ := Alg.exists_pure (x := Alg.of E x) fun r e => h ⟨r, (Alg.of E).injective (by simp [e])⟩
  obtain ⟨c, rfl⟩ := Alg.bijective_of.2 c
  exact ⟨c, by simpa using z, by simpa using t, s⟩

theorem division_reduced_cayley_hamilton (x : D) : x ^ 3 = divisionReducedTrace x • x ^ 2 - reducedSecondCoeffBase x • x + algebraMap E D (divisionReducedNorm x) :=
  (Alg.of E).injective (by simpa [Alg.of_smul] using Alg.cube (Alg.of E x))

theorem isConj_of_eq {x y : D} (t : divisionReducedTrace x = divisionReducedTrace y) (s : reducedSecondCoeffBase x = reducedSecondCoeffBase y) (n : divisionReducedNorm x = divisionReducedNorm y) : IsConj x y := by
  have := Alg.equivD.symm.toMonoidHom.map_isConj (Alg.isConj_of_eq (x := Alg.of E x) (y := Alg.of E y) (by simpa using t) s n)
  convert this <;> exact (Alg.equivD.symm_apply_apply _).symm

theorem finrank_subalgebraD {A : Subalgebra E D} (b : A ≠ ⊥) (t : A ≠ ⊤) : finrank E A = 3 := by
  have d : finrank E A ∣ 3 ^ 2 := by
    let := divisionRingOfFiniteDimensional E A
    exact ⟨_, finrank_D.symm.trans (finrank_mul_finrank E A D).symm⟩
  obtain ⟨k, l, e⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 d
  interval_cases k
  · exact (b (Subalgebra.finrank_eq_one_iff.1 e)).elim
  · exact e
  · exact (t (Algebra.toSubmodule_eq_top.1 (Submodule.eq_top_of_finrank_eq (e.trans finrank_D.symm)))).elim

theorem centralizer_ne_top_of_notMem_bot {x : D} (h : x ∉ (⊥ : Subalgebra E D)) : Subalgebra.centralizer E {x} ≠ ⊤ := by
  simpa [Subalgebra.centralizer_eq_top_iff_subset, Algebra.mem_bot] using h

theorem adjoin_le_centralizerD (x : D) : Algebra.adjoin E {x} ≤ Subalgebra.centralizer E {x} :=
  Algebra.adjoin_singleton_le (by simp [Subalgebra.mem_centralizer_iff])

theorem finrank_adjoinD {x : D} (h : x ∉ (⊥ : Subalgebra E D)) : Module.finrank E (Algebra.adjoin E {x}) = 3 :=
  finrank_subalgebraD (fun e => h (e ▸ Algebra.self_mem_adjoin_singleton E x)) (ne_top_of_le_ne_top (centralizer_ne_top_of_notMem_bot h) (adjoin_le_centralizerD x))

theorem adjoin_eq_of_notMem_bot_of_ne_top {A : Subalgebra E D} {x : D} (h : x ∉ (⊥ : Subalgebra E D)) (m : x ∈ A) (t : A ≠ ⊤) : Algebra.adjoin E {x} = A :=
  Subalgebra.eq_of_le_of_finrank_eq (Algebra.adjoin_singleton_le m) ((finrank_adjoinD h).trans (finrank_subalgebraD (fun e => h (e ▸ m)) t).symm)

theorem mem_adjoinD {x y : D} (h : x ∉ (⊥ : Subalgebra E D)) : y ∈ Algebra.adjoin E {x} ↔ Commute x y := by
  rw [adjoin_eq_of_notMem_bot_of_ne_top h (by simp [Subalgebra.mem_centralizer_iff]) (centralizer_ne_top_of_notMem_bot h)]; simp [Subalgebra.mem_centralizer_iff, commute_iff_eq]

theorem subalgebra_eq_top {A : Subalgebra E D} {x y : D} (a : x ∈ A) (b : y ∈ A) (h : ¬Commute x y) : A = ⊤ := by_contra fun t => by
  have n : x ∉ (⊥ : Subalgebra E D) := fun ⟨r, e⟩ => h (e ▸ Algebra.commutes r y)
  exact h ((mem_adjoinD n).1 ((adjoin_eq_of_notMem_bot_of_ne_top n a t).ge b))

end SteinbergRankThree
