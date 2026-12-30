import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open Polynomial
open scoped TensorProduct

namespace ANewton

theorem esymm_of_psum (E : Type) [Field E] [CharZero E] (b : ℕ → E) (i : ℕ) : ∃ c : E, ∀ (k : Type) [Field k] (ψ : E →+* k) (s : Multiset k),
    (∀ j, (s.map (· ^ j)).sum = ψ (b j)) → s.esymm i = ψ c := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    classical
    choose! c hc using ih
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact ⟨1, fun k _ ψ s _ => by simp [Multiset.esymm]⟩
    refine ⟨(i : E)⁻¹ * ((-1) ^ (i + 1) * ∑ a ∈ Finset.HasAntidiagonal.antidiagonal i with a.1 < i, (-1) ^ a.1 * c a.1 * b a.2), fun k _ ψ s hs => ?_⟩
    have hu : (Finset.univ : Finset s.ToType).val.map (fun x : s.ToType => (x : k)) = s := Multiset.map_univ_coe s
    have he : ∀ j, MvPolynomial.aeval (fun x : s.ToType => (x : k)) (MvPolynomial.esymm s.ToType k j) = s.esymm j := fun j => by
      rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, hu]
    have hp : ∀ j, MvPolynomial.aeval (fun x : s.ToType => (x : k)) (MvPolynomial.psum s.ToType k j) = ψ (b j) := fun j => by
      rw [← hs j]
      conv_rhs => rw [← hu, Multiset.map_map]
      simp [MvPolynomial.psum]
    have h := congrArg (MvPolynomial.aeval (fun x : s.ToType => (x : k))) (MvPolynomial.mul_esymm_eq_sum s.ToType k i)
    simp only [map_mul, map_pow, map_neg, map_one, map_sum, map_natCast, he, hp] at h
    have hi' : (i : k) ≠ 0 := by
      rw [← map_natCast ψ]
      exact (_root_.map_ne_zero ψ).2 (Nat.cast_ne_zero.2 hi.ne')
    simp only [map_mul, map_pow, map_neg, map_one, map_sum, map_natCast, map_inv₀]
    rw [eq_inv_mul_iff_mul_eq₀ hi', h]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hc a.1 (Finset.mem_filter.1 ha).2 k ψ s hs]

end ANewton

theorem power_sums (h₁ : MainClauses.IntegralRep.St_trace_pow) : St_power_sums := by
  intro E _ _ n b
  choose c hc using ANewton.esymm_of_psum E b
  refine ⟨∑ j ∈ Finset.range (n + 1), (-1) ^ j * (C (c j) * X ^ (n - j)), fun k _ ψ M hM => ?_⟩
  let f := algebraMap k (AlgebraicClosure k)
  apply Polynomial.map_injective f f.injective
  have hs : (M.map f).charpoly.Splits := IsAlgClosed.splits _
  have hcard : (M.map f).charpoly.roots.card = n := by
    rw [← hs.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hp : ∀ j, ((M.map f).charpoly.roots.map (· ^ j)).sum = (f.comp ψ) (b j) := fun j => by
    rw [← h₁ _ n (M.map f) j, RingHom.comp_apply, ← hM j, ← Matrix.map_pow, AddMonoidHom.map_trace]
  rw [← Matrix.charpoly_map, Polynomial.map_map, hs.eq_prod_roots_of_monic (Matrix.charpoly_monic _), Multiset.prod_X_sub_X_eq_sum_esymm, hcard,
    Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [hc j _ _ _ hp]

theorem «section» : St_section := by
  intro ℓ _ κ E hE
  have h : E ≤ κ.fieldRange := by
    intro x hx
    have hi : IsIntegral ℚ (⟨x, hx⟩ : E) := Algebra.IsIntegral.isIntegral _
    have hs : ((minpoly ℚ (⟨x, hx⟩ : E)).map (algebraMap ℚ (PadicAlgCl ℓ))).Splits := IsAlgClosed.splits _
    have hr : x ∈ (((minpoly ℚ (⟨x, hx⟩ : E)).map (algebraMap ℚ (PadicAlgCl ℓ))).map κ).roots := by
      rw [Polynomial.map_map, mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hi)), IsRoot.def, eval_map,
        Subsingleton.elim (κ.comp _) (E.subtype.comp (algebraMap ℚ E))]
      have := Polynomial.hom_eval₂ (minpoly ℚ (⟨x, hx⟩ : E)) (algebraMap ℚ E) E.subtype ⟨x, hx⟩
      rw [← aeval_def, minpoly.aeval, map_zero] at this
      exact this.symm
    rw [hs.roots_map] at hr
    obtain ⟨y, -, hy⟩ := Multiset.mem_map.1 hr
    exact ⟨y, hy⟩
  let e := RingEquiv.ofBijective _ κ.rangeRestrictField_bijective
  refine ⟨e.symm.toRingHom.comp (Subfield.inclusion h), RingHom.ext fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (Subfield.inclusion h x))

theorem tensor_simple : St_tensor_simple := by
  intro E k D _ _ _ _ _ _
  classical
  let b := Module.Basis.ofVectorSpace E k
  let φ := (TensorProduct.equivFinsuppOfBasisLeft (N := D) b).symm
  have hφ : ∀ i (a : D), φ (Finsupp.single i a) = b i ⊗ₜ a := fun i a => by
    simp [φ, TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
  have hL : ∀ (d : D) f, (1 ⊗ₜ d) * φ f = φ (d • f) := fun d f => by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [smul_add, map_add, map_add, mul_add, hf, hg]
    | single i a => rw [Finsupp.smul_single, hφ, hφ, Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_eq_mul]
  have hR : ∀ (d : D) f, φ f * (1 ⊗ₜ d) = φ (MulOpposite.op d • f) := fun d f => by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [smul_add, map_add, map_add, add_mul, hf, hg]
    | single i a => rw [Finsupp.smul_single, hφ, hφ, Algebra.TensorProduct.tmul_mul_tmul, mul_one, op_smul_eq_mul]
  have hC : ∀ f, (∀ i, f i ∈ Set.range (algebraMap E D)) → ∃ y : k, φ f = y ⊗ₜ 1 := fun f hf => by
    choose c hc using hf
    refine ⟨∑ i ∈ f.support, c i • b i, ?_⟩
    conv_lhs => rw [← f.sum_single, Finsupp.sum, map_sum]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hφ, TensorProduct.smul_tmul, ← hc i, Algebra.algebraMap_eq_smul_one]
  have key : ∀ (I : TwoSidedIdeal (k ⊗[E] D)) (n : ℕ) f, f.support.card ≤ n → f ≠ 0 → φ f ∈ I → 1 ∈ I := by
    intro I n
    induction n with
    | zero => intro f h hf; exact absurd (Finsupp.card_support_eq_zero.1 (Nat.le_zero.1 h)) hf
    | succ n ih =>
      intro f h hf hI
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 hf
      set g := (f i)⁻¹ • f with hg
      have hgi : g i = 1 := by rw [hg, Finsupp.smul_apply, smul_eq_mul, inv_mul_cancel₀ (Finsupp.mem_support_iff.1 hi)]
      have hgI : φ g ∈ I := by rw [hg, ← hL]; exact I.mul_mem_left _ _ hI
      have hgs : g.support ⊆ f.support := Finsupp.support_smul
      by_cases hc : ∀ d : D, d • g = MulOpposite.op d • g
      · obtain ⟨y, hy⟩ := hC g fun j => by
          have : g j ∈ Subalgebra.center E D := Subalgebra.mem_center_iff.2 fun d => by simpa using DFunLike.congr_fun (hc d) j
          rw [Algebra.IsCentral.center_eq_bot] at this
          exact Algebra.mem_bot.1 this
        have hy0 : y ≠ 0 := by
          rintro rfl
          rw [TensorProduct.zero_tmul, φ.map_eq_zero_iff] at hy
          rw [hy] at hgi
          exact zero_ne_one hgi
        have := I.mul_mem_left (y⁻¹ ⊗ₜ 1) _ hgI
        rwa [hy, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hy0, one_mul] at this
      · obtain ⟨d, hd⟩ := not_forall.1 hc
        refine ih (d • g - MulOpposite.op d • g) ?_ (sub_ne_zero.2 hd) ?_
        · have hs : (d • g - MulOpposite.op d • g).support ⊆ f.support.erase i := fun j hj => by
            rw [Finsupp.mem_support_iff] at hj
            refine Finset.mem_erase.2 ⟨?_, hgs (Finsupp.mem_support_iff.2 fun h0 => hj ?_)⟩
            · rintro rfl
              exact hj (by simp [hgi])
            · simp [h0]
          have := Finset.card_le_card hs
          rw [Finset.card_erase_of_mem hi] at this
          omega
        · rw [map_sub, ← hL, ← hR]
          exact I.sub_mem (I.mul_mem_left _ _ hgI) (I.mul_mem_right _ _ hgI)
  have : Nonempty (Module.Basis.ofVectorSpaceIndex E k) := b.index_nonempty
  have : Nontrivial (k ⊗[E] D) := φ.injective.nontrivial
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro hI
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra h
    push Not at h
    exact hI (eq_bot_iff.2 fun x hx => (TwoSidedIdeal.mem_bot _).2 (h x hx))
  obtain ⟨f, rfl⟩ := φ.surjective x
  exact key I _ f le_rfl (fun h => hx0 (by rw [h, map_zero])) hx

namespace ANewton

theorem finrank_square (h : St_tensor_simple) (F E D : Type) [Field F] [Field E] [Algebra F E] [Ring D] [Nontrivial D] [Algebra F D] [FiniteDimensional F D]
    (z : E →ₐ[F] D) (hu : ∀ x : D, IsUnit x ∨ x = 0) (hc : ∀ x, x ∈ Set.range z ↔ ∀ y, x * y = y * x) :
    ∃ d, Module.finrank F D = d ^ 2 * Module.finrank F E := by
  let : DivisionRing D := DivisionRing.ofIsUnitOrEqZero hu
  let : Algebra E D := z.toRingHom.toAlgebra' fun c x => (hc _).1 ⟨c, rfl⟩ x
  have : IsScalarTower F E D := IsScalarTower.of_algebraMap_eq fun x => (z.commutes x).symm
  have : Algebra.IsCentral E D := ⟨fun x hx => Algebra.mem_bot.2 ((hc x).2 fun y => (Subalgebra.mem_center_iff.1 hx y).symm)⟩
  have : FiniteDimensional E D := Module.Finite.of_restrictScalars_finite F E D
  have := h E (AlgebraicClosure E) D
  obtain ⟨d, -, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed (AlgebraicClosure E) (AlgebraicClosure E ⊗[E] D)
  refine ⟨d, ?_⟩
  have := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one] at this
  rw [← Module.finrank_mul_finrank F E D, this, mul_comm, sq]

theorem finrank_dvd (F D V : Type) [Field F] [Ring D] [Nontrivial D] [Algebra F D] [AddCommGroup V] [Module F V]
    (ρ : D →ₐ[F] Module.End F V) (hu : ∀ x : D, IsUnit x ∨ x = 0) : Module.finrank F D ∣ Module.finrank F V := by
  let : DivisionRing D := DivisionRing.ofIsUnitOrEqZero hu
  let : Module D V := Module.compHom V ρ.toRingHom
  have : IsScalarTower F D V := ⟨fun a x v => by
    change ρ (a • x) v = a • ρ x v
    rw [map_smul, LinearMap.smul_apply]⟩
  exact ⟨_, (Module.finrank_mul_finrank F D V).symm⟩

end ANewton

theorem square (h₁ : St_tensor_simple) : St_square := by
  intro E _ _ N D z hN hinv hc
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hu : ∀ x : D, IsUnit x ∨ x = 0 := fun x => by
    rw [or_iff_not_imp_right]
    intro hx
    obtain ⟨y, hy, hxy⟩ := hinv x x.2 fun h => hx (Subtype.ext h)
    exact ⟨⟨x, ⟨y, hy⟩, Subtype.ext hxy, Subtype.ext (mul_eq_one_comm.1 hxy)⟩, rfl⟩
  have hz : ∀ a, z a ∈ D := fun a => ((hc _).1 ⟨a, rfl⟩).1
  obtain ⟨d, hd⟩ := ANewton.finrank_square h₁ ℚ E D (z.codRestrict D hz) hu fun x =>
    ⟨fun ⟨a, ha⟩ y => Subtype.ext (((hc x).1 ⟨a, congrArg Subtype.val ha⟩).2 y y.2), fun hx => by
      obtain ⟨a, ha⟩ := (hc x).2 ⟨x.2, fun y hy => congrArg Subtype.val (hx ⟨y, hy⟩)⟩
      exact ⟨a, Subtype.ext ha⟩⟩
  refine ⟨d, ⟨hN, hinv, hc, hd⟩, ?_⟩
  have := ANewton.finrank_dvd ℚ D (Fin N → ℚ) ((Matrix.toLinAlgEquiv' (R := ℚ) (n := Fin N)).toAlgHom.comp D.val) hu
  rwa [hd, Module.finrank_fin_fun] at this

end MainClauses.AbelianCuspForms
