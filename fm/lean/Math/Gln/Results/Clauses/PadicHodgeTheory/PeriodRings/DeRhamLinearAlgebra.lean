import Gln.Reciprocity.AllWeights.PadicHodgeTheory.DeRhamComparison.PeriodMatrices

set_option autoImplicit false

open Matrix Module

namespace MainClauses.ArithmeticGeometry.Ring.DeRhamPeriodLinearAlgebra

theorem artin {Q B V G ι : Type} [Field Q] [Field B] [AddCommGroup V] [Module B V] [Fintype ι] (f : Q →+* B) (a : G → B →+* B) (t : G → V →+ V)
    (semi : ∀ g b v, t g (b • v) = a g b • t g v) (fixed : ∀ b, (∀ g, a g b = b) → ∃ c, b = f c) (v : ι → V) (inv : ∀ g i, t g (v i) = v i)
    (ind : ∀ c : ι → Q, ∑ i, f (c i) • v i = 0 → c = 0) : LinearIndependent B v := by
  classical
  have key (s : Finset ι) : ∀ b : ι → B, (∀ i ∉ s, b i = 0) → ∑ i, b i • v i = 0 → b = 0 := by
    induction s using Finset.induction_on with
    | empty => exact fun b h _ => funext fun i => h i (by simp)
    | insert j s _ ih =>
      intro b out zero
      by_cases e : b j = 0
      · exact ih b (fun i hi => by by_cases k : i = j; exacts [k ▸ e, out i (by simp [k, hi])]) zero
      have z : ∑ i, ((b j)⁻¹ * b i) • v i = 0 := by simp only [mul_smul, ← Finset.smul_sum, zero, smul_zero]
      have fix (g i) : a g ((b j)⁻¹ * b i) = (b j)⁻¹ * b i := by
        refine sub_eq_zero.1 (congrFun (ih (fun i => a g ((b j)⁻¹ * b i) - (b j)⁻¹ * b i) (fun i hi => ?_) ?_) i)
        · by_cases k : i = j
          · rw [k, inv_mul_cancel₀ e, map_one, sub_self]
          · rw [out i (by simp [k, hi]), mul_zero, map_zero, sub_self]
        · have := congrArg (t g) z
          simp only [map_sum, semi, inv, map_zero] at this
          simp only [sub_smul, Finset.sum_sub_distrib, this, z, sub_self]
      choose c hc using fun i => fixed _ (fix · i)
      have := hc j
      rw [ind c (by simpa only [← hc] using z), inv_mul_cancel₀ e, Pi.zero_apply, map_zero] at this
      exact absurd this one_ne_zero
  exact Fintype.linearIndependent_iff.2 fun b h i => congrFun (key Finset.univ b (by simp) h) i

theorem exists_basis {k T n ι : Type} [Field k] [CommRing T] [Algebra k T] [Fintype n] [DecidableEq n] [Fintype ι]
    (U : Matrix n ι T) (V : Matrix ι n T) (one : U * V = 1) (S : Subalgebra k T) (mem : ∀ a b, (V * U) a b ∈ S)
    (int : ∀ x ∈ S, IsIntegral k x) : ∃ C : Matrix ι n T, (∀ a b, C a b ∈ S) ∧ IsUnit (U * C) := by
  classical
  let A := Algebra.adjoin k (Set.range fun x : ι × ι => (V * U) x.1 x.2)
  have le : A ≤ S := Algebra.adjoin_le (by rintro _ ⟨x, rfl⟩; exact mem _ _)
  have : Module.Finite k A := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) (by rintro _ ⟨x, rfl⟩; exact int _ (mem _ _))
  have : IsArtinianRing A := .of_finite k A
  have each (m : MaximalSpectrum A) : ∃ c : n → ι, ∀ M : Ideal T, M.IsMaximal → M.comap A.val = m.asIdeal → (U.submatrix id c).det ∉ M := by
    have minors (M : Ideal T) (max : M.IsMaximal) : (∃ c : n → ι, (U.submatrix id c).det ∉ M) ∧ ∃ c : n → ι, (V.submatrix c id).det ∉ M := by
      let _ := Ideal.Quotient.field M
      have o : U.map (Ideal.Quotient.mk M) * V.map (Ideal.Quotient.mk M) = 1 := by
        rw [← Matrix.map_mul, one]; exact Matrix.map_one _ (map_zero _) (map_one _)
      refine ⟨(ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.PeriodMatrixMinor.exists_minor o).imp fun c h k => h ?_,
        (ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison.PeriodMatrixMinor.exists_minor (P := (V.map (Ideal.Quotient.mk M))ᵀ) (Q := (U.map (Ideal.Quotient.mk M))ᵀ)
          (by rw [← transpose_mul, o, transpose_one])).imp fun c h k => h ?_⟩
      · exact ((Ideal.Quotient.mk M).map_det _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 k)
      · exact (det_transpose _).symm.trans (((Ideal.Quotient.mk M).map_det _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 k))
    have : Nontrivial T := by
      have := m.isMaximal.ne_top
      by_contra no
      rw [not_nontrivial_iff_subsingleton] at no
      exact this (Subsingleton.elim _ _)
    by_cases ex : ∃ M : Ideal T, M.IsMaximal ∧ M.comap A.val = m.asIdeal
    · obtain ⟨M₀, max₀, e₀⟩ := ex
      obtain ⟨⟨c, hc⟩, c', hc'⟩ := minors M₀ max₀
      refine ⟨c, fun M max e k => ?_⟩
      let E : Matrix n n A := .of fun i j => ⟨(V * U) (c' i) (c j), Algebra.subset_adjoin ⟨(_, _), rfl⟩⟩
      have d : A.val E.det = (V.submatrix c' id).det * (U.submatrix id c).det := by
        rw [← det_mul, AlgHom.map_det]; rfl
      have : E.det ∈ M₀.comap A.val := by rw [e₀, ← e, Ideal.mem_comap, d]; exact M.mul_mem_left _ k
      rw [Ideal.mem_comap, d] at this
      exact (max₀.isPrime.mem_or_mem this).elim hc' hc
    · obtain ⟨M, max⟩ := Ideal.exists_maximal T
      exact (minors M max).1.imp fun c _ M max e => absurd ⟨M, max, e⟩ ex
  choose c hc using each
  have crt (a : ι) (b : n) : ∃ r : A, ∀ m : MaximalSpectrum A, Ideal.Quotient.mk m.asIdeal r = if a = c m b then 1 else 0 :=
    Ideal.pi_quotient_surjective (fun _ _ => MaximalSpectrum.isCoprime_of_ne) _
  choose C hC using crt
  refine ⟨.of fun a b => C a b, fun a b => le (C a b).2, (isUnit_iff_isUnit_det _).2 (by_contra fun no => ?_)⟩
  obtain ⟨M, max, k⟩ := exists_max_ideal_of_mem_nonunits no
  have := max.isPrime
  let m : MaximalSpectrum A := ⟨M.comap A.val, IsArtinianRing.isMaximal_of_isPrime _⟩
  refine hc m M max rfl ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det] at k ⊢
  refine Eq.trans (congrArg det (Matrix.ext fun i j => ?_)) k
  have (a : ι) : Ideal.Quotient.mk M (C a j) = if a = c m j then 1 else 0 := by
    have := hC a j m
    split_ifs at this ⊢
    · exact (Ideal.Quotient.eq (y := 1)).2 ((Ideal.Quotient.eq (I := m.asIdeal) (y := 1)).1 this :)
    · exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.Quotient.eq_zero_iff_mem.1 this :)
  simp [mul_apply, this]

theorem finrank_eq {E L M₀ M : Type} [Field E] [Field L] [Algebra E L] [AddCommGroup M₀] [Module E M₀] [AddCommGroup M] [Module L M]
    (j : M₀ →+ M) (semi : ∀ (c : E) x, j (c • x) = algebraMap E L c • j x) (co : Dual E L → M →+ M₀)
    (hco : ∀ l (c : L) x, co l (c • j x) = l c • x) (span : ∀ x, x ∈ Submodule.span L (Set.range j)) (D₀ : Submodule E M₀) (D : Submodule L M)
    (up : ∀ x ∈ D₀, j x ∈ D) (down : ∀ l, ∀ x ∈ D, co l x ∈ D₀) : finrank E D₀ = finrank L D := by
  classical
  let e := Free.chooseBasis E L
  let b := Free.chooseBasis E D₀
  have rep (x : M) : ∀ᶠ s : Finset _ in Filter.atTop, x = ∑ i ∈ s, e i • j (co (e.coord i) x) := by
    induction span x using Submodule.closure_induction with
    | zero => simp
    | add x y _ _ hx hy =>
      filter_upwards [hx, hy] with s hx hy
      simp only [map_add, smul_add, Finset.sum_add_distrib, ← hx, ← hy]
    | smul_mem c x h =>
      obtain ⟨x, rfl⟩ := h
      filter_upwards [Filter.eventually_ge_atTop (e.repr c).support] with s hs
      simp only [hco, semi, smul_smul, ← Finset.sum_smul]
      congr 1
      conv_lhs => rw [← e.linearCombination_repr c, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs _ (by simp)]
      exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]; rfl
  have ind : LinearIndependent L fun i => j (b i) := by
    refine linearIndependent_iff'.2 fun s c zero i hi => (forall_dual_apply_eq_zero_iff E _).1 fun l => ?_
    have := congrArg (co l) zero
    simp only [map_sum, hco, map_zero] at this
    exact linearIndependent_iff'.1 b.linearIndependent s (fun i => l (c i)) (Subtype.ext (by simpa using this)) i hi
  have eq : Submodule.span L (Set.range fun i => j (b i)) = D := by
    refine le_antisymm (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact up _ (b i).2)) fun x hx => ?_
    obtain ⟨s, hs⟩ := (rep x).exists
    rw [hs]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
    have (y : D₀) : j y ∈ Submodule.span L (Set.range fun i => j (b i)) := by
      rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, semi]
      exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact this ⟨_, down _ x hx⟩
  rw [← eq, finrank_eq_nat_card_basis b, finrank_eq_nat_card_basis (Basis.span ind)]

end MainClauses.ArithmeticGeometry.Ring.DeRhamPeriodLinearAlgebra
