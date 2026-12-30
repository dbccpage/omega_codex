import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Nakayama
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

noncomputable section
namespace RamanujanBound.Gram
open DualNumber
variable {k S F : Type} [Field k] [CommRing S] [Algebra k S] [Field F] [Algebra k F]

theorem mem_sq_of_tangent (v : S →ₐ[k] k) {J : Ideal S} (l : J ≤ RingHom.ker v) {x : S}
    (h : ∀ θ : S →ₐ[k] k[ε], (∀ a, (θ a).fst = v a) → (∀ a ∈ J, θ a = 0) → θ x = 0) : x ∈ J ⊔ RingHom.ker v ^ 2 := by
  have zero : v x = 0 := by
    simpa [TrivSqZeroExt.algebraMap_eq_inl] using congr($(h ((Algebra.ofId k _).comp v) (fun _ => rfl) fun a m => by simp [show v a = 0 from l m]).fst)
  by_contra n
  obtain ⟨D, ne, kills⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := (J ⊔ RingHom.ker v ^ 2).restrictScalars k) n inferInstance
  replace kills : ∀ a ∈ J ⊔ RingHom.ker v ^ 2, D a = 0 := LinearMap.le_ker_iff_map.2 kills
  let L : S →ₗ[k] k[ε] := v.toLinearMap.prod (D - D 1 • v.toLinearMap)
  have fst a : (L a).fst = v a := rfl
  have snd a : (L a).snd = D a - D 1 * v a := rfl
  have := h (.ofLinearMap L (by ext <;> simp [fst, snd]) fun a b => ?_) fst fun a m => by
    ext <;> simp [fst, snd, show v a = 0 from l m, kills a (Ideal.mem_sup_left m)]
  · exact ne (by simpa [snd, zero] using congr($(this).snd))
  have := kills ((a - v a • 1) * (b - v b • 1)) (Ideal.mem_sup_right (sq (RingHom.ker v) ▸ Ideal.mul_mem_mul (by simp) (by simp)))
  ext <;> simp [fst, snd]
  simp [mul_sub, sub_mul] at this
  linear_combination this

variable [IsAlgClosed k]

variable (k) in
theorem mem_radical_of_points [Algebra.FiniteType k S] {J : Ideal S} {x : S} (h : ∀ v : S →ₐ[k] k, (∀ a ∈ J, v a = 0) → v x = 0) :
    x ∈ J.radical := by
  have := isJacobsonRing_of_finiteType (A := k) (B := S)
  rw [Ideal.radical_eq_jacobson]
  refine Ideal.mem_sInf.2 fun M ⟨l, _⟩ => ?_
  let := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing k (S ⧸ M)
  have e a : (IsAlgClosed.lift (R := k) (M := k)).comp (Ideal.Quotient.mkₐ k M) a = 0 ↔ a ∈ M := by simp [Ideal.Quotient.eq_zero_iff_mem]
  exact (e x).1 (h _ fun a m => (e a).2 (l m))

variable (k) in
theorem eq_zero_of_points [IsReduced S] {T : Set S} (fin : T.Finite) {x : S}
    (h : ∀ C : Subalgebra k S, T ⊆ C → ∀ (m : x ∈ C) (v : C →ₐ[k] k), v ⟨x, m⟩ = 0) : x = 0 := by
  let C := Algebra.adjoin k (insert x T)
  have : Algebra.FiniteType k C := .adjoin_of_finite (fin.insert x)
  obtain ⟨m, l⟩ := Set.insert_subset_iff.1 (Algebra.subset_adjoin : insert x T ⊆ C)
  obtain ⟨n, e⟩ := mem_radical_of_points k (J := ⊥) fun v _ => h C l m v
  exact IsNilpotent.eq_zero ⟨n, congr($(Ideal.mem_bot.1 e).1)⟩

variable {O : Type} [CommRing O] [Algebra O F] {M : Ideal O}

theorem isIntegral_of_valuations (small : M ≤ .jacobson ⊥) {x : F}
    (h : ∀ V : ValuationSubring F, (∀ a, algebraMap O F a ∈ V) → (∀ a ∈ M, V.valuation (algebraMap O F a) < 1) → x ∈ V) : IsIntegral O x := by
  obtain rfl | ne := eq_or_ne x 0
  · exact isIntegral_zero
  let e := (Polynomial.aeval (R := O) x⁻¹).toRingHom
  let N := M.comap (Polynomial.constantCoeff (R := O))
  by_cases top : N.map e.rangeRestrict = ⊤
  · obtain ⟨P, m, one⟩ := (Ideal.mem_map_iff_of_surjective _ e.rangeRestrict_surjective).1 (top ▸ Submodule.mem_top (x := 1))
    obtain ⟨u, hu⟩ := Ideal.mem_jacobson_bot.1 (small m) (-1)
    have := (algebraMap O F).domain_nontrivial
    let Q := Polynomial.C u⁻¹.1 * (1 - P)
    have c : Q.coeff 0 = 1 := by
      simp only [Q, Polynomial.coeff_C_mul, Units.inv_mul_eq_one, hu]; simp; ring
    have := invertibleOfNonzero (inv_ne_zero ne)
    refine ⟨Q.reverse, ?_, ?_⟩
    · rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff, Polynomial.trailingCoeff_eq_coeff_zero (by simp [c]), c]
    · simpa using (Polynomial.eval₂_reverse_eq_zero_iff (algebraMap O F) x⁻¹ Q).2 <|
        show e Q = 0 by simp [Q, show e P = 1 from congr($(one).1)]
  obtain ⟨V, l, n⟩ := Ideal.image_subset_nonunits_valuationSubring _ top
  have less P (m : P ∈ N) : V.valuation (e P) < 1 := V.mem_nonunits_iff.1 (n ⟨_, Ideal.mem_map_of_mem _ m, rfl⟩)
  have := h V (fun a => l ⟨.C a, by simp [e]⟩) fun a m => by simpa [e] using less (.C a) (by simpa [N])
  have := (mul_le_of_le_one_left' ((V.valuation_le_one_iff x).2 this)).trans_lt (less .X (by simp [N]))
  simp [e, ne] at this

theorem mem_range_of_valuations [Algebra k O] [IsScalarTower k O F] (small : M ≤ .jacobson ⊥) (res : ∀ a : O, ∃ c, a - algebraMap k O c ∈ M)
    {ι : Type} [Finite ι] (x : ι → F) (c : ι → k)
    (proper : ∀ V : ValuationSubring F, (∀ a, algebraMap O F a ∈ V) → (∀ a ∈ M, V.valuation (algebraMap O F a) < 1) → ∀ i, x i ∈ V)
    (fibre : ∀ (B : Subalgebra O F) (m : ∀ i, x i ∈ B) (θ : B →ₐ[k] k[ε]), (∀ a ∈ M, θ (algebraMap O B a) = 0) →
      ∀ i, θ ⟨x i, m i⟩ = algebraMap k _ (c i)) (i) : ∃ a, algebraMap O F a = x i := by
  let B := Algebra.adjoin O (.range x)
  have m i : x i ∈ B := Algebra.subset_adjoin ⟨i, rfl⟩
  have : Module.Finite O B := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range x) <|
    Set.forall_mem_range.2 fun i => isIntegral_of_valuations small fun V a b => proper V a b i
  let J := M.map (algebraMap O B)
  let π := Ideal.Quotient.mkₐ k J
  have kills a (h : a ∈ M) : π (algebraMap O B a) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ h)
  let y i := π ⟨x i, m i⟩ - algebraMap k _ (c i)
  have gen (b : B) : π b ∈ Algebra.adjoin k (.range y) := by
    obtain ⟨b, h⟩ := b
    induction h using Algebra.adjoin_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      simpa [y] using add_mem (Algebra.subset_adjoin (R := k) (s := .range y) ⟨i, rfl⟩) (algebraMap_mem _ (c i))
    | algebraMap a =>
      obtain ⟨c, h⟩ := res a
      have := kills _ h
      rw [map_sub, map_sub, sub_eq_zero, ← IsScalarTower.algebraMap_apply, π.commutes] at this
      exact (show π ⟨_, _⟩ = _ from this) ▸ algebraMap_mem _ c
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b => exact mul_mem a b
  have : Algebra.FiniteType k (B ⧸ J) := ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range y, Algebra.eq_top_iff.2 (Ideal.Quotient.mk_surjective.forall.2 gen)⟩⟩
  have dies (θ : B ⧸ J →ₐ[k] k[ε]) i : θ (y i) = 0 := by
    simpa [y, sub_eq_zero] using fibre B m (θ.comp π) (fun a h => by simp [kills a h]) i
  let N := Ideal.span (.range y)
  have le (v : B ⧸ J →ₐ[k] k) : N ≤ RingHom.ker v :=
    Ideal.span_le.2 <| Set.range_subset_iff.2 fun i => congr($(dies ((Algebra.ofId k _).comp v) i).fst)
  have zero : N = ⊥ := by
    obtain _ | ⟨⟨v⟩⟩ := isEmpty_or_nonempty (B ⧸ J →ₐ[k] k)
    · exact le_bot_iff.1 (le_top.trans (Ideal.radical_eq_top.1 ((Ideal.eq_top_iff_one _).2 (mem_radical_of_points k isEmptyElim))).ge)
    have near a (h : a ∈ Algebra.adjoin k (.range y)) : Ideal.Quotient.mkₐ k N a = (Algebra.ofId k _).comp v a := by
      refine AlgHom.adjoin_le_equalizer _ _ (fun z h => ?_) h
      have := Ideal.subset_span h
      simpa [show v z = 0 from le v this, Ideal.Quotient.eq_zero_iff_mem]
    have e : RingHom.ker v = N := (le v).antisymm' <| Ideal.Quotient.mk_surjective.forall.2 fun b (h : v (π b) = 0) => by
      simpa [h, Ideal.Quotient.eq_zero_iff_mem] using! near _ (gen b)
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot N N (Submodule.fg_span (Set.finite_range y))
      (Ideal.span_le.2 <| Set.range_subset_iff.2 fun i => ?_) fun a h => Ideal.radical_le_jacobson (mem_radical_of_points k fun v _ => le v h)
    simpa [e, sq] using mem_sq_of_tangent v bot_le fun θ _ _ => dies θ i
  have : (⊤ : Submodule O B) ≤ 1 := Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top small fun b _ => by
    obtain ⟨c, e⟩ := Algebra.mem_bot.1 (Algebra.adjoin_le (S := ⊥) (fun z h => Ideal.span_eq_bot.1 zero z h ▸ Subalgebra.zero_mem _) (gen b))
    rw [← add_sub_cancel (algebraMap k B c) b, Ideal.smul_top_eq_map]
    exact Submodule.add_mem_sup (Submodule.mem_one.2 ⟨algebraMap k O c, (IsScalarTower.algebraMap_apply ..).symm⟩) (Ideal.Quotient.eq.1 e.symm)
  exact (Submodule.mem_one.1 (this (Submodule.mem_top (x := ⟨x i, m i⟩)))).imp fun _ e => congrArg Subtype.val e
end RamanujanBound.Gram
