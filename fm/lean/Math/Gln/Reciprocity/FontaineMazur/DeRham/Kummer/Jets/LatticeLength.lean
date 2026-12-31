import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Jets.Basic

open Polynomial Submodule

namespace FontaineMazurTheory.DeRham.Kummer.Jets

open Jet (orderSupportSubmodule relLength)

variable {L α M P : Type} [CommRing L] [AddCommGroup M] [Module L M] [AddCommGroup P] [Module L P]

theorem length_le_of_le {A B : Submodule L M} (h : A ≤ B) : Module.length L A ≤ Module.length L B :=
  Module.length_le_of_injective _ (inclusion_injective h)

theorem length_eq_add_relLength {A B : Submodule L M} (h : B ≤ A) :
    Module.length L A = Module.length L B + relLength A B :=
  Module.length_eq_add_of_exact _ _ (inclusion_injective h) (B.mkQ.submoduleMap_surjective A) fun a =>
    Subtype.ext_iff.trans ((Quotient.mk_eq_zero B).trans ⟨fun h => ⟨⟨a, h⟩, rfl⟩, fun ⟨b, e⟩ => e ▸ b.2⟩)

variable [IsDomain L] [IsDiscreteValuationRing L] [Fintype α] {ϖ : L} {C : ℕ}

theorem length_map_le (irr : Irreducible ϖ) (A : Submodule L M) (u : M →ₗ[L] P) (l : M →ₗ[L] α → L)
    (ker : ∀ m ∈ A, l m = 0 → u m = 0) (kill : ∀ m ∈ A, ϖ ^ C • u m = 0) :
    Module.length L (A.map u) ≤ (C * Fintype.card α : ℕ) := by
  let b := Module.finBasis L (A.map l)
  choose m mem eq using fun k => mem_map.1 (b k).2
  let F := LinearMap.lsum L _ L fun k => liftQSpanSingleton (ϖ ^ C) (.toSpanSingleton L P (u (m k))) (kill _ (mem k))
  have le : A.map u ≤ LinearMap.range F := map_le_iff_le_comap.2 fun f hf => by
    let a := b.repr ⟨l f, mem_map_of_mem hf⟩
    have e : ∑ k, a k • (b k).1 = l f := by
      simpa only [coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr ⟨l f, mem_map_of_mem hf⟩)
    have := ker (∑ k, a k • m k - f) (sub_mem (sum_mem fun k _ => smul_mem _ _ (mem k)) hf)
      (by simp only [map_sub, map_sum, map_smul, eq, e, sub_self])
    simp only [map_sub, map_sum, map_smul, sub_eq_zero] at this
    exact ⟨fun k => Submodule.Quotient.mk (a k), (LinearMap.sum_apply ..).trans this⟩
  refine (length_le_of_le le).trans ((Module.length_le_of_surjective _ F.surjective_rangeRestrict).trans ?_)
  have one : Module.length L (L ⧸ span L {ϖ ^ C}) = C := by
    change Module.length L (L ⧸ Ideal.span {ϖ ^ C}) = C
    rw [← Ideal.span_singleton_pow, ← irr.maximalIdeal_eq, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  rw [Module.length_pi_of_fintype, one, ← Nat.cast_sum, Nat.cast_le]
  simpa [mul_comm] using Nat.mul_le_mul_left C (A.map l).finrank_le

theorem relLength_le_of_leading (irr : Irreducible ϖ) {A B : Submodule L (α → L[X])} {n : ℕ}
    (hB : orderSupportSubmodule L .univ n ≤ B)
    (h : ∀ j < n, ∀ f ∈ A, f ∈ orderSupportSubmodule L .univ j → ∃ g ∈ A, g ∈ B ∧ ϖ ^ C • f - g ∈ orderSupportSubmodule L .univ (j + 1)) :
    relLength A B ≤ (C * Fintype.card α * n : ℕ) := by
  let N (j : ℕ) := (A ⊓ orderSupportSubmodule L .univ j).map B.mkQ
  have key (k j : ℕ) (e : j + k = n) : Module.length L (N j) ≤ (C * Fintype.card α * k : ℕ) := by
    induction k generalizing j with
    | zero =>
      subst e
      exact (length_le_of_le ((map_mono (inf_le_of_right_le hB)).trans (mkQ_map_self B).le)).trans (by simp)
    | succ k ih =>
      rw [length_eq_add_relLength (A := N j) (B := N (j + 1)) (map_mono (inf_le_inf_left _ (orderSupportSubmodule_mono₂ le_rfl j.le_succ))),
        mul_add_one, Nat.cast_add, relLength, ← Submodule.map_comp]
      refine add_le_add (ih _ (by omega)) (length_map_le irr _ _ ((lcoeff L j).compLeft α) (fun f hf zero => ?_)
        fun f hf => ?_)
      · refine (Quotient.mk_eq_zero _).2 (mem_map_of_mem ⟨hf.1, fun a m hm => ?_⟩)
        rcases (Nat.le_of_lt_succ (hm.resolve_left (· trivial))).eq_or_lt with rfl | lt
        exacts [congrFun zero a, hf.2 a m (.inr lt)]
      obtain ⟨g, hA, hB, near⟩ := h j (by omega) f hf.1 hf.2
      rw [← map_smul]
      exact (Quotient.mk_eq_zero _).2 ⟨_, ⟨sub_mem (smul_mem _ _ hf.1) hA, near⟩,
        (Submodule.Quotient.eq _).2 (by simpa using hB)⟩
  exact (length_le_of_le (map_mono (le_inf le_rfl fun f _ => mem_slab_univ_iff.2 (by simp)))).trans (key n 0 n.zero_add)

end FontaineMazurTheory.DeRham.Kummer.Jets
