import Mathlib

noncomputable section

open Topology Module

namespace FontaineMazurTheory.Traces.Galois

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem exists_interpolating_basis {X : Type} [TopologicalSpace X] [CompactSpace X]
    (V : Submodule ℚ_[ℓ] (X → ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] V] (hV : ∀ f ∈ V, Continuous f) :
    ∃ (n : ℕ) (x : Fin n → X) (e : Fin n → X → ℚ_[ℓ]), (∀ i, e i ∈ V) ∧ (∀ i y, ‖e i y‖ ≤ 1) ∧
      (∀ i j, e j (x i) = if i = j then 1 else 0) ∧ ∀ f ∈ V, ∀ y, f y = ∑ j, e j y * f (x j) := by
  induction hd : finrank ℚ_[ℓ] V using Nat.strong_induction_on generalizing V with
  | _ d ih =>
  by_cases zero : ∀ f ∈ V, ∀ y, f y = 0
  · exact ⟨0, Fin.elim0, Fin.elim0, by simp, by simp, by simp, by simpa using zero⟩
  push Not at zero
  obtain ⟨u, x₀, hu, one, le⟩ : ∃ u x₀, u ∈ V ∧ u x₀ = 1 ∧ ∀ y, ‖u y‖ ≤ 1 := by
    obtain ⟨f, hf, y, hy⟩ := zero
    obtain ⟨x₀, -, max⟩ := isCompact_univ.exists_isMaxOn ⟨y, trivial⟩ (hV f hf).norm.continuousOn
    have pos : 0 < ‖f x₀‖ := (norm_pos_iff.2 hy).trans_le (max (Set.mem_univ y))
    refine ⟨(f x₀)⁻¹ • f, x₀, V.smul_mem _ hf, inv_mul_cancel₀ (norm_pos_iff.1 pos), fun z => ?_⟩
    rw [Pi.smul_apply, norm_smul, norm_inv, inv_mul_le_one₀ pos]
    exact max (Set.mem_univ z)
  let W := V ⊓ LinearMap.ker (LinearMap.proj x₀ : (X → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] ℚ_[ℓ])
  have lt : W < V := inf_lt_left.2 fun h => one_ne_zero (one.symm.trans (h hu))
  obtain ⟨n, x, e, mem, bound, dual, expand⟩ :=
    ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt lt) W (fun f hf => hV f hf.1) rfl
  have vanish (i) : e i x₀ = 0 := (mem i).2
  let v := u - ∑ j, u (x j) • e j
  have hv : v ∈ V := V.sub_mem hu (V.sum_mem fun j _ => V.smul_mem _ (mem j).1)
  have v₀ : v x₀ = 1 := by simp [v, vanish, one]
  have v₁ (i) : v (x i) = 0 := by simp [v, dual]
  refine ⟨n + 1, Fin.cons x₀ x, Fin.cons v e, Fin.cases hv fun i => (mem i).1,
    Fin.forall_fin_succ.2 ⟨fun y => ?_, bound⟩, fun i j => ?_, fun f hf y => ?_⟩
  · simp only [Fin.cons_zero, v, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (PadicInt.subring ℓ).sub_mem (le y)
      (Subring.sum_mem _ fun j _ => Subring.mul_mem _ (le _) (bound j y))
  · cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [v₀, v₁, vanish, dual, (Fin.succ_ne_zero _).symm]
  · have := expand (f - f x₀ • v) ⟨V.sub_mem hf (V.smul_mem _ hv), by simp [v₀]⟩ y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, v₁, mul_zero, sub_zero] at this
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    linear_combination this

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

structure IsCoefficients (N : Subgroup G) (V : Submodule ℚ_[ℓ] (G → ℚ_[ℓ])) : Prop where
  finite : FiniteDimensional ℚ_[ℓ] V
  continuous : ∀ f ∈ V, Continuous f
  translate_mem : ∀ f ∈ V, ∀ g, (fun x => f (x * g)) ∈ V
  invariant : ∀ f ∈ V, ∀ x, ∀ n ∈ N, f (x * n) = f x

theorem exists_isCoefficients_ker {A : Type} [Ring A] [Algebra ℚ_[ℓ] A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [ContinuousSMul ℚ_[ℓ] A] [T2Space A] (ρ : H →* A) (hρ : Continuous ρ)
    (S : Submodule ℚ_[ℓ] A) [FiniteDimensional ℚ_[ℓ] S] (mem : ∀ h, ρ h ∈ S) :
    ∃ W : Submodule ℚ_[ℓ] (H → ℚ_[ℓ]), IsCoefficients ρ.ker W ∧
      ∀ φ : Dual ℚ_[ℓ] A, (fun h => φ (ρ h)) ∈ W := by
  let c : Dual ℚ_[ℓ] S →ₗ[ℚ_[ℓ]] H → ℚ_[ℓ] := LinearMap.pi fun h => Dual.eval _ S ⟨ρ h, mem h⟩
  have all (φ : Dual ℚ_[ℓ] A) : (fun h => φ (ρ h)) ∈ LinearMap.range c := ⟨φ ∘ₗ S.subtype, rfl⟩
  refine ⟨LinearMap.range c, ⟨inferInstance, ?_, ?_, ?_⟩, all⟩ <;> rintro _ ⟨φ, rfl⟩
  · exact (LinearMap.continuous_of_finiteDimensional φ).comp (hρ.subtype_mk _)
  · intro g
    obtain ⟨φ, rfl⟩ := LinearMap.exists_extend φ
    convert all (φ ∘ₗ LinearMap.mulRight ℚ_[ℓ] (ρ g)) using 2
    simp [c]
  · intro x n hn
    simp [c, MonoidHom.mem_ker.1 hn]

variable [IsTopologicalGroup G] [CompactSpace G] {N : Subgroup G}

theorem IsCoefficients.exists_matrix {V : Submodule ℚ_[ℓ] (G → ℚ_[ℓ])} (h : IsCoefficients N V) :
    ∃ (n : ℕ) (x : Fin n → G) (ρ : G →* Matrix (Fin n) (Fin n) ℤ_[ℓ]), Continuous ρ ∧ N ≤ ρ.ker ∧
      (∀ f ∈ V, (∀ i, f (x i) = 0) → f = 0) ∧
      ∀ f ∈ V, ∀ g i, f (x i * g) = ∑ j, (ρ g i j : ℚ_[ℓ]) * f (x j) := by
  have := h.finite
  obtain ⟨n, x, e, mem, bound, dual, expand⟩ := exists_interpolating_basis V h.continuous
  let m (g : G) : Matrix (Fin n) (Fin n) ℤ_[ℓ] := .of fun i j => ⟨e j (x i * g), bound _ _⟩
  have coe (g i j) : (m g i j : ℚ_[ℓ]) = e j (x i * g) := rfl
  have triv (g) (hg : g ∈ N) : m g = 1 := by
    refine Matrix.ext fun i j => PadicInt.ext ?_
    rw [coe, h.invariant _ (mem j) _ _ hg, dual, Matrix.one_apply]
    split_ifs <;> rfl
  refine ⟨n, x, ⟨⟨m, triv 1 N.one_mem⟩, fun g g' => ?_⟩, ?_, triv, fun f hf zero => ?_,
    fun f hf g i => expand f hf _⟩
  · refine Matrix.ext fun i k => PadicInt.ext ?_
    simp only [Matrix.mul_apply, PadicInt.coe_sum, PadicInt.coe_mul, coe, ← mul_assoc]
    exact expand _ (h.translate_mem _ (mem k) g') _
  · exact continuous_matrix fun i j =>
      ((h.continuous _ (mem j)).comp (continuous_const.mul continuous_id)).subtype_mk _
  · ext y
    simp [expand f hf y, zero]

theorem IsCoefficients.exists_induced {N' : Subgroup H} {W : Submodule ℚ_[ℓ] (H → ℚ_[ℓ])}
    (h : IsCoefficients N' W) {i : H →* G} (hi : IsOpenEmbedding i) [hN : N.Normal]
    (le : N ≤ N'.map i) :
    ∃ V : Submodule ℚ_[ℓ] (G → ℚ_[ℓ]), IsCoefficients N V ∧
      ∀ w ∈ W, ∃ f ∈ V, (∀ y, f (i y) = w y) ∧ ∀ x ∉ i.range, f x = 0 := by
  have := h.finite
  let c (g : G) := LinearMap.funLeft ℚ_[ℓ] ℚ_[ℓ] fun y => i y * g
  let V := ⨅ g, W.comap (c g)
  have mem {f} : f ∈ V ↔ ∀ g, (fun y => f (i y * g)) ∈ W := Submodule.mem_iInf _
  have emb (g : G) : IsOpenEmbedding fun y => i y * g :=
    (Homeomorph.mulRight g).isOpenEmbedding.comp hi
  refine ⟨V, ⟨?_, fun f hf => ?_, fun f hf g => ?_, fun f hf x n hn => ?_⟩, fun w hw => ?_⟩
  · obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ (fun g => (emb g).isOpen_range)
      fun g _ => Set.mem_iUnion.2 ⟨g, 1, by simp⟩
    refine FiniteDimensional.of_injective (V₂ := t → W)
      (LinearMap.pi fun g => (c g).restrict fun f hf => mem.1 hf g) fun f f' eq => ?_
    ext x
    obtain ⟨g, hg, y, rfl⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact congrFun (congrArg Subtype.val (congrFun eq ⟨g, hg⟩)) y
  · refine continuous_iff_continuousAt.2 fun g => ?_
    simpa using ((emb g).continuousAt_iff (g := f) (x := 1)).1
      (h.continuous _ (mem.1 hf g)).continuousAt
  · exact mem.2 fun g' => by simpa only [mul_assoc] using mem.1 hf (g' * g)
  · obtain ⟨n', hn', eq⟩ := le (hN.conj_mem n hn x)
    simpa [eq] using h.invariant _ (mem.1 hf x) 1 n' hn'
  · have inside := hi.injective.extend_apply w 0
    have outside (x) (hx : x ∉ i.range) : Function.extend i w 0 x = 0 :=
      Function.extend_apply' _ _ _ hx
    refine ⟨_, mem.2 fun g => ?_, inside, outside⟩
    by_cases hg : g ∈ i.range
    · obtain ⟨g, rfl⟩ := hg
      simpa only [← map_mul, inside] using h.translate_mem w hw g
    · convert W.zero_mem with y
      exact outside _ (mt (i.range.mul_mem_cancel_left ⟨y, rfl⟩).1 hg)

end FontaineMazurTheory.Traces.Galois
