import Mathlib

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open Module End Submodule Set
open scoped InnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing

theorem exists_stable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    {v : V} {W : Submodule ℂ V} (m : v ∈ W) (h : span ℂ {Y : L | ⁅Y, v⁆ ∈ ℂ ∙ v ∨ ∀ w ∈ W, ⁅Y, w⁆ ∈ W} = ⊤) :
    ∃ W' ≤ W, v ∈ W' ∧ ∀ Y : L, ∀ w ∈ W', ⁅Y, w⁆ ∈ W' := by
  let s := {W' : Submodule ℂ V | v ∈ W' ∧ ∀ Y : L, (∀ w ∈ W, ⁅Y, w⁆ ∈ W) → ∀ w ∈ W', ⁅Y, w⁆ ∈ W'}
  have ⟨a, b⟩ : sInf s ∈ s := ⟨mem_sInf.2 fun _ h => h.1, fun Y y w k => mem_sInf.2 fun _ h => h.2 Y y w (mem_sInf.1 k _ h)⟩
  let S := sInf s ⊓ ⨅ Y, (sInf s).comap (LieModule.toEnd ℂ L V Y)
  have mem {w} : w ∈ S ↔ w ∈ sInf s ∧ ∀ Y : L, ⁅Y, w⁆ ∈ sInf s := by simp only [S, mem_inf, mem_iInf]; rfl
  suffices S ∈ s from ⟨sInf s, sInf_le ⟨m, fun _ h => h⟩, a, fun Y w k => (mem.1 (sInf_le this k)).2 Y⟩
  refine ⟨mem.2 ⟨a, fun Y => ?_⟩, fun Y y w k => mem.2 ⟨b Y y w k.1, fun X => ?_⟩⟩
  · refine (span_le (p := (sInf s).comap ((LieModule.toEnd ℂ L V).toLinearMap.flip v))).2 ?_ (h.ge (mem_top (x := Y)))
    rintro Y (y | y)
    exacts [(span_singleton_le_iff_mem _ _).2 a y, b Y y v a]
  · rw [leibniz_lie]; exact add_mem ((mem.1 k).2 _) (b Y y _ ((mem.1 k).2 X))

theorem exists_complex {A : Type*} [LieRing A] [LieAlgebra ℂ A] (s : Set A) (h : ∀ X ∈ s, ∀ Y ∈ s, Complex.I • ⁅X, Y⁆ ∈ s) :
    ∃ L : LieSubalgebra ℂ A, ∀ {Y}, Y ∈ L ↔ Y ∈ span ℂ s :=
  ⟨⟨span ℂ s, fun {X Y} => LinearMap.BilinMap.apply_apply_mem_of_mem_span (span ℂ s) s s (LieModule.toEnd ℂ A A).toLinearMap
    (fun X x Y y => ((span ℂ s).smul_mem_iff Complex.I_ne_zero).1 (subset_span (h X x Y y))) X Y⟩, .rfl⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  {𝔭 : Submodule ℝ (End ℂ V)} (sym : ∀ Y ∈ 𝔭, LinearMap.IsSymmetric Y)
include sym

theorem exists_exposed : ∃ H ∈ 𝔭, ∃ μ : ℝ, HasEigenvalue H μ ∧ (∀ a, HasEigenvalue H a → a.re ≤ μ) ∧
    ∀ Y ∈ span ℂ (𝔭 : Set (End ℂ V)), ∃ c : ℂ, ∀ v ∈ eigenspace H μ, ‖v‖ = 1 → ⟪v, Y v⟫_ℂ = c := by
  obtain ⟨t, rfl⟩ := IsNoetherian.noetherian 𝔭
  let q (Y : End ℂ V) (v : V) := (⟪v, Y v⟫_ℂ).re
  have cq (Y) : Continuous (q Y) := Complex.continuous_re.comp (continuous_id.inner Y.continuous_of_finiteDimensional)
  obtain ⟨u, unit, max⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn (f := fun v => ∑ Y ∈ t, q Y v ^ 2)
    (NormedSpace.sphere_nonempty.2 zero_le_one) (by fun_prop)
  rw [mem_sphere_zero_iff_norm] at unit
  let H := ∑ Y ∈ t, q Y u • Y
  have mem : H ∈ span ℝ (t : Set (End ℂ V)) := sum_smul_mem _ _ fun _ h => subset_span h
  have e (v) : q H v = ∑ Y ∈ t, q Y u * q Y v := by simp [q, H, inner_sum, ← Complex.coe_smul, inner_smul_right]
  have key {v} (n : ‖v‖ = 1) : 2 * q H v + ∑ Y ∈ t, (q Y v - q Y u) ^ 2 ≤ 2 * q H u := by
    have : ∑ Y ∈ t, q Y v ^ 2 ≤ ∑ Y ∈ t, q Y u ^ 2 := max (by simpa)
    simp only [e, ← sq, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, mul_comm (q _ v)]
    linarith
  have pos (v) : 0 ≤ ∑ Y ∈ t, (q Y v - q Y u) ^ 2 := by positivity
  have eig {v a} (n : ‖v‖ = 1) (h : v ∈ eigenspace H a) : q H v = a.re := by simp [q, mem_eigenspace_iff.1 h, inner_smul_right, n]
  refine ⟨H, mem, q H u, ?_, fun a h => ?_, fun Y h => ?_⟩
  · have h := (sym H mem).toSelfAdjoint.2.hasEigenvector_of_isMaxOn (x₀ := u) (by rintro rfl; simp at unit) fun v n => by
      have : q H v ≤ q H u := by linarith [key (v := v) (by simpa [unit] using n), pos v]
      simpa only [ContinuousLinearMap.reApplyInnerSelf, inner_re_symm _ v, inner_re_symm _ u, mem_ofPred_eq] using! this
    have k := hasEigenvalue_of_hasEigenvector h
    rw [eig unit h.1]; exact k
  · obtain ⟨v, m, n⟩ := h.exists_hasEigenvector
    have n := norm_smul_inv_norm (𝕜 := ℂ) n
    linarith [eig n (smul_mem _ _ m), key n, pos ((RCLike.ofReal ‖v‖ : ℂ)⁻¹ • v)]
  rw [span_span_of_tower] at h
  obtain ⟨a, -, rfl⟩ := mem_span_finset.1 h
  refine ⟨∑ Y ∈ t, a Y * q Y u, fun v m n => ?_⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 <| (pos v).antisymm' <| by
    linarith [key n, (eig n m).trans (Complex.ofReal_re _)]
  rw [LinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun Y y => ?_
  rw [LinearMap.smul_apply, inner_smul_right, ← sub_eq_zero.1 (sq_eq_zero_iff.1 (this Y y))]
  exact congrArg _ ((sym Y (subset_span y)).coe_re_inner_self_apply v).symm

omit sym [FiniteDimensional ℂ V] [Nontrivial V] in
theorem eq_smul_of_inner {E : Submodule ℂ V} {Y : End ℂ V} {c : ℂ} (st : ∀ v ∈ E, Y v ∈ E) (e : ∀ v ∈ E, ‖v‖ = 1 → ⟪v, Y v⟫_ℂ = c) {v} (m : v ∈ E) :
    Y v = c • v := by
  let T := (Y - c • 1).restrict (p := E) (q := E) fun w h => sub_mem (st w h) (smul_mem _ c h)
  suffices T = 0 from sub_eq_zero.1 congr(($this ⟨v, m⟩).1)
  refine (inner_map_self_eq_zero T).1 fun w => inner_eq_zero_symm.1 ?_
  obtain rfl | n := eq_or_ne w 0
  · simp
  have unit {w} (n : ‖w‖ = 1) : ⟪w, T w⟫_ℂ = 0 := by
    change ⟪w.1, Y w - c • w.1⟫_ℂ = 0
    simp [inner_sub_right, inner_smul_right, e w w.2 n, show ‖w.1‖ = 1 from n]
  have := unit (norm_smul_inv_norm (𝕜 := ℂ) n)
  rw [map_smul, inner_smul_left, inner_smul_right] at this
  simpa [n] using this

omit sym [Nontrivial V] in
theorem exists_lower {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieRingModule L V] [LieModule ℂ L V] {X : L} {H : End ℂ V}
    {μ : ℝ} {v} (e : LieModule.toEnd ℂ L V X = H) (s : LinearMap.IsSymmetric H) (le : ∀ a, HasEigenvalue H a → a.re ≤ μ)
    (const : ∀ Y : L, ∃ c : ℂ, ∀ v ∈ eigenspace H μ, ‖v‖ = 1 → ⟪v, ⁅Y, v⁆⟫_ℂ = c) (m : v ∈ eigenspace H μ) :
    ∃ W ≤ (ℂ ∙ v) ⊔ ⨆ (a : ℂ) (_ : a.re < μ), eigenspace H a, v ∈ W ∧ ∀ Y : L, ∀ w ∈ W, ⁅Y, w⁆ ∈ W := by
  set W := ⨆ (a : ℂ) (_ : a.re < μ), eigenspace H a
  have low {a : ℂ} (h : a.re < μ) : eigenspace H a ≤ (ℂ ∙ v) ⊔ W := le_sup_of_le_right (le_iSup₂_of_le a h le_rfl)
  refine exists_stable (mem_sup_left (mem_span_singleton_self v)) ?_
  rw [eq_top_iff, ← iSup_maxGenEigenspace_eq_top (LieModule.toEnd ℂ L L X)]
  refine iSup_le fun a Y y => subset_span ?_
  have shift {w c} (h : w ∈ eigenspace H c) : ⁅Y, w⁆ ∈ eigenspace H (a + c) := by
    rw [← s.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, ← e] at h ⊢
    exact LieModule.lie_mem_maxGenEigenspace_toEnd y h
  obtain rfl | n := eq_or_ne a 0
  · obtain ⟨c, e⟩ := const Y
    exact .inl (mem_span_singleton.2 ⟨c, (eq_smul_of_inner (Y := LieModule.toEnd ℂ L V Y) (fun w h => by simpa using shift h) e m).symm⟩)
  obtain neg | pos := lt_or_ge a.re 0
  · refine .inr (sup_le (c := ((ℂ ∙ v) ⊔ W).comap (LieModule.toEnd ℂ L V Y)) ((span_singleton_le_iff_mem _ _).2 (low (by simpa) (shift m))) ?_)
    exact iSup₂_le fun c l w h => low (by simp; linarith) (shift h)
  refine .inl (mem_span_singleton.2 ⟨0, (zero_smul ..).trans (by_contra fun z => n ?_)⟩)
  have h := hasEigenvalue_of_hasEigenvector ⟨shift m, Ne.symm z⟩
  exact Complex.ext (pos.antisymm' (by simpa using le _ h)) (by simpa using Complex.conj_eq_iff_im.1 (s.conj_eigenvalue_eq_self h))

theorem exists_highest (lie : ∀ X ∈ 𝔭, ∀ Y ∈ 𝔭, Complex.I • (X * Y - Y * X) ∈ 𝔭) : ∃ H ∈ 𝔭, ∃ μ : ℝ, HasEigenvalue H μ ∧
    ∀ v ∈ eigenspace H μ, ∀ v' ∈ eigenspace H μ, ⟪v', v⟫_ℂ = 0 → ∀ b ∈ Algebra.adjoin ℂ (𝔭 : Set (End ℂ V)), ⟪v', b v⟫_ℂ = 0 := by
  obtain ⟨H, mem, μ, has, le, const⟩ := exists_exposed sym
  refine ⟨H, mem, μ, has, fun v m v' m' orth b hb => ?_⟩
  have s := sym H mem
  obtain ⟨L, eq⟩ := exists_complex (𝔭 : Set (End ℂ V)) (by simpa only [Ring.lie_def, SetLike.mem_coe] using lie)
  have low := exists_lower (L := L) (V := V) (X := ⟨H, eq.2 (subset_span mem)⟩) (H := H) rfl s le (fun Y => const Y.1 (eq.1 Y.2)) m
  obtain ⟨W', sub, k, st⟩ := low
  have : ∀ w ∈ W', b w ∈ W' := by
    induction hb using Algebra.adjoin_induction with
    | mem Y y => exact st ⟨Y, eq.2 (subset_span y)⟩
    | algebraMap c => intro w h; rw [algebraMap_end_apply]; exact W'.smul_mem c h
    | add _ _ _ _ a b => intro w h; rw [LinearMap.add_apply]; exact add_mem (a w h) (b w h)
    | mul _ _ _ _ a b => intro w h; rw [End.mul_apply]; exact a _ (b w h)
  refine (mem_orthogonal_singleton_iff_inner_right (𝕜 := ℂ)).1 ((sub.trans (sup_le ?_ (iSup₂_le fun a l w h => ?_))) (this v k))
  · exact (span_singleton_le_iff_mem _ _).2 (mem_orthogonal_singleton_iff_inner_right.2 orth)
  have := s v' w
  rw [mem_eigenspace_iff.1 m', mem_eigenspace_iff.1 h, inner_smul_left, inner_smul_right] at this
  exact mem_orthogonal_singleton_iff_inner_right.2 ((mul_eq_mul_right_iff.1 this).resolve_left (by rintro rfl; simp at l))

end GaussianFoundations.SlidingFunctions.Packets
