import Gln.GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.Basic
import Gln.GaussianModel.Ramanujan.Variety.Points.ProjectivityCriteria

namespace RamanujanBound.Formal
open TopologicalSpace Variety Function
variable {k : Type} [Field k] {p : ℕ}

theorem exists_ordinary {B : Type} [CommRing B] [Algebra k B] (𝓑 : ℤ → Submodule k B) [GradedAlgebra 𝓑] {K : ℤ} (pos : 0 < K) (fg : (𝓑 K).FG) :
    ∃ (X : Variety k) (h : X.G) (n : ℕ) (t : Fin n → X.A) (φ : X.A →ₐ[k] B) (w : X.G →+ ℤ), X.Ordinary h t ∧ Injective φ ∧ w h = K ∧
      (∀ g a, a ∈ X.deg g ↔ φ a ∈ 𝓑 (w g)) ∧ 𝓑 K ≤ (X.irr.restrictScalars k).map φ.toLinearMap := by
  obtain ⟨n, τ, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 fg
  have hτ (i) : τ i ∈ 𝓑 K := e.le (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨A, _, _, φ, t, inj, ht, sur⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A) (φ : A →ₐ[k] B) (t : Fin n → A),
      Injective φ ∧ (∀ i, φ (t i) = τ i) ∧ Surjective (MvPolynomial.aeval (R := k) t) :=
    ⟨_, _, _, (MvPolynomial.aeval (R := k) τ).range.val, (MvPolynomial.aeval (R := k) τ).rangeRestrict ∘ MvPolynomial.X, Subtype.val_injective,
      MvPolynomial.aeval_X τ, by rw [← MvPolynomial.aeval_unique]; exact AlgHom.rangeRestrict_surjective _⟩
  let deg (g : ℤ) := (𝓑 (g * K)).comap φ.toLinearMap
  have : SetLike.GradedMonoid deg :=
    { one_mem := by simpa [deg] using SetLike.one_mem_graded 𝓑
      mul_mem _ _ _ _ a b := by simpa [deg, add_mul] using SetLike.mul_mem_graded (A := 𝓑) a b }
  have mem (i) : t i ∈ deg 1 := by simpa [deg, ht] using hτ i
  have int : DirectSum.IsInternal deg := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun g => Submodule.disjoint_def.2 fun a h h' => inj ?_)
      (Submodule.eq_top_iff'.2 (sur.forall.2 fun q => ?_))
    · refine (Submodule.disjoint_def.1 ((DirectSum.Decomposition.isInternal 𝓑).submodule_iSupIndep.comp (mul_left_injective₀ pos.ne') g) (φ a) h
        ?_).trans (map_zero φ).symm
      exact Monotone.le_map_iSup₂ (f := Submodule.comap φ.toLinearMap) (fun _ _ => Submodule.comap_mono) (fun j (_ : j ≠ g) => 𝓑 (j * K)) h'
    · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      exact sum_mem fun α _ => Submodule.mem_iSup_of_mem _ <|
        SetLike.mul_mem_graded (SetLike.algebraMap_mem_graded deg _) (SetLike.prod_pow_mem_graded deg _ _ _ fun i _ => mem i)
  let := int.gradedAlgebra
  refine ⟨⟨ℤ, A, deg, .span (.range t), Submodule.fg_span (Set.finite_range _), Ideal.homogeneous_span _ _ (Set.forall_mem_range.2 fun i => ⟨1, mem i⟩)⟩,
    (1 : ℤ), n, t, φ, AddMonoidHom.mulRight K, ⟨?_, mem, .of_surjective _ sur, rfl⟩, inj, one_mul K, fun _ _ => .rfl, ?_⟩
  · exact Involutive.bijective (f := fun n : ℤ => n • (1 : ℤ)) fun _ => by simp
  · exact e.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ⟨t i, Ideal.subset_span ⟨i, rfl⟩, ht i⟩))

namespace Space
variable {𝔛 : Space k p}

structure Premodel.IsComplete (M : 𝔛.Premodel) (h : M.X.G) : Prop where
  generates (g : M.X.G) : ∃ n : ℤ, n • h = g
  mem {g : M.X.G} {a : M.X.A} : M.ring a ∈ 𝔛.deg ⊤ (M.weight g) → a ∈ M.X.deg g
  onto {f : 𝔛.O ⊤} : f ∈ 𝔛.deg ⊤ (M.weight h) → ∃ a ∈ M.X.irr, M.ring a = f

theorem exists_premodel {K : ℤ} (pos : 0 < K) (fg : (𝔛.deg ⊤ K).FG) (gen : ∀ x, ∃ f ∈ 𝔛.deg ⊤ K, 𝔛.ev (Opens.mem_top x) f ≠ 0) :
    ∃ (M : 𝔛.Premodel) (h : M.X.G), M.weight h = K ∧ M.IsComplete h := by
  obtain ⟨X, h, n, t, φ, w, O, inj, rfl, mem, le⟩ := exists_ordinary (𝔛.deg ⊤) pos fg
  have := O.projective
  have (x : 𝔛.Z) := RingHom.ker_isPrime ((𝔛.ev (Opens.mem_top x)).comp φ)
  have rel (x) : ¬ X.irr ≤ RingHom.ker ((𝔛.ev (Opens.mem_top x)).comp φ) := fun l => by
    obtain ⟨f, hf, n⟩ := gen x
    obtain ⟨a, m, rfl⟩ := le hf
    exact n (l m)
  refine ⟨⟨X, w, O.bijective.2.forall₂.2 (by simp +contextual [pos.ne']), fun {g} H => ?_, ⟨h, pos⟩, φ, inj, (mem _ _).1, fun x => .of _ (rel x),
    fun s _ => mem_core s.mem⟩, h, rfl, O.bijective.2, (mem _ _).2, @le⟩
  obtain ⟨n, rfl⟩ := O.bijective.2 g
  have hn : 0 < n := by simpa [pos] using H
  lift n to ℕ using hn.le
  simpa using O.polarises.nsmul (n := n) (by omega)

end Space
end RamanujanBound.Formal
