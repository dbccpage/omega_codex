import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Eigenforms.Adelic
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.PadicCompletion

noncomputable section

namespace SteinbergRankThree

open NumberField GaussianFoundations.Ideles TensorProduct

section
variable {E D : Type} [Field E] [NumberField E] [IsTotallyReal E] [IsGalois ℚ E] [DivisionRing D] [Algebra E D] [Algebra.IsCentral E D] {v : Place E}

theorem exists_datum (d : Module.finrank E D = 9) (r : Statement.IsRational v) (ι : Statement.Splitting v D) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (e : E →+* ℚ_[ℓ]) (m : D →+* M3 ℚ_[ℓ]),
      (∀ a, ‖e a‖ = ‖algebraMap E (v.adicCompletion E) a‖) ∧ ∀ a, m (algebraMap E D a) = algebraMap ℚ_[ℓ] _ (e a) := by
  have := Fact.mk r.1
  obtain ⟨ψ, iso⟩ := Places.exists_padicEquiv (v := v) rfl <| by
    have k := norm_le_pow_iff v (pnorm v)
    obtain ⟨n, e⟩ := exists_norm_eq_zpow (Nat.cast_ne_zero (R := v.adicCompletion E).2 r.1.ne_zero)
    simp only [map_natCast, e, ← zpow_natCast, inv_zpow', zpow_le_zpow_iff_right₀ (one_lt_pnorm' v)] at k
    have a := (k 1).2 (by simpa using Ideal.absNorm_mem _)
    have b := mt (k 2).1 r.2
    rw [e, show n = -1 by omega, zpow_neg_one]
  let q : Statement.Adeles E D →+* v.adicCompletion E ⊗[E] D :=
    (Algebra.TensorProduct.map (⟨ev v, ev_algebraMap v⟩ : Adele E →ₐ[E] _) (.id E D)).toRingHom
  have s x : q (ι.emb (Matrix.scalar _ x)) = algebraMap _ _ x := by rw [ι.scalar]; exact congrArg (· ⊗ₜ[E] (1 : D)) (ev_adeleAt x)
  let a : M3 (v.adicCompletion E) →ₐ[v.adicCompletion E] v.adicCompletion E ⊗[E] D :=
    { q.toNonUnitalRingHom.comp ι.emb with map_one' := s 1, commutes' := s }
  have n : Module.finrank (v.adicCompletion E) (v.adicCompletion E ⊗[E] D) = 9 := Module.finrank_baseChange.trans d
  have := Module.finite_of_finrank_eq_succ n
  have := Module.nontrivial_of_finrank_eq_succ n
  have i := a.toRingHom.injective
  let b := AlgEquiv.ofBijective a ⟨i, (a.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [n]; simp [Module.finrank_matrix])).1 i⟩
  let m := (b.symm.toAlgHom.restrictScalars E).comp Algebra.TensorProduct.includeRight
  refine ⟨_, _, ψ.symm.toRingHom.comp (algebraMap E _), ψ.symm.toRingHom.mapMatrix.comp m.toRingHom, fun x => (iso _).symm.trans (by simp), fun x => ?_⟩
  exact (congrArg ψ.symm.toRingHom.mapMatrix (m.commutes x)).trans (Matrix.diagonal_map (map_zero _))

end

theorem Statement.Eigenform.exists_form [Datum] (f : Eigenform E D) (h : f.Steinberg lam) :
    ∃ (F : SteinbergForm) (t : ℝ), ∀ v i, f.α v i = (pnorm v : ℂ) ^ (t * Complex.I) * F.α v i := Forms.product.exists_form f h

end SteinbergRankThree
