import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.CompactUnitaryGroups

set_option autoImplicit false

open Matrix
open GeneralLinearForms.MainStatements₂ (ComplexUnitaryGroup₂)

namespace MainClauses.ArithmeticGeometry.Joint.FrobeniusConjugacy₂

variable {Γ m : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [Fintype m] [DecidableEq m]

theorem isConj_of_characters (j : Γ →* Matrix m m ℂ) (hj : Continuous j) (inj : Function.Injective j) {a b : Γ}
    (h : ∀ (d : ℕ) (r : Γ →ₜ* ComplexUnitaryGroup₂ d), (r a).val.trace = (r b).val.trace) : IsConj a b := by
  let _ := borel Γ
  have : BorelSpace Γ := ⟨rfl⟩
  obtain ⟨μ, _, _⟩ := Law.Indep.exists_haar Γ
  have hM : SatoTateMaximalCompact.WeylCriterionMean.IsMean fun (f : Γ → ℂ) (_ : ℂ) => f a = f b := ⟨fun _ => rfl, fun p q => congrArg₂ (· + ·) p q, fun c p => congrArg (c * ·) p, fun {f _} p =>
    eq_of_forall_dist_le fun ε e => by
      obtain ⟨g, -, q, -, s⟩ := p (ε / 2) (half_pos e)
      have := dist_triangle_right (f a) (f b) (g a)
      have u := s a
      have w := s b
      rw [← q, ← dist_eq_norm] at w
      rw [← dist_eq_norm] at u
      linarith⟩
  let J : Γ → m → m → ℂ := fun x u v => j x u v
  have hJ : Continuous J := continuous_pi fun u => continuous_pi fun v => hj.matrix_elem u v
  let F : Γ → Γ → ℝ := fun x g => dist (J (g * x * g⁻¹)) (J b)
  have hF : Continuous fun p : Γ × Γ => F p.1 p.2 := (hJ.comp (by fun_prop)).dist continuous_const
  have e := weyl μ hM j hj inj (fun _ _ _ _ _ r _ _ i _ => h _ (r i)) (fun x => (sInf (F x '' Set.univ) : ℝ))
    (Complex.continuous_ofReal.comp (isCompact_univ.continuous_sInf hF)) fun g k => by
      have : F (g * k * g⁻¹) = F k ∘ (· * g) := funext fun y => by simp only [F, Function.comp, _root_.mul_inv_rev, mul_assoc]
      simp only [this, Set.image_univ, (mul_right_surjective g).range_comp]
  obtain ⟨g, -, hg⟩ := isCompact_univ.exists_sInf_image_eq Set.univ_nonempty (f := F a) (hF.comp (Continuous.prodMk_right a)).continuousOn
  have le : sInf (F b '' Set.univ) ≤ 0 := csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact dist_nonneg⟩ ⟨1, trivial, by simp [F]⟩
  rw [← Complex.ofReal_injective e, hg] at le
  have eq : J (g * a * g⁻¹) = J b := dist_le_zero.1 le
  exact isConj_iff.2 ⟨g, inj eq⟩

theorem isConj_closure {J : Type} [Fintype J] {n : J → ℕ} (S : Subgroup (∀ i, ComplexUnitaryGroup₂ (n i))) {a b : S.topologicalClosure}
    (h : ∀ (d : ℕ) (r : S.topologicalClosure →ₜ* ComplexUnitaryGroup₂ d), (r a).val.trace = (r b).val.trace) : IsConj a b := by
  classical
  have := compact_unitary
  have : CompactSpace S.topologicalClosure := isCompact_iff_compactSpace.1 S.isClosed_topologicalClosure.isCompact
  obtain ⟨j, hj, inj, -⟩ := exists_diagonal n
  exact isConj_of_characters (j.comp (Subgroup.subtype _)) (hj.comp continuous_subtype_val) (inj.comp Subtype.val_injective) h

end MainClauses.ArithmeticGeometry.Joint.FrobeniusConjugacy₂
