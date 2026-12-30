import Gln.Results.Clauses.GaloisRepresentations.Artin.Steps
import Gln.Results.Clauses.LFunctions.RankinSelberg.ArchimedeanParameters

set_option autoImplicit false

open Matrix Module
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Artin
open CharactersWithLocalConditions (Fld Gal)

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem trace_pow_of_nilpotent (g : End ℂ V) (μ : ℂ) (h : IsNilpotent (g - algebraMap ℂ _ μ)) (k : ℕ) :
    LinearMap.trace ℂ V (g ^ k) = (finrank ℂ V : ℂ) * μ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent μ (Commute.self_pow g k).symm h
    rw [pow_succ g, End.mul_eq_comp, this, ih]
    ring

theorem trace_pow_eq (f : End ℂ V) (m : ℕ) : LinearMap.trace ℂ V (f ^ m) = (f.charpoly.roots.map (· ^ m)).sum := by
  have int : DirectSum.IsInternal f.maxGenEigenspace :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top f.independent_maxGenEigenspace f.iSup_maxGenEigenspace_eq_top
  have fin : {μ | f.maxGenEigenspace μ ≠ ⊥}.Finite := WellFoundedGT.finite_ne_bot_of_iSupIndep f.independent_maxGenEigenspace
  have maps (μ : ℂ) : Set.MapsTo (f ^ m) (f.maxGenEigenspace μ) (f.maxGenEigenspace μ) :=
    End.mapsTo_maxGenEigenspace_of_comm (Commute.self_pow f m) μ
  have dim (μ : ℂ) : finrank ℂ (f.maxGenEigenspace μ) = f.charpoly.roots.count μ := by
    rw [Polynomial.count_roots, LinearMap.finrank_maxGenEigenspace_eq]
  rw [LinearMap.trace_eq_sum_trace_restrict' int fin maps, Finset.sum_multiset_map_count]
  refine Finset.sum_congr (Finset.ext fun μ => ?_) fun μ _ => ?_
  · rw [Set.Finite.mem_toFinset, Multiset.mem_toFinset, ← Multiset.count_ne_zero, ← dim]
    exact not_congr Submodule.finrank_eq_zero.symm
  · have one : ∀ x ∈ f.maxGenEigenspace μ, f x ∈ f.maxGenEigenspace μ := fun x hx =>
      End.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ hx
    have nil : IsNilpotent ((f.restrict one : End ℂ (f.maxGenEigenspace μ)) - algebraMap ℂ (End ℂ (f.maxGenEigenspace μ)) μ) := by
      convert f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ using 1
      exact LinearMap.ext fun x => Subtype.ext rfl
    have := trace_pow_of_nilpotent _ μ nil m
    rw [End.pow_restrict] at this
    rw [nsmul_eq_mul, ← dim]
    exact this

theorem root_pow {g : End ℂ V} {M : ℕ} (h : g ^ M = 1) : ∀ α ∈ g.charpoly.roots, α ^ M = 1 := fun α hα => by
  obtain ⟨v, hv⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly g α).2 (Polynomial.isRoot_of_mem_roots hα)).exists_hasEigenvector
  have e := hv.pow_apply M
  rw [h, End.one_apply] at e
  exact smul_left_injective ℂ hv.2 (e.symm.trans (one_smul ℂ v).symm)

theorem card_roots (g : End ℂ V) : g.charpoly.roots.card = finrank ℂ V := by
  rw [IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree]

theorem prod_scale {c : ℂ} (hc : c ≠ 0) (b : Multiset ℂ) : c ^ b.card * (b.map (c⁻¹ - ·)).prod = (b.map fun α => 1 - α * c).prod := by
  induction b using Multiset.induction_on with
  | empty => simp
  | cons a b ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, Multiset.card_cons, ← ih, pow_succ]
    linear_combination (c ^ b.card * (b.map (c⁻¹ - ·)).prod) * mul_inv_cancel₀ hc

theorem det_one_sub (g : End ℂ V) (c : ℂ) : LinearMap.det (1 - c • g : End ℂ V) = (g.charpoly.roots.map fun α => 1 - α * c).prod := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have e : (1 - c • g : End ℂ V) = c • (algebraMap ℂ (End ℂ V) c⁻¹ - g) := by
    rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [e, LinearMap.det_smul, ← LinearMap.eval_charpoly, (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic g.charpoly_monic, ← card_roots g,
    prod_scale hc]
end

theorem roots_unique (n : ℕ) (F : LocalLanglandsTheory.Mat n) (a : Multiset ℂ) (h : ∀ m : ℕ, (F ^ m).trace = (a.map (· ^ m)).sum) : a = F.charpoly.roots :=
  Arch.multiset_eq_of_sum_characters_eq (fun z : ℂ => powersHom ℂ z) (powersHom ℂ).injective _ _ fun m => by
    have := trace_pow_eq (Matrix.toLin' F) m.toAdd
    rw [← toLin'_pow, trace_toLin'_eq, charpoly_toLin', h] at this
    exact this

theorem toLin_pow_one {n M : ℕ} {F : LocalLanglandsTheory.Mat n} (h : F ^ M = 1) : (Matrix.toLin' F : End ℂ (Fin n → ℂ)) ^ M = 1 := by
  rw [← toLin'_pow, h, toLin'_one]
  rfl

theorem roots_pow {n M : ℕ} {F : LocalLanglandsTheory.Mat n} (h : F ^ M = 1) : ∀ α ∈ F.charpoly.roots, α ^ M = 1 := by
  rw [← charpoly_toLin']
  exact root_pow (toLin_pow_one h)

theorem roots_on {n M : ℕ} {F : LocalLanglandsTheory.Mat n} (h : F ^ M = 1) (U : Submodule ℂ (Fin n → ℂ)) (keeps : ∀ y ∈ U, F.mulVecLin y ∈ U) :
    ∃ b : Multiset ℂ, b.card = finrank ℂ U ∧ (∀ α ∈ b, α ^ M = 1) ∧ ∀ c : ℂ, WeilDeligneTheory.detOn (1 - c • F) U = (b.map fun α => 1 - α * c).prod := by
  refine ⟨(F.mulVecLin.restrict keeps).charpoly.roots, card_roots _, root_pow ?_, fun c => ?_⟩
  · rw [End.pow_restrict]
    exact LinearMap.ext fun u => Subtype.ext (DFunLike.congr_fun (toLin_pow_one h) u.1)
  · have val (v : Fin n → ℂ) : (1 - c • F).mulVecLin v = v - c • F.mulVecLin v := by
      rw [mulVecLin_apply, sub_mulVec, one_mulVec, smul_mulVec, mulVecLin_apply]
    have k : ∀ v ∈ U, (1 - c • F).mulVecLin v ∈ U := fun v hv => by
      rw [val]
      exact U.sub_mem hv (U.smul_mem c (keeps v hv))
    rw [← det_one_sub]
    exact (dite_eq_left k).trans (congrArg LinearMap.det (LinearMap.ext fun u => Subtype.ext (val u.1)))

theorem finrank_eigenspace {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ} {u : ℂ} (hu : u * u = 1)
    (hM : M * M = 1) : (finrank ℂ (End.eigenspace M.mulVecLin u) : ℂ) = 2⁻¹ * (r + u * M.trace) := by
  have hf : ∀ x, M *ᵥ (M *ᵥ x) = x := fun x => by rw [mulVec_mulVec, hM, one_mulVec]
  have h : LinearMap.IsProj (End.eigenspace M.mulVecLin u) (Matrix.toLin' ((2 : ℂ)⁻¹ • (1 + u • M))) := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · rw [End.mem_eigenspace_iff]
      simp only [toLin'_apply, mulVecLin_apply, smul_mulVec, add_mulVec, one_mulVec, mulVec_smul, mulVec_add, hf]
      rw [smul_comm u, smul_add u, smul_smul u u, hu, one_smul, add_comm]
    · rw [End.mem_eigenspace_iff, mulVecLin_apply] at hx
      simp only [toLin'_apply, smul_mulVec, add_mulVec, one_mulVec, hx]
      rw [smul_smul u u, hu, one_smul, ← two_smul ℂ x, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [← h.trace, trace_toLin'_eq, trace_smul, trace_add, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul]

theorem signs (b : Multiset ℂ) (h : ∀ α ∈ b, α ^ 2 = 1) : ∃ p q : ℕ, b.card = p + q ∧ b.sum = p - q ∧ b.prod = (-1) ^ q := by
  induction b using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp, by simp⟩
  | cons a b ih =>
    obtain ⟨p, q, h1, h2, h3⟩ := ih fun α m => h α (Multiset.mem_cons_of_mem m)
    rw [Multiset.card_cons, Multiset.sum_cons, Multiset.prod_cons, h1, h2, h3]
    rcases mul_self_eq_one_iff.1 ((pow_two a).symm.trans (h a (Multiset.mem_cons_self a b))) with rfl | rfl
    · exact ⟨p + 1, q, by omega, by push_cast; ring, by ring⟩
    · exact ⟨p, q + 1, by omega, by push_cast; ring, by ring⟩

theorem involution (n : ℕ) (J : LocalLanglandsTheory.Mat n) (h : J * J = 1) :
    finrank ℂ (End.eigenspace J.mulVecLin 1) + finrank ℂ (End.eigenspace J.mulVecLin (-1)) = n ∧
    J.trace = (finrank ℂ (End.eigenspace J.mulVecLin 1) : ℂ) - finrank ℂ (End.eigenspace J.mulVecLin (-1)) ∧
    J.det = (-1) ^ finrank ℂ (End.eigenspace J.mulVecLin (-1)) := by
  obtain ⟨p, q, h1, h2, h3⟩ := signs _ (roots_pow ((pow_two J).trans h))
  rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin] at h1
  rw [← trace_eq_sum_roots_charpoly] at h2
  rw [← det_eq_prod_roots_charpoly] at h3
  have e : (n : ℂ) = p + q := by exact_mod_cast h1
  have a : finrank ℂ (End.eigenspace J.mulVecLin 1) = p := by
    apply Nat.cast_injective (R := ℂ)
    rw [finrank_eigenspace (one_mul 1) h, h2, e]
    ring
  have b : finrank ℂ (End.eigenspace J.mulVecLin (-1)) = q := by
    apply Nat.cast_injective (R := ℂ)
    rw [finrank_eigenspace (by ring) h, h2, e]
    ring
  rw [a, b]
  exact ⟨h1.symm, h2, h3⟩

theorem exponent (k : Fld) (n : ℕ) (r : Gal k →* LocalLanglandsTheory.Mat n) (h : LocalLanglandsTheory.IsArtin r) : ∃ M : ℕ, 0 < M ∧ ∀ g, r g ^ M = 1 := by
  obtain ⟨-, N, fin, triv⟩ := h
  have : IsGalois ℚ CharactersWithLocalConditions.Qb := inferInstance
  have : Finite (CharactersWithLocalConditions.G ⧸ Gal N) := Subgroup.quotient_finite_of_isOpen _ N.fixingSubgroup_isOpen
  have : (Gal N).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨(Gal N).normalCore.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun g => ?_⟩
  rw [← map_pow]
  exact triv _ ((Gal N).normalCore_le ((Gal N).normalCore.pow_index_mem g.1))

theorem s_roots : St_roots :=
  ⟨fun n F => ⟨roots_unique n F, fun _ _ h => ⟨roots_pow h, roots_on h⟩⟩, involution, exponent⟩

end MainClauses.ArithmeticGeometry.Artin
