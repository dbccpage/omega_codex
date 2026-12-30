import Gln.GaussianModel.RankTwo.Automorphic.EigenformExistence.HeckeEigenform
import Gln.GaussianModel.RankTwo.Automorphic.EigenformExistence.Averaging
import Gln.GaussianModel.RankTwo.Automorphic.EigenformExistence.CongruenceCharacter

noncomputable section
namespace Automorphic.Existence
open NumberField MeasureTheory Topology GaussianFoundations.Ideles RankTwoForms.Statement ComplexConjugate Vectors
open Matrix.GeneralLinearGroup (map upperRightHom continuous_upperRightHom)
variable {F : Type} [Field F] [NumberField F] {v : Place F}

theorem exists_cusp (odd : 2 ∉ v.asIdeal) : ∃ φ, IsCusp (v.asIdeal ^ 2) φ ∧ φ 1 ≠ 0 := by
  obtain ⟨χ, c, mul, one, unipotent⟩ := exists_character odd
  have := isCompact_iff_compactSpace.1 (isCompact_congruence v.asIdeal)
  have := (rational F).isClosed_topologicalClosure
  have sq : absAt v (v.asIdeal ^ 2) = _ := sq v.asIdeal ▸ absAt_mul v.ne_bot v.ne_bot
  obtain ⟨φ, ne, inv, right⟩ := exists_equivariant (rational F).topologicalClosure (congruence v.asIdeal) (χ := fun k => χ (map (ev v) k))
    (c.comp (.units_map _ (continuous_id.matrix_map (continuous_ev v))))
    (fun k a l b => by rw [map_mul, mul _ ((mem_congruence.1 a).2 v) _ ((mem_congruence.1 b).2 v)])
    fun k a m => one _ fun i j n => by simp [entry_eq_zero m (mem_congruence.1 a).1 n, mul_self_nonneg]
  have left (γ : GL (Fin 2) F) := inv (rationalToAdelicGL2 γ) (subset_closure ⟨1, γ, by simp⟩)
  refine ⟨φ, ⟨left, fun z => inv _ (subset_closure ⟨z, 1, by simp⟩), fun g => ?_, fun g k m => ?_⟩, ne⟩
  · obtain ⟨s, k, m, e, n⟩ := unipotent (map (ev v) g)
    have e : upperRightHom (adeleAt v s) * g = g * localGL v k := by rw [← localGL_upper]; apply GA.ext_at v <;> simp +contextual only [map_mul, arch_localGL, ev_localGL, ev_localGL_ne, e] <;> simp +contextual
    refine eq_zero_of_mul_eq_self_left (mt Circle.coe_eq_one.1 n) ?_
    conv_lhs => rw [constTerm, ← (periodic_of_left left g).integral_add (adeleAt v s), ← integral_const_mul]
    refine congrArg _ (funext fun x => ?_)
    rw [AddChar.map_add_eq_mul, mul_assoc, e, ← right _ (localGL_mem m) (upperRightHom x * g), ev_localGL, mul_assoc]
  · rw [mem_congruence] at m
    rw [← right k (mem_congruence.2 ⟨m.1, fun w => localLevel_mono ?_ (m.2 w)⟩) g, one _ fun i j n => ?_, Circle.coe_one, one_mul]
    · simpa [n, sq] using (mem_localLevel.1 (m.2 v)).1 i j
    · rw [pow_two, absAt_mul v.ne_bot v.ne_bot]; exact mul_le_of_le_one_left (absAt_pos ..).le (absAt_le_one ..)

theorem exists_eigenform (odd : 2 ∉ v.asIdeal) : ∃ f : Eigenform F, f.level = v.asIdeal ^ 2 ∧ f.ω = 1 :=
  have ⟨_, e, n⟩ := exists_cusp odd
  e.exists_eigenform (pow_ne_zero _ v.ne_bot) n

variable (F) in
theorem nonempty_eigenform : Nonempty (Eigenform F) := by
  have := PrincipalIdealRing.isMaximal_of_irreducible Int.prime_three.irreducible
  obtain ⟨P, m, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 F) (.span {(3 : ℤ)}) fun _ => by simp +contextual
  have i (n : ℤ) : (n : 𝓞 F) ∈ P ↔ 3 ∣ n := by rw [← Ideal.mem_span_singleton, ← e]; rfl
  exact (exists_eigenform (v := ⟨P, m.isPrime, by rintro rfl; simpa using i 3⟩) (by simpa using i 2)).nonempty

end Automorphic.Existence
