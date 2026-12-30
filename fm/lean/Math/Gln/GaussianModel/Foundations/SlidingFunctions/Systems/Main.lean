import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Countable
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Densities
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Levels

namespace GaussianFoundations.SlidingFunctions.Systems
open GaussianFoundations.Motives Filter Set Polynomial
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ r : ℕ} [Fact ℓ.Prime] (ρ : k.fixingSubgroup →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ])

theorem Proof.semisimplify [Densities] (h : IsTrace k.fixingSubgroup (char ρ.toMonoidHom)) :
    ∃ S : System k ℓ, S.r = r ∧ ∀ σ, (S.ρ σ).trace = (ρ σ).trace ∧ (S.ρ σ).charpoly = (ρ σ).charpoly ∧ (ρ σ = 1 → S.ρ σ = 1) := by
  obtain ⟨d, π, t, e⟩ := h.2.exists_tight
  have tr σ : (π σ).trace = (ρ σ).trace := by simpa using congrFun e σ
  refine ⟨t.system (e ▸ h), show d = r by simpa using tr 1, fun σ => ⟨tr σ, ?_, fun o =>
    (mem_kernel_char (isSemisimple_iff.2 t)).1 (e ▸ mem_kernel_of_eq_one (ρ := ρ.toMonoidHom) o)⟩⟩
  change (π σ).charpoly = _
  refine map_injective _ (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective ?_
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic ((π σ).charpoly_monic.map _), (IsAlgClosed.splits _).eq_prod_roots_of_monic ((ρ σ).charpoly_monic.map _)]
  congr 2
  exact Arithmetic.eq_of_power_sums fun j => by rw [← Arithmetic.trace_pow, ← Arithmetic.trace_pow, ← map_pow, ← map_pow, tr]

theorem Proof.of_finite [Densities] (h : (range ρ).Finite) (i : ∀ σ, ∃ a : ℤ, (ρ σ).trace = a) :
    IsSemisimple ρ ∧ (∀ᶠ 𝔭 in cofinite, ∀ σ, InInertiaAt 𝔭 σ → ρ σ = 1) ∧ SmallTraces ρ 0 := by
  let N := ρ.toMonoidHom.ker.map (Subgroup.subtype _)
  have one σ (m : σ.1 ∈ N) : ρ σ = 1 := (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _)).1 m
  have o : IsOpen (N : Set GalQ) := k.fixingSubgroup_isOpen.isOpenMap_subtype_val _ <| by
    convert (h.sdiff (t := {1})).isClosed.isOpen_compl.preimage (map_continuous ρ)
    ext σ; simp only [mem_preimage, mem_compl_iff, Set.mem_sdiff, mem_range_self, true_and, not_not]; rfl
  have := finiteIndex_of_isOpen o
  choose a e using forall_mem_range (f := ρ) (p := fun A : Matrix (Fin r) (Fin r) ℚ_[ℓ] => ∃ a : ℤ, A.trace = a) |>.2 i
  have := h.to_subtype
  obtain ⟨C, b⟩ := Finite.exists_le fun A : range ρ => |(a A A.2 : ℝ)|
  refine ⟨semisimple_of_restrict (H := N) (ρ := ρ.toMonoidHom) (Subgroup.map_subtype_le _) fun V _ => V.exists_isCompl.imp fun W c => ⟨fun g x m => ?_, c⟩,
    (tendsto_primeOf.eventually (inertia_le_of_isOpen o)).mono fun 𝔭 l σ i => one _ (l (residue 𝔭).1 (ideals.inInertiaAt_inInertia i).mem),
    C, Densities.densityOne_iff.2 (.of_forall fun _ _ _ σ _ => ⟨_, e _ ⟨σ, rfl⟩, by simpa using b ⟨_, σ, rfl⟩⟩)⟩
  rwa [show ρ.toMonoidHom.comp _ g = 1 from one _ g.2, Matrix.one_mulVec]

theorem calculus {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) : Calculus :=
  have := densities T
  { semisimplify ρ u s := Proof.semisimplify ρ (isTrace_char ρ u s), of_finite ρ := Proof.of_finite ρ, countable _ _ := Proof.countable }

end GaussianFoundations.SlidingFunctions.Systems
