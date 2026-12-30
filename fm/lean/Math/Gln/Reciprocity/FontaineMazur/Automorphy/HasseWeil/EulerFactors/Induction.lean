import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.EulerFactors.Mackey
import Gln.Reciprocity.FontaineMazur.Character.Reduction.Trace
import Gln.Reciprocity.FontaineMazur.Character.Trace.Operations

open Matrix Filter Topology

namespace FontaineMazurTheory.Automorphy.Sharp

open Character Character.Euler Character.Linear Traces.Galois

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ r : ℕ} [Fact ℓ.Prime]

theorem index_range : (inclusion Ω F).range.index = Module.finrank ℚ F := by
  let f := IsScalarTower.toAlgHom ℚ F Ω
  rw [show (inclusion Ω F).range = f.fieldRange.fixingSubgroup from Subgroup.ext fun g => mem_range_inclusion_iff.trans
    ⟨fun h ⟨_, x, rfl⟩ => h x, fun h x => h ⟨_, x, rfl⟩⟩, ← IntermediateField.finrank_eq_fixingSubgroup_index]
  exact (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq.symm

theorem exists_induction {ρ : Gal(Ω/F) →* GL (Fin r) (PadicAlgCl ℓ)} (cont : Continuous ρ) :
    ∃ (R : Gal(Ω/ℚ) →* GL (Fin (Module.finrank ℚ F * r)) (PadicAlgCl ℓ)) (Φ : _), Continuous R ∧ IsInduction (inclusion Ω F) ρ R Φ ∧
      ind (inclusion Ω F).range (extendedTrace ρ) = fun g => (R g).val.trace := by
  have : (inclusion Ω F).range.FiniteIndex := ⟨index_range.trans_ne Module.finrank_pos.ne'⟩
  obtain ⟨d, x, hx⟩ := exists_isTransversal (le_top (a := (inclusion Ω F).range))
  rw [show Module.finrank ℚ F = d by simpa [index_range] using hx.card.symm]
  let E := Linear.extend (rangeRep ρ)
  have value (a) : E (inclusion Ω F a) = (ρ a).val := (extend_of_mem _ _).trans (rangeRep_apply ρ a)
  have extended : Continuous E := continuous_iff_continuousAt.2 fun g => by
    by_cases mem : g ∈ (inclusion Ω F).range
    · obtain ⟨a, rfl⟩ := mem
      exact (isOpenEmbedding_inclusion Ω F).continuousAt_iff.1 ((Units.continuous_val.comp cont).congr fun a => (value a).symm).continuousAt
    · exact continuousAt_const.congr (mem_of_superset (((inclusion Ω F).range.isClosed_of_isOpen
        (isOpenEmbedding_inclusion Ω F).isOpen_range).compl_mem_nhds mem) fun _ h => (extend_of_notMem _ h).symm)
  have e : Fin d × Fin r ≃ Fin (d * r) := finProdFinEquiv
  obtain ⟨R, entry⟩ : ∃ R : Gal(Ω/ℚ) →* GL (Fin (d * r)) (PadicAlgCl ℓ), ∀ g a b, (R g).val (e a) (e b) = E ((x a.1)⁻¹ * g * x b.1) a.2 b.2 :=
    ⟨((reindexAlgEquiv (PadicAlgCl ℓ) _ e).toMonoidHom.comp ((inducedMatrix (rangeRep ρ) hx).comp Subgroup.topEquiv.symm.toMonoidHom)).toHomUnits,
      fun g a b => congrArg₂ (inducedMatrix (rangeRep ρ) hx ⟨g, trivial⟩) (e.symm_apply_apply a) (e.symm_apply_apply b)⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin (d * r) → PadicAlgCl ℓ) →ₗ[PadicAlgCl ℓ] Gal(Ω/ℚ) → Fin r → PadicAlgCl ℓ,
      ∀ u y, Φ u y = ∑ c, E (y * x c) *ᵥ fun b => u (e (c, b)) :=
    ⟨.pi fun y => ∑ c, (E (y * x c)).mulVecLin ∘ₗ .funLeft _ _ fun b => e (c, b), fun u y => LinearMap.sum_apply _ _ u⟩
  have block (u g c b) : ((R g).val *ᵥ u) (e (c, b)) = Φ u ((x c)⁻¹ * g) b := by
    simp only [hΦ, Finset.sum_apply, mulVec, dotProduct, ← e.sum_comp, entry, Fintype.sum_prod_type]
  have left (u a y) : Φ u (inclusion Ω F a * y) = (ρ a).val *ᵥ Φ u y := by
    simp only [hΦ, mulVec_sum, mulVec_mulVec, ← value, mul_assoc, E, extend_mul (rangeRep ρ) (.inl ⟨a, rfl⟩)]
  have sum {f : Gal(Ω/ℚ) → Fin r → PadicAlgCl ℓ} (hf : ∀ a y, f (inclusion Ω F a * y) = (ρ a).val *ᵥ f y) (y g) :
      ∑ c, E (y * x c) *ᵥ f ((x c)⁻¹ * g) = f (y * g) := by
    obtain ⟨c, ⟨a, ha⟩, unique⟩ : ∃! c, y * x c ∈ (inclusion Ω F).range := by
      simpa only [← _root_.mul_inv_rev, inv_mem_iff] using hx.existsUnique y⁻¹ trivial
    rw [Fintype.sum_eq_single c fun c' ne => by rw [show E _ = 0 from extend_of_notMem _ (mt (unique c') ne), zero_mulVec],
      ← ha, value, ← hf, ha, mul_assoc, mul_inv_cancel_left]
  refine ⟨R, Φ, Continuous.of_coeHom_comp (continuous_matrix (e.surjective.forall₂.2 fun a b => ?_)),
    ⟨fun u u' h => funext (e.surjective.forall.2 fun ⟨c, b⟩ => ?_), left, fun u g y => ?_,
      fun f hf => ⟨fun t => f (x (e.symm t).1)⁻¹ (e.symm t).2, funext fun y => ?_⟩⟩, funext fun g => ?_⟩
  · exact ((extended.comp (by fun_prop)).matrix_elem _ _).congr fun g => (entry g a b).symm
  · simpa using ((block u 1 c b).trans (congrFun₂ h _ b)).trans (block u' 1 c b).symm
  · rw [hΦ]; simp only [block]; exact sum (left u) y g
  · simpa only [hΦ, e.symm_apply_apply, mul_one] using sum hf y 1
  · rw [hx.ind_eq (isTrace_extendedTrace ρ).conj, eq_trace_extend (rangeRep ρ) (extendedTrace_of_notMem ρ) (extendedTrace_eq ρ)]
    simp only [Matrix.trace, diag_apply, ← e.sum_comp, entry, Fintype.sum_prod_type, E]

end FontaineMazurTheory.Automorphy.Sharp
