import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.Uniqueness

set_option autoImplicit false

noncomputable section

open NumberField
open GeneralLinearForms.MainStatements₂ (Langlands)
open GeneralLinearForms.MainStatements₂.Shape (Splitting)
open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (into gal IsModel)
open GeneralLinearForms.Unique (pre Types Hilbert)
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param

namespace CompactLanglandsGroup

theorem imaginary {D : Datum} (D' : Datum) {Q : Subgroup GQ} (h : IsImaginary D Q) : IsImaginary D' Q := by
  refine ⟨h.1, h.2.1, fun m => h.2.2 ?_⟩
  obtain ⟨σ, e⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) D.e D'.e (Subsingleton.elim _ _)
  have a (x : Qb) : D.e (σ⁻¹ x) = D'.e x := RingHom.congr_fun e x
  have c : σ⁻¹ * D'.gal D'.j = D.gal D.j * σ⁻¹ := AlgEquiv.ext fun x => D.e.injective (by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, D.j_gal, a, a, D'.j_gal])
  have u := Subgroup.mul_mem_iff_of_index_two h.2.1 (a := σ⁻¹) (b := D'.gal D'.j)
  rw [c, Subgroup.mul_mem_iff_of_index_two h.2.1] at u
  tauto

theorem character (make : St_make) {D : Datum} (all : All D) {Q : Subgroup GQ} (h : IsImaginary D Q) :
    ∃ ξ : Q.comap D.gal →ₜ* Circle, ∀ (t : Circle) (z : Q.comap D.gal), z.val = D.ι (Circle.toUnits t) → ξ z = t := by
  obtain ⟨ξ, e⟩ := make D all Q (fun x => if x ∈ Q then 1 else -1) 1 h.1 (fun x v m => by simp only [Q.mul_mem_cancel_right m])
    (fun x => by split_ifs <;> decide) fun y x => by
      have : y⁻¹ * D.gal D.j * y * x ∈ Q ↔ x ∉ Q := by
        have := h.2.2
        simp only [Subgroup.mul_mem_iff_of_index_two h.2.1, inv_mem_iff]
        tauto
      by_cases m : x ∈ Q <;> simp [this, m]
  refine ⟨ξ, fun t z a => Circle.ext ?_⟩
  rw [e 1 (Circle.toUnits t) z (by rw [a, inv_one, one_mul, mul_one])]
  simp

variable {L : Langlands} {D : Datum} {θ : L.Z ≃ₜ* D.Z} (J : Identifies L D θ) (s : Splitting L)
include J

theorem circle : ∃ a : Circle →ₜ* s.G, ∀ t, θ (into s (a t)) = D.ι (Circle.toUnits t) := by
  have v : Continuous fun t : Circle => ((Circle.toUnits t : ℂˣ) : ℂ) := continuous_subtype_val
  have c : Continuous Circle.toUnits := Units.continuous_iff.2 ⟨v, (v.comp continuous_inv).congr fun t => congrArg Units.val (map_inv Circle.toUnits t)⟩
  let b : Circle →ₜ* D.Z := ⟨D.ι.comp Circle.toUnits, D.ι_cont.comp c⟩
  refine ⟨(ContinuousMonoidHom.snd _ _).comp ((s.f : L.Z →ₜ* Multiplicative ℝ × s.G).comp ((θ.symm : D.Z →ₜ* L.Z).comp b)), fun t => ?_⟩
  obtain ⟨w, a, e⟩ := J.inf (Circle.toUnits t)
  have o : (s.f (L.inf w)).1 = 1 := by
    refine Multiplicative.toAdd.injective ((s.inf w).trans ((congrArg Real.log ?_).trans Real.log_one))
    have := t.normSq_coe
    rw [Complex.normSq_apply] at this
    refine .trans ?_ this
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, a]
    simp [Quaternion.normSq_def', sq]
  change θ (s.f.symm (1, (s.f (θ.symm (D.ι (Circle.toUnits t)))).2)) = _
  rw [← e, θ.symm_apply_apply, ← o, Prod.mk.eta, s.f.symm_apply_apply]

theorem retract (make : St_make) (all : All D) {Q : Subgroup GQ} (h : IsImaginary D Q) :
    ∃ (η : pre (gal s) Q →ₜ* Circle) (i : Circle →ₜ* pre (gal s) Q), ∀ z, η (i z) = z := by
  obtain ⟨ξ, e⟩ := character make all h
  obtain ⟨a, b⟩ := circle J s
  have g (x : s.G) : D.gal (θ (into s x)) = gal s x := J.gal _
  let f : s.G →ₜ* D.Z := (θ : L.Z →ₜ* D.Z).comp (into s)
  let r : pre (gal s) Q →ₜ* Q.comap D.gal := ⟨(f.toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun x => show D.gal (θ (into s x.1)) ∈ Q from (g x.1).symm ▸ x.2,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have m (t) : gal s (a t) ∈ Q := by
    rw [← g, b, D.ι_gal]
    exact Q.one_mem
  exact ⟨ξ.comp r, ⟨a.toMonoidHom.codRestrict _ m, a.continuous.subtype_mk _⟩, fun t => e t _ (b t)⟩

omit J in
open GeneralLinearForms GeneralLinearForms.MainStatements₂ in
theorem abelian (m : IsModel ℚ L) : Types ⟨s.G⟩ ∧ Hilbert ⟨s.G⟩ :=
  have := GeneralLinearForms.Footing.second Collection.Top.transfers
  GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness.abelian s m

end CompactLanglandsGroup

theorem exists_compact_langlands_group : (∀ D : LocalLanglandsTheory.Datum, D.IsLanglands → All D) → St_make → ExistsCompactGroupOverGalois := fun all make => by
  obtain ⟨-, -, -, L, D, θ, J, M, -, h, l, -⟩ := langlandsGroupDefinitionsAgree_holds
  obtain ⟨s⟩ := M.shape.split
  have a := CompactLanglandsGroup.abelian s ⟨M.shape, (h ℚ).1.bijection, (h ℚ).1.finite, (h ℚ).1.infinite⟩
  exact ⟨⟨s.G⟩, gal s, GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness.isOver s M.shape, a.1, a.2, fun _ _ q => CompactLanglandsGroup.retract J s make (all D l) (CompactLanglandsGroup.imaginary D q)⟩

end MainClauses.ArithmeticGeometry.Name
