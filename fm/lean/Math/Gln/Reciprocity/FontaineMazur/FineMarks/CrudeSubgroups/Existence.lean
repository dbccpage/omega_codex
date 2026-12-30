import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Defs
import Gln.Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.ImagesOfDomains

open FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Fine.Scale

variable {I : Type*} {S : Scale I} {P : I → Points} (β : ∀ i, (P i).Pairing) [∀ i, (β i).IsLocal]

theorem Ruler.exists_elements (r : S.Ruler) : ∃ E : Elements S β, E.toRuler = r :=
  ⟨{ toRuler := r
     El := CrudeSubgroup.El r β
     map := CrudeSubgroup.map r β
     id_map := CrudeSubgroup.id_map
     comp_map := CrudeSubgroup.comp_map
     add_map := CrudeSubgroup.add_map
     exists_map := @fun _ _ _ _ _ _ a b f _ h y e => by
       have := a.finite
       have := b.finite
       obtain ⟨y, rfl⟩ := CrudeSubgroup.mk_surjective y
       exact CrudeSubgroup.exists_map_eq f ((CrudeSubgroup.mk_eq_zero.1 e).mono fun _ k i a m => h i _ (k i a m))
     Definable' X := ∃ d, CrudeSubgroup.Presented X d
     dim := CrudeSubgroup.dimension
     map' := fun f _ ⟨_, h⟩ => h.image f
     inf_comap' := fun f _ _ ⟨_, h⟩ ⟨_, k⟩ => h.inf_comap k f
     dim_lt' := fun ⟨_, h⟩ ⟨_, k⟩ lt => by
       rw [h.dimension_eq, k.dimension_eq]
       exact not_le.1 fun le => lt.not_ge ((h.compare k lt.le).2 le)
     group := CrudeSubgroup.group r β
     group_neg := CrudeSubgroup.group_neg r β
     map_mem_group := CrudeSubgroup.map_mem_group r β
     group' := CrudeSubgroup.presented_group r β }, rfl⟩

theorem small_of_elements {f : I → ℝ} (h : ∀ E : Elements S β, E.value f ≤ 0) : S.Small f :=
  small_of_forall_orderedFieldApproximation fun r => by obtain ⟨E, rfl⟩ := r.exists_elements β; exact h E

theorem exists_elements_littleO (U : Ultrafilter I) (t : I → ℝ) (h k) :
    ∃ E : Elements (littleO U t h k) β, ∀ f, E.value f ≤ 0 ↔ (littleO U t h k).Small f := by
  obtain ⟨r, hr⟩ := exists_orderedFieldApproximation_littleO U t h k
  obtain ⟨E, rfl⟩ := r.exists_elements β
  exact ⟨E, hr⟩

end FontaineMazurTheory.Fine.Scale
