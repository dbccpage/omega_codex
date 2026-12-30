import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.FirstPart

set_option autoImplicit false

noncomputable section

open Filter Topology Function
open GeneralLinearForms.Unique (Cpt tr IsUnitaryRepCharacter SameFrobeniusEigenvalues componentMapKernel Match t_char t_match)

namespace MainClauses.ArithmeticGeometry.Name

namespace Over

theorem classFn {G : Type} [Group G] [TopologicalSpace G] {f : G → ℂ} (c : IsUnitaryRepCharacter f) {a b : G} (h : IsConj a b) : f a = f b := by
  obtain ⟨d, ρ, rfl⟩ := c
  obtain ⟨y, rfl⟩ := isConj_iff.1 h
  have swap (u w : G) : tr ρ (u * w) = tr ρ (w * u) := by
    simp only [tr, map_mul, Submonoid.coe_mul]
    exact Matrix.trace_mul_comm _ _
  rw [swap, inv_mul_cancel_left]

theorem cont {G : Type} [Group G] [TopologicalSpace G] {f : G → ℂ} (c : IsUnitaryRepCharacter f) : Continuous f := by
  obtain ⟨d, ρ, rfl⟩ := c
  have k : Continuous fun g => ((ρ g).1 : Matrix (Fin d) (Fin d) ℂ) := continuous_subtype_val.comp ρ.continuous
  have : ContinuousAdd ℂ := (SeminormedAddCommGroup.toIsTopologicalAddGroup (E := ℂ)).toContinuousAdd
  exact k.matrix_trace

theorem comp {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {f : H → ℂ} (c : IsUnitaryRepCharacter f) (π : G →ₜ* H) : IsUnitaryRepCharacter (f ∘ π) := by
  obtain ⟨d, ρ, rfl⟩ := c
  exact ⟨d, ρ.comp π, rfl⟩

theorem mem {G G' : Cpt} {R : G → G' → Prop} (m : Match R) {C : Set G'} (c : IsPreconnected C) (one : (1 : G') ∈ C) {g : G} {g' : G'} (r : R g g') (h : g' ∈ C)
    (V : OpenNormalSubgroup G) : g ∈ V.toSubgroup := by
  have cl : IsClosed (V.toSubgroup : Set G) := V.toOpenSubgroup.isClosed
  have fin : Finite (G ⧸ V.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ V.toOpenSubgroup.isOpen
  let π : G →ₜ* G ⧸ V.toSubgroup := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  have e : IsConj (π g) (π 1) := (t_char ⟨G ⧸ V.toSubgroup⟩).2.2.1 _ _ fun f cf => by
    obtain ⟨f', c', t⟩ := m.1.twin _ (comp cf π)
    have r1 : R 1 1 := by simpa using m.1.pow _ _ 0 r
    have k : f' g' = f' 1 := c.constant_of_mapsTo (T := Set.range f) (Set.finite_range f).isDiscrete (cont c').continuousOn
      (fun y _ => (m.2.total y).elim fun x s => ⟨π x, t _ _ s⟩) h one
    exact (t _ _ r).trans (k.trans (t _ _ r1).symm)
  rw [map_one, isConj_one_left] at e
  exact (QuotientGroup.eq_one_iff _).1 e

end Over

theorem s_over : St_over := fun ι G G' Γ _ x x' γ γ' al same => by
  have tw (f : Γ → ℂ) (c : IsUnitaryRepCharacter f) : SameFrobeniusEigenvalues (InConjClassAt x) (InConjClassAt x') (f ∘ γ) (f ∘ γ') := Eventually.of_forall fun v u u' h h' k => by
    have a := Over.classFn (Over.comp c γ) (IsConj.pow k h)
    have b := Over.classFn (Over.comp c γ') (IsConj.pow k h')
    rw [← a, ← b]
    simp only [comp_apply, map_pow, same]
  refine ⟨tw, fun s o => ⟨s, ?_⟩⟩
  have m := (t_match ι G G' _ _ al).1
  have e : (componentMapKernel γ : Set G) = connectedComponent 1 := by
    refine Set.Subset.antisymm (fun g hg => ?_) fun g hg => ?_
    · obtain ⟨g', r⟩ := m.1.total g
      have c : IsConj (γ' g') (γ g) := (t_char Γ).2.2.1 _ _ fun f cf => by
        simpa using (r _ _ (Over.comp cf γ) (Over.comp cf γ') (tw f cf) 1).symm
      have g1 : γ g = 1 := hg
      rw [g1, isConj_one_left] at c
      rw [connectedComponent_eq_iInter_isClopen]
      refine Set.mem_iInter.2 fun S => ?_
      obtain ⟨V, hV⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one S.2.1 S.2.2
      exact hV (Over.mem m o.2.isPreconnected (componentMapKernel γ').one_mem r c V)
    · have := γ.continuous.image_connectedComponent_eq_singleton 1
      have k : γ g ∈ ({γ 1} : Set Γ) := this ▸ Set.mem_image_of_mem _ hg
      exact (Set.mem_singleton_iff.1 k).trans (map_one γ)
  rw [e]
  exact isConnected_connectedComponent

end MainClauses.ArithmeticGeometry.Name
