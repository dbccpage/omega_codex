import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.SchurOrthogonality

set_option autoImplicit false

noncomputable section

open Filter Topology Function
open GeneralLinearForms.Unique (Cpt tr IsUnitaryRepCharacter SameFrobeniusEigenvalues Same componentMapKernel Inside)

namespace MainClauses.ArithmeticGeometry.Name
open Lift (U)

namespace Align

theorem conj_on (G G' : Cpt) {n : ℕ} (ρ : G →ₜ* U n) (ρ' : G' →ₜ* U n) (C : Subgroup (G × G')) (T : Set (G × G')) (hT : IsClosed T) (hC : (C : Set (G × G')) ⊆ T)
    (h : ∀ w ∈ T, tr ρ w.1 = tr ρ' w.2) : ∃ B : U n, ∀ w ∈ C, ρ' w.2 = B * ρ w.1 * B⁻¹ := by
  have : CompactSpace C.topologicalClosure := isCompact_iff_compactSpace.1 C.isClosed_topologicalClosure.isCompact
  let i : C.topologicalClosure →ₜ* G × G' := ⟨C.topologicalClosure.subtype, continuous_subtype_val⟩
  obtain ⟨B, hB⟩ := (GeneralLinearForms.Unique.s_char ⟨C.topologicalClosure⟩).2.2.2 n (ρ.comp ((ContinuousMonoidHom.fst G G').comp i)) (ρ'.comp ((ContinuousMonoidHom.snd G G').comp i))
    (funext fun w => h w.1 (closure_minimal hC hT w.2))
  exact ⟨B, fun w hw => hB ⟨w, C.le_topologicalClosure hw⟩⟩

theorem rel_map {ι G G' H H' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] [Group H] [TopologicalSpace H] [Group H'] [TopologicalSpace H']
    (j : G →ₜ* H) (j' : G' →ₜ* H') (x : ι → G) (x' : ι → G') {g : G} {g' : G'} (h : GeneralLinearForms.Unique.Rel (InConjClassAt x) (InConjClassAt x') g g') :
    GeneralLinearForms.Unique.Rel (InConjClassAt (j ∘ x)) (InConjClassAt (j' ∘ x')) (j g) (j' g') := by
  rintro f f' ⟨d, t, rfl⟩ ⟨d', t', rfl⟩ ft k
  rw [← map_pow, ← map_pow]
  refine h (tr (t.comp j)) (tr (t'.comp j')) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ (Filter.Eventually.mono ft fun v hv a a' ha ha' m => ?_) k
  have := hv (j a) (j' a') (j.toMonoidHom.map_isConj ha) (j'.toMonoidHom.map_isConj ha') m
  rw [← map_pow, ← map_pow] at this
  exact this

theorem comp_le {H Δ : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group Δ] [Finite Δ] (p : H →* Δ) (cl : IsClosed (p.ker : Set H)) {a : H}
    (h : a ∈ connectedComponent (1 : H)) : p a = 1 :=
  IsClopen.connectedComponent_subset ⟨cl, p.ker.isOpen_of_isClosed_of_finiteIndex cl⟩ p.ker.one_mem h

theorem sub_group {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (K : Subgroup H) : IsTopologicalGroup K := inferInstance
theorem units_group (M : Type) [Monoid M] [TopologicalSpace M] [ContinuousMul M] : IsTopologicalGroup Mˣ := inferInstance
theorem gl_group {n : ℕ} (K : Subgroup (GL (Fin n) ℂ)) : IsTopologicalGroup K :=
  have : ContinuousAdd ℂ := (NonUnitalSeminormedRing.toIsTopologicalRing (α := ℂ)).toIsTopologicalSemiring.toContinuousAdd
  have : ContinuousMul ℂ := NonUnitalSeminormedRing.toContinuousMul
  @sub_group _ _ _ (@units_group (Matrix (Fin n) (Fin n) ℂ) _ _ ⟨continuous_fst.matrix_mul continuous_snd⟩) K

end Align

theorem s_align : St_tw → St_align := by
  intro tw ι G G' Γ₀ n K Γ Δ _ _ γ γ' j j' x x' r q e u b same sj sj' sq hq hk hu ht he
  obtain ⟨S, Φ, rel, ⟨ov, -, side, -⟩, ⟨ins, φ, hφ⟩, ext⟩ := same.aligned
  let i : Γ →ₜ* U n := ⟨Γ.subtype, continuous_subtype_val⟩
  have ft := tw ι G G' n (u.comp j) (i.comp j') x x' ht
  have good : ∀ C : Subgroup (G × G'), Inside C S → ∃ c : GL (Fin n) ℂ, ∀ w ∈ C, (j' w.2).val.val = (c * j w.1 * c⁻¹).val := fun C hC => by
    obtain ⟨B, hB⟩ := Align.conj_on G G' (u.comp j) (i.comp j') C _ side.closed hC fun w hw => by
      have := rel _ _ hw _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ft 1
      rwa [pow_one, pow_one] at this
    refine ⟨Unitary.toUnits B * b, fun w hw => ?_⟩
    have h1 : Unitary.toUnits (u (j w.1)) = b * j w.1 * b⁻¹ := Units.ext (hu _)
    have h2 : Unitary.toUnits (j' w.2).val = Unitary.toUnits (B * u (j w.1) * B⁻¹) := congrArg _ (hB w hw)
    rw [map_mul, map_mul, map_inv, h1] at h2
    have h3 : Unitary.toUnits (j' w.2).val = Unitary.toUnits B * b * j w.1 * (Unitary.toUnits B * b)⁻¹ := by rw [h2]; group
    exact congrArg Units.val h3
  have inj : ∀ C : Subgroup (G × G'), Inside C S → ∀ w ∈ C, ∀ w' ∈ C, j w.1 = j w'.1 ↔ j' w.2 = j' w'.2 := fun C hC w hw w' hw' => by
    obtain ⟨c, hc⟩ := good C hC
    refine ⟨fun h => Subtype.ext (Subtype.ext (by rw [hc w hw, hc w' hw', h])), fun h => Subtype.ext ?_⟩
    have : c * j w.1 * c⁻¹ = c * j w'.1 * c⁻¹ := Units.ext (by rw [← hc w hw, ← hc w' hw', h])
    exact mul_left_cancel (mul_right_cancel this)
  have left : ∀ h ∈ componentMapKernel γ, ∃ h', (h, h') ∈ Φ := fun h hh => ⟨_, (hφ _).2 ⟨⟨h, hh⟩, rfl⟩⟩
  have right : ∀ h' ∈ componentMapKernel γ', ∃ h ∈ componentMapKernel γ, (h, h') ∈ Φ := fun h' hh => ⟨_, (φ.symm ⟨h', hh⟩).2, (hφ _).2 ⟨φ.symm ⟨h', hh⟩, by rw [φ.apply_symm_apply]⟩⟩
  have qs : ∀ g g', S g g' → q (j' g') = r (γ g) := fun g g' h => by rw [hq, side.same _ _ h]
  have le : j.toMonoidHom.ker ≤ (r.comp γ.toMonoidHom).ker := fun g hg => by
    obtain ⟨C, -, hC, g', m⟩ := ext g
    have h1 : j' g' = j' 1 := (inj C hC _ m 1 C.one_mem).1 (show j g = j 1 from (MonoidHom.mem_ker.1 hg).trans (map_one j).symm)
    show r (γ g) = 1
    rw [← qs g g' (hC _ m), h1, map_one, map_one]
  obtain ⟨p, hp⟩ : ∃ p : K →* Δ, ∀ g, p (j g) = r (γ g) :=
    ⟨j.toMonoidHom.liftOfRightInverse (surjInv sj) (rightInverse_surjInv sj) ⟨_, le⟩, j.toMonoidHom.liftOfRightInverse_comp_apply _ _ _⟩
  have ker : ∀ a, p a = 1 ↔ a ∈ j '' (componentMapKernel γ : Set G) := fun a => by
    constructor
    · intro h
      obtain ⟨g, rfl⟩ := sj a
      obtain ⟨C, lC, hC, g', m⟩ := ext g
      obtain ⟨h', hh', e'⟩ := hk (j' g') (by rw [qs g g' (hC _ m), ← hp, h])
      obtain ⟨h, hh, m'⟩ := right h' hh'
      exact ⟨h, hh, (inj C hC _ (lC m') _ m).2 e'⟩
    · rintro ⟨h, hh, rfl⟩
      rw [hp, show γ h = 1 from hh, map_one]
  have sp : Surjective p := fun s => by
    obtain ⟨y, rfl⟩ := sq s
    obtain ⟨g', rfl⟩ := sj' y
    obtain ⟨g, hg⟩ := ov.1 (γ' g')
    exact ⟨j g, by rw [hp, hq, hg]⟩
  have carry : ∀ (C : Subgroup (G × G')) (c : GL (Fin n) ℂ) (E : Subgroup Δ), Φ ≤ C → Inside C S → (∀ w ∈ C, (j' w.2).val.val = (c * j w.1 * c⁻¹).val) →
      (∀ s ∈ E, ∃ w ∈ C, r (γ w.1) = s) → Carries p q e c E := fun C c E lC hC hc hE => by
    constructor
    · intro a ha
      obtain ⟨w, hw, hs⟩ := hE _ ha
      obtain ⟨h, hh, e'⟩ := (ker ((j w.1)⁻¹ * a)).1 (by rw [map_mul, map_inv, hp, hs, inv_mul_cancel])
      obtain ⟨h', m⟩ := left h hh
      have m' := C.mul_mem hw (lC m)
      have ea : j (w * (h, h')).1 = a := by rw [Prod.fst_mul, map_mul, e', mul_inv_cancel_left]
      rw [← ea]
      exact ⟨j' (w * (h, h')).2, hc _ m', by rw [qs _ _ (hC _ m'), hp], (he _ _).2 (Align.rel_map j j' x x' (rel _ _ (hC _ m')))⟩
    · intro y hy
      obtain ⟨w, hw, hs⟩ := hE _ hy
      obtain ⟨h', hh', e'⟩ := hk ((j' w.2)⁻¹ * y) (by rw [map_mul, map_inv, qs _ _ (hC _ hw), hs, inv_mul_cancel])
      obtain ⟨h, -, m⟩ := right h' hh'
      have m' := C.mul_mem hw (lC m)
      have ey : j' (w * (h, h')).2 = y := by rw [Prod.snd_mul, map_mul, e', mul_inv_cancel_left]
      exact ⟨j (w * (h, h')).1, by rw [hp, ← qs _ _ (hC _ m'), ey]; exact hy, by rw [← ey]; exact hc _ m'⟩
  refine ⟨p, ⟨sp, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩, hp, ?_⟩
  · exact (ov.2.image j j.continuous.continuousOn).isPreconnected.subset_connectedComponent ((ker 1).1 (map_one p)) ((ker a).1 h)
  · have cl : IsClosed (p.ker : Set K) := by
      rw [show (p.ker : Set K) = j '' (componentMapKernel γ : Set G) from Set.ext ker]
      exact ((isClosed_singleton.preimage γ.continuous : IsClosed (γ ⁻¹' {1})).isCompact.image j.continuous).isClosed
    have := Align.gl_group K
    exact Align.comp_le p cl h
  · obtain ⟨b₀, h₀⟩ := good Φ ins
    refine ⟨b₀, carry Φ b₀ ⊥ le_rfl ins h₀ fun s hs => ⟨1, Φ.one_mem, by rw [Prod.fst_one, map_one, map_one, Subgroup.mem_bot.1 hs]⟩, fun s => ?_⟩
    obtain ⟨a, rfl⟩ := sp s
    obtain ⟨g, rfl⟩ := sj a
    obtain ⟨C, lC, hC, g', m⟩ := ext g
    obtain ⟨c, hc⟩ := good C hC
    refine ⟨c, carry C c _ lC hC hc ?_, fun a ha => ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨(g, g') ^ k, C.zpow_mem m k, show r (γ (g ^ k)) = p (j g) ^ k by rw [map_zpow, map_zpow, hp]⟩
    · obtain ⟨h, hh, rfl⟩ := (ker a).1 ha
      obtain ⟨h', m'⟩ := left h hh
      exact Units.ext ((hc _ (lC m')).symm.trans (h₀ _ m'))

end MainClauses.ArithmeticGeometry.Name
