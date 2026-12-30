import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.ComponentConjugations

set_option autoImplicit false

noncomputable section

open Filter Topology Function
open GeneralLinearForms.Unique (Cpt tr SameFrobeniusEigenvalues AgreeOnRelated componentMapKernel)

namespace MainClauses.ArithmeticGeometry.Name
open Lift (U)

namespace Carry

theorem rel_symm {ι G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] {F : ι → G → Prop} {F' : ι → G' → Prop} {g : G} {g' : G'}
    (h : GeneralLinearForms.Unique.Rel F F' g g') : GeneralLinearForms.Unique.Rel F' F g' g :=
  fun f' f hf' hf ft k => (h f f' hf hf' (Filter.Eventually.mono ft fun _ hv a a' ha ha' m => (hv a' a ha' ha m).symm) k).symm

theorem one_of_eq {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] (f : G →ₜ* H) {a c : G} (h : f c = f a) : f (a * c⁻¹) = 1 := by
  rw [map_mul, map_inv, h, mul_inv_cancel]

end Carry

theorem s_carry : St_tw → CompactGroupConjugacyCases → St_carry := by
  intro tw whole I G G' Γ₀ Γ₁ _ n K Γ Δ _ γ γ' j j' x x' r p q e u b ι ε η same sj hp hq hk hu ht he ii io hil sr tor hη rig
  obtain ⟨S, Φ, rel, strong, al⟩ := same.aligned
  have ft := tw I G' G n ((standard Γ).comp j') (u.comp j) x' x (Filter.Eventually.mono ht fun _ h => h.symm)
  have twin : AgreeOnRelated S (tr ((standard Γ).comp j')) (tr (u.comp j)) := fun g' g h => by
    have := rel _ _ h _ _ ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ft 1
    rwa [pow_one, pow_one] at this
  have hu' : ∀ a, Unitary.toUnits (u a) = b * a * b⁻¹ := fun a => Units.ext (hu a)
  have iu : Injective u := fun a c h => Subtype.ext (mul_left_cancel (mul_right_cancel ((hu' a).symm.trans (h ▸ hu' c))))
  have onto' : ∀ y, ∃ g', γ' g' ∈ Set.range ι ∧ j' g' = y := fun y => by
    obtain ⟨t, h⟩ := sr (q y)
    obtain ⟨g, hg⟩ := strong.1.1 (ι t)
    obtain ⟨κ, hκ, e'⟩ := hk ((j' g)⁻¹ * y) (by rw [map_mul, map_inv, hq, hg, ← h, comp_apply, inv_mul_cancel])
    exact ⟨g * κ, ⟨t, by rw [map_mul, show γ' κ = 1 from hκ, mul_one, hg]⟩, by rw [map_mul, e', mul_inv_cancel_left]⟩
  have onto : ∀ a, ∃ g, γ g ∈ Set.range ι ∧ j g = a := fun a => by
    obtain ⟨g, rfl⟩ := sj a
    obtain ⟨t, h⟩ := sr (r (γ g))
    obtain ⟨g', hg⟩ := strong.1.1 ((ι t)⁻¹ * γ g)
    obtain ⟨κ, hκ, e'⟩ := hk (j' g') (by rw [hq, hg, map_mul, map_inv, ← h, comp_apply, inv_mul_cancel])
    obtain ⟨C, -, hC, m, hm⟩ := al.2 (g' * κ⁻¹)
    obtain ⟨B, hB⟩ := Align.conj_on G' G ((standard Γ).comp j') (u.comp j) C _ strong.2.2.1.closed hC fun w hw => twin _ _ hw
    have h1 : j' (g' * κ⁻¹) = 1 := Carry.one_of_eq j' e'
    have h2 : u (j m) = B * standard Γ (j' (g' * κ⁻¹)) * B⁻¹ := hB _ hm
    rw [h1, map_one, mul_one, mul_inv_cancel, ← map_one u] at h2
    have h3 : γ' (g' * κ⁻¹) = γ m := strong.2.2.1.same _ _ (hC _ hm)
    rw [map_mul, map_inv, show γ' κ = 1 from hκ, inv_one, mul_one, hg] at h3
    exact ⟨g * m⁻¹, ⟨t, by rw [map_mul, map_inv, ← h3, mul_inv_rev, inv_inv, mul_inv_cancel_left]⟩, by rw [map_mul, map_inv, iu h2, inv_one, mul_one]⟩
  obtain ⟨B, h₁, h₂⟩ := whole G' G Γ₀ Γ₁ γ' γ S Φ ι ε η n Γ j' (u.comp j) strong al ii io hil tor hη onto' rig twin
  have val : ∀ (y : Γ) (a : K), B * y.val * B⁻¹ = u a → y.val.val = ((Unitary.toUnits B)⁻¹ * b * a * ((Unitary.toUnits B)⁻¹ * b)⁻¹).val := fun y a h => by
    have h2 : Unitary.toUnits (B * y.val * B⁻¹) = Unitary.toUnits (u a) := congrArg _ h
    rw [map_mul, map_mul, map_inv, hu'] at h2
    have h3 : Unitary.toUnits y.val = (Unitary.toUnits B)⁻¹ * b * a * ((Unitary.toUnits B)⁻¹ * b)⁻¹ :=
      calc Unitary.toUnits y.val = (Unitary.toUnits B)⁻¹ * (Unitary.toUnits B * Unitary.toUnits y.val * (Unitary.toUnits B)⁻¹) * Unitary.toUnits B := by group
        _ = _ := by rw [h2]; group
    exact congrArg Units.val h3
  refine ⟨(Unitary.toUnits B)⁻¹ * b, fun a _ => ?_, fun y _ => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := onto a
    obtain ⟨g', hg', e₁⟩ := h₂ g hg
    obtain ⟨m, hm, e₂⟩ := h₁ g' (by rw [hg']; exact hg)
    have em : j m = j g := iu (e₂.symm.trans e₁)
    refine ⟨j' g', val _ _ e₁, by rw [hq, hp, hg'], (he _ _).2 ?_⟩
    rw [← em]
    exact Align.rel_map j j' x x' (Carry.rel_symm (rel _ _ hm))
  · obtain ⟨g', hg', rfl⟩ := onto' y
    obtain ⟨m, -, e₂⟩ := h₁ g' hg'
    exact ⟨j m, Subgroup.mem_top _, val _ _ e₂⟩

end MainClauses.ArithmeticGeometry.Name
