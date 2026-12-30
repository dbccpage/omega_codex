import Gln.Reciprocity.FontaineMazur.Local.Transport.RegularFamilies
import Gln.Reciprocity.FontaineMazur.Local.Transport.Generic

noncomputable section

open MeasureTheory Set Real Filter Topology Function NumberField FontaineMazurTheory.Fine

namespace FontaineMazurTheory.Local.Tower

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} [Registers G] (T : Tower K Ω G) {q : ℕ} {𝔔 : Ideal (𝓞 Ω)}
  {C A : ℕ → Type} [∀ k, AddCommGroup (C k)] [∀ k, Finite (C k)] [∀ k, AddCommGroup (A k)] [∀ k, Finite (A k)]
  {𝒪 : Type} [CommRing 𝒪] [∀ k, Module 𝒪 (C k)] [∀ k, Module 𝒪 (A k)] {ρ : ∀ k, Gal(Ω/ℚ) → A k →+ A k}

theorem exists_constant_period (bij : ∀ k γ, Bijective (ρ k γ)) (ι : ∀ k, C k →ₗ[𝒪] A k) (inj : ∀ k, Injective (ι k))
    (Φ : ∀ k, Module.End 𝒪 (C k)) (weil : ∀ k j γ, IsFrobeniusPow 𝔔 q j γ → ∀ c, ρ k γ (ι k c) = ι k ((Φ k ^ j) c))
    (b : ℝ) (card : ∀ k : ℕ, log (Nat.card (A k)) ≤ b * (k + 1)) :
    ∃ y : ∀ k, Pt K → G.points.Point (C k × A k), (∀ N, T.IsRegularFamily N 1 y) ∧
      ∀ s : Situation T.toSites q, T.IsFrobeniusPeriod s ρ 𝔔 Φ y := by
  have card' (k : ℕ) : log (Nat.card (C k)) ≤ b * (k + 1) :=
    (Scale.log_natCast_mono (Nat.card_le_card_of_injective _ (inj k))).trans (card k)
  let f k : C k × A k →+ A k := .snd _ _ - (ι k).toAddMonoidHom.comp (.fst _ _)
  refine ⟨fun k _ => G.points.subgroupPointNoise (f k).ker, fun N => T.isRegularFamily_subgroupPointNoise N 1 _ (2 * b) fun k => ?_, fun s => ?_⟩
  · rw [Nat.card_prod]
    linarith [Scale.log_natCast_mul_le (Nat.card (C k)) (Nat.card (A k)), card k, card' k]
  have := s.moderate b card
  have := s.moderate b card'
  have mem (E : s.Model G) (c : E.El C) (m : E.El A) : (E.pair c m ∈ E.group fun k => G.points.subgroupPointNoise (f k).ker) ↔
      m = E.map (fun k => (ι k).toAddMonoidHom) c := by
    rw [E.group_subgroupPointNoise_ker]; simp [f, sub_eq_zero]
  have cancel (E : s.Model G) (γ : ℕ → Gal(Ω/ℚ)) := E.map_injective fun k => (bij k (γ k)).1
  refine ⟨⟨fun _ _ => inferInstance, fun x _ g hg E c m => ?_⟩, fun E => ⟨E.map fun k => (ι k).toAddMonoidHom,
    inferInstance, E.map_injective inj, fun a c => E.map_comm (by simp) c, fun j φ _ _ h c m => ?_⟩⟩
  · rw [mem, mem, ← (cancel E fun k => T.gal (g k)).eq_iff, E.map_map fun k => (ι k).toAddMonoidHom]
    exact fun k c => weil k 0 _ (isFrobeniusPow_zero.2 (hg k)) c
  · rw [mem, ← (cancel E fun k => T.gal (φ k).sheet).eq_iff]
    exact Eq.congr_right (E.map_comm (fun k c => weil k _ _ (h k) c) c)

end FontaineMazurTheory.Local.Tower
