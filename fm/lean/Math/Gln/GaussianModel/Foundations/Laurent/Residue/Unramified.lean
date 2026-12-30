import Gln.GaussianModel.Foundations.Laurent.Residue.Basic
import Gln.GaussianModel.Foundations.Laurent.TwoVariables.Shear

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Label Ser

variable {F F' : Type} [OpField F] [OpField F'] {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H] {Y : Cover (Ser F) G} {Z : Cover (Ser F) H} {φ : F →ₒ F'}

theorem Ser.map_mem_range_C {X : Ser F} : Ser.map φ X ∈ range C ↔ X ∈ range C := by
  refine ⟨fun ⟨x, e⟩ => ⟨coeff 0 X, (Ser.map φ).injective ?_⟩, fun ⟨x, e⟩ => ⟨φ x, by simp [← e]⟩⟩
  rw [map_C, ← coeff_map φ ((map_mem_series_iff φ).1 (e ▸ C_mem_series)), ← e]; simp

private theorem sameConstants_C : (C (F := F)).SameConstants := OpHom.sameConstants_of_dense denseRange_of fun g S X c f => by
  obtain ⟨θ, u, l, e⟩ := exists_swap_of_countable g (fun p : ℕ × ℤ => (X p.1).coeff p.2) c f
  refine ⟨θ, u, l, fun n => Ser.ext (by is_series) (by is_series) fun m => ?_⟩
  simpa [coeff_C_mul, coeff_mul_C, coeff_smul] using e (n, m)

namespace Cover

theorem map_between_shift (Y : Cover (Ser F) G) (φ : F →ₒ F') :
    (Y.between shift C).image (Ser.map (Ser.map φ)) = (Y.image (Ser.map φ)).between shift C := by
  rw [map_between deforms_shift deforms_C, between_image, shift_comp_map, map_comp_C]

def ReachesOrigin (Y : Cover (Ser F) G) : Prop := (Y.between shift C).Bounded ofShift

theorem Unramified.reachesOrigin (h : Y.Unramified) (m : Y.Meromorphic) : Y.ReachesOrigin := by
  obtain ⟨F', _, φ, h⟩ := h
  obtain ⟨u, h⟩ := iso_one_iff.1 h
  obtain ⟨n, p⟩ := m.exists_nat
  have q := h.poles (p.map φ)
  refine ⟨n + n, Link.in_of_apart fun a b ab B => (map_mem_dom_ofShift (φ := φ)).1 ?_⟩
  rw [← Label.image_apply, ← Link.image_apply, map_between_shift, h.between deforms_shift deforms_C, Link.ratio_apply ab]
  exact in_mul (ofShift.closed _) (fun A B => ofShift.mul_mem (shift_mem_dom_ofShift (q a A))
    (by rw [imageOn_apply, ← Label.image_inv]; exact C_mem_dom_ofShift ((q b).inv B))) B

theorem ReachesOrigin.isIso (h : Y.ReachesOrigin) (m : Y.Meromorphic) :
    (Y.image (Ser.map C)).IsIso (Y.image C) ((Y.between shift C).value ofShift) := by
  obtain ⟨n, p⟩ := m.exists_nat
  convert (Y.isIso_between deforms_shift deforms_C).value h <;> symm
  · exact Bounded.value_eq ⟨n, fun a b B => shift_mem_dom_ofShift (p a b B)⟩ (by simp [m.series])
  · exact Bounded.value_eq ⟨n, fun a b B => C_mem_dom_ofShift (p a b B)⟩ (by simp [m.series])

theorem Meromorphic.unramified_iff (m : Y.Meromorphic) : Y.Unramified ↔ Y.image (Ser.map C) ≋ Y.image C :=
  ⟨fun h => ((h.reachesOrigin m).isIso m).iso, fun i => ((unramified_C Y).of_iso i.symm).of_map⟩

theorem ReachesOrigin.unramified (h : Y.ReachesOrigin) (m : Y.Meromorphic) : Y.Unramified := m.unramified_iff.2 (h.isIso m).iso

namespace Unramified
variable (h : Y.Unramified) (m : Y.Meromorphic)
include h m

theorem exists_galois : ∃ (E : Type) (_ : OpField E) (k : F →ₒ E), k.IsGalois ∧ Y.image (Ser.map k) ≋ 1 := by
  have i := m.unramified_iff.1 h
  obtain ⟨F', _, ψ, h⟩ := h
  obtain ⟨Γ, g⟩ := Y.exists_group
  have := g.isClosed
  obtain ⟨L, _, φ, ρ, u, o⟩ := g.exists_splitting
  obtain ⟨τ, e⟩ := (o.iso_one_iff Subtype.val_injective).1 h
  obtain ⟨w, h⟩ := iso_one_iff.1 h
  obtain ⟨v, s⟩ := iso_one_iff.1 <| show Y.image (Ser.map (φ.comp C)) ≋ 1 from
    .trans (by simpa using i.image (Ser.map φ)) (by simpa using (iso_one_iff.2 ⟨u, o.solves⟩).image C)
  obtain ⟨D, p⟩ := m
  have ser (a B) : v a B ∈ series L := Val.series (s.poles (p.map _) a B)
  have key (σ : L →ₒ Ser F') (e : σ.comp φ = Ser.map ψ) (a B n) : σ (coeff n (v a B)) ∈ range C := by
    obtain ⟨x, q⟩ := (h.image (Ser.map C)).exists_translate (u' := imageOn v (Ser.map σ)) <| by
      have := s.image (Ser.map σ)
      rwa [image_image, map_comp_map, ← OpHom.comp_assoc, e, map_comp_C, ← map_comp_map, ← image_image] at this
    have : Ser.map σ (v a B) = Ser.map C ((w a).map (· * x) (by fun_prop) B) := by
      simp only [← Label.image_apply, Label.image_map, ← imageOn_apply, q]
    rw [← coeff_map σ (ser a B), this, coeff_map _ (Val.series ((h.poles (p.map _) a).map B))]; simp
  obtain ⟨E, _, k, j, ρ', c, o', -, r⟩ := o.galois.exists_core ((IsOpSubfield.range C).preimage τ) sameConstants_C
    fun x => by rw [mem_preimage, ← OpHom.comp_apply, e, map_mem_range_C]
  obtain ⟨v', q⟩ := exists_preimageOn (Ser.map j) (v := v) fun a B => exists_map_eq j (ser a B) fun n =>
    (r _).2 fun d => key (τ.comp (ρ d)) (by rw [OpHom.comp_assoc, o.galois.comp_eq, e]) a B n
  exact ⟨E, _, k, o'.isGalois, iso_one_iff.2 ⟨v', (solves_image (Ser.map j)).1 (by simpa [q, c])⟩⟩

theorem iso_one [AlgClosed F] : Y ≋ 1 := by
  obtain ⟨E, _, k, g, i⟩ := h.exists_galois m
  obtain ⟨τ, e⟩ := g.exists_lift (.id F)
  simpa [e] using i.image (Ser.map τ)

theorem iso_subst {s : Scalar (Ser F)} (p : 0 < ord s) : Y.image (subst s) ≋ Y := by
  have r := h.reachesOrigin m
  obtain ⟨k, b⟩ := id r
  obtain ⟨n, q⟩ := m.exists_nat
  have d (n) := dom_eval (φ := .id F) (n := n) (s := t F) (by simp) p
  convert ((r.isIso m).value (φ := eval (.id F) (t F) s) ⟨k, d k ▸ Link.Bounded.value_in r b fun _ => ofShift_mem⟩).iso <;> symm
  · exact Bounded.value_eq ⟨n, d n ▸ fun a b B => Val₂.mono (Val₂.map_C (q a b B)) (by simp)⟩ (by simp [m.series, p])
  · exact Bounded.value_eq ⟨n, d n ▸ fun a b B => Val₂.mono (Val₂.C (q a b B)) le_rfl (by simp)⟩ (by simp [m.series])

theorem iso_expand {n : ℕ} (z : n ≠ 0) : Y.image (expand n) ≋ Y := h.iso_subst m (ord_t_pow_pos z)

protected theorem map (φ : F →ₒ F') : (Y.image (Ser.map φ)).Unramified :=
  (m.map φ).unramified_iff.2 (by simpa using (m.unramified_iff.1 h).image (Ser.map (Ser.map φ)))

theorem prod (k : Z.Unramified) (n : Z.Meromorphic) : (Y.prod Z).Unramified :=
  (m.prod n).unramified_iff.2 (by simpa using (m.unramified_iff.1 h).prod (n.unramified_iff.1 k))

end Unramified

theorem Meromorphic.unramified_map_iff (m : Y.Meromorphic) : (Y.image (Ser.map φ)).Unramified ↔ Y.Unramified := ⟨.of_map, (·.map m φ)⟩

theorem Meromorphic.unramified_iff_iso_one [AlgClosed F'] (m : Y.Meromorphic) (φ : F →ₒ F') : Y.Unramified ↔ Y.image (Ser.map φ) ≋ 1 :=
  ⟨fun h => (h.map m φ).iso_one (m.map φ), fun h => ⟨_, _, φ, h⟩⟩

theorem Meromorphic.unramified_tfae (m : Y.Meromorphic) :
    [Y.Unramified, Y.ReachesOrigin, ∃ (E : Type) (_ : OpField E) (k : F →ₒ E), k.IsGalois ∧ Y.image (Ser.map k) ≋ 1].TFAE := by
  tfae_have 1 ↔ 2 := ⟨(·.reachesOrigin m), (·.unramified m)⟩
  tfae_have 1 ↔ 3 := ⟨(·.exists_galois m), fun ⟨_, _, k, _, h⟩ => ⟨_, _, k, h⟩⟩
  tfae_finish

end Cover
end GaussianFoundations.Laurent
