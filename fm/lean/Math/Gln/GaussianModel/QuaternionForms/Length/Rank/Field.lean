import Gln.GaussianModel.QuaternionForms.Length.Rank.Lattice
import Gln.GaussianModel.QuaternionForms.Rings.IndependentCopies

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Function MulOpposite Submodule
open scoped ENNReal

variable {A B K M N : Type} [NRing A] [HasRank A] [Bezout A] [NRing B] [HasRank B] [Bezout B] [OpField K] [AddCommGroup M] [AddCommGroup N]

theorem exists_eq_span [Module Aᵐᵒᵖ M] {X : Submodule Aᵐᵒᵖ M} (g : X.FG) (s : Saturated (⊥ : Submodule Aᵐᵒᵖ M)) (l : Rk X ⊥ ≤ 1) : ∃ x, X = Aᵐᵒᵖ ∙ x := by
  have := s.isLat_of_fg g
  obtain ⟨p, o⟩ := IsLat.exists_surjective (A := A) (M := X) (N := A) (by simpa)
  have := congrArg (map X.subtype) (LinearMap.range_eq_top.2 o)
  rw [LinearMap.range_eq_map, ← img_one] at this
  exact ⟨p 1, by simpa [img, map_span] using this.symm⟩

section
variable [Module Kᵐᵒᵖ M] {X Y : Submodule Kᵐᵒᵖ M} {a b : K}

theorem IsLat.of_field [Module.FinitePresentation Kᵐᵒᵖ M] : IsLat K M := by
  obtain ⟨n, a, ⟨f⟩⟩ := (eventually_equiv_coker K M).exists
  obtain ⟨b, h⟩ := OpField.regular a
  have := (saturated_iff_img.2 ⟨a * b, by rw [← mul_assoc, h], img_eq_img.2 ⟨⟨a, h.symm⟩, b, rfl⟩⟩).isLat
  exact .of_equiv f

theorem saturated_iff_fg [IsLat K M] : Saturated X ↔ X.FG := ⟨(·.fg), fun g =>
  have := Module.finitePresentation_of_surjective _ X.mkQ_surjective (by simpa)
  have : IsLat K (M ⧸ X) := .of_field
  saturated_of_isLat⟩

theorem Saturated.sup_of_field (s : Saturated Y) (g : X.FG) : Saturated (X ⊔ Y) := by
  rw [sup_comm, ← comap_map_mkQ]
  refine .comap (fun Z h x m => ?_) _
  let W := Kᵐᵒᵖ ∙ x ⊔ X.map Y.mkQ
  have : IsLat K W := s.quotient.isLat_of_fg ((fg_span_singleton x).sup (g.map _))
  have t : Saturated ((X.map Y.mkQ).comap W.subtype) := saturated_iff_fg.2 <| fg_of_fg_map_injective _ W.subtype_injective <| by
    rw [map_comap_subtype, inf_eq_right.2 le_sup_right]; exact g.map _
  exact @t (Z.comap W.subtype) (le_zero_iff.1 (h ▸ Rk.comap_le ..)) ⟨x, mem_sup_left (mem_span_singleton_self x)⟩ m

theorem img_inf_img_of_apart (h : a ⫫ b) : img a ⊓ img b = img (a * b) := by
  refine le_antisymm (fun x ⟨p, q⟩ => ?_) (le_inf (by simp) (by simp [h.commute.eq]))
  obtain ⟨c, e, k⟩ := h.exists_fresh (OpField.regular a) fun g f c e => by simpa [f] using congrArg (g • ·) e
  obtain ⟨⟨y, rfl⟩, z, q⟩ := And.intro (mem_img.1 p) (mem_img.1 q)
  exact mem_img.2 ⟨c * z, by rw [mul_assoc, ← k.commute.left_comm, ← q, ← mul_assoc, ← mul_assoc, e]⟩

end

namespace Bezout

theorem Rk_img_of_le {e : A} {I : RIdeal A} (i : e * e = e) (l : I ≤ img e) (z : Rk (img e) I = 0) (a : A) : Rk (img a) I = .ofReal (rkOf ((1 - e) * a)) := by
  rw [← Rk.closure_right, ((Rk.closure_mono l).trans (saturated_img i).closure_eq.le).antisymm (Rk.le_closure_iff.2 z), img_eq_ker i, ← Rk.map_bot,
    ← Rk_img, ← smul_img]; rfl

theorem exists_support_apart {γ : Type*} [MulAction 𝔖 γ] {z : γ} {a : A} (h : a ⫫ z) : ∃ e, e * e = e ∧ img a ≤ img e ∧ Rk (img e) (img a) = 0 ∧ e ⫫ z := by
  obtain ⟨e, ⟨i, r, p⟩, k⟩ := h.exists_fresh (exists_support a) fun g f e ⟨i, r, p⟩ =>
    ⟨by rw [← smul_mul', i], by simpa, by simpa [f] using congrArg (g • ·) p⟩
  have l := img_le_img.2 ⟨a, p.symm⟩
  exact ⟨e, i, l, (ENNReal.add_left_inj (Rk.ne_top (img a) ⊥)).1 (by rw [Rk.add_of_le l bot_le]; simp [r]), k⟩

end Bezout
open Bezout

theorem Rk_img_mul {a b c d : A} (h : (a, b) ⫫ (c, d)) : Rk (img (a * c)) (img b ⊔ img d) = Rk (img a) (img b) * Rk (img c) (img d) := by
  obtain ⟨e, i, l, z, p⟩ := exists_support_apart (prod_apart.1 h).2
  obtain ⟨f, j, l', z', q⟩ := exists_support_apart (a := d) (z := (a, e)) (by apart!)
  have k : Commute e f := NRing.commute (by apart!)
  have s : img (e + f - e * f) = img e ⊔ img f := le_antisymm (img_le.2 (mem_img_sup_img.2 ⟨1 - f, 1, by noncomm_ring⟩)) <|
    sup_le (img_le_img.2 ⟨e, by simp [k.eq, sub_mul, add_mul, mul_assoc, i]⟩) (img_le_img.2 ⟨f, by simp [sub_mul, add_mul, mul_assoc, j]⟩)
  rw [Rk_img_of_le i l z, Rk_img_of_le j l' z', ← ENNReal.ofReal_mul (by simp), ← rkOf_mul (by apart!),
    Rk_img_of_le (IsIdempotentElem.add_sub_mul_of_commute k i j) (s ▸ sup_le_sup l l') (by simpa [s, z, z'] using Rk.sup_sup (img e) (img f) (img b) (img d)),
    (NRing.commute (by apart!) : Commute a (1 - f)).mul_mul_mul_comm]
  congr 3; noncomm_ring

namespace Bezout
variable [Module Aᵐᵒᵖ M] [Module Bᵐᵒᵖ N] {T : Submodule Aᵐᵒᵖ M → Submodule Bᵐᵒᵖ N} {u : Submodule Bᵐᵒᵖ N → Submodule Aᵐᵒᵖ M}

theorem Rk_of_fg_left (c : GaloisConnection T u) (h : ∀ X Y, X.FG → Rk (T X) (T Y) = Rk X Y) (X Y) : Rk (T X) (T Y) = Rk X Y := by
  obtain ⟨Z, m, g, rfl⟩ := exists_directed X
  rw [c.l_iSup, Rk.iSup_left m.directed_le, Rk.iSup_left (X := fun s => T (Z s)) (c.monotone_l.comp m).directed_le]; simp [h, g]

theorem Rk_of_fg [Module.Finite Aᵐᵒᵖ M] (c : GaloisConnection T u) (h : ∀ X Y, X.FG → Y.FG → Rk (T X) (T Y) = Rk X Y) : ∀ X Y, Rk (T X) (T Y) = Rk X Y :=
  Rk_of_fg_left c fun X Y f => by
    obtain ⟨Z, m, g, rfl⟩ := exists_directed Y
    rw [c.l_iSup, Rk.iSup_right m.directed_le (i := ∅), Rk.iSup_right (Y := fun s => T (Z s)) (c.monotone_l.comp m).directed_le (i := ∅)] <;> simp [h, f, g]

end Bezout

theorem Rk_push {F : Type*} [FunLike F A B] [RingHomClass F A B] {φ : F} (h : ∀ a, rkOf (φ a) = rkOf a) (I J : RIdeal A) : Rk (I.push φ) (J.push φ) = Rk I J := by
  refine Rk_of_fg (RIdeal.gc φ) (fun I J f g => ?_) I J
  have e {I : RIdeal A} (g : I.FG) : Rk (I.push φ) ⊥ = Rk I ⊥ := by obtain ⟨a, rfl⟩ := exists_eq_img g; simp [h]
  simpa [Rk.sup_left, e g] using e (g.sup f)

end QuaternionForms
