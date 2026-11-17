import WitnessedDifference.PointedInitiality

/-!
# Unordered pointings

Source: section E of `lean4/Handoffs/InvolutionPrimitive/WirPrimitiveChecks.lean`, the check
file of the referee answer
`dag/derivations/01_pregenesis/involution_primitive/WIR_PRIMITIVE_ANSWER_fable.md`
(2026-11-11). Taken over with the same arguments. Formal distinctions only: none of these
statements is an operational specification or a performed witnessing.

A morphism that keeps the pointing only as an unordered pair may swap the two designated
points. In any class of pointed witnessed relations that contains the symmetric two-point
object `s2` of DER-102, no object is initial for these morphisms. When the target's
designated edge has no reverse, an unordered morphism is ordered, and among such targets
`d2` of DER-102 is initial for unordered morphisms.

Not claimed: a tenth reading of the one-way property in the matrix of DER-103; a derivation
of two-ness; the price of producing the two ends of a symmetric single-edge relation as
data (OWE-202); any minimum (no comparison class and no cost measure is fixed under which
an unordered pointing is least).

Imports only `WitnessedDifference.PointedInitiality`.
-/

namespace WitnessedDifference.UnorderedPointing

open WitnessedDifference.PointedInitiality

/-- Morphism that preserves the pointing only as an unordered pair. -/
structure UHom (P Q : PtdRel) where
  f : P.X → Q.X
  hp : (f P.a = Q.a ∧ f P.b = Q.b) ∨ (f P.a = Q.b ∧ f P.b = Q.a)
  hr : ∀ x y, P.r x y → Q.r (f x) (f y)

theorem uhom_ext {P Q : PtdRel} {h k : UHom P Q} (e : h.f = k.f) : h = k := by
  cases h
  cases k
  cases e
  rfl

theorem not_ne_self : ∀ u : Bool, (!u) ≠ u := by decide

/-- With unordered pointings, no class of objects containing `s2` has an initial object:
the swap composes with the map into `s2` to give a second map. -/
theorem no_initial_unordered (K : PtdRel → Prop) (hs : K s2) :
    ¬ ∃ P : PtdRel, K P ∧ ∀ T : PtdRel, K T → ∃ h : UHom P T, ∀ h' : UHom P T, h' = h := by
  intro ⟨P, _, hinit⟩
  obtain ⟨h, hu⟩ := hinit s2 hs
  have hp' : ((!(h.f P.a)) = false ∧ (!(h.f P.b)) = true) ∨
      ((!(h.f P.a)) = true ∧ (!(h.f P.b)) = false) := by
    rcases h.hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
      exact Or.inr ⟨rfl, rfl⟩
    · rw [ha, hb]
      exact Or.inl ⟨rfl, rfl⟩
  let h' : UHom P s2 :=
    ⟨fun x => !(h.f x), hp', fun x y hxy => swap_preserves_s2 _ _ (h.hr x y hxy)⟩
  have e : h' = h := hu h'
  have e1 : (!(h.f P.a)) = h.f P.a := congrArg (fun k : UHom P s2 => k.f P.a) e
  exact not_ne_self _ e1

/-- Over a target whose designated edge is one-way, an unordered morphism is ordered. -/
theorem uhom_ordered_of_oneway {P T : PtdRel} (hT : ¬ T.r T.b T.a) (h : UHom P T) :
    h.f P.a = T.a ∧ h.f P.b = T.b := by
  rcases h.hp with hord | ⟨ha, hb⟩
  · exact hord
  · have h1 := h.hr _ _ P.w
    rw [ha, hb] at h1
    exact absurd h1 hT

/-- Among objects with a one-way designated edge, `d2` is initial for unordered morphisms. -/
theorem d2_initial_unordered_oneway (T : PtdRel) (hT : ¬ T.r T.b T.a) :
    ∃ h : UHom d2 T, ∀ h' : UHom d2 T, h' = h := by
  obtain ⟨h0, hu0⟩ := d2_initial T
  refine ⟨⟨h0.f, Or.inl ⟨h0.ha, h0.hb⟩, h0.hr⟩, fun h' => ?_⟩
  obtain ⟨ha, hb⟩ := uhom_ordered_of_oneway hT h'
  have e : (⟨h'.f, ha, hb, h'.hr⟩ : Hom d2 T) = h0 := hu0 _
  exact uhom_ext (congrArg (fun k : Hom d2 T => k.f) e)

/-- On the carrier `Bool`, the identity and the swap are two distinct unordered
endomorphisms of `s2`. -/
theorem s2_id_ne_swap :
    ∃ i s : UHom s2 s2, i.f = (fun x => x) ∧ s.f = Bool.not ∧ i ≠ s := by
  let i : UHom s2 s2 := ⟨fun x => x, Or.inl ⟨rfl, rfl⟩, fun _ _ h => h⟩
  let s : UHom s2 s2 := ⟨Bool.not, Or.inr ⟨rfl, rfl⟩, fun x y hxy => swap_preserves_s2 x y hxy⟩
  refine ⟨i, s, rfl, rfl, ?_⟩
  intro e
  have ef : i.f false = s.f false := congrArg (fun k : UHom s2 s2 => k.f false) e
  simp [i, s] at ef

/-- No unordered endomorphism of `d2` is the swap. -/
theorem d2_swap_not_uhom : ¬ ∃ h : UHom d2 d2, h.f = Bool.not := by
  intro ⟨h, hf⟩
  have image := h.hr false true d2.w
  rw [hf] at image
  have : D2 true false := by simpa [d2] using image
  simp [D2] at this

end WitnessedDifference.UnorderedPointing
