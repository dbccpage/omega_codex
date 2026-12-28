import Aleph.«0.2.4.0.6.Observation»
import Aleph.«0.4.4.0.99.PresentationRelativity»
import Aleph.«1.2.0.0.43.RetentionAndRefusal»

/-! The domain of a decoder determines where agreement with a readout fixes it. -/
set_option autoImplicit false
namespace OmegaCodexEschaton.FactorDomains

open OmegaCodexEschaton.Observation
universe u v w
variable {X : Type u} {Q : Type v} {Y : Type w}

def ReportImage (p : X → Q) := {y : Q // ∃ x, p x = y}

def inImage (p : X → Q) (x : X) : ReportImage p := ⟨p x, x, rfl⟩

theorem quotient_factor_iff (p : X → Q) (f : X → Y) :
    (∃ F : ObsQuotient (kernelObs p) → Y, ∀ x, F (project _ x) = f x) ↔
      OmegaCodex.ReadoutDescent.Descends p f :=
  descends_iff (kernelObs p) f

/-- The archive's arbitrary-image construction selects a witness of realization. -/
theorem image_factor_iff (p : X → Q) (f : X → Y) :
    (∃ F : ReportImage p → Y, ∀ x, F (inImage p x) = f x) ↔
      OmegaCodex.ReadoutDescent.Descends p f := by
  constructor
  · rintro ⟨F, hF⟩ x y hxy
    exact (hF x).symm.trans ((congrArg F (Subtype.ext hxy)).trans (hF y))
  · intro agreement
    refine ⟨fun q => f (Classical.choose q.property), fun x => ?_⟩
    exact agreement _ x (Classical.choose_spec (inImage p x).property)

theorem image_factor_unique (p : X → Q) (f : X → Y) (F G : ReportImage p → Y)
    (hF : ∀ x, F (inImage p x) = f x) (hG : ∀ x, G (inImage p x) = f x) : F = G := by
  funext ⟨q, x, hx⟩
  subst q
  exact (hF x).trans (hG x).symm

theorem section_factor (p : X → Q) (f : X → Y) (s : Q → X) (hs : ∀ q, p (s q) = q)
    (h : OmegaCodex.ReadoutDescent.Descends p f) : ∀ x, f (s (p x)) = f x :=
  fun x => (OmegaCodex.ReadoutDescent.factor_of_descends p f s hs h x).symm

theorem section_factor_unique (p : X → Q) (f : X → Y) (s : Q → X) (hs : ∀ q, p (s q) = q)
    (F : Q → Y) (hF : ∀ x, F (p x) = f x) : F = f ∘ s := by
  funext q
  exact (congrArg F (hs q)).symm.trans (hF (s q))

/-- The finite decoder needs a comparison on reports and a fallback answer. -/
theorem list_factor_iff {H V S : Type} [DecidableEq V]
    (D : List H) (p : H → V) (f : H → S) (fallback : S) :
    (∃ g : V → S, ∀ x ∈ D, g (p x) = f x) ↔
      ∀ x ∈ D, ∀ y ∈ D, p x = p y → f x = f y :=
  OmegaCodex.RetentionAndRefusal.oq06_history_report_criterion_fin D p f fallback

theorem factor_unique_on_image (D : List X) (p : X → Q) (f : X → Y) (F G : Q → Y)
    (hF : ∀ x ∈ D, F (p x) = f x) (hG : ∀ x ∈ D, G (p x) = f x) :
    ∀ x ∈ D, F (p x) = G (p x) :=
  fun x hx => (hF x hx).trans (hG x hx).symm

theorem factor_not_unique_off_image :
    ∃ (D : List Nat) (p f F G : Nat → Nat),
      (∀ x ∈ D, F (p x) = f x) ∧ (∀ x ∈ D, G (p x) = f x) ∧ F ≠ G := by
  refine ⟨[0], id, id, id, fun n => if n = 5 then 6 else n, fun _ _ => rfl, ?_, ?_⟩
  · intro x hx
    have h : x = 0 := List.mem_singleton.mp hx
    subst x
    rfl
  · intro h
    exact absurd (congrFun h 5) (by decide)

#print axioms ReportImage
#print axioms inImage
#print axioms quotient_factor_iff
#print axioms image_factor_iff
#print axioms image_factor_unique
#print axioms section_factor
#print axioms section_factor_unique
#print axioms list_factor_iff
#print axioms factor_unique_on_image
#print axioms factor_not_unique_off_image

end OmegaCodexEschaton.FactorDomains
