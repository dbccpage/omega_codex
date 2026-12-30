import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.IntermediateStatements
import Gln.Results.Clauses.AutomorphicForms.TwistedDescent.CentralExtension
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Main

set_option autoImplicit false

namespace MainClauses.ArithmeticGeometry.Twist
open GeneralLinearForms.Unique (Cpt t_tate)

attribute [local instance] Split.top Split.grp Split.topGroup

theorem s_split : St_split := by
  intro G _ H c hG hH hc h
  let d := Split.normal c hc h
  haveI : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hH).isCompact
  haveI : CompactSpace (Split.Ext d) := inferInstanceAs (CompactSpace (Circle × H))
  haveI : T2Space (Split.Ext d) := inferInstanceAs (T2Space (Circle × H))
  haveI : SecondCountableTopology (Split.Ext d) := inferInstanceAs (SecondCountableTopology (Circle × H))
  let f : Split.Ext d →ₜ* G := (⟨H.subtype, continuous_subtype_val⟩ : H →ₜ* G).comp (Split.proj d)
  have hf : ∀ p, f p = 1 → p.2 = 1 := fun p hp => Subtype.ext hp
  have hr : Set.range f = H := Set.ext fun g => ⟨fun ⟨p, hp⟩ => hp ▸ p.2.2, fun hg => ⟨(1, ⟨g, hg⟩), rfl⟩⟩
  obtain ⟨ξ, hξ⟩ := t_tate G ⟨Split.Ext d⟩ f (Split.incl d) hG (hr ▸ hH)
    (Subgroup.ext fun p => ⟨fun hp => ⟨p.1, Prod.ext rfl (hf p hp).symm⟩, by rintro ⟨a, rfl⟩; rfl⟩)
    (fun p hp => Split.central d p (hf p hp))
    (fun z hz => congrArg Prod.fst (Split.derived_bot f (fun p hp => Split.central d p (hf p hp)) _ hz))
  obtain ⟨b, hb, e⟩ := Split.split d ξ hξ
  refine ⟨fun x => c 1 1 * b x, continuous_const.mul hb, fun x y => ?_⟩
  have e' : c x y / c 1 1 * b (x * y) = b x * b y := e x y
  rw [mul_mul_mul_comm, ← e', mul_assoc, ← mul_assoc (c 1 1) (_ / _), mul_div_cancel, mul_left_comm]

end MainClauses.ArithmeticGeometry.Twist
