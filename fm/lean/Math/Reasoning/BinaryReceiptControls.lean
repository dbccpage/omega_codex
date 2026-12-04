/-! Finite controls for the two-bit seed audit and the observer error census. -/
namespace Reasoning.BinaryReceiptControls

abbrev History := Bool × Bool
def result (h : History) := Bool.xor h.1 h.2

/-- OWE-3963. Any constant reset identifies two histories needing different answers. -/
theorem full_reset_merges {S : Type} (reset : History → S) (constant : ∀ a b, reset a = reset b) :
    ∃ a b, a ≠ b ∧ result a ≠ result b ∧ reset a = reset b :=
  ⟨(false,false), (false,true), by decide, by decide, constant _ _⟩

/-- OWE-3965. Swapping preserves XOR. Full reset loses it, while retaining
a result bit beside the reset state suffices to decode it. -/
theorem swap_and_reset {S : Type} (reset : History → S) (constant : ∀ a b, reset a = reset b) :
    (∀ a b, result (a,b) = result (b,a)) ∧
    (¬ ∃ decode : S → Bool, ∀ h, decode (reset h) = result h) ∧
    (∃ decode : S × Bool → Bool, ∀ h, decode (reset h, result h) = result h) := by
  refine ⟨by decide, ?_, ⟨Prod.snd, fun _ => rfl⟩⟩
  rintro ⟨decode, h⟩
  obtain ⟨a,b,_,diff,same⟩ := full_reset_merges reset constant
  exact diff ((h a).symm.trans ((congrArg decode same).trans (h b)))

/-- OWE-3964. The collapsed endpoints are the sole point of Unit. Each
displayed model satisfies the other two conditions and falsifies the deleted one. -/
theorem deletion_countermodels :
    (∃ (d : Unit → Bool) (z o : Bool), d () ≠ z ∧ d () = o ∧ z ≠ o) ∧
    (∃ (d : Unit → Bool) (z o : Bool), d () = z ∧ d () ≠ o ∧ z ≠ o) ∧
    (∃ (d : Unit → Bool) (z o : Bool), d () = z ∧ d () = o ∧ z = o) :=
  ⟨⟨fun _ => true, false, true, by decide, rfl, by decide⟩,
   ⟨fun _ => false, false, true, rfl, by decide, by decide⟩,
   ⟨fun _ => false, false, false, rfl, rfl, rfl⟩⟩

/-- OWE-4055. In an error row the report misses the witness and the forecast
matches memory. The ternary census permits a simultaneous memory and forecast fault. -/
theorem binary_and_ternary_faults :
    (∀ w b f r : Bool, r ≠ w → f = b → b ≠ w → f = r) ∧
    (∃ w b f r : Fin 3, r ≠ w ∧ f = b ∧ b ≠ w ∧ f ≠ r) := by
  exact ⟨by decide, ⟨1, 0, 0, 2, by decide, rfl, by decide, by decide⟩⟩

/-- OWE-4084. Every post-composition respects collisions of the supplied carrier map. -/
theorem no_downstream_refinement {X P R : Type} (carrier : X → P) (chain : P → R)
    {x y : X} (collision : carrier x = carrier y) : chain (carrier x) = chain (carrier y) :=
  congrArg chain collision

end Reasoning.BinaryReceiptControls
