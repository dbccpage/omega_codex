/- Constructive parts of the queue batch. The compatible-model family,
two-point cover, and maps transporting declarations are explicit inputs. -/
namespace Reasoning.QueueTerms

theorem disagreement_has_admissible_model {M : Type} {compatible admits : M → Prop}
    (h : ∃ m, compatible m ∧ admits m) :
    ¬ (∀ m, compatible m → ¬ admits m) := by
  rintro excluded
  obtain ⟨m, hm, witness⟩ := h
  exact excluded m hm witness

theorem successful_action_survives {M U : Type} {compatible : M → Prop}
    {reaches : M → U → Prop} (actual : M) (u : U) (h : compatible actual)
    (plan : reaches actual u) : ¬ (∀ m, compatible m → ¬ reaches m u) := by
  intro pruned
  exact pruned actual h plan

theorem distinct_readouts {X V : Type} (d : X → V) {a p : X} {z o : V}
    (ha : d a = z) (hp : d p = o) (hne : z ≠ o) : d a ≠ d p ∧ a ≠ p := by
  have distinct : d a ≠ d p := fun e => hne (ha.symm.trans (e.trans hp))
  exact ⟨distinct, fun e => distinct (congrArg d e)⟩

/-- Each witness merges the two source names after omitting one term. -/
theorem readout_deletion_models :
    (∃ d : Unit → Bool, d () = true ∧ false ≠ true ∧ d () = d ()) ∧
    (∃ d : Unit → Bool, d () = false ∧ false ≠ true ∧ d () = d ()) ∧
    (∃ d : Unit → Unit, d () = () ∧ d () = () ∧ d () = d ()) := by
  exact ⟨⟨fun _ => true, rfl, by decide, rfl⟩,
         ⟨fun _ => false, rfl, by decide, rfl⟩, ⟨id, rfl, rfl, rfl⟩⟩

theorem unique_partner {X : Type} {a b : X} (cover : ∀ x, x = a ∨ x = b)
    (f g : X → X) (hf : ∀ x, f x ≠ x) (hg : ∀ x, g x ≠ x) (x : X) :
    f x = g x := by
  rcases cover x with hx | hx <;> subst x
  · rcases cover (f a) with h | h
    · exact False.elim (hf a h)
    · rcases cover (g a) with k | k
      · exact False.elim (hg a k)
      · exact h.trans k.symm
  · rcases cover (f b) with h | h
    · rcases cover (g b) with k | k
      · exact h.trans k.symm
      · exact False.elim (hg b k)
    · exact False.elim (hf b h)

theorem compare_on_two {X : Type} {a b : X} (distinct : a ≠ b)
    (cover : ∀ x, x = a ∨ x = b) (x y : X) : x = y ∨ x ≠ y := by
  rcases cover x with rfl | rfl <;> rcases cover y with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr distinct
  · exact Or.inr fun e => distinct e.symm
  · exact Or.inl rfl

theorem transport_link {X Y V : Type} (s : X → Y) (r : Y → X)
    (leftInv : ∀ x, r (s x) = x) (f : X → V) (x y : X) :
    f x = f y ↔ (f ∘ r) (s x) = (f ∘ r) (s y) := by
  simp only [Function.comp_apply, leftInv]

#print axioms disagreement_has_admissible_model
#print axioms successful_action_survives
#print axioms distinct_readouts
#print axioms readout_deletion_models
#print axioms unique_partner
#print axioms compare_on_two
#print axioms transport_link
end Reasoning.QueueTerms
