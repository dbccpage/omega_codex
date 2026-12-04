namespace Reasoning.ShadowAugmentation

variable {W S E V : Type} (s : W → S) (e : W → E) (v : W → V)

/-- A readout defined on every pair of reported values. -/
def Predicts : Prop :=
  ∃ f : S × E → V, ∀ w, f (s w, e w) = v w

theorem extra_separates (h : Predicts s e v) {a b : W}
    (hs : s a = s b) (hv : v a ≠ v b) : e a ≠ e b := by
  obtain ⟨f, hf⟩ := h
  intro he
  exact hv ((hf a).symm.trans ((congrArg f (Prod.ext hs he)).trans (hf b)))

theorem derived_extra_fails (d : S → E) {a b : W}
    (hs : s a = s b) (hv : v a ≠ v b) : ¬ Predicts s (d ∘ s) v := by
  intro h
  exact extra_separates s (d ∘ s) v h hs hv (congrArg d hs)

theorem successful_extra_is_independent (h : Predicts s e v) {a b : W}
    (hs : s a = s b) (hv : v a ≠ v b) : ¬ ∃ d : S → E, ∀ w, e w = d (s w) := by
  rintro ⟨d, hd⟩
  exact extra_separates s e v h hs hv ((hd a).trans ((congrArg d hs).trans (hd b).symm))

def pairSetoid : Setoid W where
  r a b := (s a, e a) = (s b, e b)
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- On the quotient of the observed pairs there are no unobserved fibres to fill. -/
theorem quotient_descent_iff [DecidableEq V] :
    (∃ f : Quotient (pairSetoid s e) → V, ∀ w, f (Quotient.mk _ w) = v w) ↔
      ∀ a b, s a = s b → v a ≠ v b → e a ≠ e b := by
  constructor
  · rintro ⟨f, hf⟩ a b hs hv he
    have hq : (Quotient.mk (pairSetoid s e) a) = Quotient.mk _ b :=
      Quotient.sound (show (s a, e a) = (s b, e b) from Prod.ext hs he)
    exact hv ((hf a).symm.trans ((congrArg f hq).trans (hf b)))
  · intro sep
    refine ⟨Quotient.lift v ?_, fun _ => rfl⟩
    intro a b hab
    change (s a, e a) = (s b, e b) at hab
    by_cases hv : v a = v b
    · exact hv
    · exact False.elim (sep a b (congrArg Prod.fst hab) hv (congrArg Prod.snd hab))

/-- Empty observations return the same report on the three words. Either extra
    predicate distinguishes a from ab, and their readings differ on aa. -/
theorem word_extensions_disagree :
    let base := fun (_ : List Bool) => ()
    let g := fun (w : List Bool) => w.contains true
    let f := fun (w : List Bool) => decide (1 < w.length)
    let a := [false]; let ab := [false, true]; let aa := [false, false]
    base a = base ab ∧ base a = base aa ∧
      g a ≠ g ab ∧ f a ≠ f ab ∧ g aa ≠ f aa := by decide

end Reasoning.ShadowAugmentation
