import Gln.GaussianModel.SteinbergForms.Lifting.Defs
import Mathlib.Algebra.FreeAlgebra.Cardinality
import Mathlib.Algebra.Algebra.Subalgebra.Directed

namespace SteinbergForms.Canonical.Model

open Filter Lifting

variable {R : Type} [Ring R] [Algebra ℚ R]

variable (R) in
abbrev algebras : Filter (Subalgebra ℚ R) := countableGenerate (.range fun a : R => {B | a ∈ B})

theorem eventually_mem (a : R) : ∀ᶠ B in algebras R, a ∈ B := CountableGenerateSets.basic ⟨a, rfl⟩

theorem exists_subalgebra {P : R → Subalgebra ℚ R → Prop} (h : ∀ a, ∀ᶠ B in algebras R, P a B) : ∃ B : Subalgebra ℚ R, Countable B ∧ ∀ a ∈ B, P a B := by
  have {T} (m : T ∈ algebras R) : ∃ X : Set R, X.Countable ∧ ∀ B : Subalgebra ℚ R, X ⊆ B → B ∈ T := by
    induction m with
    | basic m => obtain ⟨a, rfl⟩ := m; exact ⟨{a}, by simp⟩
    | univ => exact ⟨∅, by simp⟩
    | superset _ l h => exact h.imp fun _ h => ⟨h.1, fun B k => l (h.2 B k)⟩
    | sInter c _ h => choose! X x h using h; exact ⟨_, c.biUnion x, fun B l T m => h T m B (Set.iUnion₂_subset_iff.1 l T m)⟩
  choose X x h using fun a => this (h a)
  have count {X : Set R} (c : X.Countable) : (Algebra.adjoin ℚ X : Set R).Countable :=
    Cardinal.le_aleph0_iff_set_countable.1 ((Algebra.cardinalMk_adjoin_le ℚ X).trans (sup_le (sup_le Cardinal.mk_le_aleph0 c.le_aleph0) le_rfl))
  let B (k : ℕ) : Subalgebra ℚ R := k.rec (Algebra.adjoin ℚ ∅) fun _ B => Algebra.adjoin ℚ (B ∪ ⋃ a ∈ B, X a)
  have c (k : ℕ) : (SetLike.coe (B k : Subalgebra ℚ R)).Countable := by
    induction k with
    | zero => exact count Set.countable_empty
    | succ _ c => exact count (c.union (c.biUnion fun a _ => x a))
  have e := Subalgebra.coe_iSup_of_directed (monotone_nat_of_le_succ (f := B) fun _ _ m => Algebra.subset_adjoin (.inl m)).directed_le
  refine ⟨iSup B, (e ▸ Set.countable_iUnion c : (↑(iSup B) : Set R).Countable), fun a m => h a _ fun b i => ?_⟩
  obtain ⟨k, m⟩ := Set.mem_iUnion.1 (e.le m)
  exact le_iSup B (k + 1) (Algebra.subset_adjoin (.inr (Set.mem_biUnion m i)))

theorem eventually_exists {ι : Type} [Countable ι] {P : (ι → R) → Prop} : (∃ t, P t) → ∀ᶠ B : Subalgebra ℚ R in algebras R, ∃ t : ι → B, P (t ·)
  | ⟨t, h⟩ => (eventually_countable_forall.2 fun i => eventually_mem (t i)).mono fun _ m => ⟨fun i => ⟨_, m i⟩, h⟩

theorem eventually_witness {P : R → Prop} : (∃ t, P t) → ∀ᶠ B : Subalgebra ℚ R in algebras R, ∃ t : B, P t
  | ⟨t, h⟩ => (eventually_mem t).mono fun _ m => ⟨⟨t, m⟩, h⟩

theorem exists_witnesses {Λ : Type} [Countable Λ] {ι : Λ → Type} [∀ l, Countable (ι l)] (P : ∀ l, R → (ι l → R) → Prop) {Λ' : Type} [Countable Λ'] (P' : Λ' → R → R → Prop)
    {Q : Subalgebra ℚ R → Prop} (h : ∀ᶠ B in algebras R, Q B) : ∃ B : Subalgebra ℚ R, Countable B ∧ Q B ∧ (∀ l (a : B), (∃ t, P l a t) → ∃ t : _ → B, P l a (t ·)) ∧
      ∀ l (a : B), (∃ t, P' l a t) → ∃ t : B, P' l a t :=
  let ⟨B, c, k⟩ := exists_subalgebra fun a => h.and ((eventually_countable_forall.2 fun l => eventually_imp_distrib_left.2 (eventually_exists (P := P l a))).and
    (eventually_countable_forall.2 fun l => eventually_imp_distrib_left.2 (eventually_witness (P := P' l a))))
  ⟨B, c, (k 0 (zero_mem _)).1, fun l a => (k a a.2).2.1 l, fun l a => (k a a.2).2.2 l⟩

open Exp (order term)
open scoped NNRat

instance instCountableNNRat : Countable ℚ≥0 := NNRat.coe_injective.countable

theorem exists_countable {n q : ℕ} {Y : Scheme n} (γ : Y.Cut q) : ∃ (Y' : Scheme n) (γ' : Y'.Cut q) (f : Y'.B →+* Y.B), Countable Y'.B ∧
    (∀ e, f (Y'.mono e) = Y.mono e) ∧ f γ'.ϖ = γ.ϖ ∧ ∀ p t w, ∀ s ∈ γ'.ideal p t w, f s ∈ γ.ideal p t w := by
  have : Countable (Exp n) := inferInstance
  have _ (N : ℕ) : Countable (Fin N → Exp n) := inferInstance
  have : Countable Weight := inferInstance
  obtain ⟨N, inc⟩ := γ.incidence
  simp only [iSup_bool_eq, Submodule.mem_sup] at inc
  choose! δ pos lt c mem σ s τ t e using inc
  obtain ⟨B, count, ⟨mono, ϖ, has⟩, gen, div⟩ := exists_witnesses (Λ := Σ N M : ℕ, (Fin (N + 1) → Exp n) × (Fin (M + 1) → Exp n) × Weight) (ι := fun l => Fin (l.1 + 1))
    (fun l s t => (∀ j, t j ∈ Y.form l.2.2.2.2 (order l.2.2.2.1 + (l.1 + 1) • order l.2.2.1)) ∧ s = ∑ j, Y.mono (l.2.2.1 j) * t j) (fun w s r => r ∈ Y.sec w ∧ s = γ.ϖ * r)
    ((eventually_countable_forall.2 fun e => eventually_mem (Y.mono e)).and ((eventually_mem γ.ϖ).and (eventually_countable_forall.2 fun ε => eventually_all.2 fun i =>
      (eventually_all.2 fun k => eventually_mem (c ε i k)).and ((eventually_mem (σ ε i)).and (eventually_mem (τ ε i))))))
  let Y' : Scheme n := {
    B
    form w φ := (Y.form w φ).comap B.val.toLinearMap
    form_anti w _ _ l := Submodule.comap_mono (Y.form_anti w l)
    mul_mem h k := Y.mul_mem h k
    mono e := ⟨_, mono e⟩
    mono_zero := Subtype.ext Y.mono_zero
    mono_add _ _ := Subtype.ext (Y.mono_add ..)
    mono_comm e s := Subtype.ext (Y.mono_comm e s)
    mono_mem := Y.mono_mem
    generates P Q _ _ a b s m := (gen ⟨_, _, P, Q, _⟩ s (Y.generates P Q a b s m)).imp fun _ h => ⟨h.1, Subtype.ext (by simpa using h.2)⟩ }
  exact ⟨Y', {
    ϖ := ⟨_, ϖ⟩
    ϖ_mem := γ.ϖ_mem
    ϖ_comm s := Subtype.ext (γ.ϖ_comm s.1)
    ideal p t w := (γ.ideal p t w).comap B.val.toLinearMap
    ideal_zero p w := congrArg _ (γ.ideal_zero p w)
    ideal_anti p w _ _ l := Submodule.comap_mono (γ.ideal_anti p w l)
    mul_mem h k := γ.mul_mem h k
    cover {_ _ _ s t} h k := (div _ (s * t) (γ.cover h k)).imp fun _ h => ⟨h.1, Subtype.ext h.2⟩
    incidence := ⟨N, fun ε p => ⟨_, pos ε p, lt ε p, fun i => ⟨fun k => ⟨_, (has ε i).1 k⟩, mem ε p i, SetLike.le_def.1 iSup_bool_eq.ge (Submodule.mem_sup.2
      ⟨⟨_, (has ε i).2.1⟩, s ε p i, ⟨_, (has ε i).2.2⟩, t ε p i, Subtype.ext (by simpa [Y'] using e ε p i)⟩)⟩⟩⟩ }, B.val.toRingHom, count, fun _ => rfl, rfl, fun _ _ _ _ => id⟩

end SteinbergForms.Canonical.Model
