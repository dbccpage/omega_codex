import Gln.Results.AllFields.ProperMotives.Steps
import Gln.Results.AllFields.ProperMotives.EndomorphismLifts

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace MainClauses.ArithmeticGeometry.Complete

theorem IsPeriodic.exists_idempotent {M : Type*} [Monoid M] {e : M} (h : IsPeriodic e) : ∃ N, 0 < N ∧ IsIdempotentElem (e ^ N) := by
  obtain ⟨a, b, lt, eq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => e ^ n) Set.mem_range_self h
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have key (n : ℕ) : e ^ (a + (p + 1) * n) = e ^ a := by
    induction n with
    | zero => rw [mul_zero, add_zero]
    | succ n ih => rw [mul_add_one, ← add_assoc, pow_add, ih, ← pow_add, ← add_assoc, ← eq]
  refine ⟨(p + 1) * (a + 1), by positivity, ?_⟩
  have s : (p + 1) * (a + 1) = p * (a + 1) + 1 + a := by ring
  change e ^ _ * e ^ _ = e ^ _
  calc e ^ ((p + 1) * (a + 1)) * e ^ ((p + 1) * (a + 1))
      = e ^ (p * (a + 1) + 1) * e ^ (a + (p + 1) * (a + 1)) := by rw [← pow_add, ← pow_add, ← add_assoc, ← s]
    _ = e ^ ((p + 1) * (a + 1)) := by rw [key, ← pow_add, ← s]

theorem Periodic.exists_closed {X : Scheme.{0}} [X.IsSeparated] {e : End X} (h : IsPeriodic e) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ X) (δ : End Z) (N : ℕ) (r : X ⟶ Z), IsClosedImmersion i ∧ δ ≫ i = i ≫ e ∧ IsOfFinOrder δ ∧ r ≫ i = (e ^ N : End X) := by
  obtain ⟨N, pos, idem⟩ := h.exists_idempotent
  obtain ⟨ε, hε⟩ : ∃ ε : X ⟶ X, ε = (e ^ N : End X) := ⟨_, rfl⟩
  have sq : ε ≫ ε = ε ≫ 𝟙 X := by
    rw [Category.comp_id]
    subst hε
    exact idem
  have comm : e ≫ ε = ε ≫ e := by
    subst hε
    exact (pow_succ e N).symm.trans (pow_succ' e N)
  have fix : equalizer.ι ε (𝟙 X) ≫ ε = equalizer.ι ε (𝟙 X) := (equalizer.condition _ _).trans (Category.comp_id _)
  have w : (equalizer.ι ε (𝟙 X) ≫ e) ≫ ε = (equalizer.ι ε (𝟙 X) ≫ e) ≫ 𝟙 X :=
    ((Category.assoc _ _ _).trans (congrArg _ comm)).trans <| ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e) fix)).trans (Category.comp_id _).symm
  refine ⟨_, equalizer.ι ε (𝟙 X), equalizer.lift _ w, N, equalizer.lift ε sq, inferInstance, equalizer.lift_ι _ _,
    isOfFinOrder_iff_pow_eq_one.2 ⟨N, pos, (cancel_mono (equalizer.ι ε (𝟙 X))).1 ?_⟩, (equalizer.lift_ι _ _).trans hε⟩
  refine (Lift.pow_comp _ (equalizer.lift_ι _ w) N).trans ?_
  exact ((congrArg _ hε).symm.trans fix).trans (Category.id_comp _).symm

theorem periodic : St_Finite → St_Periodic := by
  intro fin k P hP A h
  have := A.proper
  have : A.X.IsSeparated := ⟨by
    rw [← terminal.comp_from A.f]
    infer_instance⟩
  obtain ⟨Z, i, δ, N, r, _, w, ord, fac⟩ := Periodic.exists_closed h
  let B : Pair k := ⟨Z, i ≫ A.f, δ, Lift.base i w A.comm, inferInstance⟩
  let V : A.X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have keeps : A.Keeps V := by
    rintro _ hx ⟨z, rfl⟩
    exact hx ⟨_, Lift.apply i w z⟩
  have leaves : A.Leaves V := ⟨N, eq_bot_iff.2 fun x hx => (hx ⟨r x, (r.comp_apply i x).symm.trans (congrArg (fun g : A.X ⟶ A.X => g x) fac)⟩).elim⟩
  exact hP.mid A B i V ⊤ (i ⁻¹ᵁ ⊤) ⟨rfl, w⟩ ⟨‹_›, Set.compl_eq_univ_sdiff _, rfl⟩ keeps le_top (hP.free A V keeps (.inr leaves))
    (fin k P hP B ord _ fun _ _ => trivial)

end MainClauses.ArithmeticGeometry.Complete
