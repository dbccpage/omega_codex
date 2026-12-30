import Gln.GaussianModel.Foundations.SlidingFunctions.Assembly.Tower
import Gln.GaussianModel.Foundations.SlidingFunctions.Assembly.Ideals
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Recurrence.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Main

namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Systems Polynomial Filter
open GaussianFoundations.Integers (Cover)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : GaussianFoundations.Integers.Theta L} {F : Frobenii Θ.primes} {Z : Flow}

variable (F) in
def Finally (P : ∀ Z, Extension Θ F Z → Prop) : Prop := ∃ (Z₀ : Flow) (M₀ : Cover Θ Z₀), ∀ Z E, M₀.field ≤ E.field → P Z E

theorem Finally.mono {P Q} (h : Finally F P) (l : ∀ Z E, P Z E → Q Z E) : Finally F Q :=
  let ⟨_, M, h⟩ := h; ⟨_, M, fun _ _ k => l _ _ (h _ _ k)⟩

theorem Coefs.int_eq_of {ℓ : ℕ} [Fact ℓ.Prime] {S S' : System ⊥ ℓ} {M M' : Coefs ℓ} (o : M.IsModuleOfSystem S) (o' : M'.IsModuleOfSystem S') (e : S.f = S'.f) :
    M.int M.f 0 = M'.int M'.f 0 := funext fun σ => by
  have : M.form 0 σ ⬝ᵥ M.f = M'.form 0 σ ⬝ᵥ M'.f := Subtype.ext ((o σ).trans (e ▸ (o' σ).symm))
  classical
  exact congrArg (fun x : ℤ_[ℓ] => if h : ∃ a : ℤ, x = a then h.choose else 0) this

namespace Ground
variable (G : Ground Θ F)
include G

theorem finally_true : Finally F fun _ _ => True := let ⟨_, M, _⟩ := G.extension; ⟨_, M, fun _ _ _ => trivial⟩

theorem finally_all {I : Type} [Countable I] {P : I → ∀ Z, Extension Θ F Z → Prop} (h : ∀ i, Finally F (P i)) :
    Finally F fun Z E => ∀ i, P i Z E := by
  cases isEmpty_or_nonempty I
  · exact G.finally_true.mono fun _ _ _ => isEmptyElim
  obtain ⟨e, s⟩ := exists_surjective_nat I
  choose Z M h using h
  obtain ⟨_, E, l⟩ := G.exists_extension _ fun n => M (e n)
  exact ⟨_, E.toCover, fun _ _ k => s.forall.2 fun n => h _ _ _ ((l n).trans k)⟩

theorem exists_of_finally {P} (h : Finally F P) : ∃ Z E, P Z E :=
  let ⟨_, M, h⟩ := h
  let ⟨_, E, l⟩ := G.exists_extension _ fun _ => M
  ⟨_, E, h _ _ (l 0)⟩

theorem finally_returns_of_recurs {ℓ r : ℕ} [Fact ℓ.Prime] {M : Coefs ℓ} {β Q} (h : M.RecurrenceHypothesis r β Q) : Finally F fun _ E => E.RecurrenceConclusion M r β := by
  obtain ⟨_, E, -⟩ := G.exists_of_finally G.finally_true
  have := G.readings
  obtain ⟨R, ⟨c⟩⟩ := exists_lead L ℓ
  have B : Frame M := Classical.arbitrary _
  have := ladder (G.tower E) c h.integral
  have := box_theorem (G.tower E) c B
  exact G.recurrence_theorem E c B h

theorem finally_forall_returns_of_recurs (ℓ : ℕ) : Finally F fun _ E =>
    ∀ [Fact ℓ.Prime] (S : System ⊥ ℓ) (M : Coefs ℓ) (r β Q), M.IsModuleOfSystem S → M.RecurrenceHypothesis r β Q → E.RecurrenceConclusion M r β := by
  by_cases prime : Fact ℓ.Prime; swap
  · exact G.finally_true.mono fun _ _ _ h => absurd h prime
  let I := {f | ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k) (S : System k ℓ), S.f = f}
  have := (Calculus.countable ℓ).to_subtype
  have := (Algebraic.countable ℤ ℂ).to_subtype
  have key (i : I × ℕ × ℕ × {z : ℂ | IsAlgebraic ℤ z}) : Finally F fun _ E => ∀ (S : System ⊥ ℓ) (M : Coefs ℓ) (Q), S.f = i.1 → M.IsModuleOfSystem S →
      M.RecurrenceHypothesis i.2.1 (Real.logb i.2.2.1 ‖i.2.2.2.1‖) Q → E.RecurrenceConclusion M i.2.1 (Real.logb i.2.2.1 ‖i.2.2.2.1‖) := by
    by_cases! h : ∃ (S : System ⊥ ℓ) (M : Coefs ℓ) (Q : _), S.f = i.1 ∧ M.IsModuleOfSystem S ∧ M.RecurrenceHypothesis i.2.1 (Real.logb i.2.2.1 ‖i.2.2.2.1‖) Q
    · obtain ⟨S, M, Q, e, o, h⟩ := h
      refine (G.finally_returns_of_recurs h).mono fun _ E r S' M' _ e' o' _ => ?_
      rwa [Frobenius.RecurrenceConclusion, ← Coefs.int_eq_of o o' (e.trans e'.symm)]
    · exact G.finally_true.mono fun _ _ _ S M Q e o r => absurd r (h S M Q e o)
  refine (G.finally_all key).mono fun _ E h _ S M r β Q o R => ?_
  obtain ⟨p, q, u, n⟩ := ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOfPred_prime).and_eventually (M.unramified.and (eventually_ne_atTop ℓ))).exists
  have g : M.Good p := ⟨q, n, u q⟩
  obtain ⟨z, m⟩ : ∃ z, z ∈ (Q p).aroots ℂ := Multiset.card_pos_iff_exists_mem.1 (by
    rw [IsAlgClosed.card_aroots_eq_natDegree, R.natDegree g]; exact R.pos)
  obtain rfl : Real.logb p ‖z‖ = β := by rw [R.norm_root g z m, Real.logb_rpow (mod_cast q.pos) (mod_cast q.ne_one)]
  exact h (⟨_, _, _, S, rfl⟩, r, p, ⟨z, _, mem_aroots.1 m⟩) S M Q rfl o R

theorem sections : IntegerTraces ∧ Relations ∧ Weights :=
  let ⟨_, E, _⟩ := G.exists_of_finally G.finally_true
  have := G.readings
  ⟨(G.tower E).hasIntegerTraces, (G.tower E).hasRelations, (G.tower E).hasWeights⟩

theorem finally_packets : Finally F fun _ E => HasPackets (G.tower E) := by
  obtain ⟨i, _, _⟩ := G.sections
  have := i.facts
  have := G.readings
  refine (G.finally_all G.finally_forall_returns_of_recurs).mono fun _ E h => ?_
  let T := G.tower E
  have : Packets.Earlier T :=
    { lead ℓ _ := exists_lead L ℓ
      space c _ i := have := ladder T c i; inferInstance
      coherence c M i _ p := have := ladder T c i; T.hasCoherence c M p
      means c _ i := have := ladder T c i; inferInstance
      every c M i _ := have := ladder T c i; have B : Frame M := Classical.arbitrary _; have := box_theorem T c B; T.everyPrime c B
      recurrentFamilyOfRecurs o _ r := h _ _ _ _ _ _ o r }
  exact T.hasPackets

theorem mainTheorems : FrobeniusSystemProperties Θ F where
  extensions := by
    obtain ⟨Z₁, M₁, h⟩ := G.extension
    obtain ⟨Z₂, M₂, k⟩ := G.finally_packets
    obtain ⟨_, E, l⟩ := G.exists_extension (fun n => n.casesOn Z₁ fun _ => Z₂) fun n => n.casesOn M₁ fun _ => M₂
    exact ⟨_, E.toCover, fun Z M m => ⟨h Z M ((l 0).trans m), fun E e => (k Z E (e ▸ (l 1).trans m)).theorems⟩⟩
  ideals E := (G.tower E).forIdeals
  marks ℓ _ := have := G.readings; ⟨(exists_lead L ℓ).nonempty, fun R => R.nonempty_lead⟩
  basis S := S.exists_basis
  colours {Z} E := by
    refine ⟨fun x y (e : Z.real x.1 * x.2 = Z.real y.1 * y.2) => ?_, fun z => ⟨(Z.pos z, ⟨Z.phase z, Z.pos_phase z, ?_⟩), Z.real_mul_phase z⟩⟩
    · have p : x.1 = y.1 := by simpa [Z.pos_mul, Z.pos_real, Z.mem_ker.1 x.2.2.1, Z.mem_ker.1 y.2.2.1] using congrArg Z.pos e
      exact Prod.ext p (by simpa [p] using e)
    · exact IntermediateField.fixingSubgroup_bot.ge (Subgroup.mem_top _)

end GaussianFoundations.SlidingFunctions.Ground
