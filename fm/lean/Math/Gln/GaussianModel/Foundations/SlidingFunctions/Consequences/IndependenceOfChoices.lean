import Gln.GaussianModel.Foundations.Statement.RiemannHypothesisMotives
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Basic

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Systems
open scoped Classical
variable {G G' : Type} [Group G] [Group G'] {H : Subgroup G} {f : G → ℂ}

theorem isIrreducible_comp {X Y : Type} {n} {ρ : X → Matrix (Fin n) (Fin n) ℂ} {e : Y → X} (s : e.Surjective) : IsIrreducible (ρ ∘ e) ↔ IsIrreducible ρ := by
  simp only [IsIrreducible, IsStable, s.forall, Function.comp]

theorem isSemisimple_of_irreducible {X : Type} {n} {ρ : X → Matrix (Fin n) (Fin n) ℂ} (h : IsIrreducible ρ) : IsSemisimple ρ := fun V s => by
  obtain rfl | rfl := h.2 V s
  exacts [⟨⊤, by simp [IsStable], isCompl_bot_top⟩, ⟨⊥, by simp [IsStable], isCompl_top_bot⟩]

theorem isChar_trace {n : Type} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n ℂ) : IsChar ⊤ fun g => (ρ g).trace :=
  isChar_of (fun g => ρ g) ρ.map_one (by simp) (by simp) fun _ => rfl

theorem isIrr_trace {n} {ρ : G →* Matrix (Fin n) (Fin n) ℂ} (h : IsIrreducible ρ) : IsIrr ⊤ fun g => (ρ g).trace :=
  ⟨n, ρ.comp (Subgroup.subtype ⊤), (isIrreducible_comp (ρ := ρ) (e := ((↑) : (⊤ : Subgroup G) → G)) fun g => ⟨⟨g, trivial⟩, rfl⟩).2 h, char_eq (by simp) fun _ => rfl⟩

variable [Calculus]

theorem splits_pieces (c : IsChar H f) (e : G' ≃* H) : Splits (fun g => f (e g)) ((pieces H f).map fun (u : G → ℂ) g => u (e g)) := by
  refine ⟨funext fun g => by rw [← congrFun c.sum_pieces, Pi.multiset_sum_apply, Pi.multiset_sum_apply, Multiset.map_map]; rfl, Multiset.forall_mem_map_iff.2 fun u m => ?_⟩
  obtain ⟨d, ρ, i, rfl⟩ := isIrr_of_mem m
  exact ⟨d, ρ.comp e.toMonoidHom, (isIrreducible_comp (ρ := ρ) (e := e) e.surjective).2 i, funext fun g => char_coe ρ (e g)⟩

theorem splits_iff (c : IsChar H f) (e : G' ≃* H) {s} : Splits (fun g => f (e g)) s ↔ s = (pieces H f).map fun (u : G → ℂ) g => u (e g) := by
  refine ⟨fun ⟨sum, irr⟩ => ?_, fun h => h ▸ splits_pieces c e⟩
  have (ψ) (m : ψ ∈ s) : ∃ u, IsIrr H u ∧ ∀ g, u (e g) = ψ g := by
    obtain ⟨d, ρ, i, rfl⟩ := irr ψ m
    exact ⟨_, ⟨d, ρ.comp e.symm.toMonoidHom, (isIrreducible_comp e.symm.surjective).2 i, rfl⟩, by simp⟩
  choose! up irr eq using this
  have : f = (s.map up).sum := funext fun σ => by
    rw [Pi.multiset_sum_apply, Multiset.map_map]
    by_cases m : σ ∈ H
    · obtain ⟨g, rfl⟩ : ∃ g, (e g).1 = σ := ⟨e.symm ⟨σ, m⟩, by simp⟩
      rw [← congrFun sum g, Pi.multiset_sum_apply]
      exact congrArg _ (Multiset.map_congr rfl fun ψ m => (eq ψ m g).symm)
    · exact (c.eq_zero m).trans (Multiset.sum_eq_zero (Multiset.forall_mem_map_iff.2 fun ψ i => (irr ψ i).isChar.eq_zero m)).symm
  rw [this, Characters.pieces_sum (Multiset.forall_mem_map_iff.2 irr), Multiset.map_map]
  exact s.map_id.symm.trans (Multiset.map_congr rfl fun ψ m => (funext (eq ψ m)).symm)

theorem occurrences_eq (c : IsChar H f) (e : G' ≃* H) (X) : occurrences (fun g => f (e g)) X = (pieces H f).countP fun u => (fun g => u (e g)) ∈ X := by
  rw [occurrences, (splits_iff c e).1 (Classical.epsilon_spec ⟨_, (splits_iff c e).2 rfl⟩), Multiset.countP_map, Multiset.countP_eq_card_filter]

theorem occurrences_single (c : IsChar ⊤ f) (u) : occurrences f {u} = mult ⊤ f u :=
  (occurrences_eq c Subgroup.topEquiv.symm _).trans (Multiset.countP_congr rfl fun _ _ => propext eq_comm)

theorem choices : Choices where
  splits G _ d ρ := ⟨_, (splits_iff (isChar_trace ρ) Subgroup.topEquiv.symm).2 rfl, fun _ => (splits_iff (isChar_trace ρ) Subgroup.topEquiv.symm).1⟩
  frobenius _ _ := Ideals.isFrobAt_frobAt
  good k _ ℓ _ S := ⟨S.eventually_goodAt, fun 𝔭 σ good h => by
    replace good := System.goodAt_iff.1 good
    obtain ⟨g, i⟩ := Ideals.isFrobAt_exists_conj h (Ideals.isFrobAt_frobAt 𝔭)
    replace i := @Ideals.inInertiaAt_inInertia k ‹_› _ _ _ i
    have conj {M : Type} [Monoid M] (ρ : k.fixingSubgroup →* M) (e : ρ ((g * σ * g⁻¹)⁻¹ * frobAt 𝔭) = 1) : IsConj (ρ σ) (ρ (frobAt 𝔭)) :=
      ρ.eq_iff.2 e ▸ ρ.map_isConj (isConj_iff.2 ⟨g, rfl⟩)
    exact ⟨conj S.ρ.toMonoidHom (good.unramified i).2, fun ι U => conj U.ρ <|
      (mem_kernel_char (isSemisimple_of_irreducible U.irreducible)).1 (((good.isGood ι).of_mem (S.isChar ι) U.char_mem).le i.mem)⟩⟩

end GaussianFoundations.SlidingFunctions.Consequences
