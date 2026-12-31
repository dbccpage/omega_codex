import Gln.Motives.AbelianVarieties.Weights.Representation.Basic
import Gln.GaussianModel.Foundations.Statement.RiemannHypothesisMotives

noncomputable section
namespace AbelianMotives.ModelBaseHypothesis
open Weights.Statement Weights.Rep Motives.Galois Module
open GaussianFoundations.SlidingFunctions.Consequences (Splits occurrences Choices)

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] {d : ℕ}

def ofMatrices (ρ : G →* Matrix (Fin d) (Fin d) k) : Representation k G (Fin d → k) where
  toFun g := Matrix.toLin' (ρ g)
  map_one' := by rw [map_one, Matrix.toLin'_one]; rfl
  map_mul' g h := by rw [map_mul, Matrix.toLin'_mul]; rfl

theorem character_ofMatrices (ρ : G →* Matrix (Fin d) (Fin d) k) (g : G) :
    (ofMatrices ρ).character g = (ρ g).trace :=
  Matrix.trace_toLin'_eq (ρ g)

def toMatrices (b : Basis (Fin d) k V) (ρ : Representation k G V) : G →* Matrix (Fin d) (Fin d) k where
  toFun g := LinearMap.toMatrix b b (ρ g)
  map_one' := by rw [map_one, LinearMap.toMatrix_one]
  map_mul' g h := by rw [map_mul, LinearMap.toMatrix_mul]

theorem toMatrices_apply (b : Basis (Fin d) k V) (ρ : Representation k G V) (g : G) :
    toMatrices b ρ g = LinearMap.toMatrix b b (ρ g) := rfl

theorem trace_toMatrices (b : Basis (Fin d) k V) (ρ : Representation k G V) (g : G) :
    (toMatrices b ρ g).trace = ρ.character g :=
  (LinearMap.trace_eq_matrix_trace k b (ρ g)).symm

theorem continuous_toMatrices [TopologicalSpace G] [TopologicalSpace k] (b : Basis (Fin d) k V)
    {ρ : Representation k G V} (h : IsContinuous ρ) : Continuous (toMatrices b ρ) :=
  continuous_matrix fun i j => (h (b j) (b.coord i)).congr fun g => (LinearMap.toMatrix_apply b b (ρ g) i j).symm

theorem coeff_irreducible {ρ : G →* Matrix (Fin d) (Fin d) k} (h : GaussianFoundations.SlidingFunctions.IsIrreducible ρ) (ψ : G →* k)
    (ne : ⇑ψ ≠ fun g => (ρ g).trace) : Coeff ψ (fun g => (ρ g).trace) 0 := by
  have simple (S : Subrepresentation (ofMatrices ρ)) : S = ⊥ ∨ S = ⊤ :=
    (h.2 S.toSubmodule fun g x hx => S.apply_mem_toSubmodule g hx).imp
      (fun e => Subrepresentation.toSubmodule_injective e) fun e => Subrepresentation.toSubmodule_injective e
  have c : Coeff ψ (ofMatrices ρ).character (finrank k (part ψ (ofMatrices ρ)) : k) :=
    coeff_trace_semisimple ψ (ofMatrices ρ) (semisimple_of_forall simple)
  rw [funext (character_ofMatrices ρ)] at c
  have act (g : G) (v : Fin d → k) (hv : v ∈ part ψ (ofMatrices ρ)) : ofMatrices ρ g v = ψ g • v :=
    End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hv g)
  have stable (W : Submodule k (Fin d → k)) (l : W ≤ part ψ (ofMatrices ρ)) : GaussianFoundations.SlidingFunctions.IsStable ρ W := by
    intro g x hx
    have m : ofMatrices ρ g x ∈ W := by
      rw [act g x (l hx)]
      exact W.smul_mem _ hx
    exact m
  rcases h.2 _ (stable _ le_rfl) with e | e
  · rwa [e, finrank_bot, Nat.cast_zero] at c
  refine (ne (funext fun g => ?_)).elim
  have v0 : (fun _ : Fin d => (1 : k)) ≠ 0 := fun z => one_ne_zero (congrFun z ⟨0, h.1⟩)
  have top : (k ∙ fun _ : Fin d => (1 : k)) = ⊤ :=
    (h.2 _ (stable _ (le_top.trans e.ge))).resolve_left (mt Submodule.span_singleton_eq_bot.1 v0)
  have one := finrank_span_singleton (K := k) v0
  rw [top, finrank_top] at one
  have all : ofMatrices ρ g = ψ g • (1 : End k (Fin d → k)) :=
    LinearMap.ext fun v => act g v (e.ge Submodule.mem_top)
  rw [← character_ofMatrices, Representation.character, all, map_smul, LinearMap.trace_one, one, Nat.cast_one,
    smul_eq_mul, mul_one]

open Classical in
theorem coeff_sum_irreducible (ψ : G →* k) (s : Multiset (G → k))
    (h : ∀ u ∈ s, ∃ (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) k), GaussianFoundations.SlidingFunctions.IsIrreducible ρ ∧ u = fun g => (ρ g).trace) :
    Coeff ψ s.sum (s.count ⇑ψ : k) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, ev_one ψ, fun x => by simp [ev]⟩
  | cons u s ih =>
    have ih := ih fun v m => h v (Multiset.mem_cons_of_mem m)
    obtain ⟨d, ρ, irr, e⟩ := h u (Multiset.mem_cons_self u s)
    have cl (σ τ : G) : u (σ * τ) = u (τ * σ) := by
      rw [e]
      simp only [map_mul]
      exact Matrix.trace_mul_comm _ _
    rw [Multiset.sum_cons]
    by_cases same : ⇑ψ = u
    · have c : Coeff ψ u 1 := ⟨1, ev_one ψ, fun x => by rw [mul_one, one_mul, same]⟩
      have n : (u ::ₘ s).count ⇑ψ = 1 + s.count ⇑ψ := by rw [same, Multiset.count_cons_self, add_comm]
      rw [n, Nat.cast_add, Nat.cast_one]
      exact c.add ih cl
    · have c : Coeff ψ u 0 := by
        rw [e] at same ⊢
        exact coeff_irreducible irr ψ same
      rw [Multiset.count_cons_of_ne same, ← zero_add (s.count ⇑ψ : k)]
      exact c.add ih cl

variable [FiniteDimensional k V]

open Classical in
theorem multiplicityOf_eq_count (j : k →+* ℂ) (ρ : Representation k G V) (ψ : G →* k) {s : Multiset (G → ℂ)}
    (h : Splits (fun g => j (ρ.character g)) s) : multiplicityOf ρ ψ = s.count fun g => j (ψ g) := by
  have a := coeff_map j (coeff_character ρ ψ)
  have b := coeff_sum_irreducible (j.toMonoidHom.comp ψ) s h.2
  rw [h.1] at b
  have cl : IsClassFun fun g => j (ρ.character g) := fun σ τ => congrArg j (isClassFun_character ρ σ τ)
  have e := coeff_unique cl a b
  rw [map_natCast, Nat.cast_inj] at e
  exact e

theorem exists_splits (c : Choices) (j : k →+* ℂ) (ρ : Representation k G V) :
    ∃ s, Splits (fun g => j (ρ.character g)) s := by
  have e : (fun g => j (ρ.character g)) =
      fun g => ((j.mapMatrix.toMonoidHom.comp (toMatrices (finBasis k V) ρ)) g).trace := funext fun g => by
    rw [← trace_toMatrices (finBasis k V)]
    exact AddMonoidHom.map_trace j _
  rw [e]
  exact (c.splits G _ _).exists

open Classical in
theorem occurrences_eq_multiplicityOf (c : Choices) (j : k →+* ℂ) (ρ : Representation k G V) (ψ : G →* k) :
    occurrences (fun g => j (ρ.character g)) {fun g => j (ψ g)} = multiplicityOf ρ ψ := by
  rw [multiplicityOf_eq_count j ρ ψ (Classical.epsilon_spec (exists_splits c j ρ)), occurrences,
    Multiset.countP_eq_card_filter, Multiset.count_eq_card_filter_eq]
  exact congrArg Multiset.card (@Multiset.filter_congr _ _ _ (_) (_) _ fun _ _ => eq_comm)

end AbelianMotives.ModelBaseHypothesis
