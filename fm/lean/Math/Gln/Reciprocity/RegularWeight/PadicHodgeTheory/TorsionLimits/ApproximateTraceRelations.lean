import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement MvPolynomial Filter Topology TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra
noncomputable section
namespace EichlerShimuraIwahori.TraceRelationDenseExtension
variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem approximate_trace_relation_extra_variables {H : Subgroup G} {J : Type} [Fintype J] {ρ : J → Rep N (Ol l)} {r : Rep N (Ol l)}
    {b : J → ℕ → Ol l} {a : ℕ → Ol l} {D : Set G} {m : ℕ} (hD : D ⊆ H) (hc : (H : Set G) ⊆ closure D)
    (hρ : ∀ j, IsRep H (ρ j)) (hr : IsRep H r)
    (h : ∀ Q : MvPolynomial (D ⊕ ℕ) (Ol l), (∀ j, eval (Sum.elim (fun g : D => (ρ j g).val.trace) (b j)) Q = 0) →
      (l : Ol l) ^ m ∣ eval (Sum.elim (fun g : D => (r g).val.trace) a) Q) :
    ∃ ε > 0, ∀ Q : MvPolynomial ((H : Set G) ⊕ ℕ) (Ol l),
      (∀ j, ‖((eval (Sum.elim (fun g : (H : Set G) => (ρ j g).val.trace) (b j)) Q : Ol l) : Ql l)‖ < ε) →
      ‖((eval (Sum.elim (fun g : (H : Set G) => (r g).val.trace) a) Q : Ol l) : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ m := by
  obtain ⟨δ, d0, hδ⟩ := UnitarySimilitudeShimura.IdempotentLifting₂.bound _ _ m h
  refine ⟨δ, d0, fun Q hQ => ?_⟩
  have nb : ∀ g : (H : Set G), (𝓝[D] (g : G)).NeBot := fun g => mem_closure_iff_nhdsWithin_neBot.1 (hc g.2)
  let P : G → MvPolynomial (D ⊕ ℕ) (Ol l) := fun g => if a : g ∈ D then X (Sum.inl ⟨g, a⟩) else 0
  let F := Filter.pi fun g : (H : Set G) => 𝓝[D] (g : G)
  let B : (Set.Elem (H : Set G) → G) → (Set.Elem (H : Set G) ⊕ ℕ) → MvPolynomial (D ⊕ ℕ) (Ol l) :=
    fun d => Sum.elim (fun g => P (d g)) (fun n => X (Sum.inr n))
  have key : ∀ (x : Rep N (Ol l)) (bx : ℕ → Ol l), IsRep H x → Tendsto (fun d =>
      ‖((eval (Sum.elim (fun g : D => (x g).val.trace) bx) (bind₁ (B d) Q) : Ol l) : Ql l)‖) F
      (𝓝 ‖((eval (Sum.elim (fun g : (H : Set G) => (x g).val.trace) bx) Q : Ol l) : Ql l)‖) := by
    intro x bx hx
    simp only [UnitarySimilitudeShimura.IdempotentLifting₂.eval_bind]
    refine (UnitarySimilitudeShimura.IdempotentLifting₂.tend (fun i => ?_) Q).norm
    rcases i with g | n
    · have hcont : ContinuousOn (fun g => (((x g).val.trace : Ol l) : Ql l)) H := by
        simp only [← gen_tr]
        exact (continuous_id.matrix_trace).comp_continuousOn hx.2
      refine Tendsto.comp (g := fun d =>
        ((eval (Sum.elim (fun g : D => (x g).val.trace) bx) (P d) : Ol l) : Ql l)) ?_ (tendsto_eval_pi _ g)
      exact Tendsto.congr' (eventually_nhdsWithin_of_forall fun d hd => by simp [P, hd])
        ((hcont g g.2).mono hD).tendsto
    · simp [B]
  refine le_of_tendsto (key r a hr) ?_
  filter_upwards [eventually_all.2 fun j => (key _ (b j) (hρ j)).eventually_lt_const (hQ j)] with d hd
  exact hδ _ fun j => hd j

end EichlerShimuraIwahori.TraceRelationDenseExtension
end
