import Gln.Reciprocity.FontaineMazur.RiemannHypothesisStatement
import Gln.Reciprocity.FontaineMazur.OrderOfPoleStatement

open Matrix

namespace FontaineMazurTheory

theorem exists_series_minimal {α : Type} [PartialOrder α] [OrderTop α] [WellFoundedLT α] [WellFoundedGT α]
    {stable : α → Prop} (top : stable ⊤) (a : α) :
    ∃ (n : ℕ) (W : ℕ → α), W 0 = a ∧ W n = ⊤ ∧ ∀ i < n, Minimal (fun U => W i < U ∧ stable U) (W (i + 1)) := by
  induction a using WellFoundedGT.induction with | _ a ih
  rcases eq_top_or_lt_top a with eq | lt
  · exact ⟨0, fun _ => a, rfl, eq, nofun⟩
  obtain ⟨b, hb⟩ := exists_minimal_of_wellFoundedLT (fun U => a < U ∧ stable U) ⟨⊤, lt, top⟩
  obtain ⟨n, W, rfl, last, step⟩ := ih b hb.1.1
  exact ⟨n + 1, fun | 0 => a | i + 1 => W i, rfl, last, fun | 0, _ => hb | i + 1, lt => step i (by omega)⟩

example {G : Type} [Group G] {ℓ r : ℕ} [Fact ℓ.Prime] (ρ : G →* GL (Fin r) (PadicAlgCl ℓ)) :
    ∃ (n : ℕ) (W : ℕ → Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ)), W 0 = ⊥ ∧ W n = ⊤ ∧
      ∀ i < n, Minimal (fun U => W i < U ∧ ∀ σ, ∀ v ∈ U, (ρ σ).val *ᵥ v ∈ U) (W (i + 1)) :=
  exists_series_minimal (by simp) ⊥

theorem RiemannHypothesisWithOrderOfPole.forPureRepresentations (h : RiemannHypothesisWithOrderOfPole) :
    RiemannHypothesisForPureRepresentations := by
  intro F E _ _ _ _ ℓ _ j ι w r ρ S P hρ polynomials integral pure
  obtain ⟨m, Λ, diff, prod, zeros, odd, even⟩ := h F E ℓ j ι w r ρ S P hρ polynomials integral pure
  refine ⟨m, Λ, diff, prod, zeros, fun hr irr => ?_⟩
  obtain ⟨k, hk | hk⟩ := w.even_or_odd'
  swap; · exact odd ⟨k, hk⟩
  have : NeZero r := ⟨by omega⟩
  rw [even k 1 (fun | 0 => ⊥ | _ + 1 => ⊤) hk rfl rfl fun
    | 0, _ => ⟨⟨bot_lt_top, fun _ _ _ => trivial⟩, fun U hU _ => ((irr U hU.2).resolve_left hU.1.ne').ge⟩]
  convert Set.ncard_empty ℕ
  refine Set.eq_empty_of_forall_notMem fun | 0, ⟨_, scalar⟩ => ?_
  have line := finrank_span_singleton (K := PadicAlgCl ℓ) (one_ne_zero (α := Fin r → PadicAlgCl ℓ))
  rcases irr (Submodule.span _ {1}) (fun σ v hv => by
    rw [sub_eq_zero.1 ((Submodule.mem_bot _).1 (scalar σ v trivial))]
    exact Submodule.smul_mem _ _ hv) with eq | eq <;> rw [eq] at line <;> simp [hr.ne'] at line

end FontaineMazurTheory
