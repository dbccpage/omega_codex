import Gln.Motives.AbelianVarieties.Weights.Representation.Basic

namespace Weights.Rep
open Weights.Statement

variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem multiplicityOf_eq_card (ρ : Representation k G V) (ψ : G →* k) {n : ℕ} (s : Fin (n + 1) → Subrepresentation ρ)
    (h0 : s 0 = ⊥) (h1 : s (.last n) = ⊤) (h : ∀ i : Fin n, s i.castSucc ⋖ s i.succ) :
    multiplicityOf ρ ψ = Nat.card {i : Fin n // ∀ σ, ∀ v ∈ s i.succ, ρ σ v - ψ σ • v ∈ s i.castSucc} := by
  classical
  apply le_antisymm
  · obtain ⟨A, B, lt, le, act⟩ := chain_multiplicityOf ρ ψ
    have ex (j) : ∃ i : Fin n, B j ⊓ s i.castSucc ≤ A j ∧ ¬ B j ⊓ s i.succ ≤ A j := by
      by_contra! c
      have all (i) : B j ⊓ s i ≤ A j := Fin.induction (by simp [h0]) c i
      exact (lt j).not_ge (by simpa [h1] using all (.last n))
    choose f f1 f2 using ex
    have out (j) : ¬ B j ⊓ s (f j).succ ≤ s (f j).castSucc := fun l => f2 j ((le_inf inf_le_left l).trans (f1 j))
    have gen {i : Fin n} {X} (hX : ¬ X ⊓ s i.succ ≤ s i.castSucc) {v} (hv : v ∈ s i.succ) :
        ∃ x ∈ X.toSubmodule, ∃ y ∈ (s i.castSucc).toSubmodule, x + y = v := by
      rw [← ((h i).eq_or_eq le_sup_right (sup_le (inf_le_right (a := X)) (h i).le)).resolve_left
        (mt sup_eq_right.1 hX)] at hv
      obtain ⟨x, hx, e⟩ := Submodule.mem_sup.1 hv
      exact ⟨x, hx.1, e⟩
    have inj : Function.Injective f := .of_lt_imp_ne fun j j' l e => f2 j' fun v hv => by
      obtain ⟨x, hx, y, hy, rfl⟩ := gen (i := f j') (X := A j')
        (e ▸ fun c => out j ((inf_le_inf_right _ (le j j' l)).trans c)) hv.2
      exact (A j').toSubmodule.add_mem hx
        (f1 j' ⟨((B j').toSubmodule.add_mem_iff_right ((lt j').le hx)).1 hv.1, hy⟩)
    refine (Nat.card_fin _).ge.trans (Nat.card_le_card_of_injective (fun j => ⟨f j, fun σ v hv => ?_⟩)
      fun _ _ e => inj (congrArg Subtype.val e))
    obtain ⟨x, hx, y, hy, rfl⟩ := gen (out j) hv
    have st (X : Subrepresentation ρ) {u} (hu : u ∈ X.toSubmodule) : ρ σ u - ψ σ • u ∈ X.toSubmodule :=
      sub_mem (X.apply_mem_toSubmodule σ hu) (Submodule.smul_mem _ _ hu)
    have low : A j ⊓ s (f j).succ ≤ s (f j).castSucc := by_contra fun c => f2 j fun v hv => by
      obtain ⟨x, hx, y, hy, rfl⟩ := gen c hv.2
      exact (A j).toSubmodule.add_mem hx (f1 j ⟨((B j).toSubmodule.add_mem_iff_right ((lt j).le hx)).1 hv.1, hy⟩)
    rw [map_add, smul_add, add_sub_add_comm]
    exact (s _).toSubmodule.add_mem
      (low ⟨act j σ x hx, st _ (((s _).toSubmodule.add_mem_iff_left ((h _).le hy)).1 hv)⟩) (st _ hy)
  · let e := monoEquivOfFin {i : Fin n // ∀ σ, ∀ v ∈ s i.succ, ρ σ v - ψ σ • v ∈ s i.castSucc}
      Nat.card_eq_fintype_card.symm
    exact Chain.le ⟨fun j => s (e j).1.castSucc, fun j => s (e j).1.succ, fun j => (h _).lt,
      fun i j l => (Fin.monotone_iff_le_succ.2 fun i => (h i).le) (e.strictMono l), fun j => (e j).2⟩

end Weights.Rep
