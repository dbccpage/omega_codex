import Gln.Motives.AbelianVarieties.Weights.Representation.Basic
import Gln.Motives.AbelianVarieties.Weights.Representation.Eigenvalues
import Gln.Motives.AbelianVarieties.ChevalleyTensorProducts

noncomputable section
namespace Weights.Rep
open Weights.Statement Motives.Galois Module AbelianMotives.ChevalleyTensorSemisimple

variable {k G V U : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup U] [Module k U] [FiniteDimensional k U] {ρ : Representation k G V} {τ : Representation k G U}

variable [IsAlgClosed k] [CharZero k]

theorem semisimple_tprod (h : ρ.IsSemisimpleRepresentation) (h' : τ.IsSemisimpleRepresentation) :
    (ρ.tprod τ).IsSemisimpleRepresentation :=
  Semisimple.tprod h h'

theorem semisimple_dual (h : ρ.IsSemisimpleRepresentation) : ρ.dual.IsSemisimpleRepresentation :=
  semisimple_of_hasCoeffsIn h (hasCoeffsIn_dual_self ρ)

theorem semisimple_extPow (h : ρ.IsSemisimpleRepresentation) (n : ℕ) : (extPow ρ n).IsSemisimpleRepresentation :=
  semisimple_of_hasCoeffsIn h (coeff_extPow_mem (hasCoeffsIn_self ρ) n)

omit [FiniteDimensional k V] [IsAlgClosed k] [CharZero k] in
theorem mem_part_linHom {f : End k V} : f ∈ part 1 (ρ.linHom ρ) ↔ ∀ g v, f (ρ g v) = ρ g (f v) := by
  simp only [part, Submodule.mem_iInf, End.mem_eigenspace_iff, MonoidHom.one_apply, one_smul, LinearMap.ext_iff]
  exact forall_congr' fun g => ⟨fun h v => by simpa using (h (ρ g v)).symm, fun h v => by simp [← h]⟩

theorem one_le_multiplicityOf_linHom [Nontrivial V] (ρ : Representation k G V) :
    1 ≤ multiplicityOf (ρ.linHom ρ) (1 : G →* k) := by
  refine le_trans (Submodule.one_le_finrank_iff.2 ((Submodule.ne_bot_iff _).2 ⟨1, ?_, one_ne_zero⟩)) (finrank_part_le _ _)
  exact mem_part_linHom.2 fun _ _ => rfl

theorem irreducible_iff (ρ : Representation k G V) :
    ρ.IsIrreducible ↔ multiplicityOf (ρ.linHom ρ) (1 : G →* k) = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra k G) ρ.asModule
    refine le_antisymm ?_ (one_le_multiplicityOf_linHom ρ)
    rw [multiplicityOf_semisimple (semisimple_of_hasCoeffsIn (π := ρ) inferInstance
      (hasCoeffsIn_linHom (hasCoeffsIn_self ρ))), ← finrank_span_singleton (K := k) (one_ne_zero (α := End k V))]
    refine Submodule.finrank_mono fun f hf => Submodule.mem_span_singleton.2 ?_
    obtain ⟨c, hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2
      ⟨f, fun g => LinearMap.ext (mem_part_linHom.1 hf g)⟩
    exact ⟨c, congrArg (·.toLinearMap) hc⟩
  have : Nontrivial V := by
    have := h ▸ multiplicityOf_le_finrank (ρ.linHom ρ) 1
    rw [finrank_linearMap] at this
    exact nontrivial_of_finrank_pos (R := k) (Nat.pos_of_mul_pos_left this)
  have : Nontrivial (Subrepresentation ρ) := ⟨⊥, ⊤, fun e => bot_ne_top (congrArg Subrepresentation.toSubmodule e)⟩
  refine ⟨fun S => ?_⟩
  by_contra! hS
  have := Submodule.nontrivial_iff_ne_bot.2 (Subrepresentation.toSubmodule_injective.ne hS.1)
  have := Submodule.Quotient.nontrivial_iff.2 (Subrepresentation.toSubmodule_injective.ne hS.2)
  rw [multiplicityOf_add (ρ := ρ.linHom S.toRepresentation) (ρ' := ρ.linHom (quot S)),
    multiplicityOf_add (τ := ρ.linHom S.toRepresentation) (ρ := S.toRepresentation.linHom S.toRepresentation)
      (ρ' := (quot S).linHom S.toRepresentation),
    multiplicityOf_add (τ := ρ.linHom (quot S)) (ρ := S.toRepresentation.linHom (quot S))
      (ρ' := (quot S).linHom (quot S))] at h
  · have := one_le_multiplicityOf_linHom S.toRepresentation
    have := one_le_multiplicityOf_linHom (quot S)
    omega
  all_goals intro g; simp only [Representation.char_linHom, character_eq_add S]; ring

end Weights.Rep
