import Gln.Reciprocity.FontaineMazur.Character.Constituents.TraceField
import Gln.Reciprocity.FontaineMazur.Character.Lattice.Trace
import Gln.Reciprocity.FontaineMazur.Boxes.Ground.Main

namespace FontaineMazurTheory.Character

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ}
  {H : Subgroup Gal(Ω/ℚ)} {w : ℕ} {τ τ' : Gal(Ω/ℚ) → PadicAlgCl ℓ}

theorem IsArithmetic.of_isSummand (h : IsArithmetic bad H w τ) (sum : IsSummand H τ' τ) : IsArithmetic bad H w τ' := by
  rcases eq_or_ne τ 0 with rfl | ne
  · have : translates (0 : Gal(Ω/ℚ) → PadicAlgCl ℓ) = ⊥ := Submodule.span_eq_bot.2 (Set.forall_mem_range.2 fun _ => rfl)
    obtain rfl : τ' = 0 := this.le sum.mem_translates
    exact h
  obtain ⟨W, -, frob, stages⟩ := Boxes.exists_frobeniusSetting_stage (Ω := Ω) bad
  obtain ⟨σ⟩ := nonempty_complexEmbedding ℓ
  obtain ⟨B, _, c, T, hT, -⟩ := h.exists_isTraceOf ne σ ⊥ one_pos W fun hφ => frob ▸ hφ
  refine hT.isArithmetic_summand (fun _ _ => by rw [frob]) (fun n => ?_) sum
  obtain ⟨S, level, -⟩ := stages (T.level (n + 1)) ⟨inferInstance, hT.isOpen_level _, hT.inertia_le_level _⟩
  refine ⟨S, ?_⟩
  rw [level, T.rep.kernel_eq_inf_congruence]
  exact le_inf (T.level_anti n.succ_pos) fun _ hk => (T.level_anti n.le_succ hk).1.1

end FontaineMazurTheory.Character
