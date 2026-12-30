import Gln.Reciprocity.FontaineMazur.Local.Transport.Invariants
import Gln.Reciprocity.FontaineMazur.Local.Transport.FarBoxes
import Gln.Reciprocity.FontaineMazur.Local.Towers.Main

namespace FontaineMazurTheory.Local

open Transport

theorem eigenvalueBound (Ω : Type) [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] (ℓ : ℕ) [Fact ℓ.Prime] :
    EigenvalueBound Ω ℓ := by
  refine eigenvalueBound_of_integralForm fun B bad w r R form q 𝔔 φ hq _ max mem frob α v i one fixed eq => ?_
  have := NeZero.of_pos i.pos
  obtain ⟨_, G, _, _, K, _, _, T, rank, -⟩ := exists_galoisTower Ω
  obtain ⟨Z⟩ := form.nonempty_farBoxes T q
  refine Z.exists_integer hq (.inl rank) (hasPeriod_of_invariant T (φ := φ) (V := .replicateCol (Fin 1) v)
    (V' := .replicateRow _ (Pi.single i 1)) (Φ := α • 1) hq max mem (by simpa [IsFrobeniusPow] using frob) ?_
    (fun ι h => ?_) ?_) (leftMul_scalar α) fun k => ?_
  · ext a b; obtain rfl := Subsingleton.elim a b; simp [one]
  · rw [← Matrix.replicateCol_mulVec, fixed ι h]
  · rw [← Matrix.replicateCol_mulVec, eq]; simp
  · rw [log_card_constants, Nat.cast_one, one_mul]
    gcongr
    exact le_mul_of_one_le_left B.unit_pos.le (Nat.one_le_cast.2 i.pos)

end FontaineMazurTheory.Local
