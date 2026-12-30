import Gln.GaussianModel.QuaternionForms.Length.Packing.Tensor
import Gln.GaussianModel.QuaternionForms.Length.Packing.ExactRingChange
import Gln.GaussianModel.QuaternionForms.Rings.Action.Constructions

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Set Function

variable {K ι : Type} [OpField K] [Fintype ι]

theorem exists_packHom [DecidableEq ι] [Nonempty ι] {R : Type} [NRing R] (c : K →ᵣ R) : ∃ ρ : Act (Matrix ι ι R) R, ρ.Unital ∧
    ∃ (e : K) (P : Packing e ι), P.Full ∧ ∀ a : ℕ → Matrix ι ι R, ∃ g : 𝔖, ∀ n, (e, P.inj, P.proj) ⫫ g • a n ∧ ρ (a n) = pack (P.map c) (P.map c) (g • a n) := by
  obtain ⟨e, P, -, -, full, -⟩ := exists_full K ι ()
  obtain ⟨f, l⟩ := exists_frame (e, P.inj, P.proj)
  obtain ⟨p, j, -, s, o, -, h⟩ := Act.exists_shift (apart_unit (z := f))
  have k (a : Matrix ι ι R) : move j a ⫫ (e, P.inj, P.proj) :=
    l.of_frame (apart_frame_iff.2 ((lies_move j (Nominal.lies a)).mono (image_subset_iff.2 fun s _ => o s)))
  refine ⟨⟨⟨⟨fun a => pack (P.map c) (P.map c) (moveHom j a), fun a b => ?_⟩, by simp only [map_zero, pack_zero], by simp only [map_add, pack_add, implies_true]⟩,
    _, countable_range p, fun g t a => ?_⟩, ⟨?_⟩, e, P, full, fun a => (exists_move_eq j a).imp fun g t n => ?_⟩
  · rw [map_mul]; exact pack_mul _ _ _ _ fun _ _ => (c.apart (entry_apart (apart_prod.1 (k b)).1).symm).comm
  · have := (l.mono s).fixed t
    simp only [Prod.smul_mk, Prod.mk.injEq, funext_iff, Pi.smul_apply] at this
    change pack _ _ (move j _) = g • pack _ _ (move j _)
    simp [move_smul j (h g t), pack, Finset.smul_sum, ← map_smul c, this]
  · exact (congrArg _ (map_one (moveHom j))).trans ((pack_one _).trans (full.map c))
  · rw [← Pi.smul_apply, ← t, map_move j (fun a : ℕ → Matrix ι ι R => a n) fun _ _ => rfl]; exact ⟨(k _).symm, rfl⟩

end QuaternionForms.Mx
