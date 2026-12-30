import Gln.Reciprocity.FontaineMazur.Boxes.Reading.Defs
import Gln.Reciprocity.FontaineMazur.Boxes.Digits.Levels

noncomputable section

open Function FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Boxes

variable {B : Base} {Ω Ω' α : Type} {t n : ℕ} {ξ : Ω → B.Torus} {Z : Ω → α}

def FillsGiven (t : ℕ) (ξ : Ω → B.Torus) (Z : Ω → α) : Prop :=
  ∀ a : B.Torus, B.ϖ ^ t • a = 0 → ∃ σ : Equiv.Perm Ω, ∀ x, ξ (σ x) = ξ x + a ∧ Z (σ x) = Z x

theorem FillsGiven.fills (h : FillsGiven t ξ Z) : Fills t ξ := fun a ha => (h a ha).imp fun _ h x => (h x).1

theorem FillsGiven.mono (h : FillsGiven n ξ Z) (le : t ≤ n) : FillsGiven t ξ Z := fun a ha => h a (B.pow_smul_eq_zero_mono ha le)

theorem FillsGiven.add (h : FillsGiven t ξ Z) (k : α → B.Torus) : FillsGiven t (fun x => ξ x + k (Z x)) Z := fun a ha => (h a ha).imp fun _ h x => by simp [h x, add_right_comm]

theorem FillsGiven.round (h : FillsGiven t ξ Z) (le : t ≤ n) : FillsGiven t (fun x => B.round n (ξ x)) Z := fun a ha => (h a ha).imp fun _ h x => by simp [h x, B.round_add _ (B.pow_smul_eq_zero_mono ha le)]

theorem Fills.mono (h : Fills n ξ) (le : t ≤ n) : Fills t ξ := fun a ha => h a (B.pow_smul_eq_zero_mono ha le)

theorem Fills.add_const (h : Fills t ξ) (a : B.Torus) : Fills t fun x => ξ x + a := fun b hb => (h b hb).imp fun _ h x => by simp only [h x, add_right_comm]

theorem Fills.round (h : Fills t ξ) (le : t ≤ n) : Fills t fun x => B.round n (ξ x) := fun a ha => (h a ha).imp fun _ h x => by simp [h x, B.round_add _ (B.pow_smul_eq_zero_mono ha le)]

theorem Fills.comp_equiv (h : Fills t ξ) (e : Ω' ≃ Ω) : Fills t fun x => ξ (e x) := fun a ha => (h a ha).elim fun σ h => ⟨e.trans (σ.trans e.symm), fun x => by simp [h]⟩

theorem fillsGiven_snd {ζ : Ω × Ω' → B.Torus} (h : ∀ d, Fills t fun x => ζ (x, d)) : FillsGiven t ζ Prod.snd := fun a ha => by
  choose σ hσ using fun d => h d a ha
  exact ⟨Equiv.prodCongrLeft σ, fun x => ⟨hσ x.2 x.1, rfl⟩⟩

theorem fillsGiven_fst {ζ : Ω × Ω' → B.Torus} (h : ∀ x, Fills t fun d => ζ (x, d)) : FillsGiven t ζ Prod.fst := fun a ha => by
  choose σ hσ using fun d => h d a ha
  exact ⟨Equiv.prodCongrRight σ, fun x => ⟨hσ x.1 x.2, rfl⟩⟩

theorem Fills.comp_fst (h : Fills t ξ) : Fills t fun x : Ω × Ω' => ξ x.1 := (fillsGiven_snd fun _ => h).fills

theorem Fills.comp_snd (h : Fills t ξ) : Fills t fun x : Ω' × Ω => ξ x.2 := (fillsGiven_fst fun _ => h).fills

theorem Fills.add_snd (h : Fills t ξ) (k : Ω' → B.Torus) : Fills t fun x : Ω × Ω' => ξ x.1 + k x.2 := (fillsGiven_snd fun d => h.add_const (k d)).fills

theorem Fills.sub_snd (h : Fills t ξ) (k : Ω' → B.Torus) : Fills t fun x : Ω × Ω' => ξ x.1 - k x.2 := by simpa only [sub_eq_add_neg] using h.add_snd fun d => -k d

theorem fills_of_translate [AddGroup Ω] (h : ∀ a : B.Torus, B.ϖ ^ t • a = 0 → ∃ y, ∀ x, ξ (x + y) = ξ x + a) :
    Fills t ξ := fun a ha => (h a ha).elim fun y h => ⟨Equiv.addRight y, h⟩

section

variable {M : Type} [AddCommGroup M] [Module B.Adic M] {l : M →ₗ[B.Adic] B.Adic}

theorem fillsGiven_read (onto : Surjective l) (le : t ≤ n) :
    FillsGiven t (B.read n l) fun f => B.gen ^ t • f := fun a ha => by
  obtain ⟨f, rfl⟩ := B.exists_read_eq onto ha
  refine ⟨Equiv.addRight (B.levelChange₃ M t n f), fun x => ⟨by simp [B.read_levelChange₃ le], ?_⟩⟩
  simp only [Equiv.coe_addRight, smul_add, ← map_smul, B.gen_pow_smul, map_zero, add_zero]

theorem fills_read (onto : Surjective l) (le : t ≤ n) : Fills t (B.read n l) := (fillsGiven_read onto le).fills

end

variable [Finite Ω] [Nonempty Ω]

theorem Fills.isUniform_round (h : Fills t ξ) : IsUniform fun x => B.round t (ξ x) := isUniform_of_forall_exists fun x y => by
  obtain ⟨σ, hσ⟩ := h.round le_rfl (B.round t (ξ y) - B.round t (ξ x)) (by simp [smul_sub])
  exact ⟨σ, σ.injective, fun z hz => (hσ z).trans (by simp [hz])⟩

theorem Fills.logRange_round (h : Fills t ξ) : logRange (fun x => B.round t (ξ x)) = t * B.unit := by
  rw [← B.log_card_digits, ← logRange_of_injective (B.read_injective t), logRange, logRange]
  congr 4
  refine subset_antisymm (Set.range_subset_iff.2 fun x => B.exists_read_eq surjective_id (by simp))
    (Set.range_subset_iff.2 fun d => ?_)
  obtain ⟨x⟩ := ‹Nonempty Ω›
  obtain ⟨σ, hσ⟩ := h.round le_rfl (B.read t .id d - B.round t (ξ x)) (by simp [smul_sub])
  exact ⟨σ x, (hσ x).trans (by simp)⟩

theorem FillsGiven.isIndependent (h : FillsGiven t ξ Z) (hZ : IsUniform Z) :
    IsIndependent (fun x => B.round t (ξ x)) Z := by
  have move (x y : Ω) := h.round le_rfl (B.round t (ξ y) - B.round t (ξ x)) (by simp [smul_sub])
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · obtain ⟨σ, hσ⟩ := move y x
    exact ⟨σ y, (hσ y).1.trans (by simp), (hσ y).2⟩
  choose σ hσ using fun d : B.Digits t => h.round le_rfl (B.read t .id d) (by simp)
  dsimp only at hσ
  have card (x : Ω) : Nat.card (B.Digits t) *
      Nat.card {z // (B.round t (ξ z), Z z) = (B.round t (ξ x), Z x)} = Nat.card {z // Z z = Z x} := by
    rw [← Nat.card_prod]
    refine Nat.card_eq_of_bijective (fun a => ⟨σ a.1 a.2, (hσ ..).2.trans (Prod.mk.inj a.2.2).2⟩) ⟨?_, ?_⟩
    · rintro ⟨d, a, ha⟩ ⟨d', b, hb⟩ eq
      replace eq : σ d a = σ d' b := congrArg Subtype.val eq
      obtain rfl : d = d' := B.read_injective t (by
        simpa [hσ, (Prod.mk.inj ha).1, (Prod.mk.inj hb).1] using congrArg (fun z => B.round t (ξ z)) eq)
      simpa using eq
    · rintro ⟨z, hz⟩
      obtain ⟨d, hd⟩ := B.exists_read_eq (n := t) (l := .id) surjective_id
        (a := B.round t (ξ z) - B.round t (ξ x)) (by simp [smul_sub])
      obtain ⟨a, rfl⟩ := (σ d).surjective z
      rw [(hσ d a).1] at hd
      exact ⟨(d, ⟨a, Prod.ext (by grind) ((hσ d a).2.symm.trans hz)⟩), rfl⟩
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos ((card x).trans ((hZ x y).trans (card y).symm))

end FontaineMazurTheory.Boxes
