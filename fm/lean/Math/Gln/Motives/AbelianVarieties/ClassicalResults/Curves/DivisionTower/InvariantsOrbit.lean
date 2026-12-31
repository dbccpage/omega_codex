import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Polynomial

theorem exists_smul_of_eq_on_invariants (k : Type*) {B H R : Type*} [Field k] [Infinite k] [CommRing B] [Algebra k B]
    [Group H] [Finite H] [MulSemiringAction H B] [CommRing R] [IsDomain R]
    (hk : ∀ (h : H) (c : k), h • algebraMap k B c = algebraMap k B c) (α β : B →+* R)
    (e : ∀ f, (∀ h : H, h • f = f) → α f = β f) : ∃ h : H, ∀ f, α f = β (h • f) := by
  cases nonempty_fintype H
  let p : H → Subspace k B := fun h =>
    { carrier := {f | α f = β (h • f)}
      zero_mem' := by simp
      add_mem' := fun {a b} (ha : α a = β (h • a)) (hb : α b = β (h • b)) => by
        change α (a + b) = β (h • (a + b))
        rw [smul_add, map_add, map_add, ha, hb]
      smul_mem' := fun c a (ha : α a = β (h • a)) => by
        change α (c • a) = β (h • (c • a))
        rw [Algebra.smul_def c, smul_mul', hk, map_mul, map_mul, ha, e _ fun h => hk h c] }
  have cover : ⋃ h, (p h : Set B) = Set.univ := by
    refine Set.eq_univ_of_forall fun f => ?_
    have h1 : (MulSemiringAction.charpoly H f).map α = (MulSemiringAction.charpoly H f).map β := by
      ext n
      rw [coeff_map, coeff_map]
      exact e _ (MulSemiringAction.smul_coeff_charpoly f n)
    have h2 : ((MulSemiringAction.charpoly H f).map α).eval (α f) = 0 := by
      rw [eval_map, eval₂_at_apply, MulSemiringAction.eval_charpoly, map_zero]
    rw [h1, MulSemiringAction.charpoly_eq, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff] at h2
    obtain ⟨h, -, hh⟩ := h2
    refine Set.mem_iUnion.2 ⟨h, ?_⟩
    change α f = β (h • f)
    simpa [sub_eq_zero] using hh
  obtain ⟨h, hh⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ cover
  exact ⟨h, fun f => (hh.ge Submodule.mem_top : f ∈ p h)⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r : ℕ}

abbrev DeckGroup (ℓ g j : ℕ) := Multiplicative (HomologyBasisIndex g → ZMod (ℓ ^ j))

def DeckGroup.lift {j : ℕ} (b : DeckGroup ℓ g j) : HomologyBasisIndex g → ℤ_[ℓ] := fun k => ((b.toAdd k).val : ℕ)

theorem DeckGroup.toZModPow_lift {j : ℕ} (b : DeckGroup ℓ g j) (k) : PadicInt.toZModPow j (b.lift k) = b.toAdd k := by
  rw [DeckGroup.lift, map_natCast, ZMod.natCast_zmod_val]

namespace Generic'
variable {C : Tower ℓ g r} {d : ℕ} {δ : Qbar[X]} (G : Generic' C d δ)

abbrev deckAction (j : ℕ) : MulSemiringAction (DeckGroup ℓ g j) (C.level j) where
  smul b f := ⟨C.deck b.lift f, G.deck_mem _ f.2⟩
  one_smul f := Subtype.ext <| by
    change C.deck _ f.1 = f.1
    rw [G.deck_congr (b := 0) f.2 fun k => by simp [DeckGroup.toZModPow_lift], G.deck_zero, AlgEquiv.one_apply]
  mul_smul a b f := Subtype.ext <| by
    change C.deck _ f.1 = C.deck _ (C.deck _ f.1)
    rw [G.deck_deck]
    exact G.deck_congr f.2 fun k => by simp [DeckGroup.toZModPow_lift]
  smul_zero b := Subtype.ext (map_zero (C.deck b.lift))
  smul_add b f f' := Subtype.ext (map_add (C.deck b.lift) f.1 f'.1)
  smul_one b := Subtype.ext (map_one (C.deck b.lift))
  smul_mul b f f' := Subtype.ext (map_mul (C.deck b.lift) f.1 f'.1)

include G in
theorem mem_level_zero {j : ℕ} {f : C.A} (hf : f ∈ C.level j) (h : ∀ b : DeckGroup ℓ g j, C.deck b.lift f = f) :
    f ∈ C.level 0 := Tower.mem_level.2 fun a => by
  refine .trans (G.deck_congr hf fun k => ?_) (h (.ofAdd fun k => PadicInt.toZModPow j (a k)))
  simp [DeckGroup.toZModPow_lift]

end Generic'

variable (ℓ g r)

theorem lOrbit : LOrbit ℓ g r := fun C d δ G R _ _ j α β e => by
  let _ := G.deckAction j
  obtain ⟨b, hb⟩ := exists_smul_of_eq_on_invariants Qbar (H := DeckGroup ℓ g j)
    (fun b c => Subtype.ext ((C.deck b.lift).commutes c)) α (β.comp (C.level j).val.toRingHom)
    fun f hf => e f (G.mem_level_zero f.2 fun b => congrArg Subtype.val (hf b))
  exact ⟨b.lift, hb⟩

end AbelianMotives.ClassicalResults₂.Curves
