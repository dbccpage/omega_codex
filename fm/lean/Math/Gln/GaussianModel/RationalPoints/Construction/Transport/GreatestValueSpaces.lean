import Gln.GaussianModel.RationalPoints.Construction.Transport.QuotientSections
import Gln.GaussianModel.RationalPoints.Construction.Transport.Modules.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open LineBundle Lin.Sub Function
variable {k : Type} [Field k] [Ground k] {K : Lin} [Ranked K] [Module k K.M] {F G : Type} [Finite F] [Finite G] {z : F → tors k} {ξ : LineBundle (M k)}

variable (k K) in
structure SectionValueSpace where
  Mem (ξ : LineBundle (M k)) {F : Type} [Finite F] (z : F → tors k) : K.Sub F → Prop
  bot {ξ : LineBundle (M k)} {F : Type} [Finite F] {z : F → tors k} : Mem ξ z ⊥
  sup {ξ : LineBundle (M k)} {F : Type} [Finite F] {z : F → tors k} {Y Y'} : Mem ξ z Y → Mem ξ z Y' → Mem ξ z (Y ⊔ Y')
  map {ξ : LineBundle (M k)} {F G : Type} [Finite F] [Finite G] {z : F → tors k} {Y} (e : G → F) : Mem ξ z Y → Mem ξ (fun b => z (e b)) (Y.map (.pull e))
  mul {ξ η : LineBundle (M k)} {F : Type} [Finite F] {z : F → tors k} {Y g} : Mem ξ z Y → g ∈ η.sec → ∃ Y', Mem (ξ * η) z Y' ∧ ∀ x ∈ Y, (fun a => g (z a) • x a) ∈ Y'
  rk_le {ξ : LineBundle (M k)} {F : Type} [Finite F] {z : F → tors k} {Y} : Mem ξ z Y → Injective z → 0 < ξ.deg → rk Y ≤ ξ.deg
  exists_large {ξ : LineBundle (M k)} {F : Type} [Finite F] {z : F → tors k} : Injective z → 0 < ξ.deg → ξ.deg ≤ Nat.card F →
    ∃ Y, Mem ξ z Y ∧ ∀ {G : Type} [Finite G] {e : G → F}, Injective e → Nat.card G ≤ ξ.deg → Nat.card G ≤ rk (Y.map (.pull e))

structure Enough (ξ : LineBundle (M k)) (z : F → tors k) : Prop where
  inj : Injective z
  pos : 0 < ξ.deg
  le : ξ.deg ≤ Nat.card F

theorem exists_enough [CharZero k] (z : F → tors k) (pos : 0 < ξ.deg) :
    ∃ (G : Type) (_ : Finite G) (w : G → tors k) (e : F → G), Enough ξ w ∧ z = fun a => w (e a) := by
  obtain ⟨A, l, c⟩ := Infinite.exists_superset_card_eq (Set.finite_range z).toFinset _ (Nat.le_add_right _ ξ.deg.toNat)
  exact ⟨A, inferInstance, (↑), fun a => ⟨z a, l (by simp)⟩, ⟨Subtype.val_injective, pos, by rw [Nat.card_eq_finsetCard, c]; omega⟩, rfl⟩

omit [Ranked K] in
theorem map_pull_pull {H : Type} [Finite H] (Y : K.Sub F) (e : G → F) (f : H → G) : (Y.map (.pull e)).map (.pull f) = Y.map (.pull fun a => e (f a)) := by
  ext; simp

theorem Enough.le_rk (h : Enough ξ z) {Y : K.Sub F}
    (l : ∀ {G : Type} [Finite G] {e : G → F}, Injective e → Nat.card G ≤ ξ.deg → Nat.card G ≤ rk (Y.map (.pull e))) : ξ.deg ≤ rk Y := by
  obtain ⟨a, e⟩ := Int.eq_ofNat_of_zero_le h.pos.le
  simpa [e] using (l ((Finite.equivFin F).symm.injective.comp (Fin.castLE_injective (show a ≤ _ by simpa only [e, Nat.cast_le] using h.le))) (by simp [e])).trans (rk_map_le ..)

namespace SectionValueSpace
variable (V : SectionValueSpace k K) {Y : K.Sub F}

def full (ξ : LineBundle (M k)) (z : F → tors k) : K.Sub F := Classical.epsilon fun Y => V.Mem ξ z Y ∧ ξ.deg ≤ rk Y

theorem full_spec (h : Enough ξ z) : V.Mem ξ z (V.full ξ z) ∧ ξ.deg ≤ rk (V.full ξ z) :=
  Classical.epsilon_spec (p := fun Y => V.Mem ξ z Y ∧ ξ.deg ≤ rk Y) ((V.exists_large h.inj h.pos h.le).imp fun _ y => ⟨y.1, h.le_rk y.2⟩)

theorem le_full (h : Enough ξ z) (y : V.Mem ξ z Y) : Y ≤ V.full ξ z :=
  right_eq_sup.1 (eq_of_le_of_rk_le le_sup_right ((V.rk_le (V.sup y (V.full_spec h).1) h.inj h.pos).trans (V.full_spec h).2))

theorem eq_full (h : Enough ξ z) (y : V.Mem ξ z Y) (l : ξ.deg ≤ rk Y) : Y = V.full ξ z :=
  eq_of_le_of_rk_le (V.le_full h y) ((V.rk_le (V.full_spec h).1 h.inj h.pos).trans l)

theorem map_full {e : G → F} (h : Enough ξ z) (h' : Enough ξ fun b => z (e b)) : (V.full ξ z).map (.pull e) = V.full ξ fun b => z (e b) := by
  obtain ⟨Y, y, l⟩ := V.exists_large h.inj h.pos h.le
  refine V.eq_full h' (V.map e (V.full_spec h).1) (h'.le_rk fun i c => ?_)
  rw [map_pull_pull]
  exact (l ((Injective.of_comp (f := z) h'.inj).comp i) c).trans (rk_mono (map_mono _ (V.le_full h y)))

variable [CharZero k]

theorem exists_greatest (ξ : LineBundle (M k)) (z : F → tors k) : ∃ Y : K.Sub F, (ξ.deg ≤ 0 → Y = ⊥) ∧
    ∀ {G : Type} [Finite G] {w : G → tors k} (e : F → G), Enough ξ w → (z = fun a => w (e a)) → Y = (V.full ξ w).map (.pull e) := by
  rcases le_or_gt ξ.deg 0 with l | pos
  · exact ⟨⊥, fun _ => rfl, fun _ h => (h.pos.not_ge l).elim⟩
  obtain ⟨G, _, w, e, h, rfl⟩ := exists_enough z pos
  refine ⟨(V.full ξ w).map (.pull e), fun l => (pos.not_ge l).elim, fun {G'} _ w' e' h' q => ?_⟩
  obtain ⟨H, _, u, f, s, r⟩ := exists_enough (Sum.elim w w') pos
  obtain rfl : w = fun a => u (f (.inl a)) := funext fun a => congrFun r (.inl a)
  obtain rfl : w' = fun a => u (f (.inr a)) := funext fun a => congrFun r (.inr a)
  simp only [← V.map_full s h, ← V.map_full s h', map_pull_pull, fun a => s.inj (congrFun q a)]

@[irreducible] def greatest (ξ : LineBundle (M k)) (z : F → tors k) : K.Sub F := (V.exists_greatest ξ z).choose

theorem greatest_eq_bot (l : ξ.deg ≤ 0) : V.greatest ξ z = ⊥ := by rw [greatest]; exact (V.exists_greatest ξ z).choose_spec.1 l

theorem greatest_comp (h : Enough ξ z) (e : G → F) : V.greatest ξ (fun b => z (e b)) = (V.full ξ z).map (.pull e) := by
  rw [greatest]; exact (V.exists_greatest ξ _).choose_spec.2 e h rfl

theorem greatest_eq (h : Enough ξ z) : V.greatest ξ z = V.full ξ z := (V.greatest_comp h id).trans (by ext; simp)

theorem map_greatest (e : G → F) : V.greatest ξ (fun b => z (e b)) = (V.greatest ξ z).map (.pull e) := by
  rcases le_or_gt ξ.deg 0 with l | pos
  · simp [V.greatest_eq_bot l]
  obtain ⟨H, _, w, f, h, rfl⟩ := exists_enough z pos
  rw [V.greatest_comp h, V.greatest_comp h, map_pull_pull]

theorem mem_greatest : V.Mem ξ z (V.greatest ξ z) := by
  rcases le_or_gt ξ.deg 0 with l | pos
  · rw [V.greatest_eq_bot l]; exact V.bot
  obtain ⟨H, _, w, f, h, rfl⟩ := exists_enough z pos
  rw [V.greatest_comp h]; exact V.map f (V.full_spec h).1

def values : Values k K where
  toFun ξ _ _ := V.greatest ξ
  comp _ _ _ _ _ _ := V.map_greatest
  rk_eq {ξ a _ _ z} e pos i l := by
    have h : Enough ξ z := ⟨i, by omega, by omega⟩
    simpa [V.greatest_eq h, e] using (V.rk_le (V.full_spec h).1 i h.pos).antisymm (V.full_spec h).2
  mul {ξ η _ _ z g x} s m := by
    rcases le_or_gt ξ.deg 0 with l | pos
    · rw [V.greatest_eq_bot l, mem_bot] at m; simp [m]
    rcases lt_or_ge η.deg 0 with l | l
    · rw [η.isSystem.eq_bot l, Submodule.mem_bot] at s; simp [s]
    obtain ⟨H, _, w, f, h, rfl⟩ := exists_enough (ξ := ξ * η) z (by simp; omega)
    rw [V.map_greatest] at m
    obtain ⟨x, q, rfl⟩ := mem_map.1 m
    obtain ⟨Y, y, l⟩ := V.mul (V.mem_greatest (ξ := ξ) (z := w)) s
    rw [V.greatest_comp h]
    exact mem_map.2 ⟨_, V.le_full h y (l x q), by simp⟩

theorem values_apply : V.values ξ z = V.greatest ξ z := rfl

end SectionValueSpace
end GaussianFoundations.Points.Construction.Transport
