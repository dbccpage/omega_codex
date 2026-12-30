import Gln.GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.Defs
import Gln.GaussianModel.FormsAsCovers.SheafTests.PatchFarTest

namespace FormsAsCovers.Tests.Sheaves
variable {P : Type} (T : Sheaves P) (S : P → ℝ)

inductive Meet : (P → ℝ) → (P → ℝ) → Prop
  | of {D D' : P → ℝ} (c : ℝ) : T.Eff D → T.Eff D' → D ⊓ D' ∈ T.Div → 0 ≤ c → (∀ p, min (D p) (D' p) ≤ c * S p) → Meet D D'
  | symm {D D' : P → ℝ} : Meet D D' → Meet D' D
  | add {D E E' : P → ℝ} : Meet D E → Meet D E' → Meet D (E + E')

structure DoubleCones where
  cone : (P → ℝ) → (P → ℝ) → T.Ob
  comm {D D' : P → ℝ} : T.Meet S D D' → cone D D' = cone D' D
  liesOn {D D' : P → ℝ} : T.Meet S D D' → T.LiesOn S (cone D D')
  kills {D D' : P → ℝ} : T.Meet S D D' → T.Kills ((2 : ℝ) • D) (cone D D')
  add {D E E' : P → ℝ} : T.Meet S D E → T.Meet S D E' → T.Ext (T.twist (-E') (cone D E)) (cone D (E + E')) (cone D E')
  swap {D E E' : P → ℝ} : T.Meet S D E → T.Meet S D E' → T.cone E' (cone D E) = T.cone E (cone D E')
  single {D E : P → ℝ} : T.Eff D → T.Eff E → Below D S → ∃ M, T.LiesOn S M ∧ cone D E = T.cone E M

variable {T S} {U V W D : P → ℝ} {t : T.Ob → ℝ} {a : ℝ}

theorem Meet.eff (h : T.Meet S U V) : T.Eff U ∧ T.Eff V := by
  induction h with
  | of _ a b => exact ⟨a, b⟩
  | symm _ h => exact h.symm
  | add _ _ h k => exact ⟨h.1, add_mem h.2.1 k.2.1, add_nonneg h.2.2 k.2.2⟩

variable (S) in
def doubleCones (M : T.Ob) : T.DoubleCones S where
  cone D D' := T.cone D' (T.cone D M)
  comm h := T.cone_comm h.eff.2 h.eff.1 M
  liesOn h := by
    induction h with
    | of c a b d p l => exact (((thick_liesOn _).cone b (liesOn_cone a M)).inf (liesOn_cone b _) a b d).of_le c (fun p _ => l p) p
    | symm h k => rwa [T.cone_comm h.eff.1 h.eff.2]
    | add h k a b => exact (thick_liesOn S).ext₂ (T.cone_add h.eff.2 k.eff.2 _) ((thick_liesOn S).twist _ a) b
  kills h := T.cone_comm h.eff.1 h.eff.2 M ▸ T.kills_cone h.eff.1 _
  add h k := T.cone_add h.eff.2 k.eff.2 _
  swap h k := T.cone_comm k.eff.2 h.eff.2 _
  single d _ := fun ⟨c, p, l⟩ => ⟨_, (liesOn_cone d M).of_le c (fun p _ => (le_abs_self _).trans (l p)) p, rfl⟩

namespace DoubleCones
variable (F : T.DoubleCones S) (ht : T.IsTest (T.LiesOn S) a t)
include ht

theorem eq_zero (s : T.Slight S W U t) (f : T.Flat S V) (h : T.Meet S U V) (k : T.Meet S U W) : t (F.cone U V) = 0 := by
  have q := thick_liesOn (T := T) S
  have e (n : ℕ) : T.Meet S U ((n + 1) • V) ∧ t (F.cone U ((n + 1) • V)) = (n + 1) * t (F.cone U V) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [succ_nsmul, ht.1 (F.add ih.1 h) (q.twist _ (F.liesOn ih.1)) (F.liesOn (ih.1.add h)) (F.liesOn h), f.neg.test_twist ht (F.liesOn ih.1), ih.2]
      exact ⟨ih.1.add h, by push_cast; ring⟩
  obtain ⟨c, _, s⟩ := s 2
  refine eq_zero_of_bounded (b := c * (T.cost 1 * T.mass (F.cone U W) + T.mass (F.cone U W))) fun n => ?_
  have := s _ (F.liesOn (e n).1) (F.kills (e n).1)
  grw [F.swap (e n).1 k, mass_third (T.ext_cone (e n).1.eff.2 _), (f.nsmul _).neg.mass_le (F.liesOn k), (e n).2] at this
  grw [← this, abs_mul, abs_mul]; gcongr; simp

theorem congr (b : Below D S) (f : T.Flat S V) (g : T.Flat S W) (h : T.Meet S V D ∧ T.Meet S V U) (k : T.Meet S W D ∧ T.Meet S W U)
    (sup : V ⊔ W ∈ T.Div) (eq : ∀ p, 0 < U p → V p = W p) : t (F.cone V (D + U)) = t (F.cone W (D + U)) := by
  have q := thick_liesOn (T := T) S
  suffices ∀ {V X}, T.Flat S V → T.Meet S V D ∧ T.Meet S V U → X ∈ T.Div → V ≤ X → (∀ p, 0 < U p → X p = V p) → t (F.cone V (D + U)) = t (F.cone U X) from
    (this f h sup le_sup_left (by simp +contextual [eq])).trans (this g k sup le_sup_right (by simp +contextual [eq])).symm
  intro V X f ⟨m₁, m₂⟩ x l eq
  have h := m₁.add m₂
  have e := m₂.eff.2
  have z : U ⊓ (X - V) = 0 := funext fun p => (e.2 p).eq_or_lt.elim (fun z => by simp [← z, l p]) fun h => by simpa [eq p h] using h.le
  have m : T.Meet S U (X - V) := .of 0 e ⟨sub_mem x f.div, sub_nonneg.2 l⟩ (z ▸ zero_mem _) le_rfl fun p => (congrFun z p).le.trans (by simp)
  have z₂ : (2 : ℝ) • U ⊓ (2 : ℝ) • (X - V) = 0 := funext fun p => (mul_min_of_nonneg _ _ zero_le_two).symm.trans (mul_eq_zero_of_right _ (congrFun z p))
  have zero := T.kills_inf (eff_smul e two_pos.le) (eff_smul m.eff.2 two_pos.le) (z₂ ▸ zero_mem _) (F.kills m) (F.comm m ▸ F.kills m.symm)
  rw [z₂, smul_zero] at zero
  obtain ⟨M, on, c⟩ := F.single m₁.eff.2 h.eff.1 b
  have x := ht.1 (F.add m m₂.symm) (q.twist _ (F.liesOn m)) (F.liesOn (m.add m₂.symm)) (F.liesOn m₂.symm)
  have y := ht.1 (F.add m₁ m₂) (q.twist _ (F.liesOn m₁)) (F.liesOn h) (F.liesOn m₂)
  rw [sub_add_cancel, ht.1.zero (q.twist _ (F.liesOn m)) (T.kills_zero.1 (T.kills_twist _ zero))] at x
  rw [F.comm m₁, F.comm m₂, c, ← T.cone_twist h.eff.1 (neg_mem e.1)] at y
  replace on := q.twist (-U) on
  linarith [ht.1 (T.ext_cone h.eff.1 _) (q.twist _ on) on (q.cone h.eff.1 on), f.neg.test_twist ht on]

theorem eq_zero_of_linked {Z Z' : P → ℝ} {C : ℝ} (e : S = Z ⊓ Z') (pZ : 0 ≤ Z) (pZ' : 0 ≤ Z') (pU : 0 ≤ U) (z : T.Flat S Z) (z' : T.Flat S Z') (u : T.Flat S U)
    (pC : 1 ≤ C) (d : Z ⊓ C • Z' ∈ T.Div) (sup : U ⊔ Z' ∈ T.Div) (inf : ∀ V ∈ ({U, Z'} : Set _), ∀ D ∈ ({Z ⊓ C • Z', Z - Z ⊓ C • Z'} : Set _), V ⊓ D ∈ T.Div)
    (eq : ∀ p, C * Z' p < Z p → U p = Z' p) (s : T.Slight S Z U t) : t (F.cone Z Z') = 0 := by
  subst e
  have le (p) : min (Z p) (C * Z' p) ≤ C * (Z ⊓ Z') p :=
    (min_le_min (le_mul_of_one_le_left (pZ p) pC) le_rfl).trans (mul_min_of_nonneg _ _ (by positivity)).ge
  have pD : 0 ≤ Z ⊓ C • Z' := le_inf pZ (smul_nonneg (by positivity) pZ')
  have key {V} (m : V ∈ ({U, Z'} : Set _)) (e : T.Eff V) (eq : ∀ p, C * Z' p < Z p → V p = Z' p) :
      T.Meet (Z ⊓ Z') V (Z ⊓ C • Z') ∧ T.Meet (Z ⊓ Z') V (Z - Z ⊓ C • Z') :=
    have k (p) : min (V p) (Z p) ≤ C * (Z ⊓ Z') p := le_trans (le_min (min_le_right ..) <| (le_or_gt _ _).elim min_le_of_right_le
      fun l => min_le_of_left_le ((eq p l).trans_le (le_mul_of_one_le_left (pZ' p) pC))) (le p)
    ⟨.of C e ⟨d, pD⟩ (inf V m _ (.inl rfl)) (by positivity) fun p => (min_le_min le_rfl inf_le_left).trans (k p),
      .of C e ⟨sub_mem z.div d, sub_nonneg.2 inf_le_left⟩ (inf V m _ (.inr rfl)) (by positivity) fun p => (min_le_min le_rfl (sub_le_self _ (pD p))).trans (k p)⟩
  have k := key (.inl rfl) ⟨u.div, pU⟩ eq
  have m := key (.inr rfl) ⟨z'.div, pZ'⟩ fun _ _ => rfl
  have := F.congr ht ⟨C, by positivity, fun p => (abs_of_nonneg (pD p)).trans_le (le p)⟩ u z' k m sup fun p l => eq p (by simpa using l)
  replace k := k.1.add k.2
  replace m := m.1.add m.2
  rw [add_sub_cancel] at this k m
  rw [← F.comm m, ← this, F.eq_zero ht s z k k]

end DoubleCones
end FormsAsCovers.Tests.Sheaves
