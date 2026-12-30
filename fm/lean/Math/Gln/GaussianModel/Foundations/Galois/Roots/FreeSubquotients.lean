import Gln.GaussianModel.Foundations.Galois.Roots.AbsorbingFactor
import Gln.GaussianModel.Foundations.Ultralimits.SubquotientRank
import Gln.GaussianModel.Foundations.Sites.Independence

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Equiv
variable {L N Ω : Lin} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {R : Set Site}

theorem lift_right (S : Subquot L α) (Y : S.lin.Sub κ) : (S.lift (Y.right ι)).reindex (.prodAssoc ι κ α) = (S.lift Y).right ι := by
  ext x
  simp only [mem_reindex, mem_right, S.mem_lift]
  refine ⟨fun ⟨t, h, e⟩ i => ⟨fun k => t (i, k), h i, funext fun p => congrFun e ((i, p.1), p.2)⟩, fun h => ?_⟩
  choose t h e using h
  exact ⟨fun p => t p.1 p.2, h, funext fun p => congrFun (e p.1.1) (p.1.2, p.2)⟩

variable [Sited L] [Sited N] [Sited Ω] {A : L.Sub ι}

def Free (A : L.Sub ι) : Prop := ∀ ⦃κ : Type⦄ [Finite κ] ⦃X : L.Sub κ⦄, Indep A X → rk (A.tens X) = rk A * rk X

protected theorem Free.perm (h : Free A) (g) : Free (perm g A) := fun κ _ X i => by
  rw [← (perm g⁻¹).rk_eq, perm_tens]; simpa using h (X := perm g⁻¹ X) (by simpa using i.perm g⁻¹)

structure Good (φ : Lax L N) : Prop where
  map_perm {ι : Type} [Finite ι] (g) (X : L.Sub ι) : φ (perm g X) = perm g (φ X)
  free {ι : Type} [Finite ι] {A : L.Sub ι} : Free A → Free (φ A)
  rk_eq {ι : Type} [Finite ι] {A : L.Sub ι} : Free A → rk (φ A) = rk A
  map_sup {ι : Type} [Finite ι] {A B : L.Sub ι} : Free A → Free B → Free (A ⊔ B) → Free (A ⊓ B) → φ (A ⊔ B) = φ A ⊔ φ B

namespace Good
variable {φ : Lax L N} {ψ : Lax N Ω}

protected theorem id : Good (Hom.id L).toLax := ⟨fun _ _ => rfl, id, fun _ => rfl, fun _ _ _ _ => rfl⟩

theorem on (h : Good φ) {S} : On S A → On S (φ A) := fun ⟨T, l, c, e⟩ => ⟨T, l, c, fun g f => by rw [← h.map_perm, e g f]⟩

theorem comp (k : Good ψ) (h : Good φ) : Good (ψ.comp φ) := by
  refine ⟨by simp [h.map_perm, k.map_perm], fun a => k.free (h.free a), fun a => (k.rk_eq (h.free a)).trans (h.rk_eq a), fun {ι _ A B} a b s i => ?_⟩
  have e := h.map_sup a b s i
  have e' := eq_of_le_of_rk_le (φ.inf_le A B) (by
    linarith [rk_sup_add_inf A B, rk_sup_add_inf (φ A) (φ B), h.rk_eq a, h.rk_eq b, e ▸ h.rk_eq s, h.rk_eq i])
  simpa [e] using k.map_sup (h.free a) (h.free b) (e ▸ h.free s) (e' ▸ h.free i)

end Good

theorem Hides.good {i : SitedFieldEmbedding L N} {b} (h : Hides R i b) (c : R.Countable) : Good i.toLax := by
  refine ⟨i.map_perm, fun {ι _ A} a κ _ Y d => ?_, by simp, by simp⟩
  obtain ⟨S, T, s, t, d, x, y⟩ := d.exists_countable
  obtain ⟨g, off⟩ := Site.exists_disjoint (s.union t) c
  rw [Set.image_union, Set.disjoint_union_right] at off
  replace x := On.image (i.on_iff.1 x) g; replace y := On.image y g
  obtain ⟨X, e⟩ := h.onto (On.compl y off.2)
  have := a.perm g (On.indep x ((h.on_iff c).1 (e ▸ y)) (off.1.symm.union_right ((Set.disjoint_image_iff g.injective).2 d)))
  rw [← b.rk_eq, ← b.rk_eq X, tens, b.map_inf, b.map_left, b.map_right, h.off (On.compl x off.1), e, i.map_perm, ← tens, ← perm_tens] at this
  simpa only [Emb.rk_eq] using this

section
variable (S : Subquot L α) (hb : On ∅ S.bot) (ht : On ∅ S.top)
include hb ht

theorem lift_induce_perm (g) (Y : S.lin.Sub ι) : S.lift (S.induce (perm g (S.lift Y))) = perm g (S.lift Y) :=
  S.lift_induce_of_le (by simpa [On.fixed hb] using (perm g).mono (S.le_lift Y)) (by simpa [On.fixed ht] using (perm g).mono (S.lift_le Y))

abbrev subquotSited : Sited S.lin :=
  have e {ι : Type} [Finite ι] := lift_induce_perm (ι := ι) S hb ht
  { perm g := ⟨.mk' (fun Y => S.induce (perm g (S.lift Y))) (fun _ _ => S.lift_inj.1 (by rw [e]; simp [e]))
      (fun _ _ => S.lift_inj.1 (by rw [e]; simp [e, S.lift_map, On.fixed hb]))
      (fun _ _ => S.lift_inj.1 (by rw [e]; simp [e, S.lift_comap, On.fixed ht])), fun Y => show rk (S.induce _) = _ by simp [S.rk_eq, e]⟩
    perm_one Y := show S.induce _ = _ by simp
    perm_mul g h Y := show S.induce _ = S.induce (perm g (S.lift (S.induce _))) by rw [e, perm_mul]
    exists_fixed Y := (Sited.exists_fixed (S.lift Y)).imp fun _ m => ⟨m.1, fun g f => show S.induce _ = _ by simp [m.2 g f]⟩ }

theorem good_subquot (h : S.bot = ⊥ ∨ S.top = ⊤) : letI := subquotSited S hb ht; Good S.lax := by
  let _ := subquotSited S hb ht
  have e {ι : Type} [Finite ι] (g) (Y : S.lin.Sub ι) : S.lift (perm g Y) = perm g (S.lift Y) := lift_induce_perm S hb ht g Y
  have r {ι : Type} [Finite ι] {A : L.Sub ι} (a : Free A) : rk (S.lax A) = rk A := mul_left_cancel₀ S.size_pos.ne' (by
    rw [S.lax_apply, S.rk_induce, ← tens, ← tens, a (On.indep (on_univ A) ht (by simp)), a (On.indep (on_univ A) hb (by simp)), Subquot.size]; ring)
  refine ⟨fun g X => S.lift_inj.1 (by rw [e]; simp [S.lax_apply, S.lift_induce, On.fixed hb, On.fixed ht]), ?_, r, fun {ι _ A B} a b s i => ?_⟩
  · intro ι _ A a κ _ Y d
    obtain ⟨U, T, u, t, d, x, y⟩ := d.exists_countable
    obtain ⟨V, v, o⟩ := exists_on A
    obtain ⟨g, f, off⟩ := Site.exists_move_off u v t d
    have q : S.lax (perm g A) = S.lax A := by
      rw [← On.fixed x f, ← S.lift_inj, e]; simp [S.lax_apply, S.lift_induce, On.fixed hb, On.fixed ht]
    replace y : On T (S.lift Y) := (on_iff t).2 fun k f => by rw [← e, On.fixed y f]
    have h₁ := a.perm g (On.indep (On.image o g) y off.symm)
    have h₂ := a.perm g (On.indep (on_univ _) ((On ∅).right (κ := κ) hb) (by simp))
    rw [← q, r (a.perm g)]
    generalize perm g A = B at h₁ h₂
    have key (Y : S.lin.Sub κ) : rk ((B.left κ).left α ⊓ S.lift (Y.right ι)) = rk (B.tens (S.lift Y)) := by
      rw [← rk_reindex (.prodAssoc ι κ α), reindex_inf, lift_right, tens]; congr 2; ext; simpa using forall_comm
    have h₃ := S.rk_induce (S.lift (Y.right ι) ⊓ (B.left κ).left α)
    rw [S.induce_inf (S.le_lift _), S.induce_lift, ← S.lax_apply, Lax.map_left, inf_comm, ← tens, inf_comm (S.lift _), inf_assoc, inf_assoc,
      inf_eq_left.2 (S.lift_le (Y.right ι)), inf_eq_right.2 (S.le_lift (Y.right ι)), key, h₁,
      ← S.lift_bot, ← right_bot, key, S.lift_bot, h₂, S.rk_lift, rk_right] at h₃
    exact mul_left_cancel₀ S.size_pos.ne' (h₃.trans (by ring))
  obtain h | h := h
  · have q : S.lax (A ⊓ B) = S.lax A ⊓ S.lax B := by simp only [S.lax_apply, left_inf]; exact S.induce_inf (by simp [h]) _
    refine (eq_of_le_of_rk_le (S.lax.sup_le A B) ?_).symm
    linarith [rk_sup_add_inf A B, rk_sup_add_inf (S.lax A) (S.lax B), r a, r b, r s, q ▸ r i]
  · simp only [S.lax_apply, left_sup]; exact S.induce_sup (by simp [h]) _

end

theorem exists_two_spaces {X : L.Sub α} (c : R.Countable) (o : On R X) (hb : X ≠ ⊥) (ht : X ≠ ⊤) :
    ∃ (N₁ N₂ : Lin) (_ : Sited N₁) (_ : Sited N₂) (ψ₁ : Lax L N₁) (ψ₂ : Lax L N₂) (s t : ℝ), Good ψ₁ ∧ Good ψ₂ ∧ 0 < s ∧ 0 < t ∧
      ∀ {ι : Type} [Finite ι] (C : L.Sub ι), s * rk (ψ₁ C) + t * rk (ψ₂ C) = (s + t) * rk C ∧ (On Rᶜ C → rk (C.tens X) = rk (ψ₁ C) * rk X) := by
  obtain ⟨N, _, i, b, h⟩ := exists_hides L c
  replace o : On ∅ (b X) := h.on (On.inl o)
  let S₁ : Subquot N α := ⟨⊥, b X, bot_lt_iff_ne_bot.2 fun e => hb (b.eq_iff.1 (by simpa))⟩
  let S₂ : Subquot N α := ⟨b X, ⊤, lt_top_iff_ne_top.2 fun e => ht (b.eq_iff.1 (by simpa))⟩
  let _ := subquotSited S₁ (Class.bot _) o
  let _ := subquotSited S₂ o (Class.top _)
  refine ⟨S₁.lin, S₂.lin, ‹_›, ‹_›, _, _, _, _, (good_subquot S₁ _ _ (.inl rfl)).comp (h.good c), (good_subquot S₂ _ _ (.inr rfl)).comp (h.good c),
    S₁.size_pos, S₂.size_pos, fun C => ?_⟩
  have h₁ : S₁.size * rk (S₁.lax (i C)) = rk ((i C).tens (b X)) - rk ((i C).tens ⊥) := S₁.rk_induce _
  have h₂ : S₂.size * rk (S₂.lax (i C)) = rk ((i C).tens ⊤) - rk ((i C).tens (b X)) := S₂.rk_induce _
  have s₁ : S₁.size = rk X := by simp [Subquot.size, S₁]
  have s₂ : S₂.size = Nat.card α - rk X := by simp [Subquot.size, S₂]
  refine ⟨(congrArg₂ _ h₁ h₂).trans (by simp [s₁, s₂]), fun x => ?_⟩
  rw [mul_comm, ← s₁]; refine .trans ?_ h₁.symm
  rw [← b.rk_eq, ← h.off x]; simp [tens]

end GaussianFoundations.Galois
