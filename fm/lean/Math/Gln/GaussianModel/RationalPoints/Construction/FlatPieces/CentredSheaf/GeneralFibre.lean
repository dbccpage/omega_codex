import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Gap.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds
open Finset Recording GaussianFoundations.Flag Filter MeasureTheory
variable {P T α : Type*} {β : P → Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [∀ p, Lattice (β p)] [∀ p, BoundedOrder (β p)] [∀ p, RankLattice (β p)]

structure Fibres (l : Filter P) (φ : ∀ p, α → β p) : Prop where
  top : ∀ᶠ p in l, φ p ⊤ = ⊤
  inf (a b) : ∀ᶠ p in l, φ p (a ⊓ b) = φ p a ⊓ φ p b
  rk_eq (a) : ∀ᶠ p in l, rk (φ p a) = rk a

theorem joint_congr {γ : Type*} [Lattice γ] [BoundedOrder γ] [RankLattice γ] {F G : Flag α} {F' G' : Flag γ} (h : ∀ s t, rk (F' s ⊓ G' t) = rk (F s ⊓ G t)) :
    joint F' G' = joint F G := joint_eq _ _ fun s t => by rw [joint_quadrant, h]

theorem eventually_steps {l : Filter P} {F : Flag α} (f : F.IsFinite) {q : P → α → Prop} (h : ∀ a, ∀ᶠ p in l, q p a) : ∀ᶠ p in l, ∀ t, q p (F t) :=
  ((Set.Finite.eventually_all f).2 fun a _ => h a).mono fun _ => Set.forall_mem_range.1

namespace Fibres
variable {l : Filter P} {φ : ∀ p, α → β p} (h : Fibres l φ) {F G : Flag α}
include h

theorem bot : ∀ᶠ p in l, φ p ⊥ = ⊥ := by simpa [rk_bot] using h.rk_eq ⊥

theorem mono (a b) : ∀ᶠ p in l, a ≤ b → φ p a ≤ φ p b := (h.inf a b).mono fun _ e k => by rw [← inf_eq_left, ← e, inf_eq_left.2 k]

theorem sup (a b) : ∀ᶠ p in l, φ p (a ⊔ b) = φ p a ⊔ φ p b := by
  filter_upwards [h.mono a (a ⊔ b), h.mono b (a ⊔ b), h.inf a b, h.rk_eq a, h.rk_eq b, h.rk_eq (a ⊔ b), h.rk_eq (a ⊓ b)] with p x y e _ _ _ _
  exact (eq_of_le_of_rk_le (sup_le (x le_sup_left) (y le_sup_right)) (by linarith [rk_sup_add_inf a b, e ▸ rk_sup_add_inf (φ p a) (φ p b)])).symm

theorem finsetSup (s : Finset T) (a : T → α) : ∀ᶠ p in l, φ p (s.sup a) = s.sup fun i => φ p (a i) := by
  induction s using Finset.cons_induction with
  | empty => exact h.bot
  | cons i s _ k => filter_upwards [k, h.sup (a i) (s.sup a)] with p e f; simp only [sup_cons, e, f]

theorem exists_flag (f : F.IsFinite) : ∀ᶠ p in l, ∃ F' : Flag (β p), ∀ t, F' t = φ p (F t) := by
  filter_upwards [h.top, h.rk_eq ⊤, eventually_steps f h.rk_eq, eventually_steps f fun a => eventually_steps f (h.mono a)] with p a b r m
  exact ⟨⟨fun t => φ p (F t), fun _ _ k => m _ _ (F.antitone k), F.law, inferInstance, by simp [← b, a], by simp [r], F.memLp⟩, fun _ => rfl⟩

theorem d2_eq (f : F.IsFinite) (g : G.IsFinite) :
    ∀ᶠ p in l, ∀ F' G' : Flag (β p), (∀ t, F' t = φ p (F t)) → (∀ t, G' t = φ p (G t)) → d2 F' G' = d2 F G := by
  filter_upwards [eventually_steps f fun a => eventually_steps g fun b => (h.inf a b).and (h.rk_eq (a ⊓ b))] with p k F' G' a b
  rw [d2, d2, joint_congr (F := F) (G := G) (F' := F') (G' := G') fun s t => by rw [a, b, ← (k s t).1, (k s t).2]]

theorem chain {C : α → Prop} {W : ℕ → α} {N} (w : Chain C W N) : ∀ᶠ p in l, Chain (fun _ => True) (fun j => φ p (W j)) N := by
  filter_upwards [h.top, h.bot, (range N).eventually_all.2 fun j _ => h.mono (W j) (W (j + 1))] with p a b m
  refine ⟨monotone_nat_of_le_succ fun j => ?_, by rwa [w.bot], by rwa [w.top], fun _ => trivial⟩
  rcases lt_or_ge j N with k | k
  · exact m j (mem_range.2 k) (w.mono j.le_succ)
  · rw [top_unique (w.top.ge.trans (w.mono (k.trans j.le_succ))), a]; exact le_top

theorem val_induce (a b x) : ∀ᶠ p in l, (induce (φ p a) (φ p b) (φ p x)).1 = φ p (induce a b x).1 := by
  filter_upwards [h.inf x b, h.inf a b, h.sup (x ⊓ b) (a ⊓ b)] with p e f g; simp only [Flag.val_induce, e, f, g]

theorem mismatch [Fintype T] [CompleteSpace α] [∀ p, CompleteSpace (β p)] (H : Summands α T) (W : ℕ → α) (N) :
    ∀ᶠ p in l, ∀ H' : Summands (β p) T, (∀ a, H' a = φ p (H a)) → H'.mismatch (fun j => φ p (W j)) N = H.mismatch W N := by
  have k (a b x y) : ∀ᶠ p in l, rk (induce (φ p a) (φ p b) (φ p x) ⊓ induce (φ p a) (φ p b) (φ p y)) = rk (induce a b x ⊓ induce a b y) := by
    filter_upwards [h.val_induce a b x, h.val_induce a b y, h.inf (induce a b x).1 (induce a b y).1, h.rk_eq ((induce a b x).1 ⊓ (induce a b y).1),
      h.inf a b, h.rk_eq (a ⊓ b)] with p e₁ e₂ e₃ e₄ e₅ e₆
    simp only [Between.rk_def, Between.val_inf, e₁, e₂, ← e₃, e₄, ← e₅, e₆]
  filter_upwards [eventually_all.2 (h.finsetSup · H), (range N).eventually_all.2 fun j _ => eventually_all.2 fun s : Finset T × Finset T =>
    k (W j) (W (j + 1)) (s.1.sup H) (s.2.sup H)] with p e k H' q
  ext f g
  refine sum_congr rfl fun j m => ?_
  simp only [norm_sq, law_add]
  congr 2; refine joint_congr fun s t => ?_
  simpa only [Flag.map_apply, Summands.label_apply, e, ← q] using k j m (univ.filter (s ≤ f ·), univ.filter (t ≤ g ·))

end Fibres
end GaussianFoundations.Points.Construction.GaussianMixingBounds
