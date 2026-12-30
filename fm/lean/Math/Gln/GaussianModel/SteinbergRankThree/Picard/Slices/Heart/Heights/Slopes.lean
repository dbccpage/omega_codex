import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Heights.Defs
import Gln.GaussianModel.MaassForms.RichFields.CompleteLattice

namespace SteinbergRankThree.Picard.Slices
open GaussianFoundations Set Maass Filter Topology

variable {L : Lin} [Ranked L] {f : L.Sub Unit → ℝ} {W A A' B B' X Y : L.Sub Unit} {c c' r r' ε : ℝ}

structure Submodular (f : L.Sub Unit → ℝ) (W : L.Sub Unit) : Prop where
  lsc : LowerSemicontinuousOn f (Iic W)
  le {X Y : L.Sub Unit} : X ≤ W → Y ≤ W → f (X ⊓ Y) + f (X ⊔ Y) ≤ f X + f Y

structure Gentle (f : L.Sub Unit → ℝ) (W : L.Sub Unit) (c : ℝ) (A B : L.Sub Unit) : Prop where
  left : A ≤ W
  right : B ≤ W
  le {Y : L.Sub Unit} : B ≤ Y → Y ≤ W → f (A ⊔ Y) ≤ f Y + c * exc A Y

def Steep (f : L.Sub Unit → ℝ) (W : L.Sub Unit) (c : ℝ) (X : L.Sub Unit) : Prop := ∀ ⦃Y⦄, X ≤ Y → Y ≤ W → f X + c * (rk Y - rk X) ≤ f Y

namespace Gentle
variable (g : Gentle f W c A B)
include g

theorem mono (p : c ≤ c') (l : B ≤ B') (w : B' ≤ W) (e : A ⊔ B' = A' ⊔ B') : Gentle f W c' A' B' := by
  refine ⟨(sup_le_iff.1 (e ▸ sup_le g.left w)).1, w, fun {Y} b y => ?_⟩
  have : A' ⊔ Y = A ⊔ Y := by rw [← sup_eq_right.2 b, ← sup_assoc, ← e, sup_assoc]
  grw [exc, this, g.le (l.trans b) y, ← exc]; gcongr; simp

theorem trans (k : Gentle f W c B X) (l : B ≤ A) : Gentle f W c A X := by
  refine ⟨g.left, k.right, fun {Y} x y => ?_⟩
  have p := g.le le_sup_left (sup_le g.right y)
  have q := k.le x y
  simp only [exc, ← sup_assoc, sup_eq_left.2 l] at *; linarith

theorem of_le (b : B ≤ Y) (l : Y ≤ A) : f A ≤ f Y + c * (rk A - rk Y) := by simpa [l, exc] using g.le b (l.trans g.left)

theorem le_of_steep (s : Steep f W c' B) (p : c < c') : A ≤ B := by
  have q := s le_sup_right (sup_le g.left g.right)
  rw [← exc] at q
  exact excess_eq_zero₂.1 (by nlinarith [g.le le_rfl g.right, exc_nonneg A B])

end Gentle

theorem Gentle.narrow (g : Gentle f W c X ⊥) (s : Steep f W c' X) (p : c ≤ 1 + r) (q : 1 - r ≤ c') : Narrow f W X r :=
  ⟨g.left, fun l => by nlinarith [g.of_le bot_le l, rk_mono l], fun l w => by nlinarith [s l w, rk_mono l]⟩

theorem Narrow.weaken (n : Narrow f W X r ε) (p : r ≤ r') : Narrow f W X r' ε :=
  ⟨n.le, fun l => by nlinarith [n.low l, rk_mono l], fun l w => by nlinarith [n.high l w, rk_mono l]⟩

theorem exists_minimal_of_closed [Complete L] {s} (c : IsClosed s) (m : A ∈ s) : ∃ X, Minimal (· ∈ s) X := by
  refine (zorn_le_nonempty₀ (α := (L.Sub Unit)ᵒᵈ) s (fun (t : Set (L.Sub Unit)) l k Y y => ?_) A m).imp fun _ h => h.2
  have : Nonempty t := ⟨⟨Y, y⟩⟩
  exact ⟨_, iInf_of_directed (X := fun X : t => X.1) (p := (· ∈ s)) k.directedOn.directed_val c fun X => l X.2, fun X m => iInf_le (fun X : t => X.1) ⟨X, m⟩⟩

namespace Submodular
variable (h : Submodular f W)
include h

theorem isClosed {u : L.Sub Unit → L.Sub Unit} {g : L.Sub Unit → ℝ} (p : Continuous u) (q : Continuous g) : IsClosed {A | u A ≤ W ∧ f (u A) ≤ g A} :=
  ((lowerSemicontinuousOn_iff_isClosed_epigraph isClosed_Iic).1 h.lsc).preimage (p.prodMk q)

theorem gentle (l : B ≤ A) (w : A ≤ W) (k : ∀ Y, B ≤ Y → Y ≤ A → f A ≤ f Y + c * (rk A - rk Y)) : Gentle f W c A B :=
  ⟨w, l.trans w, fun b y => by rw [excess_eq_rank_sub_rank_inf₂]; linarith [k _ (le_inf l b) inf_le_left, h.le w y]⟩

theorem narrow (b : Narrow f W B r) (a : Narrow f W A r) (m : X ∈ Icc B A) (g : Gentle f W c X B) (s : Steep f A c X) (p : c ≤ 1 + r)
    (q : 1 - r ≤ c) : Narrow f W X r := by
  refine ((g.mono p le_rfl b.le rfl).trans (h.gentle bot_le b.le fun Y _ l => by simpa using b.low l) m.1).narrow (fun Y l w => ?_) le_rfl le_rfl
  have i := le_inf m.2 l
  linear_combination s i inf_le_left + a.high le_sup_left (sup_le a.le w) + h.le a.le w - (1 - r) * rk_sup_add_inf A Y +
    mul_nonneg (sub_nonneg.2 q) (sub_nonneg.2 (rk_mono i))

variable [Complete L]

theorem gentle_isLUB {s} (w : B ≤ W) (l : IsLUB s A) (k : ∀ X ∈ s, Gentle f W c X B) : Gentle f W c A B := by
  refine ⟨l.2 fun X m => (k X m).left, w, ?_⟩
  suffices ∀ Y, B ≤ Y → Y ≤ W → A ⊔ Y ≤ W ∧ f (A ⊔ Y) ≤ f Y + c * exc A Y from @fun Y b y => (this Y b y).2
  rw [← l.sSup_eq, sSup_eq_iSup']
  refine iSup_of_closed (p := fun A => ∀ Y, B ≤ Y → Y ≤ W → A ⊔ Y ≤ W ∧ f (A ⊔ Y) ≤ f Y + c * exc A Y) ?_ (by simp [exc]) (fun X Z x z Y b y => ?_)
    fun X Y b y => ⟨sup_le (k _ X.2).left y, (k _ X.2).le b y⟩
  · simp only [ofPred_forall]
    exact isClosed_iInter fun Y => isClosed_iInter fun _ => isClosed_iInter fun _ => h.isClosed (by fun_prop) (by fun_prop)
  · obtain ⟨p, q⟩ := z Y b y
    obtain ⟨u, v⟩ := x _ (le_sup_of_le_right b) p
    simp only [exc, sup_assoc] at q v ⊢
    exact ⟨u, by linarith⟩

theorem exists_cut (l : B ≤ A) (w : A ≤ W) (c) : ∃ X ∈ Icc B A, Gentle f W c X B ∧ Steep f A c X := by
  obtain ⟨X, lub⟩ : ∃ X, IsLUB {X | X ≤ A ∧ Gentle f W c X B} X := ⟨_, isLUB_sSup _⟩
  have g := h.gentle_isLUB (l.trans w) lub fun _ m => m.2
  refine ⟨X, ⟨lub.1 ⟨l, g.right, g.right, fun b _ => by simp [exc, b]⟩, lub.2 fun _ m => m.1⟩, g, fun Y x a => ?_⟩
  have cl := (isClosed_Icc (a := X) (b := A)).inter (h.isClosed (g := fun Z => f Y + c * (rk Z - rk Y)) continuous_id' (by fun_prop))
  obtain ⟨Z, ⟨z, y, p⟩, least⟩ := exists_minimal_of_closed cl (A := Y) ⟨⟨x, a⟩, a.trans w, by simp⟩
  have k : Gentle f W c Z X := h.gentle z.1 y fun U u v => not_lt.1 fun n => by
    obtain rfl := v.antisymm (least ⟨⟨u, v.trans z.2⟩, v.trans y, by linarith⟩ v); simp at n
  obtain rfl := z.1.antisymm (lub.1 ⟨z.2, k.trans g z.1⟩); linarith

theorem exists_gentle (n : Narrow f W A (1 / 200) ε) : ∃ X ≤ A, Gentle f W 1.01 X ⊥ ∧ dist X A ≤ 200 * ε := by
  obtain ⟨X, ⟨-, l⟩, g, s⟩ := h.exists_cut bot_le n.le 1.01
  exact ⟨X, l, g, by linarith [dist_of_le l, s l le_rfl, n.low l]⟩

theorem exists_steep (n : Narrow f W A (1 / 200) ε) : ∃ X ∈ Icc A W, Steep f W 0.99 X ∧ dist X A ≤ 200 * ε := by
  obtain ⟨X, m, g, s⟩ := h.exists_cut n.le le_rfl 0.99
  exact ⟨X, m, s, by linarith [dist_of_le m.1, dist_comm X A, g.of_le le_rfl m.1, n.high m.1 m.2]⟩

theorem exists_narrow (mono : MonotoneOn f (Iic W)) (n : Narrow f W A (1 / 200) ε) : ∃ X, Narrow f W X 0.01 ∧ dist X A ≤ 10 ^ 5 * ε := by
  obtain ⟨B, l, k, d⟩ := h.exists_gentle n
  obtain ⟨X, ⟨b, w⟩, g, s⟩ := h.exists_cut k.left le_rfl 0.99
  refine ⟨X, ((g.mono (by norm_num) le_rfl k.left rfl).trans k b).narrow s (by norm_num) (by norm_num), ?_⟩
  have i := le_inf b l
  linarith [dist_eq_rk X A, dist_of_le l, rk_sup_add_inf X A, h.le w n.le, mono k.left (inf_le_of_left_le w) i, rk_mono i, rk_mono l,
    n.high le_sup_right (sup_le w n.le), g.of_le le_rfl b, rk_mono (inf_le_right : X ⊓ A ≤ A)]

end Submodular

end SteinbergRankThree.Picard.Slices
