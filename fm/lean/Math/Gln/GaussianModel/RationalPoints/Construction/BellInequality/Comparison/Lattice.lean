import Gln.GaussianModel.Foundations.LinearAlgebra.Homomorphisms

noncomputable section
namespace GaussianFoundations.Points.Construction
open Finset
open scoped Classical

structure Regrading (α T₀ T M : Type) where
  over₀ : T₀ → M
  over₁ : T → M
  weight : M → ℝ
  (bot top : M → α)
  (part lo₀ hi₀ : T₀ → α)
  (lo hi : T → α)

namespace Regrading
variable {α β T₀ T M : Type} [Lattice α] [Lattice β] [Fintype T₀] [Fintype T]

def Telescopes (s : Finset T) (lo hi : T → α) (A B : α) : Prop := ∀ f : α → ℝ, ∑ t ∈ s, (f (B ⊓ hi t) - f (B ⊓ lo t)) = f B - f A

omit [Fintype T] in
theorem Telescopes.map {s : Finset T} {lo hi : T → α} {lo' hi' : T → β} {A B} (h : Telescopes s lo hi A B) (F : α → β)
    (e : ∀ t ∈ s, F B ⊓ lo' t = F (B ⊓ lo t) ∧ F B ⊓ hi' t = F (B ⊓ hi t)) : Telescopes s lo' hi' (F A) (F B) :=
  fun f => (sum_congr rfl fun t m => by rw [(e t m).1, (e t m).2]).trans (h fun X => f (F X))

omit [Fintype T] in
theorem Telescopes.inside {s : Finset T} {lo hi : T → α} {A B S} (h : Telescopes s lo hi A B) (l : A ≤ S) (u : S ≤ B) (f : α → ℝ) :
    ∑ t ∈ s, (f (S ⊓ hi t) - f (S ⊓ lo t)) = f S - f A := by
  simpa only [← inf_assoc, inf_eq_left.2 u, inf_eq_right.2 l] using h fun X => f (S ⊓ X)

structure Valid (R : Regrading α T₀ T M) : Prop where
  le_top (m) : R.bot m ≤ R.top m
  part_le_top (t) : R.part t ≤ R.top (R.over₀ t)
  part_le (t) : R.part t ≤ R.hi₀ t
  part_inf (t) : R.part t ⊓ R.lo₀ t = R.bot (R.over₀ t)
  le₀ (t) : R.lo₀ t ≤ R.hi₀ t
  le (j) : R.lo j ≤ R.hi j
  fills₀ (m) : Telescopes {t | R.over₀ t = m} R.lo₀ R.hi₀ (R.bot m) (R.top m)
  fills (m) : Telescopes {j | R.over₁ j = m} R.lo R.hi (R.bot m) (R.top m)

variable (R : Regrading α T₀ T M)

@[reducible] def map (F : α → β) : Regrading β T₀ T M :=
  ⟨R.over₀, R.over₁, R.weight, (F <| R.bot ·), (F <| R.top ·), (F <| R.part ·), (F <| R.lo₀ ·), (F <| R.hi₀ ·), (F <| R.lo ·), (F <| R.hi ·)⟩

variable {R} in
theorem Valid.map (h : R.Valid) {F : α → β} (e : ∀ X Y, F (X ⊓ Y) = F X ⊓ F Y) : (R.map F).Valid :=
  have m := Monotone.of_map_inf e
  ⟨fun _ => m (h.le_top _), fun _ => m (h.part_le_top _), fun _ => m (h.part_le _), fun t => (e ..).symm.trans (congrArg F (h.part_inf t)), fun _ => m (h.le₀ _),
    fun _ => m (h.le _), fun _ => (h.fills₀ _).map F fun _ _ => ⟨(e ..).symm, (e ..).symm⟩, fun _ => (h.fills _).map F fun _ _ => ⟨(e ..).symm, (e ..).symm⟩⟩

variable [OrderBot α]

def sum (Y : T₀ → α) (m : M) : α := Finset.sup {t | R.over₀ t = m} Y ⊔ R.bot m
def gr (Y : T₀ → α) (j : T) : α := R.sum Y (R.over₁ j) ⊓ R.hi j ⊔ R.lo j

variable [RankLattice α]

theorem rk_induced {lo hi : α} (l : lo ≤ hi) (S : α) : rk (S ⊓ hi ⊔ lo) - rk lo = rk (S ⊓ hi) - rk (S ⊓ lo) := by
  have := rk_sup_add_inf (S ⊓ hi) lo
  rw [inf_assoc, inf_eq_right.2 l] at this; linarith

omit [Fintype T₀] in
theorem excess_sup_le_sum (s : Finset T₀) (X Y : T₀ → α) (A B : α) : exc (s.sup X ⊔ A) (s.sup Y ⊔ B) ≤ ∑ t ∈ s, exc (X t) (Y t) + exc A B := by
  induction s using Finset.induction with
  | empty => simp
  | insert t s n h => grw [sup_insert, sup_insert, sum_insert n, sup_assoc, sup_assoc, excess_sup_sup, h, add_assoc]

omit [Fintype T₀] in
theorem rk_sup_le_sum (s : Finset T₀) {Y : T₀ → α} {A} (l : ∀ t ∈ s, A ≤ Y t) : rk (s.sup Y ⊔ A) - rk A ≤ ∑ t ∈ s, (rk (Y t) - rk A) := by
  have := excess_sup_le_sum s Y (fun _ => A) A A
  rwa [sup_eq_right.2 sup_const_le, excess_of_ge₂ le_sup_right, excess_self₃, add_zero, sum_congr rfl fun t m => excess_of_ge₂ (l t m)] at this

def Super (P : α → Prop) (d : α → ℝ) : Prop := ∀ {X Y}, P X → P Y → P (X ⊔ Y) ∧ P (X ⊓ Y) ∧ d X + d Y ≤ d (X ⊔ Y) + d (X ⊓ Y)

omit [Fintype T₀] in
theorem Super.sum_le {P d} (k : Super (α := α) P d) (s : Finset T₀) {Y : T₀ → α} {A} (a : P A) (l : ∀ t ∈ s, A ≤ Y t) (p : ∀ t ∈ s, P (Y t))
    (r : ∑ t ∈ s, (rk (Y t) - rk A) ≤ rk (s.sup Y ⊔ A) - rk A) : P (s.sup Y ⊔ A) ∧ ∑ t ∈ s, (d (Y t) - d A) ≤ d (s.sup Y ⊔ A) - d A := by
  induction s using Finset.induction with
  | empty => simpa
  | insert t s n h =>
    rw [forall_mem_insert] at l p
    rw [sum_insert n, sup_insert, sup_assoc] at r ⊢
    have r₁ := rk_sup_le_sum s l.2
    have r₂ := rk_sup_add_inf (Y t) (s.sup Y ⊔ A)
    have i : A ≤ Y t ⊓ (s.sup Y ⊔ A) := le_inf l.1 le_sup_right
    obtain ⟨q, h⟩ := h l.2 p.2 (by linarith [rk_mono i])
    have u := k p.1 q
    rw [← eq_of_le_of_rk_le i (by linarith)] at u
    exact ⟨u.1, by linarith [u.2.2]⟩

theorem sum_over [Fintype M] (π : T → M) (w : M → ℝ) (f : M → T → ℝ) : ∑ t, w (π t) * f (π t) t = ∑ m, w m * ∑ t with π t = m, f m t := by
  rw [← sum_fiberwise univ π]
  exact sum_congr rfl fun m _ => by rw [mul_sum]; exact sum_congr rfl fun t h => by rw [(mem_filter.1 h).2]

theorem over_eq {π : T → M} {p : M → T → Prop} (h : ∀ t, p (π t) t) (m) : ∀ t ∈ ({t | π t = m} : Finset T), p m t :=
  fun t k => (mem_filter.1 k).2 ▸ h t

namespace Valid
variable {R} (h : R.Valid) {Y : T₀ → α} (l : ∀ t, R.bot (R.over₀ t) ≤ Y t) (u : ∀ t, Y t ≤ R.part t)
include h

omit [OrderBot α] [RankLattice α] in
theorem bot_le {t X} (l : R.lo₀ t ≤ X) : R.bot (R.over₀ t) ≤ X ⊓ R.part t := by rw [← h.part_inf, inf_comm]; exact inf_le_inf_right _ l

theorem rk_inf_part {t X} (s : R.part t ⊔ R.lo₀ t = R.hi₀ t) (l : R.lo₀ t ≤ X) (u : X ≤ R.hi₀ t) :
    rk (X ⊓ R.part t) - rk (R.bot (R.over₀ t)) = rk X - rk (R.lo₀ t) := by
  have a := rk_sup_add_inf (R.part t) (R.lo₀ t)
  have b := rk_sup_add_inf X (R.part t)
  rw [s, h.part_inf] at a; rw [show X ⊔ R.part t = R.hi₀ t by order] at b; linarith

include u

omit [RankLattice α] in
theorem sum_le (m) : R.sum Y m ≤ R.top m :=
  sup_le (Finset.sup_le (over_eq (p := fun m t => Y t ≤ R.top m) (fun t => (u t).trans (h.part_le_top t)) m)) (h.le_top m)

include l

theorem rk_sum (m) : rk (R.sum Y m) - rk (R.bot m) = ∑ t with R.over₀ t = m, (rk (Y t) - rk (R.bot m)) := by
  refine (rk_sup_le_sum _ (over_eq (p := fun m t => R.bot m ≤ Y t) l m)).antisymm ?_
  refine (sum_le_sum fun t k => ?_).trans ((h.fills₀ m).inside le_sup_right (h.sum_le u m) rk).le
  have i : Y t ≤ R.sum Y m ⊓ R.hi₀ t := le_inf (le_sup_of_le_left (le_sup k)) ((u t).trans (h.part_le t))
  have a := excess_mono₃ i (le_refl (R.lo₀ t))
  have b := rk_mono ((inf_le_inf_right _ (u t)).trans (h.part_inf t).le)
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (h.le₀ t)] at a; rw [(mem_filter.1 k).2] at b
  exact le_trans (by linarith) a

variable [Fintype M]

theorem rk_gr : ∑ j, R.weight (R.over₁ j) * (rk (R.gr Y j) - rk (R.lo j)) = ∑ t, R.weight (R.over₀ t) * (rk (Y t) - rk (R.bot (R.over₀ t))) := by
  simp only [gr, rk_induced (h.le _)]
  rw [sum_over R.over₁ R.weight fun m j => rk (R.sum Y m ⊓ R.hi j) - rk (R.sum Y m ⊓ R.lo j), sum_over R.over₀ R.weight fun m t => rk (Y t) - rk (R.bot m)]
  exact sum_congr rfl fun m _ => by rw [← h.rk_sum l u]; exact congrArg _ ((h.fills m).inside le_sup_right (h.sum_le u m) rk)

theorem le_gr {P : M → α → Prop} {d : M → α → ℝ} (k : ∀ m, Super (P m) (d m)) (w : ∀ m, 0 ≤ R.weight m) (b : ∀ m, P m (R.bot m))
    (y : ∀ t, P (R.over₀ t) (Y t)) (lo : ∀ j, P (R.over₁ j) (R.lo j)) (hi : ∀ j, P (R.over₁ j) (R.hi j)) :
    ∑ t, R.weight (R.over₀ t) * (d (R.over₀ t) (Y t) - d (R.over₀ t) (R.bot (R.over₀ t))) ≤
      ∑ j, R.weight (R.over₁ j) * (d (R.over₁ j) (R.gr Y j) - d (R.over₁ j) (R.lo j)) := by
  rw [sum_over R.over₁ R.weight fun m j => d m (R.gr Y j) - d m (R.lo j), sum_over R.over₀ R.weight fun m t => d m (Y t) - d m (R.bot m)]
  refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (w m)
  obtain ⟨p, a⟩ := Super.sum_le (k m) _ (b m) (over_eq (p := fun m t => R.bot m ≤ Y t) l m) (over_eq (p := fun m t => P m (Y t)) y m) (h.rk_sum l u m).ge
  refine a.trans (((h.fills m).inside le_sup_right (h.sum_le u m) (d m)).ge.trans (sum_le_sum fun j e => ?_))
  obtain rfl := (mem_filter.1 e).2
  have := (k _ (k _ p (hi j)).2.1 (lo j)).2.2
  rw [inf_assoc, inf_eq_right.2 (h.le j)] at this; unfold gr sum; linarith

end Valid
end Regrading
end GaussianFoundations.Points.Construction
