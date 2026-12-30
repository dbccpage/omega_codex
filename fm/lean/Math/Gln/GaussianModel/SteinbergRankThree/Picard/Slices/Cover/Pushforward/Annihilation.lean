import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Koszul.LongExactSequence
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Defs

namespace SteinbergRankThree.Picard.Slices.Push
open GaussianFoundations Finset Picard.Graded

variable {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]

theorem climb {Q : (ι → ℕ) → Prop} {a b : ι → ℕ} (l : a ≤ b) (h : Q a) (s : ∀ c k, a ≤ c → c + Pi.single k 1 ≤ b → Q c → Q (c + Pi.single k 1)) :
    Q b := by
  induction b using WellFoundedLT.induction with | _ b i
  obtain rfl | o := l.eq_or_lt
  · exact h
  obtain ⟨k, o⟩ := (Pi.lt_def.1 o).2
  obtain ⟨c, u, rfl⟩ : ∃ c ≥ a, c + Pi.single k 1 = b := by
    refine ⟨b - Pi.single k 1, fun j => ?_, funext fun j => ?_⟩ <;> have := l j <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply] <;> grind
  exact s c k u le_rfl (i c (Pi.lt_def.2 ⟨le_self_add, k, by simp⟩) u fun c k x y => s c k x (y.trans le_self_add))

theorem descend {Q : (ι → ℕ) → Prop} {a b : ι → ℕ} (l : a ≤ b) (h : Q b)
    (s : ∀ c k, a ≤ c → c + Pi.single k 1 ≤ b → Q (c + Pi.single k 1) → Q c) : Q a :=
  climb (Q := fun c => Q c → Q a) l id (fun c k x y i q => i (s c k x y q)) h

theorem kills_of_one {R : Pencils ι S} {D e : ι → ℕ} {E : Graded R.sec D} (r : E.Regular R.x) {t} (m : t ∈ R.sec e) (l : 2 + e ≤ D)
    (h : E.KillsAt 1 e t) : E.Kills e t := by
  intro a o
  have w {c : ι → ℕ} (k : c ≤ a ⊔ 1) : c + e ≤ D := fun j => by
    have := l j; have := o j; have := k j
    simp only [Pi.add_apply, Pi.sup_apply, Pi.one_apply, Pi.ofNat_apply] at *
    omega
  have q {c k x} (u : c + Pi.single k 1 ≤ a ⊔ 1) (i) (y : x ∈ E.top c) :=
    act_comm (b := c + Pi.single k 1) (b' := c + e) rfl rfl rfl (w u) m (R.x_mem k i) y
  refine descend (Q := (E.KillsAt · e t)) (le_sup_left (b := 1)) (climb (Q := (E.KillsAt · e t)) le_sup_right h ?_) ?_ <;> intro c k p u i x y
  · obtain ⟨z, v, b⟩ := (r k).exists_sum (a := c - Pi.single k 1) (b := c)
      (funext fun j => by have := p j; simp [Pi.single_apply] at *; grind) rfl (le_self_add.trans (w u)) y
    rw [← sub_add_cancel x (∑ j, E.act c (c + Pi.single k 1) (R.x k j) (z j)), map_add, map_sum]
    exact add_mem (E.act_bot rfl (w u) m b) (sum_mem fun j _ => q u j (v j) ▸ E.act_bot (add_right_comm ..) (w u) (R.x_mem k j) (i _ (v j)))
  · refine (r k).mem_bot (add_right_comm ..) (fun j => ?_) (E.act_top rfl (w (le_self_add.trans u)) m y) fun j =>
      q u j y ▸ i _ (E.act_top rfl (le_self_add.trans (w u)) (R.x_mem k j) y)
    have l := l j; have o := o j; have p : a j ≤ c j := p j; have u := u j
    simp only [Pi.add_apply, Pi.sup_apply, Pi.one_apply, Pi.ofNat_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at l o u ⊢
    grind

end SteinbergRankThree.Picard.Slices.Push
