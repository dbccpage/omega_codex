import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Grading
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.SignOperators
import Gln.GaussianModel.RationalPoints.Statement.HardConstants

noncomputable section
namespace GaussianFoundations.Points
open Finset Equiv Lin.Sub GaussianFoundations.Flag Maass
variable {L : Lin} [World L] {C : ℝ} {n : ℕ} {ι Λ : Type} [Finite ι] [Fintype Λ] [DecidableEq Λ]

@[simps] def HardFlag.partition (h : HardFlag L C n) : Partition L (Perm (Fin h.R)) := ⟨h.H, top_unique fun x _ => by
  rw [show x = ∑ π, fun _ => h.proj π (x ()) by ext; simp [h.sum_proj]]
  exact sum_mem fun π m => le_sup (f := h.H) m (h.proj_mem ..), h.direct⟩

namespace Construction.Recording

variable (ι) in
def powMap : Flag.Map (L.Sub Unit) (L.Sub ι) := .ofScale (pow ι) (fun _ _ => pow_mono) pow_top _ rk_pow

@[simp] theorem powMap_apply (X : L.Sub Unit) : powMap ι X = X.pow ι := rfl

structure Fibre (h : HardFlag L C n) (ι Λ : Type) [Finite ι] [Fintype Λ] [DecidableEq Λ] extends Layout (L.Sub ι) Λ h.R where
  S : Set Site
  H_eq (π) : H π = (h.H π).pow ι
  on_H (π) : On S (h.H π)
  on_F (u) : On S (h.F u)
  off (ℓ i j) : On Sᶜ (link ℓ i j)
  grid (π) : ∑ r, (rk (toLayout.word π r) - rk (toLayout.rest π r)) = Nat.card ι

namespace Fibre
variable {h : HardFlag L C n} (D : Fibre h ι Λ) (π : Perm (Fin h.R)) (r : Finset (Λ × Fin h.R)) (ρ : Record Λ h.R)

theorem apart {κ : Type} [Finite κ] {X : L.Sub κ} (o : On D.Sᶜ X) : h.partition.Off X := Partition.In.off (Q := h.partition) D.on_H o

theorem on_word : On D.Sᶜ (D.word π r) := (On _).finsetInf fun _ _ => D.off ..
theorem on_rest : On D.Sᶜ (D.rest π r) := (On _).finsetSup fun _ _ => D.on_word ..

theorem sup_eq_mix (s : Finset (Perm (Fin h.R))) (X : Perm (Fin h.R) → L.Sub ι) :
    (s.sup fun π => X π ⊓ D.H π) = h.partition.mix fun π => if π ∈ s then X π else ⊥ := by
  refine .trans ?_ (sup_congr rfl fun π _ => (apply_ite (· ⊓ (h.H π).pow ι) ..).symm)
  simp [D.H_eq, sup_ite]

theorem rk_sup (s : Finset (Perm (Fin h.R))) {X : Perm (Fin h.R) → L.Sub ι} (o : ∀ π, On D.Sᶜ (X π)) :
    rk (s.sup fun π => X π ⊓ D.H π) = ∑ π ∈ s, rk (h.H π) * rk (X π) := by
  rw [sup_eq_mix, Partition.rk_mix _ fun π => D.apart (by split <;> in_class)]; simp [apply_ite rk]

theorem rk_member : rk (D.upper ρ) - rk (D.lower ρ) = ∑ π ∈ ρ.fits, rk (h.H π) * (rk (D.word π ρ.left) - rk (D.rest π ρ.left)) := by
  simp [Layout.upper, Layout.lower, D.rk_sup _ (D.on_word · _), D.rk_sup _ (D.on_rest · _), mul_sub]

theorem sum_rk_member : ∑ ρ, (rk (D.upper ρ) - rk (D.lower ρ)) = Nat.card ι := by
  simp only [rk_member, ← Fintype.sum_ite_mem (Record.fits _)]
  rw [sum_comm]; simp only [Record.sum_fits, Record.of_left, ← mul_sum, D.grid, ← sum_mul, h.direct, one_mul]

theorem sup_upper : univ.sup D.upper = ⊤ := top_unique <| (parts ι h.partition).sup_eq ▸ Finset.sup_le fun π _ =>
  le_sup_of_le (mem_univ _) (by simpa [Layout.word, D.H_eq] using D.le_upper π ∅)

theorem below_inf_upper : D.below ρ ⊓ D.upper ρ = D.lower ρ := by
  have l (ρ) : D.lower ρ ≤ D.below ρ ⊓ D.upper ρ := le_inf (Finset.sup_le fun π _ => by
    rw [Layout.rest, D.H_eq, finsetSup_inf_pow (Q := h.H π) fun _ _ => D.apart (D.on_word ..) π, ← D.H_eq]
    exact Finset.sup_le fun a m => le_sup_of_le (mem_filter.2 ⟨mem_univ _, Record.lt_of_ssubset (ssubset_insert (mem_compl.1 m))⟩) (D.le_upper ..))
    (D.lower_le_upper ρ)
  refine (eq_of_le_of_rk_le (l ρ) ((sum_eq_sum_iff_of_le fun ρ _ => rk_mono (l ρ)).1 ?_ ρ (mem_univ _)).ge).symm
  have e := sum_excess_partialSup D.upper ⊥ univ
  have := D.sum_rk_member
  simp only [excess_eq_rank_sub_rank_inf₂, sum_sub_distrib, D.sup_upper, inf_comm (D.upper _), bot_sup_eq, top_inf_eq, rk_bot, rk_top, Layout.below] at *
  linarith

abbrev Member := Between (D.lower ρ) (D.upper ρ)

theorem rk_eq {ρ} (X : D.Member ρ) : rk X = rk X.1 - rk (D.lower ρ) := by rw [Between.rk_def, inf_eq_left.2 (D.lower_le_upper ρ)]

def gr : Flag.Map (L.Sub ι) (D.Member ρ) :=
  .ofQuot (fun X => ⟨D.grade ρ X, inf_le_inf_right _ (le_sup_of_le_right (D.below_inf_upper ρ ▸ inf_le_left)), inf_le_right⟩)
    (fun _ _ l => inf_le_inf_right _ (sup_le_sup_right l _)) (Between.ext (by simp [Layout.grade])) (D.below ρ) (D.below ρ ⊔ D.upper ρ) one_pos fun X => by
      have := rk_sup_add_inf (X ⊔ D.below ρ) (D.upper ρ)
      rw [sup_assoc] at this; rw [rk_eq]; simp only [Layout.grade, ← below_inf_upper]
      linarith [rk_sup_add_inf X (D.below ρ), rk_sup_add_inf X (D.below ρ ⊔ D.upper ρ), rk_sup_add_inf (D.below ρ) (D.upper ρ)]

@[simp] theorem val_gr (X) : (D.gr ρ X).1 = D.grade ρ X := rfl

theorem grades : Grades univ (fun _ => 1) D.gr :=
  ⟨by simp, fun X => by simp only [rk_eq, val_gr, one_mul]; simp only [← below_inf_upper]; exact sum_rk_partial D.sup_upper X⟩

def F₁ : Flag (D.Member ρ) := (h.F.map (powMap ι)).map (D.gr ρ)

@[simp] theorem val_F₁ (u) : (D.F₁ ρ u).1 = D.grade ρ ((h.F u).pow ι) := rfl

def weight : ℝ := if π ∈ ρ.fits then rk (h.H π) * (rk (D.word π ρ.left) - rk (D.rest π ρ.left)) else 0

theorem sum_weight : ∑ ρ, D.weight π ρ = Nat.card ι * rk (h.H π) := by
  simp only [weight, Record.sum_fits, Record.of_left, ← mul_sum, D.grid]; ring

theorem sup_inf_H (s : Finset (Perm (Fin h.R))) (X : Perm (Fin h.R) → L.Sub ι) :
    D.H π ⊓ (s.sup fun π => X π ⊓ D.H π) = if π ∈ s then X π ⊓ D.H π else ⊥ := by
  rw [sup_eq_mix, inf_comm, D.H_eq]; exact (h.partition.mix_inf_event _ π).trans (by split <;> simp)

theorem rk_induce_H : rk (induce (D.lower ρ) (D.upper ρ) (D.H π)) = D.weight π ρ := by
  have (X : L.Sub ι) (o : On D.Sᶜ X) : rk (X ⊓ D.H π) = rk (h.H π) * rk X := by rw [D.H_eq, mul_comm]; exact rk_inf_pow (D.apart o π)
  rw [rk_induce (D.lower_le_upper ρ), Layout.upper, Layout.lower, sup_inf_H, sup_inf_H, weight]
  split <;> simp [this, D.on_word, D.on_rest, mul_sub]

def summands : Summands (D.Member ρ) (Perm (Fin h.R)) where
  part π := induce _ _ (D.H π)
  sup_eq := top_unique <| Between.le_def.2 <| Finset.sup_le fun π m => le_trans
    (le_sup_of_le_left (le_inf inf_le_right (le_sup (f := fun π => D.word π ρ.left ⊓ D.H π) m)))
    (Between.le_def.1 (le_sup (f := fun π => induce (D.lower ρ) (D.upper ρ) (D.H π)) (mem_univ π)))
  sum_rk := by simp only [rk_induce_H]; simp [rk_eq, rk_member, weight]

@[simp] theorem rk_summands : rk (D.summands ρ π) = D.weight π ρ := D.rk_induce_H π ρ

theorem val_summands : (D.summands ρ π).1 = D.H π ⊓ D.upper ρ ⊔ D.lower ρ := by simp [summands, D.lower_le_upper]

theorem val_sup_summands (s : Finset (Perm (Fin h.R))) :
    (s.sup (D.summands ρ)).1 = ((s ∩ ρ.fits).sup fun π => D.word π ρ.left ⊓ D.H π) ⊔ D.lower ρ := by
  induction s using Finset.induction with
  | empty => simp [D.lower_le_upper]
  | insert π s _ e =>
    rw [sup_insert, Between.val_sup, e, val_summands, Layout.upper, sup_inf_H, ← sup_sup_distrib_right]
    split <;> simp [*]

def signs : Action (D.Member ρ) (Perm (Fin h.R) → ZMod 2) :=
  (Recording.signs ι h.partition).between (by simp [Layout.lower, sup_eq_mix]) (by simp [Layout.upper, sup_eq_mix])

@[simp] theorem val_signs (s X) : (D.signs ρ s X).1 = (sign h.partition s).image X.1 := rfl

def Free (X : L.Sub ι) : Prop := ∃ Y : Perm (Fin h.R) → L.Sub ι, (∀ π, On D.Sᶜ (Y π)) ∧ X = h.partition.mix Y

theorem free_sup (s : Finset (Perm (Fin h.R))) {X : Perm (Fin h.R) → L.Sub ι} (o : ∀ π ∈ s, On D.Sᶜ (X π)) : D.Free (s.sup fun π => X π ⊓ D.H π) :=
  ⟨_, fun π => by split; exacts [o π ‹_›, Class.bot _], D.sup_eq_mix s X⟩

def Recorded (η : ℝ) : Prop := ∀ (G : ∀ ρ, Flag (D.Member ρ)) (f : Perm (Fin h.R) → ℝ), (∀ ρ t, D.Free (G ρ t).1) →
  (∀ π, ∑ ρ, (G ρ).meanOn (D.summands ρ π) = Nat.card ι * rk (h.H π) * f π) →
    ∑ ρ, pair (D.F₁ ρ) (G ρ) ≤ Nat.card ι * pair h.F ((parts Unit h.partition).label f) + η * √(Nat.card ι * ∑ ρ, ‖G ρ‖ ^ 2)

def mismatch (W : ℕ → D.Member ρ) (N : ℕ) (f g : Perm (Fin h.R) → ℝ) : ℝ :=
  ∑ t ∈ range N, ‖((D.summands ρ).label f).map (induce (W t) (W (t + 1))) + ((D.summands ρ).label g).map (induce (W t) (W (t + 1)))‖ ^ 2

end Fibre

def reading {R : ℕ} (s : Finset (Fin R)) (ξ : Bool × Fin R → ℝ) (π : Perm (Fin R)) : ℝ := (∑ i ∈ s, ξ (false, i) * ξ (true, π i)) / √R

end GaussianFoundations.Points.Construction.Recording
