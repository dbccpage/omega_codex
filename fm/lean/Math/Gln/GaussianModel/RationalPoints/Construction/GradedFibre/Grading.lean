import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.DirectSummands

noncomputable section
namespace GaussianFoundations.Points.Construction.Recording
open Finset Equiv
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {R : ℕ}

@[ext] structure Record (Λ : Type) (R : ℕ) where
  (left right : Finset (Λ × Fin R))

namespace Record
def equiv : Record Λ R ≃ Finset (Λ × Fin R) × Finset (Λ × Fin R) := ⟨fun ρ => (ρ.left, ρ.right), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩

instance instFintype : Fintype (Record Λ R) := .ofEquiv _ equiv.symm

@[irreducible] def key (ρ : Record Λ R) : ℕ ×ₗ ℕ := toLex (#ρ.leftᶜ, Fintype.equivFin _ ρ)

instance instLinearOrder : LinearOrder (Record Λ R) := .lift' key fun _ _ h => by simp_all [key, Fin.val_inj]

theorem lt_of_ssubset {ρ σ : Record Λ R} (h : σ.left ⊂ ρ.left) : ρ < σ := by
  change key ρ < key σ; unfold key; exact .left _ _ (card_lt_card (compl_ssubset_compl.2 h))

@[simps left] def of (π : Perm (Fin R)) (r : Finset (Λ × Fin R)) : Record Λ R := ⟨r, {a | (a.1, π.symm a.2) ∈ r}⟩

@[simp] theorem mem_right {π : Perm (Fin R)} {r : Finset (Λ × Fin R)} {a} : a ∈ (of π r).right ↔ (a.1, π.symm a.2) ∈ r := by simp [of]

def fits (ρ : Record Λ R) : Finset (Perm (Fin R)) := {π | ∀ ℓ i, (ℓ, π i) ∈ ρ.right ↔ (ℓ, i) ∈ ρ.left}

theorem mem_fits {ρ : Record Λ R} {π} : π ∈ ρ.fits ↔ ∀ ℓ i, (ℓ, π i) ∈ ρ.right ↔ (ℓ, i) ∈ ρ.left := by simp [fits]

theorem mem_fits_iff_of {ρ : Record Λ R} {π} : π ∈ ρ.fits ↔ of π ρ.left = ρ := by
  simp only [mem_fits, Record.ext_iff, of_left, true_and]; simp only [Finset.ext_iff, Prod.forall]
  exact forall_congr' fun ℓ => π.forall_congr (by simp [Iff.comm])

@[simp] theorem fits_of (π : Perm (Fin R)) (r : Finset (Λ × Fin R)) : π ∈ (of π r).fits := mem_fits_iff_of.2 rfl

theorem sum_fits {M : Type*} [AddCommMonoid M] (π : Perm (Fin R)) (f : Record Λ R → M) : (∑ ρ, if π ∈ ρ.fits then f ρ else 0) = ∑ r, f (of π r) :=
  (Fintype.sum_of_injective (of π) (fun _ _ h => congrArg left h) _ _ (fun _ n => ite_eq_right fun h => n ⟨_, mem_fits_iff_of.1 h⟩) (by simp)).symm

end Record

structure Layout (α : Type*) (Λ : Type) (R : ℕ) where
  H : Perm (Fin R) → α
  link (ℓ : Λ) (i j : Fin R) : α

namespace Layout
variable {α β : Type*} [Lattice α] [BoundedOrder α] [Lattice β] [BoundedOrder β] (D : Layout α Λ R) (π : Perm (Fin R))
  (r : Finset (Λ × Fin R)) (ρ : Record Λ R)

def word : α := r.inf fun a => D.link a.1 a.2 (π a.2)

def rest : α := rᶜ.sup fun a => D.word π (insert a r)

def upper : α := ρ.fits.sup fun π => D.word π ρ.left ⊓ D.H π

def lower : α := ρ.fits.sup fun π => D.rest π ρ.left ⊓ D.H π

def below : α := Finset.sup {σ | σ < ρ} D.upper

def grade (X : α) : α := (X ⊔ D.below ρ) ⊓ D.upper ρ

theorem rest_le : D.rest π r ≤ D.word π r := Finset.sup_le fun _ _ => inf_mono (subset_insert ..)

theorem lower_le_upper : D.lower ρ ≤ D.upper ρ := sup_mono_fun fun _ _ => inf_le_inf_right _ (D.rest_le ..)

theorem le_upper : D.word π r ⊓ D.H π ≤ D.upper (.of π r) := le_sup (f := fun π => D.word π r ⊓ D.H π) (Record.fits_of π r)

@[simps] def map (φ : α → β) : Layout β Λ R := ⟨fun π => φ (D.H π), fun ℓ i j => φ (D.link ℓ i j)⟩

structure Related (p : α → β → Prop) (D : Layout α Λ R) (E : Layout β Λ R) : Prop where
  bot : p ⊥ ⊥
  top : p ⊤ ⊤
  sup {a b c d} : p a c → p b d → p (a ⊔ b) (c ⊔ d)
  inf {a b c d} : p a c → p b d → p (a ⊓ b) (c ⊓ d)
  H : ∀ π, p (D.H π) (E.H π)
  link (ℓ i j) : p (D.link ℓ i j) (E.link ℓ i j)

namespace Related
variable {D} {p : α → β → Prop} {E : Layout β Λ R} (h : Related p D E)
include h

omit [Fintype Λ] [DecidableEq Λ] in
theorem finsetSup {σ : Type*} (s : Finset σ) {f g} (e : ∀ a, p (f a) (g a)) : p (s.sup f) (s.sup g) := by
  induction s using Finset.cons_induction <;> simp [h.bot, h.sup, *]

omit [Fintype Λ] [DecidableEq Λ] in
theorem word : p (D.word π r) (E.word π r) := by unfold Layout.word; induction r using Finset.cons_induction <;> simp [h.top, h.inf, h.link, *]

theorem rest : p (D.rest π r) (E.rest π r) := h.finsetSup _ fun _ => h.word ..
theorem upper : p (D.upper ρ) (E.upper ρ) := h.finsetSup _ fun π => h.inf (h.word ..) (h.H π)
theorem lower : p (D.lower ρ) (E.lower ρ) := h.finsetSup _ fun π => h.inf (h.rest ..) (h.H π)
theorem below : p (D.below ρ) (E.below ρ) := h.finsetSup _ h.upper
theorem grade {X Y} (e : p X Y) : p (D.grade ρ X) (E.grade ρ Y) := h.inf (h.sup e (h.below ρ)) (h.upper ρ)

end Related
end Layout

theorem sum_excess_partialSup {α P : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [LinearOrder P] (U : P → α) (X : α) (s : Finset P) :
    ∑ a ∈ s, exc (U a) (X ⊔ {b ∈ s | b < a}.sup U) = exc (s.sup U) X := by
  induction s using Finset.induction_on_max with
  | empty => simp [exc]
  | insert a s l h =>
    rw [sum_insert fun m => (l a m).false, sum_congr rfl fun b m => by rw [filter_insert, ite_eq_right (l b m).not_gt], h,
      filter_insert, ite_eq_right (lt_irrefl a), filter_true_of_mem l]
    simp [exc, sup_assoc, sup_comm X]

theorem sum_rk_partial {α P : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [LinearOrder P] [Fintype P] {U : P → α} (h : univ.sup U = ⊤) (X : α) :
    ∑ a, (rk ((X ⊔ Finset.sup {b | b < a} U) ⊓ U a) - rk (Finset.sup {b | b < a} U ⊓ U a)) = rk X := by
  have e := sum_excess_partialSup U X univ
  have e' := sum_excess_partialSup U ⊥ univ
  simp only [excess_eq_rank_sub_rank_inf₂, sum_sub_distrib, h, inf_comm (U _), bot_sup_eq, top_inf_eq, rk_bot] at *
  linarith

end GaussianFoundations.Points.Construction.Recording
