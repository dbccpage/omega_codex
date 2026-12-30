import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Links
import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Defs
import Gln.GaussianModel.RationalPoints.Construction.Configurations.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds
open Finset Lin.Sub Recording
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {C : ℝ} {n N : ℕ}

structure Setup (b : WeightedConfiguration.Bond c.spectrum) (C : ℝ) (n N : ℕ) where
  h : HardFlag L C n
  S : Set Site
  const_H (π) : c.C (h.H π)
  const_F (u) : c.C (h.F u)
  on_H (π) : On S (h.H π)
  on_F (u) : On S (h.F u)
  axis : Bool × Fin N × Fin h.R → Axis c
  width (v) : (axis v).width = 2
  apart (v) : Disjoint S (axis v).sites
  disjoint : Pairwise fun v w => Disjoint (axis v).sites (axis w).sites

variable (c) in
structure Lines (R : ℕ) where
  line (i j : Fin R) : L.Sub (Bool × Unit)
  const (i j) : c.C (line i j)
  on (i j) : On ∅ (line i j)

abbrev Rec (N R : ℕ) := Record (Option (Fin N)) R

section
variable {R : ℕ} (ρ : Rec N R) (v : Bool × Fin R)

def side (σ : Bool) : Finset (Option (Fin N) × Fin R) := bif σ then ρ.right else ρ.left

def kept : Finset (Fin N) := {ℓ | (some ℓ, v.2) ∈ side ρ v.1}

def lineSign : ℝ := if (none, v.2) ∈ side ρ v.1 then -1 else 1

def active : Finset (Bool × Fin N × Fin R) := {v | v.2.1 ∈ kept ρ (v.1, v.2.2)}

def chance (b : WeightedConfiguration.Bond c.spectrum) : Option (Fin N) → ℝ := Option.elim' (1 / 2) fun _ => b.rank / 4

end

namespace Setup
variable {b : WeightedConfiguration.Bond c.spectrum} (s : Setup b C n N)

abbrev R : ℕ := s.h.R

abbrev ι : Type := (Fin s.h.R → Bool) × (Fin s.h.R → Unit)

def bond (ℓ : Fin N) (i j : Fin s.h.R) : L.Sub Unit :=
  (s.axis (true, ℓ, j)).Γ ((s.axis (false, ℓ, i)).K b.ψ) ⊓ ((s.axis (false, ℓ, i)).T 1 ⊓ (s.axis (true, ℓ, j)).T 1)

def sites : Bool × Option (Fin N) × Fin s.h.R → Set Site
  | (_, none, _) => ∅
  | (σ, some ℓ, i) => (s.axis (σ, ℓ, i)).sites

theorem on_bond (ℓ i j) : On ((s.axis (false, ℓ, i)).sites ∪ (s.axis (true, ℓ, j)).sites) (s.bond ℓ i j) :=
  Class.inf _ (Axis.on_Γ _ Set.subset_union_right (Axis.on_K _ Set.subset_union_left))
    (Class.inf _ (Axis.on_T _ Set.subset_union_left) (Axis.on_T _ Set.subset_union_right))

@[simps] def links (l : Lines c s.h.R) : Links s.h s.ι (Fin N) Bool Unit where
  index := .refl _
  bond := s.bond
  line := l.line
  S := s.S
  sites := s.sites
  apart := by rintro ⟨σ, _ | ℓ, i⟩ <;> simp [sites, s.apart]
  disjoint := by
    rintro ⟨σ, _ | ℓ, i⟩ ⟨τ, _ | m, j⟩ e <;> try simp [sites]
    exact s.disjoint (by simpa using e)
  on_H := s.on_H
  on_F := s.on_F
  on_bond := s.on_bond
  on_line i j := On.mono (l.on i j) (Set.empty_subset _)

abbrev fibre (l : Lines c s.h.R) : Fibre s.h s.ι (Option (Fin N)) := (s.links l).fibre

def Binomial (l : Lines c s.h.R) : Prop := ∀ π r, rk ((s.fibre l).word π r) - rk ((s.fibre l).rest π r) =
  Nat.card s.ι * ∏ a, if a ∈ r then chance b a.1 else 1 - chance b a.1

@[simps axes] def vars (A : Finset (Bool × Fin N × Fin s.h.R)) : Vars c where
  axes := A.image s.axis
  w F := if F ∈ A.image s.axis then 1 else 0
  disjoint m n e := by
    obtain ⟨v, -, rfl⟩ := mem_image.1 m
    obtain ⟨w, -, rfl⟩ := mem_image.1 n
    exact s.disjoint fun k => e (k ▸ rfl)
  pos m := by simp only [m, ↓reduceIte, one_pos]
  lt m := by simp only [m, ↓reduceIte]; obtain ⟨v, -, rfl⟩ := mem_image.1 m; simp [s.width]
  junk m := by simp only [m, ↓reduceIte]

def probe (x : c.spectrum.N) (v : Bool × Fin s.h.R) (A : Finset (Fin N)) (F : Axis c) : c.spectrum.N :=
  if ∃ ℓ ∈ A, F = s.axis (v.1, ℓ, v.2) then x else 0

end Setup
end GaussianFoundations.Points.Construction.GaussianMixingBounds
