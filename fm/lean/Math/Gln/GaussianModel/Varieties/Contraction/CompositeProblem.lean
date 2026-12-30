import Gln.GaussianModel.Varieties.Contraction.OrdinaryClasses
import Gln.GaussianModel.Varieties.Contraction.Kernel
import Gln.GaussianModel.Varieties.CycleClasses.ProblemProducts

noncomputable section
namespace GaussianVarieties.Contract
open Module RamanujanBound TensorProduct

variable {A K α β ι J : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Ring K] [Algebra Qbar K] [Fintype ι] {S S' T : Blocks}

theorem exists_gens (s : Set (ι → Qbar)) : ∃ t : Finset (ι → Qbar), ↑t ⊆ s ∧ Submodule.span Qbar s = .span Qbar t :=
  (Submodule.fg_span_iff_fg_span_finset_subset s).1 (IsNoetherian.noetherian _)

def gens (s : Set (ι → Qbar)) : Finset (ι → Qbar) := (exists_gens s).choose

def sliced (W : Set ((J × (α → K)) × Set (ι → Qbar))) : Set (J × (α × ι → K)) := ⋃ c ∈ W, (fun k : ι → Qbar => (c.1.1, fun r => k r.2 • c.1.2 r.1)) '' gens c.2

variable (Z : Variety A) [e : Embedded Z T] [Jets.Base Z] {tw : ℕ → ℤ} {c : ℕ}

def annihilatingForms₃ (m : T.Mark) (d : ℕ) : Set (Index Z 1 d → Qbar) :=
  {k | ∃ φ : Dual Qbar (Qbar ⊗[A] Z.A), (∀ f ∈ (m.ideal 1).map e.bar, φ f = 0) ∧ ∀ p, k p = φ (1 ⊗ₜ basis Z 1 d p)}

namespace Chain
variable {Z} (B : Chain Z 1 tw c) (d d' : ℕ)

abbrev Middle := B.V 1 × Index Z 1 d × Index Z 1 d'

def equations : Set (B.Middle d d' → Qbar) := .range fun (l : B.V 0 × Dual A Z.A × Dual A Z.A) r =>
  algebraMap A Qbar (dualDistrib A _ _ (l.2.1 ⊗ₜ l.2.2) (B.d 0 r.1 l.1 * (basis Z 1 d r.2.1).1 ⊗ₜ (basis Z 1 d' r.2.2).1))

open Classical in
def comp (ψ : Problem (S.prod T) K α) (φ : Problem (T.prod S') K β) : Problem (S.prod S') K ((α × β) × B.Middle d d') := sliced <|
  Set.image2 (fun c b => ((Blocks.Mark.inl S' (c.1 <| .inl ·), fun p => if p.2 = b then c.2 p.1 else 0),
    {k | ∀ v q, (k ⟨v, ·, q⟩) ∈ annihilatingForms₃ Z (c.1 <| .inr ·) d})) ψ .univ ∪
  Set.image2 (fun c a => ((Blocks.Mark.inr S (c.1 <| .inr ·), fun p => if p.1 = a then c.2 p.2 else 0),
    {k | ∀ v p, (k ⟨v, p, ·⟩) ∈ annihilatingForms₃ Z (c.1 <| .inl ·) d'})) φ .univ ∪
  .range fun p => ((.zero, Pi.single p 1), B.equations d d')

end Chain
end GaussianVarieties.Contract
