import Gln.Reciprocity.FontaineMazur.Boxes.Defs

noncomputable section

open Real NumberField FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Boxes

variable {Γ : Type} [Group Γ] {B : Base}

structure IsKernel (K : ℝ) (κ : ℝ → ℂ) : Prop where
  eq_zero : ∀ u, K ≤ |u| → κ u = 0
  norm_le : ∀ u, ‖κ u‖ ≤ K
  norm_sub_le : ∀ u u', ‖κ u - κ u'‖ ≤ K * |u - u'|

def smoothMean (κ : ℝ → ℂ) (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑' p : ℕ, if p.Prime then (log p / p) • (κ (x - log p) * a p) else 0

def meanSlope (β : ℝ) (κ : ℝ → ℂ) (a : ℕ → ℂ) (x u : ℝ) : ℂ := exp (β * u) • smoothMean κ a (x + u)

namespace AdicRep.Reader

variable {L : AdicRep Γ B} (R : L.Reader) (W : FrobeniusSetting Γ) (ι : InfinitePlace B.E) (β : ℝ)

def HasValues (e : L.M) (a : Γ → ℕ → ℂ) : Prop :=
  ∃ C : ℕ, ∀ {p φ}, W.IsFrob p φ → ∀ γ, ∃ n : 𝓞 B.E, algebraMap _ _ n = R.form (γ * φ) (L.ρ γ e) ∧
    ‖B.emb n‖ ≤ (p : ℝ) ^ C ∧ B.emb n ι = (p : ℝ) ^ β • a (γ * φ) p

structure IsRealVector (a : Γ → ℕ → ℂ) : Prop where
  bounded : ∃ C, ∀ g p, ‖a g p‖ ≤ C
  coarse_mul : ∀ k ∈ L.coarse, ∀ g, a (k * g) = a g
  mem_span : a ∈ Submodule.span ℂ {a | ∃ e, R.HasValues W ι β e a}

def sloped (P : Points) (t n : ℕ) (g : Γ) {𝒮 : Type} [Finite 𝒮] [Nonempty 𝒮] (c : 𝒮 → ℂ) :
    P.Point (L.Reg n × 𝒮) :=
  R.displaced P t n g fun z => B.toTorus (Pi.single ι (c z))

end AdicRep.Reader

end FontaineMazurTheory.Boxes
