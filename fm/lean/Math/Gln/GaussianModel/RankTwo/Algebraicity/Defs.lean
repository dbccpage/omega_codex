import Gln.GaussianModel.RankTwo.BaseChange.GroundField
import Gln.GaussianModel.RankTwo.GenericSurface.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.Defs
import Gln.GaussianModel.MaassForms.RemoteFields.Degeneration

noncomputable section
namespace RankTwoForms.Algebraicity₂
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Surf
open GaussianFoundations.Nullstellensatz (Spins Extension RankOneConstantFlag img)

section
variable {K F Ω : Lin} [Tensor K] [Tensor F] [Tensor Ω] (P : Spins)

def atLeast (Y : Ω.Sub Unit) (A : Finset ℕ) (j : ℕ) : Ω.Sub Unit := (A.powersetCard j).sup (Remote.prodOn P Y)

structure Thresholds (s : ℝ) (m : ℕ) (u : Finset ℕ → ℕ → RankOneConstantFlag K) : Prop where
  «on» {A : Finset ℕ} (j t) : A ⊆ range m → On (P.sites A) (u A j t)
  scoresIn {A} (j) : A ⊆ range m → (u A j).LawSupportedIn (Set.Icc 0 1)
  mean {A} (j) : A ⊆ range m → (u A j).mean = ∑ i ∈ Icc j #A, (#A).choose i * s ^ i * (1 - s) ^ (#A - i)
  le_insert {A i} (j) : insert i A ⊆ range m → u A j ≤ u (insert i A) j
  insert_le {A i} (j) : insert i A ⊆ range m → u (insert i A) (j + 1) ≤ u A j
  symm {π : Equiv.Perm ℕ} {A} (j t) : (∀ i ≥ m, π i = i) → A ⊆ range m → perm (P.move π) (u A j t) = u (A.image π) j t

def Averaged (e : SitedFieldEmbedding K F) (j : SitedFieldEmbedding F Ω) (Y : Ω.Sub Unit) : Prop :=
  ∃ S : Set Site, S.Countable ∧ ∀ P : Spins, S ⊆ P.sites {0} → ∀ (tests : Finset (Finset ℕ × ℕ × F.Sub Unit)), ∀ δ > 0,
    ∃ π > 0, ∀ (m : ℕ) (𝒵 : Finset (F.Sub Unit)), ∃ u, Thresholds P (rk Y) m u ∧ ∀ A ⊆ range m, ∀ Z ∈ 𝒵, ∀ (w : ℕ → ℝ) (θ : ℝ), 0 ≤ w →
      (∀ (M : Extension F) (X : M.Ω.Sub Unit), On (P.sites {0}) X → rk X = rk Y →
        (∀ t ∈ tests, rk (atLeast P Y t.1 t.2.1 ⊓ j t.2.2) - δ ≤ rk (atLeast P X t.1 t.2.1 ⊓ M.j t.2.2)) →
          θ ≤ ∑ i ∈ range (#A + 1), w i * rk (atLeast P X A i ⊓ M.j Z)) →
      π * θ ≤ ∑ i ∈ range (#A + 1), w i * (img e.toEmb (u A i)).meanOn Z

end

variable {K F : Ground} (e : K.Hom F)

structure Residue where
  (N Ω : Ground)
  base : K.Hom N
  near : N.Hom Ω
  far : F.Hom Ω
  comm : near.comp base = far.comp e

variable {e} in
def Residue.Averaged (Q : Residue e) : Prop := Dense {Y | Algebraicity₂.Averaged e.emb Q.far.emb (Q.near.emb Y)}

variable {e} in
abbrev Residue.upow (Q : Residue e) {I : Type} (𝒰 : Ultrafilter I) : Residue (e.upow 𝒰) :=
  ⟨_, _, Q.base.upow 𝒰, Q.near.upow 𝒰, Q.far.upow 𝒰, Ground.Hom.ext <| by
    simpa only [Ground.Hom.comp_emb, Ground.Hom.upow_emb, SitedFieldEmbedding.upow, SitedFieldEmbedding.uprod_comp] using congrArg (·.emb.upow 𝒰) Q.comm⟩

def Recurrent (α : F.S.SystemClass₂) : Prop := ∀ ε > 0, ∃ (Q : Residue e) (β : _), Q.Averaged ∧ Nef β ∧ dist (Q.near.cl β) (Q.far.cl α) ≤ ε

def Algebraic (D : F.S.Prim) : Prop := ∀ (C M : Ground) (i : K.Hom C) (τ : C.Hom M) (j : F.Hom M), τ.comp i = j.comp e →
  IsClosure (⊤ : SubField C.k) ⊤ → ∃ D', τ.prim D' = j.prim D

end RankTwoForms.Algebraicity₂
