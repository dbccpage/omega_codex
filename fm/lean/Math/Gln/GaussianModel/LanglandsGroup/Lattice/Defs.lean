import Gln.GaussianModel.LanglandsGroup.IntermediateStatements
import Gln.GaussianModel.Foundations.CodesAndCurves.Length

noncomputable section

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Maass Filter

variable {L L' : Lin} [World L] [World L'] {ι κ α : Type} [Finite ι] [Finite κ] [Fintype α]

def excessLength (V : L.Div) (X Y : L.Sub ι) : ℝ := lenAt V (.fst + .snd) (X.prod Y) - ddeg V * rk Y

def latDeg (Y : α → L.Sub ι) (J : α → L.Div) (X : L.Sub ι) : ℝ := -ht X - ∑ k, excessLength (J k) X (Y k)

def LatBest (Y : α → L.Sub ι) (J : α → L.Div) (a : ℝ) (X : L.Sub ι) : Prop :=
  Bdl X ∧ ∀ X', Bdl X' → latDeg Y J X' - a * rk X' ≤ latDeg Y J X - a * rk X

open Classical in
def latStep (Y : α → L.Sub ι) (J : α → L.Div) (a : ℝ) : L.Sub ι := if h : ∃ X, IsGreatest {X | LatBest Y J a X} X then h.choose else ⊥

open Sheaf in
def latSheaf [Core L] (Y : α → L.Sub ι) (J : α → L.Div) : L.Sheaf ι := Finset.univ.inf fun k => sheaf (Y k) ⊔ (ideal (J k)).pow ι

structure NearIdeal (V : L.Div) (ε : ℝ) (f : Mat κ Unit) (B : L.Sub κ) : Prop where
  bdl : Bdl B
  le_rk : 1 - ε ≤ rk (B.map f)
  lenAt_le : lenAt V f B ≤ ε
  ht_le : ht B - ht (B ⊓ ker f) ≤ ddeg V + ε

def DivOver (F : SubField L) (V : L.Div) : Prop := ∀ ε > 0, ∃ (κ : Type) (_ : Finite κ) (f : Mat κ Unit) (B : L.Sub κ), F B ∧ NearIdeal V ε f B

def DivMap {F : SubField L} (σ : PartialFieldEmb F L') (V : L.Div) (V' : L'.Div) : Prop :=
  ∀ ε > 0, ∃ (κ : Type) (_ : Finite κ) (f : Mat κ Unit) (B : L.Sub κ), F B ∧ NearIdeal V ε f B ∧ NearIdeal V' ε f (σ B)

structure LimitSubfieldData (F₀ F : SubField L) (φ : Ext L L') where
  field : SubField L'
  div : Set L'.Div
  latStep_mem {ι α : Type} [Finite ι] [Fintype α] {Y : α → L.Sub ι} {J : α → L'.Div} : (∀ k, F₀ (Y k)) → (∀ k, Neutral (Y k)) →
    Probe.Separate J → (∀ k, J k ∈ div) → ∀ a, field (latStep (fun k => φ (Y k)) J a)
  𝒰 : Ultrafilter ℕ
  le_atTop : (𝒰 : Filter ℕ) ≤ atTop
  emb : PartialFieldEmb field (FieldUltrapower 𝒰 L)
  range_le : emb.range ≤ F.upow 𝒰
  extension_mem_subfield {ι : Type} [Finite ι] {X : L.Sub ι} : F X → field (φ X) ∧ emb (φ X) = udiag 𝒰 L X
  const_compatibility {ι : Type} [Finite ι] {X : (FieldUltrapower 𝒰 L).Sub ι} : (F ⊓ constants L).upow 𝒰 X → ∃ C, field C ∧ Neutral C ∧ emb C = X

end LanglandsGroupTheory
