import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.CountableFamily
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.SmallHeights.Defs

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count FormsAsCovers.Powers Filter Topology
open Grand.Far (Const)
open Grand.Volume (Exact Rep)

variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] [Complete Ω] {ι : Type} [Finite ι] (F : CoverField L)

abbrev intoClosure : SitedFieldEmbedding F.lin (CoverField.closure L).lin := SubField.inclusion F.le_closure

theorem isFree_up : F.IsFree ((CoverField.closure L).leg₁.comp (intoClosure F)) ((CoverField.closure L).leg₂.comp (intoClosure F)) := fun _ _ X Y =>
  ((CoverField.closure L).isFree_legs (intoClosure F X) (intoClosure F Y)).congr fun t => by
    rw [← CoverField.inclusion_flow (G := .closure L) F.le_closure, ← Hom.map_inf, Emb.rk_eq]

def toClosure : SitedFieldEmbedding F.Sq (CoverField.closure L).Sq := (isFree_up F).lift

@[simp] theorem toClosure_leg₁ (X : F.lin.Sub ι) : toClosure F (F.leg₁ X) = (CoverField.closure L).leg₁ (intoClosure F X) := (isFree_up F).lift_leg₁ X
@[simp] theorem toClosure_leg₂ (X : F.lin.Sub ι) : toClosure F (F.leg₂ X) = (CoverField.closure L).leg₂ (intoClosure F X) := (isFree_up F).lift_leg₂ X

variable {F}

structure IsGeneric (k : SubField Ω) (σ : SitedFieldEmbedding F.Sq Ω) : Prop where
  rich : k.Rich
  const {ι : Type} [Finite ι] (C : (Const L).Sub ι) : k (σ (F.sqConst C))
  rk_eq {ι : Type} [Finite ι] (s t) (A : F.Sq.Sub ι) {X} : k X → rk (σ (F.flows s t A) ⊓ X) = rk (σ A ⊓ X)

variable (F) in
abbrev square (k : SubField Ω) (σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω) : SubField Ω := k ⊔ (σ.comp (toClosure F)).range

section

variable [Products Ω] (k : SubField Ω) [Exact k] (σ : SitedFieldEmbedding F.Sq Ω)

def Spanned (s : ℝ) {α : Type*} (a : α → Op Ω) : Prop := ∃ X S, (IsInCountableFamilyOrbit F S ∧ Sized F X s) ∧ F.sqSizes.Size X s ∧ Rep F.sqConsts X S ∧ 1 ∈ S ∧
  ∀ i, a i ∈ Submodule.span (Op k.lin)ᵐᵒᵖ (OpHom.ofFEmb σ '' S)

def IsRatio (s ε : ℝ) (x : Op Ω) : Prop := ∃ a b, Spanned k σ s ![a, b] ∧ 1 - ε ≤ ‖b‖ ∧ ‖x * b - a‖ ≤ ε

def IsFraction (s ε : ℝ) (x : Op Ω) : Prop :=
  ∀ R : Set Site, R.Countable → ∃ a b, Spanned k σ s ![a, b] ∧ Lies Rᶜ b ∧ 1 - ε ≤ ‖b‖ ∧ ‖x * b - a‖ ≤ ε

variable {k σ} in
theorem IsFraction.isRatio {s ε x} (h : IsFraction k σ s ε x) : IsRatio k σ s ε x := let ⟨a, b, s, _, h⟩ := h ∅ Set.countable_empty; ⟨a, b, s, h⟩

variable {k σ} in
open scoped Pointwise Grand.Volume in
theorem Spanned.copy {s} {α β : Type*} {a : α → Op Ω} {b : β → Op Ω} (h : Spanned k σ s a) (g : Laurent.Sym) (e : ∀ j, ∃ i, g • a i = b j) : Spanned k σ s b := by
  obtain ⟨X, S, stock, size, r, one, m⟩ := h
  refine ⟨X, g • S, stock.imp_left (.copy g), size, r.copy g, Finset.mem_smul_finset.2 ⟨1, one, smul_one g⟩, fun j => (e j).elim fun i e => e ▸ ?_⟩
  refine Submodule.span_mono ?_ (Variety.map_mem_span (MulSemiringAction.toRingHom _ (Op k.lin) g) (DistribSMul.toAddMonoidHom _ g) (by simp) (m i))
  rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
  exact ⟨g • s, Finset.smul_mem_smul_finset m, map_smul ..⟩

def IsNearSmallCombination (T ε : ℝ) (x : Op Ω) : Prop := ∃ X S, F.sqSizes.tilt X T ≤ ε * T ∧ Rep F.sqConsts X S ∧ 1 ∈ S ∧
  ∃ a ∈ Submodule.span (Op k.lin)ᵐᵒᵖ (OpHom.ofFEmb σ '' S), ‖x - a‖ ≤ ε

end

structure IsBounded {I : Type} [Countable I] (𝒰 : Ultrafilter I) {Ω : I → Lin} [∀ i, Tensor (Ω i)] [∀ i, Complete (Ω i)] [∀ i, Products (Ω i)] (k : ∀ i, SubField (Ω i))
    [∀ i, Exact (k i)] (σ : ∀ i, SitedFieldEmbedding F.Sq (Ω i)) (w : I → ℝ) [Unbounded (𝒰 : Filter I)] (J : SubField (FieldUltraproduct 𝒰 Ω)) : Prop where
  const_le : .uprod 𝒰 k ≤ J
  le : J ≤ .uprod 𝒰 fun i => k i ⊔ (σ i).range
  rich : J.Rich
  closed : Tuples.AlgClosedIn J (.uprod 𝒰 fun i => k i ⊔ (σ i).range)
  mem {x : ∀ i, Op (Ω i)} : (∀ ε > 0, ∃ C > 0, ∀ᶠ i in 𝒰, IsNearSmallCombination (k i) (σ i) (C * w i) ε (x i)) → J (ulim 𝒰 fun i => (x i).graph)
  ratio {x : ∀ i, Op (Ω i)} : J (ulim 𝒰 fun i => (x i).graph) → ∀ ε > 0, ∃ C, ∀ᶠ i in 𝒰, IsRatio (k i) (σ i) (C * w i) ε (x i)
  fraction {x : ∀ i, Op (Ω i)} : J (ulim 𝒰 fun i => (x i).graph) → ∀ ε > 0, ∃ C, ∀ᶠ i in 𝒰, IsFraction (k i) (σ i) (C * w i) ε (x i)
  range {X : ∀ i, (Ω i).Sub Unit} : J (ulim 𝒰 X) → ∀ ε > 0, ∃ C, ∀ᶠ i in 𝒰, ∃ a, Spanned (k i) (σ i) (C * w i) ![a] ∧ dist a.range (X i) ≤ ε

end FormsAsCovers.Summit.Closed
