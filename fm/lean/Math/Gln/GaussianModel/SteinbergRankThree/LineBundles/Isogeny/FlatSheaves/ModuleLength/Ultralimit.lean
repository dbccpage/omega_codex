import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Dimension.Realisation
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub
variable {I ι κ : Type} {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] {K : Lin} [Ranked K] (Λ : Ultra 𝒰 L K)

include Λ in
theorem hasCompl_lim (h : ∀ i, HasCompl (L i)) : HasCompl K := fun ι _ => ⟨fun X => by
  obtain ⟨X, rfl⟩ := Λ.surjective X
  choose Y c using fun i => (h i ι).exists_isCompl (X i)
  refine ⟨Λ.lim Y, .of_eq ?_ ?_⟩
  · simp [← Λ.lim_inf trivial trivial, -UltraOn.lim_inf, (c _).inf_eq_bot]
  · simp [← Λ.lim_sup trivial trivial, -UltraOn.lim_sup, (c _).sup_eq_top]⟩

theorem exists_limOp : ∃ f : (∀ i, Op (L i)) →+* Op K, ∀ x, (f x).graph = Λ.lim fun i => (x i).graph := by
  choose f h using fun x : ∀ i, Op (L i) => (Op.exists_graph (Γ := Λ.lim fun i => (x i).graph)).2
    (by rw [← Λ.lim_map _ trivial, ← Λ.lim_comap _ trivial]; simp)
  refine ⟨.mk' ⟨⟨f, ?_⟩, fun _ _ => ?_⟩ fun _ _ => ?_, h⟩ <;>
    simp [← Op.graph_inj, h, Op.graph_one, Op.graph_mul, Op.graph_add, relOfMat, relComp, relSymm, relProd]

variable [∀ i, Scalars (L i)]

def KeepsScalars [Scalars K] : Prop := ∀ c, (Λ.lim fun i => (scalar c : Op (L i)).graph) = (scalar c).graph

theorem exists_keepsScalars : ∃ _ : Scalars K, KeepsScalars Λ := by
  obtain ⟨f, h⟩ := exists_limOp Λ
  refine ⟨⟨f.comp (RingHom.pi fun _ => scalar), fun X c x m => ?_⟩, fun _ => (h _).symm⟩
  obtain ⟨X, rfl⟩ := Λ.surjective X
  refine Λ.lim_mono (X := fun i => Galois.turn (scalar c).graph (X i)) (.of_forall fun i _ k => ?_) ?_
  · obtain ⟨v, n, rfl⟩ := Op.mem_turn_graph.1 k; exact Scalars.scalar_mem _ c n
  · have := (Op.mem_turn_graph (θ := f fun _ => scalar c)).2 ⟨x, m, rfl⟩
    convert this using 1
    · simp [h, Galois.turn, pack, packAlong, relImage]
    · rfl

namespace KeepsScalars
variable {Λ} [Scalars K] (h : KeepsScalars Λ) [Fintype ι] [Fintype κ] (A : Matrix κ ι ℂ)
include h

theorem lim_graphC : (Λ.lim fun i => graphC (L i) A) = graphC K A := by simp [graphC, matGraph, relComp, relSymm, relOfMat, h _]

theorem lim_mapC (X : ∀ i, (L i).Sub ι) : (Λ.lim fun i => mapC A (X i)) = mapC A (Λ.lim X) := by simp [← relImage_graphC, relImage, h.lim_graphC]

theorem lim_comapC (X : ∀ i, (L i).Sub κ) : (Λ.lim fun i => comapC A (X i)) = comapC A (Λ.lim X) := by
  simp [← relPreimage_graphC, relPreimage, relImage, relSymm, h.lim_graphC]
