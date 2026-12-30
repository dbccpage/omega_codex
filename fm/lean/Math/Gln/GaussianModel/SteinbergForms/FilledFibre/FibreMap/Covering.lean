import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.VanishingComponents
import Gln.GaussianModel.SteinbergForms.HodgeMetric.MapToModel.Main

noncomputable section

namespace SteinbergForms.Filling.Map
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms Filter Topology MeasureTheory
open RankTwoForms.ValuedField (excMod)
open SteinbergForms.Theta (Pattern HaveSameType)
open Cover.Points (Pos leafLattice families fixed around deep Tubular Covering)
open scoped Cover.Points

variable [Datum] [SteinbergRankThree.Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [SteinbergForms.Legs.Claims O.W] {C : TrueCover O} [C.Large] {E E' Fn K : Lin} [Tensor E] [Complete E]
  [Tensor E'] [Complete E'] [Tensor Fn] [Complete Fn] [Tensor K] [ValuedField K] {σ : Scale} [SteinbergRankThree.AdicField σ K] {𝔰 : Scope C E} {c : Local.Choice} {I R Φ : Type}
  [Group Φ] [TopologicalSpace Φ] {𝒰 : Ultrafilter I} {V : ValuedPow 𝒰 1 K} {out : I → R} {y : R → SteinbergForms.Leaf.Roots SteinbergRankThree.Half.Cl}
  {Y : Filled (leafLattice c.𝔭) V out y} {𝔪 : 𝔰.Marks} {j : SitedFieldEmbedding (constants O.L).lin K} {𝓕 : Functions 𝔾c Φ E' Fn} {β : SitedFieldEmbedding 𝔰.Far Fn} {u : SitedFieldEmbedding E' V.K}

set_option linter.unusedSectionVars false

attribute [local instance] Input.unbounded

namespace Input
variable (h : Input Y 𝔪 j 𝓕 β u) [IsScaled V] [Unbounded (𝒰 : Filter I)]

def actual : Set Y.Pt := {x | Takes Y 𝔪 j 𝓕 β u x (h.map x)}

theorem mem_actual {x ψ} (t : Takes Y 𝔪 j 𝓕 β u x ψ) : x ∈ h.actual ∧ h.map x = ψ := ⟨by rwa [actual, Set.mem_ofPred_eq, h.map_eq t], h.map_eq t⟩

theorem tendsto {z} (t : Cover.Points.fixed Y z ∈ h.actual) : Tendsto h.map (around Y z ⊓ 𝓟 h.actual) (𝓝 (h.map (Cover.Points.fixed Y z))) := by
  suffices ⊤ ≤ Cover.Points.converging (around Y z ⊓ 𝓟 h.actual) h.map (h.map (Cover.Points.fixed Y z)) from Cover.Points.tendsto_of_converging fun _ => this trivial
  refine h.generates.ge.trans (SubField.adjoin_le.2 ⟨fun _ _ _ m => ?_, fun q θ p => ?_⟩)
  · obtain ⟨Z, e⟩ := h.exists_const m
    change Cover.Points.Under _ _ _
    simp only [e]; exact .refl _
  exact ((tendsto_value t.1 q.1 (q.2.1, q.2.2) θ p).mono_left (inf_le_inf_left _ (principal_mono.2 fun _ => Takes.good))).congr'
    (mem_inf_of_right fun x k => (congrArg₂ (excMod θ) (Takes.eq t q) (Takes.eq k q)).symm)

@[simps] def covering {k : SubField V.K} (rational : ∀ᵐ z, Cover.Points.IsRational k (h.map (Cover.Points.fixed Y z)))
    (moves : ∃ g, ∃ X : Fn.Sub Unit, 𝓕.translate (toModel c (g, 1))⁻¹ X ≠ X) : Covering Y k h.map where
  good := h.actual
  act g := 𝓕.translate (toModel c g)⁻¹
  ae := h.deep_takes
  move g _ t := h.mem_actual (Takes.move t h.translate g)
  shift m t := h.mem_actual (Takes.shift t m)
  limit := (h.fixed.and rational).mono fun z ⟨⟨_, t⟩, r⟩ => ⟨_, (h.mem_actual t).1, fun _ => Cover.Points.near_fixed Y z, r, h.tendsto (h.mem_actual t).1⟩
  moves := moves

@[simps] def model [IsRich E] {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {L} (e : 𝓜₀.Extends 𝓜 L) (eq : e.emb = β) : Cover.ToModel Y.toric 𝓜 u where
  pt x := .of (h.map x) fun X => congr($(h.map_const x) X)
  act := toModel c
  onto := toModel_surjective
  isMap := by simpa using h.isMap
  scales m ψ := by subst eq; simpa using Fibre.Toric.Scales.kernels (T := Y.toric) (φ := h.map) e h.scales m ψ
  kills := ⟨_, kills Y.toric⟩

end SteinbergForms.Filling.Map.Input
