import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.Theta.PatternValues
import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericPoints.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.Main

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms Filter Topology Set MeasureTheory Stokes
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Rim)
open SteinbergForms.Theta (Pattern HaveSameType)
open scoped MatrixGroups

namespace Chow.Generic
variable [SteinbergRankThree.Datum] {σ : Scale} {k K₀ K : Lin} [Tensor k] [Tensor K₀] [Tensor K] [ValuedField K] [SteinbergRankThree.AdicField σ K] {m : ℕ} {Γ G H Δ A I O : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin (m + 1)) ℚ_[ℓ]} {𝒮 : Local.Sections σ A toH mat}
  {ι : G →* H} {c : Generic (m := m) (H := H) (A := A) k K₀ K} [Complete k] [IsRich k] [Complete K₀] {R : Set Site}

variable (𝒮 ι c) in
structure IsValue {Λ : Subgroup (G × SL(m + 1, ℚ_[ℓ]))} {𝒰 : Ultrafilter I} {V : ValuedPow 𝒰 1 K} {out : I → O} {y} (Y : Filled Λ V out y) (p : Pattern k A) (R : Set Site)
    (F : Y.Pt → V.K.Sub Unit) : Prop where
  regular : ∃ d b, (p.map c.far).Regular c.family d b
  pattern : p.In (On R)
  «on» (x) : On R (F x)
  spanned : ∀ ε > 0, ∃ D, Y.gauss.Spanned D ε F
  eq : ∀ᶠ x in Y.gauss.mean.ae, F x = (p.map ((V.diag one_pos).comp c.const)).value (c.value 𝒮 ι V (Y.pt x))

theorem Around.shares [MeasureSpace G] {L : Setting K (m + 1) Γ G} [m.AtLeastTwo] {X : Region L} [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G]
    {S : Shared L} {B : Fin 2 → Built X.𝒦 S} (P : Passage B X) {r p F} (h : c.Around B r 𝒮 ι) (v : ∀ i, c.IsValue 𝒮 ι (B i).filled p R (F i)) (cR : R.Countable)
    (d : Disjoint R (L.sites ∪ X.sites)) : Crossing.Fibres.Shares P.annulus F :=
  have _ (i) : HasLim (F i) := ⟨R, cR, (v i).on⟩
  let ⟨_, _, reg⟩ := (v 0).regular
  .of_deep (fun i y => On.mono ((v i).on y) (d.mono_right ((P.holds i).sites.trans subset_union_right)).subset_compl_right) (v · |>.spanned) fun _ e =>
    h.exists_deep P reg ⟨fun a => On.mono ((v 0).pattern.mark a) d.subset_compl_right, fun a => On.mono ((v 0).pattern.label a) d.subset_compl_right⟩ e (v · |>.eq)

end Chow.Generic

namespace Map.Input
open Cover.Points (leafLattice)
open scoped Cover.Points
variable [Datum] [SteinbergRankThree.Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [SteinbergForms.Legs.Claims O.W] {C : TrueCover O} [C.Large] {E E' Fn K : Lin} [Tensor E] [Complete E]
  [Tensor E'] [Complete E'] [Tensor Fn] [Complete Fn] [Tensor K] [ValuedField K] {σ : Scale} [SteinbergRankThree.AdicField σ K] {𝔰 : Scope C E} {c : Local.Choice} {I R Φ Γ : Type}
  [Group Φ] [TopologicalSpace Φ] [Group Γ] {𝒰 : Ultrafilter I} {V : ValuedPow 𝒰 1 K} {out : I → R} {y : R → SteinbergForms.Leaf.Roots SteinbergRankThree.Half.Cl}
  {Y : Filled (leafLattice c.𝔭) V out y} {𝔪 : 𝔰.Marks} {j : SitedFieldEmbedding (constants O.L).lin K} {𝓕 : Functions 𝔾c Φ E' Fn} {β : SitedFieldEmbedding 𝔰.Far Fn} {u : SitedFieldEmbedding E' V.K}

variable (𝔪) in
theorem exists_sites (q : 𝔰.Coord) : ∃ S : Set Site, S.Countable ∧ (𝔪.pat q.1).In (On S) ∧ On S (𝔰.coord q) := by
  obtain ⟨⟨A, B, a, b, -, x, y⟩, S, s, z⟩ := And.intro (𝔪.pat q.1).apart (exists_on (𝔰.coord q))
  exact ⟨_, (a.union b).union s, ⟨fun i => On.mono (x i) (by grind), fun i => On.mono (y i) (by grind)⟩, On.mono z (by simp)⟩

variable (h : Input Y 𝔪 j 𝓕 β u) [IsScaled V] [i : Unbounded (𝒰 : Filter I)]
attribute [local instance] unbounded
include h

theorem ae_gauss : ∀ᶠ x in Y.gauss.mean.ae, Takes Y 𝔪 j 𝓕 β u x (h.map x) := by
  rw [show Y.gauss = Cover.Points.deep Y.toric fun _ => (0 : ℕ) by simpa [Cover.Points.deep] using! Y.toric.vertex_zero.symm]
  exact h.deep_takes fun _ => 0

theorem gauss_good (a) : ∀ᶠ x in Y.gauss.mean.ae, (𝔪.generic c j a).Good (c.tame σ) c.𝔭.G.subtype V (Y.pt x) :=
  h.ae_gauss.mono fun _ t => Scope.Marks.good t.good.2 a

theorem isValue {q : 𝔰.Coord} {S} (o : (𝔪.pat q.1).In (On S) ∧ On S (𝔰.coord q)) (π : Equiv.Perm Site) :
    (𝔪.generic c j q.2.1).IsValue (c.tame σ) c.𝔭.G.subtype Y (((𝔪.pat q.1).rescale q.2.2).move π) (π '' S) fun x => perm π (h.map x (β (𝔰.coord q))) := by
  obtain ⟨d, κ, r⟩ := 𝔪.exists_regular
  refine ⟨⟨d, κ, by rw [map_move]; exact (r _ _).move π⟩, ⟨fun a => On.image (o.1.mark a) π, fun a => On.image (o.1.label a) π⟩, fun x => On.image ((h.map x).on (β.on o.2)) π,
    fun ε e => ?_, h.ae_gauss.mono fun x t => ?_⟩
  · obtain ⟨w, -, k⟩ := h.exists_stack q.1 q.2.1 (show 0 < ε / 3 by positivity)
    obtain ⟨κ, _, f, m, s⟩ := k q.2.2
    exact ⟨_, spanned_perm (.of_le m (fun _ => le_rfl) ((h.near_stack s (IsRange.range m).algebraic).trans (by linarith))) π⟩
  rw [map_move, ← Pattern.perm_value]; exact congrArg _ ((t.takes q).trans (𝔪.values_eq c j V (Y.pt x) q))

omit h in
theorem goodOver (L : Setting K n Γ c.𝔭.G) (rat : (L.toG.prod L.toSL).range ≤ leafLattice c.𝔭) (cont : Theta.Family.Continuous 𝔪.far C.tameFamily) {𝒱 : Ultrafilter ℕ}
    [Local.Unbounded 𝒱] (W : ValuedPow 𝒱 1 K) (dense : ∀ z ∈ Local.offGraphs n, ∀ U ∈ Local.Kummer.near z, ∃ y : ℕ → Leaf.Pt n, range y ⊆ U ∧ Local.Tame (range y) ∧
      ∀ g : c.𝔭.G, HaveSameType 𝔪.far ((W.diag one_pos).comp (j.comp 𝔪.k.incl)) C.tameFamily (c.family W (fun _ => g.1) y))
    (μ : Measure SL(n, ℚ_[ℓ])) [μ.IsHaarMeasure] (most : ∀ᵐ s ∂μ, ∀ g, Cover.Points.fixed Y (g, s) ∈ good Y 𝔪 j) {r : Rim} {A : Leaf.Annulus}
    (inA : Typical.closedDisc r ⊆ A.set 0) (mem : ∀ᶠ i in 𝒰, Leaf.Roots.up (y (out i)) ∈ Typical.closedDisc r) (a) :
    (𝔪.generic c j a).GoodOver L (c.tame σ) c.𝔭.G.subtype r := by
  obtain ⟨𝒯, count, tests⟩ := Local.exists_countable_dense_tests 𝔪.small
  obtain ⟨s, good⟩ := most.exists
  obtain ⟨B, t, k⟩ := (good 1).1
  refine ⟨I, 𝒰, i, V, ‹_›, (Typical.mostly_generic (𝒮 := c.tame σ) (φ := Subgroup.subtype _) (j := j.comp 𝔪.k.incl) (V := V) (V' := W) inA continuous_subtype_val cont
    (fun _ m => Cover.Points.exists_rational (rat m)) (fun g z o r p => ?_) c.continuous_label count tests ⟨fun i => .diag 0 (y (out i)), _,
      Chow.bounded_of_tame (t.smul s⁻¹.toGL.det_ne_zero), (k.and mem).mono fun i m => ⟨⟨_, m.1, ?_⟩, by simpa using m.2⟩, _, inferInstance, μ, ‹_›,
      most.mono fun s h g => ?_⟩).mono fun x g _ _ _ => Scope.Marks.good g a⟩
  · obtain ⟨y, l, -, good⟩ := dense z o _ (preimage_mem_comap (Metric.closedBall_mem_nhds _ p))
    exact ⟨y, fun i => mem_closedBall_iff_norm.1 (l ⟨i, rfl⟩), good g⟩
  · simp only [Cover.Points.fixed, Equiv.apply_symm_apply]; exact inv_smul_smul s _
  · simpa only [Cover.Points.families, Cover.Points.fixed, Equiv.apply_symm_apply] using! (h g).2

end Map.Input
end SteinbergForms.Filling
