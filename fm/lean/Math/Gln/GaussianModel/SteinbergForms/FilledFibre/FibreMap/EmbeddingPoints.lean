import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.Defs
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.Main
import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.ChowHypotheses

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
  (Y : Filled (leafLattice c.𝔭) V out y) (𝔪 : 𝔰.Marks) (j : SitedFieldEmbedding (constants O.L).lin K) (𝓕 : Functions 𝔾c Φ E' Fn) (β : SitedFieldEmbedding 𝔰.Far Fn) (u : SitedFieldEmbedding E' V.K)

set_option linter.unusedSectionVars false

variable (c) in
def toModel : Pos c.𝔭 →* 𝔾c := Full.toGc.comp c.lift

theorem toModel_surjective : Function.Surjective (toModel c) := Full.isOpenQuotientMap_toGc.surjective.comp fun g =>
  ⟨Cover.Points.flip ((c.𝔭.removed.sl g).1, (c.𝔭.removed.sl g).2 ()), c.𝔭.removed.sl.injective (by rw [c.sl_lift, Cover.Points.flip_flip]; rfl)⟩

abbrev good : Set Y.Pt := Cover.Points.good Y ((V.diag one_pos).comp (j.comp 𝔪.k.incl)) 𝔪.far C.tameFamily

def value (x : Y.Pt) (p : 𝔰.patterns) (l : CM.Label) : V.K.Sub Unit := ((𝔪.pat p).map ((V.diag one_pos).comp (j.comp 𝔪.k.incl))).value (families Y x l)

structure Takes (x : Y.Pt) (ψ : SitedFieldEmbedding Fn V.K) : Prop where
  good : x ∈ good Y 𝔪 j
  const : ψ.comp 𝓕.const = u
  takes : 𝔰.Takes ((V.diag one_pos).comp j) (families Y x) (.id _) (ψ.comp β)

variable {Y 𝔪 j 𝓕 β u} {x : Y.Pt} {ψ χ : SitedFieldEmbedding Fn V.K} {γ : Pos c.𝔭}

theorem values_eq (x q) : 𝔰.values ((V.diag one_pos).comp j) (families Y x) q = value Y 𝔪 j x q.1 (q.2.1, q.2.2) := by rw [Scope.values, ← 𝔪.eq]; rfl

theorem Takes.eq (h : Takes Y 𝔪 j 𝓕 β u x ψ) (q) : ψ (β (𝔰.coord q)) = value Y 𝔪 j x q.1 (q.2.1, q.2.2) := (h.3 q).trans (values_eq x q)

theorem Takes.unique (h : Takes Y 𝔪 j 𝓕 β u x ψ) (k : Takes Y 𝔪 j 𝓕 β u x χ) (gen : 𝓕.const.range.adjoin (β <| 𝔰.coord ·) = ⊤) : ψ = χ :=
  SitedFieldEmbedding.ext fun _ _ _ => ψ.ext_adjoin χ (by rintro _ _ _ ⟨X, -, rfl⟩; exact congr($(h.2.trans k.2.symm) X)) (fun q => (h.eq q).trans (k.eq q).symm) (gen.ge trivial)

theorem families_move (g x) : families Y (Y.toric.move g x) = families Y x ∘ fun l => ((c.lift g).1 * l.1, l.2) := by
  simp only [families, Y.pt_move]; exact c.family_move V _ _ g

theorem value_move (g x p l) : value Y 𝔪 j (Y.toric.move g x) p l = value Y 𝔪 j x p ((c.lift g).1 * l.1, l.2) := by rw [value, families_move]; rfl

theorem good_move (h : x ∈ good Y 𝔪 j) (g) : Y.toric.move g x ∈ good Y 𝔪 j := by
  obtain ⟨z, t, e⟩ := h.1.exists_eq
  refine ⟨⟨_, t.range_translate g.2.toGL, e.mono fun i e => ⟨i, by simp [Y.pt_move, ← e]⟩⟩, fun T => ?_⟩
  rw [families_move, Function.comp_def, ← T.count_relabel _ _ (families Y x), ← h.2, Scope.Marks.far, Local.count_generic, Local.count_generic,
    ← Local.genericCount_relabel C (g := (c.lift g).1) (by simp [CM.det])]; rfl

theorem Takes.move (h : Takes Y 𝔪 j 𝓕 β u x ψ) (e : ∀ g (X : 𝔰.Far.Sub Unit), β (𝔰.translate g X) = 𝓕.translate g (β X)) (g) :
    Takes Y 𝔪 j 𝓕 β u (Y.toric.move g x) (ψ.comp (𝓕.translate (toModel c g)⁻¹)) := by
  refine ⟨good_move h.1 g, SitedFieldEmbedding.ext fun _ _ X => by simp [𝓕.translate_const, ← h.2], fun q => .trans ?_ (families_move g x ▸ h.3.move (c.lift g) q)⟩
  simp only [SitedFieldEmbedding.comp_apply, ← 𝔰.translate_toGc, e, map_inv Full.toGc]; rfl

theorem rk_value {k L L' : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor L] [Complete L] [Tensor L'] [Complete L'] {A Λ : Type} {j : SitedFieldEmbedding k L} {j' : SitedFieldEmbedding k L'} {x x'}
    (h : HaveSameType (ι := Λ) j j' x x') {p : Pattern k A} {l d κ} (r : (p.map j).Regular (x l) d κ) : rk ((p.map j').value (x' l)) = rk ((p.map j).value (x l)) := by
  simpa using h.rk_values (fun _ : Unit => p) (fun _ => l) (fun _ => ⟨d, κ, r⟩) ⊤

theorem rk_value_eq (h : x ∈ good Y 𝔪 j) (p l) : rk (value Y 𝔪 j x p l) = rk (((𝔪.pat p).map 𝔪.far).value (C.tameFamily l)) :=
  have := 𝔪.rich; have ⟨_, _, r⟩ := 𝔪.exists_regular; rk_value h.2 (r ..)

variable [Local.Unbounded 𝒰]

theorem value_shift (h : x ∈ good Y 𝔪 j) (m : γ ∈ leafLattice c.𝔭) :
    Cover.Points.shift Y γ x ∈ good Y 𝔪 j ∧ value Y 𝔪 j (Cover.Points.shift Y γ x) = value Y 𝔪 j x := by
  have := 𝔪.rich
  obtain ⟨d, κ, r⟩ := 𝔪.exists_regular
  obtain ⟨g, t⟩ := Cover.Points.good_shift (Local.continuous_tameFamily C _) m h
  exact ⟨g, funext₂ fun p l => (eq_of_le_of_rk_le (excess_eq_zero₂.1 (tendsto_nhds_unique (ValuedField.tendsto_excMod_atTop ..) (tendsto_const_nhds.congr'
    ((eventually_gt_atTop 0).mono fun θ z => tendsto_nhds_unique (t (𝔪.pat p) l d κ (r ..) θ z) tendsto_const_nhds))))
    ((rk_value_eq (𝔪 := 𝔪) g p l).trans (rk_value_eq h p l).symm).le).symm⟩

theorem Takes.shift (h : Takes Y 𝔪 j 𝓕 β u x ψ) (m : γ ∈ leafLattice c.𝔭) : Takes Y 𝔪 j 𝓕 β u (Cover.Points.shift Y γ x) ψ :=
  ⟨(value_shift h.1 m).1, h.2, fun q => by rw [values_eq (𝔪 := 𝔪), (value_shift h.1 m).2]; exact h.eq q⟩

theorem tendsto_value {z} (h : fixed Y z ∈ good Y 𝔪 j) (p l) : Cover.Points.Under (around Y z ⊓ 𝓟 (good Y 𝔪 j)) (value Y 𝔪 j (fixed Y z) p l) (value Y 𝔪 j · p l) := fun θ z => by
  have := 𝔪.rich
  obtain ⟨d, κ, r⟩ := 𝔪.exists_regular
  rw [← Filter.subtype_coe_map_comap, tendsto_map'_iff]
  exact Cover.Points.converge_fixed (Local.continuous_tameFamily C _) h _ l d κ (r ..) θ z

end SteinbergForms.Filling.Map
