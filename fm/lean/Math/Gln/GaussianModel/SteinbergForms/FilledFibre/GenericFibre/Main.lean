import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericFibre.FilledFibres
import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericPoints.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericPoints.TypicalFibres
import Gln.GaussianModel.SteinbergForms.FilledFibre.ChowGenericFibre.Main
import Gln.GaussianModel.SteinbergForms.Local.SlowVariation.Main
import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Main
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.DegreeOnePrimes
import Gln.GaussianModel.SteinbergForms.ConstantLabels.Main

noncomputable section
namespace SteinbergForms.Filling.FilledFibreOverMultiple
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms Filter Topology MeasureTheory Set
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Theta (HaveSameType)
open SteinbergForms.Leaf (Roots Rim)
open Stokes (Shared Built)
open Cover.Points (leafLattice Tubular HasKind)
open scoped MatrixGroups Cover.Points
variable [Datum] [SteinbergRankThree.Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [SteinbergForms.Legs.Claims O.W] {C : TrueCover O} [C.Large] {E E' Fn K : Lin} [Tensor E] [Complete E]
  [Tensor E'] [Complete E'] [Tensor Fn] [Complete Fn] [Tensor K] [ValuedField K] {σ : Scale} [SteinbergRankThree.AdicField σ K] {𝔰 : Scope C E} {c : Local.Choice} {Φ : Type}
  [Group Φ] [TopologicalSpace Φ] {𝔪 : 𝔰.Marks} {j : SitedFieldEmbedding (constants O.L).lin K} {𝓕 : Functions 𝔾c Φ E' Fn} {β : SitedFieldEmbedding 𝔰.Far Fn} {r : Rim} {k : ℕ}

set_option linter.unusedSectionVars false

variable (c 𝔪 j) in
structure General : Prop where
  dense (a) : (𝔪.generic c j a).IsDense (c.tame σ) c.𝔭.G.subtype
  near (W : ValuedPow (hyperfilter ℕ) 1 K) : ∀ z ∈ Local.offGraphs n, ∀ U ∈ Local.Kummer.near z, ∃ y : ℕ → Leaf.Pt n, range y ⊆ U ∧ Local.Tame (range y) ∧
    ∀ g : c.𝔭.G, HaveSameType 𝔪.far ((W.diag one_pos).comp (j.comp 𝔪.k.incl)) C.tameFamily (c.family W (fun _ => g.1) y)
  fixed {P : Sheets.Power K (hyperfilter ℕ)} (F : Sheets.Fibre P) : Local.Off (range F.pt) Roots.up →
    ∀ᵐ s, ∀ g, HaveSameType 𝔪.far (P.diag.comp (j.comp 𝔪.k.incl)) C.tameFamily (c.fixed P.V 0 F.pt (g, s))

variable (𝔪) in
theorem eventually_general (T : Legs.Tower C.N) (q : Crossing.Fibres.Quot C) (S : O.Stretch) (𝒱) :
    ∀ᶠ 𝔊 in generalGround S 𝒱, ∀ G : Crossing.Fibres.AtPrime T q 𝔊, General G.c 𝔪 𝔊.const.toSitedFieldEmbedding := by
  have mem (X : 𝔪.k.lin.Sub Unit) := (constants O.L).incl_mem (𝔪.k.incl X)
  filter_upwards [𝔪.eventually_isDense S 𝒱, Local.exists_good C S 𝒱 𝔪.small ((Legs.const C.N).comp 𝔪.k.incl) fun X => ⟨C.N.act.constants_le (mem X), rfl⟩,
    Local.ae_good C S 𝒱 volume 0 q.restricts.le 𝔪.small ((Legs.const C.N).comp 𝔪.k.incl) fun X =>
      SubField.sup_left ((legs C.N).fst.range_self (C.N.act.constants_le (mem X)))] with 𝔊 dense near fixed G
  refine ⟨dense G.under, near G.under (fun X => (𝔊.leg_neutral _ (mem X)).symm) Nat.hyperfilter_le_atTop, fun F off => (fixed G.under).mono fun s h => ?_⟩
  obtain ⟨t, -⟩ := F.exists_twoLegs C q.restricts.le G.splits.toTypical G.lines
  unfold Local.Choice.fixed
  exact h t off fun X => ((t.fst (C.N.act.constants_le (mem X))).trans (congrArg _ (𝔊.leg_neutral _ (mem X)))).symm

example {S : O.Stretch} {𝒱} (𝔊 : GroundField S 𝒱) : Nonempty (Leaves c.𝔭 𝔊.K) := inferInstance

variable {Λ : Leaves c.𝔭 K} {S : Shared Λ.setting}

theorem rational (γ) : ∃ δ, c.𝔭.unitAddr δ = (Λ.setting.toG γ).1 ∧ (Local.contra.comp c.𝔭.unitMat δ).1 = (Λ.setting.toSL γ).1 :=
  Cover.Points.exists_rational (c := c) ⟨γ, rfl⟩

theorem continuous_toModel : Continuous (Map.toModel c) := Full.isOpenQuotientMap_toGc.continuous.comp c.continuous_lift

theorem families_fixed {I J : Type} {𝒰 : Ultrafilter I} [Local.Unbounded 𝒰] {V : ValuedPow 𝒰 1 K} {out : I → J} {y} (Y : Filled (leafLattice c.𝔭) V out y) {x : I → _}
    (h : ∀ᶠ i in 𝒰, y (out i) = x i) (z) : Cover.Points.families Y (Cover.Points.fixed Y z) = c.fixed V 0 x z := by
  ext1 l; simp only [Cover.Points.families, Cover.Points.fixed, Equiv.apply_symm_apply, Local.Choice.fixed, Local.Choice.family]
  rw [Cover.Points.family_congr (h.mono fun _ => congrArg (z.2 • Leaf.Shtuka.diag 0 ·))]; rfl

section
variable {H : DimGroup} {𝓕 : Functions H Φ E' Fn} {𝓜 : 𝓕.Framed}

def HasAtom {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Γ : Type} [Group Γ] {T : Y.Toric Γ} {u : SitedFieldEmbedding E' K} (φ : Cover.ToModel T 𝓜 u) : Prop :=
  ∀ (τ : 𝓕.Point u) (F : Cover.Framed Y (𝓜.variety τ) (φ.mapped τ).pt), ∀ m > 0, ∃ g > 0, F.kernels.Atom g m

theorem hasAtom {𝒦} (B : Built 𝒦 S) {u : SitedFieldEmbedding E' B.V.K} (φ : Cover.ToModel (filled B).toric 𝓜 u) (cont : Continuous φ.act) (h : Local.Slow.Kernels (Y := filled B) φ) :
    HasAtom φ := fun τ => let ⟨cir, ber, tub, lv⟩ := rules B; Atom.atom_of_mapped lv cir tub ber (φ.mapped τ) rfl cont (h τ)

end

section
variable {𝒦 : Ultrafilter ℕ} {B : Built 𝒦 S} {u : SitedFieldEmbedding E' B.V.K} (g : B.IsGeneric r)
include g

theorem onCircle : B.levels.OnCircle r := ⟨⟨_, S.leaves_eq.le⟩, tendsto_iInf.2 fun x =>
  tendsto_principal.2 ((B.eventually_iff (p := fun _ y => ‖y - x‖₊ = r.size x)).2 (.of_forall (g · x)))⟩

theorem tubular (free : (𝒦 : Filter ℕ) ≤ atTop) (big : (10 * n) ^ 6 ≤ ℓ) (kind : ∀ᶠ y in Chow.generic r, HasKind k y) : Tubular (filled B) {k} :=
  Cover.Points.tubular big (by simp) (((onCircle g).tendsto.eventually kind).mono fun i h => by simpa [← B.centre] using h)
    ⟨B.index, fun s h => (B.eventually_iff (p := fun k _ => k ∈ s)).2 (by simpa using free h)⟩ (bumps B)

variable (G : General c 𝔪 j) (h : Map.Input (filled B) 𝔪 j 𝓕 β u) [IsRich E] {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {L} (e : 𝓜₀.Extends 𝓜 L) (eq : e.emb = β)
include G

theorem General.slowKernels : Local.Slow.Kernels (Y := filled B) (h.model e eq) := h.slowKernels G.dense (fun a b _ p =>
  (Chow.Marked.uniform K (c.tame σ) c.𝔭.G.subtype a b rational p).hasFormOfSmallImage_filled B.orders B.centre B.V (onCircle g)) e eq

theorem General.hasAtom : HasAtom (h.model e eq) := FilledFibreOverMultiple.hasAtom B _ continuous_toModel (G.slowKernels g h e eq)

end

theorem off_base {𝒦} {P : Sheets.Power K 𝒦} {F : Sheets.Fibre P} (h : Local.Off (range F.pt) Roots.up) (X : Indexed F) : Local.Off (range X.base.pt) Roots.up :=
  have s : range X.base.pt ⊆ range F.pt := range_subset_iff.2 fun i => X.base_pt i ▸ mem_range_self _
  ⟨h.1.imp fun _ => .imp_right fun h y i => h y (s i), h.2.imp fun _ => .imp_right fun h y i => h y (s i)⟩

variable {P : Sheets.Power K (hyperfilter ℕ)} {F : Sheets.Fibre P} (G : General c 𝔪 j) (off : Local.Off (range F.pt) Roots.up) (X : Indexed F)
  (Z : Limit.Levels S.toCommon (uiter (hyperfilter ℕ) X.power.inner) X.outer) (R : Z.Orders) (d : ∃ t, ∀ o, (Z.outline o).area.depth = t) (b : R.back = S.back)
  (e : ∀ o, (Z.outline o).area.centre = Roots.up (X.pt o))
include G off

theorem General.most : ∀ᵐ s, ∀ g, Cover.Points.fixed (filled (.of X Z R d b e)) (g, s) ∈ Map.good (filled (.of X Z R d b e)) 𝔪 j := by
  have o : Local.Off (range X.base.pt) Roots.up := off_base off X
  filter_upwards [G.fixed _ o] with s h g
  refine ⟨?_, by rw [families_fixed (filled (.of X Z R d b e)) X.pt_outer]; exact h g⟩
  simp only [Cover.Points.fixed, Equiv.apply_symm_apply]
  exact ⟨_, (Local.Choice.tame_diag (o := 0) o).smul s.toGL.det_ne_zero, X.pt_outer.mono fun i k => ⟨_, mem_range_self i, congrArg (s • Leaf.Shtuka.diag 0 ·) k.symm⟩⟩

theorem General.input {u : SitedFieldEmbedding E' X.power.V.K} (g : (Built.of X Z R d b e).IsGeneric r) (big : (10 * n) ^ 6 ≤ ℓ) (kind : ∀ᶠ y in Chow.generic r, HasKind k y)
    (small : 𝔰.Small) (part : IsPart (⊤ : SubField E')) (generates : 𝓕.const.range.adjoin (β <| 𝔰.coord ·) = ⊤)
    (const : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), 𝓕.const.range (β (𝔰.const X))) (translate : ∀ g (X : 𝔰.Far.Sub Unit), β (𝔰.translate g X) = 𝓕.translate g (β X))
    (takes : ∀ᵐ z, ∃ ψ : SitedFieldEmbedding Fn X.power.V.K, ψ.comp 𝓕.const = u ∧ 𝔰.Takes (X.power.diag.comp j) (c.fixed X.power.V 0 X.base.pt z) (.id _) (ψ.comp β)) :
    Map.Input (filled (.of X Z R d b e)) 𝔪 j 𝓕 β u := by
  have most := G.most off X Z R d b e
  have : Local.Unbounded (hyperfilter ℕ) := ⟨_, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩
  obtain ⟨W, -⟩ := RankTwoForms.exists_valuedPow (𝒰 := hyperfilter ℕ) (K := K) one_pos
  refine ⟨small, part, generates, const, translate, ?_, fun t => ?_,
    fun a => Chow.hasSteps R e _ (G.dense a) continuous_subtype_val rational (onCircle g), ergodic _, _, tubular g Nat.hyperfilter_le_atTop big kind⟩
  · filter_upwards [takes, Measure.quasiMeasurePreserving_snd.ae most] with z ⟨ψ, x, y⟩ good
    exact ⟨ψ, good z.1, x, by rw [families_fixed (filled (.of X Z R d b e)) X.pt_outer]; exact y⟩
  have := Cover.Points.ae_good (Y := filled (.of X Z R d b e)) (R.typical e _) 𝔪.small (Local.continuous_tameFamily C _) W (G.near W) volume most 1
    (fun k i => if i = 0 then 0 else t k) 1
  simpa only [apply_ite Rat.cast, Rat.cast_zero, Rat.cast_natCast, Fibre.Toric.move_one] using! this

end SteinbergForms.Filling.FilledFibreOverMultiple
