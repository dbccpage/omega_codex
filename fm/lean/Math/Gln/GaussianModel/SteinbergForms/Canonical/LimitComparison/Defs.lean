import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.Defs
import Gln.GaussianModel.SteinbergForms.Crossing.Averaging.FarNumber
import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.LevelSets
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.Covering
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ergodic.Defs
import Gln.GaussianModel.SteinbergForms.Local.SlowVariation.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.Tori
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Lech.GeneralGroundField
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.GenericScalars

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Crossing Crossing.Fibres
open Filling (Filled)
open Filling.Divisor (std)
open Cover.Points (leafLattice Tubular)
def covering [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {G : DimGroup} {Φ Γ : Type} [Group Φ] [TopologicalSpace Φ] [Group Γ] {E Fn K : Lin} [Tensor E] [Complete E] [Tensor Fn]
    [Complete Fn] [Tensor K] [ValuedField K] {𝓕 : Functions G Φ E Fn} {𝓜 : 𝓕.Framed} [𝓜.S.Generating] {Y : Filling.Fibre n K} {T : Y.Toric Γ} {j : SitedFieldEmbedding E K}
    (φ : Cover.ToModel T 𝓜 j) (e : T.Ergodic) (σ : 𝓕.Point j) : Sections.Covering 𝓜.v Y :=
  ⟨φ.mapped σ, e, 𝓜.hom σ, (𝓜.image_const σ).symm, by rw [𝓜.frames_eq]; rfl, fun m => (𝓜.fits_iff σ (𝓜.v.subset m)).2⟩

def _root_.SteinbergForms.Sections.Covering.Wide [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {G : DimGroup} {P : Type} [MulAction G P] {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K]
    [ValuedField K] {S : Variety Ω G P} {v : S.Var} {Y : Filling.Fibre n K} (c : Sections.Covering v Y) : Prop := ∀ k, ¬c.φ.Collapses k

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E]
  [Tensor E'] [Complete E'] [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn}

variable (𝔰) in
def _root_.SteinbergForms.Scope.HasValues (x : CM.Special) : Prop := ∀ p ∈ 𝔰.patterns, ∀ l, 𝔰.incl.range (C.cmValue x p l)

variable (𝔰) in
def _root_.SteinbergForms.Scope.HasRationalSpecialPoints : Prop := ∀ T, 𝔰.HasValues (CM.torus T)

structure Base (𝓜₀ : Model 𝔰) (𝓜 : 𝓕.Framed) (T : Legs.Tower C.N) where
  L : 𝔰.functions.Larger Φ E'
  ext : 𝓜₀.Extends 𝓜 L
  u : SitedFieldEmbedding E' T.K
  comm : u.comp L.incl = T.legs.emb.comp 𝔰.incl
  onto : Function.Surjective L.proj
  base (s : Φ) : ∃ g : SitedFieldEmbedding T.K T.K, u.comp (L.base s) = g.comp u ∧ g.comp T.second.const = T.second.const.comp (T.first.act (L.proj s).1.1.1) ∧
    ∀ {ι : Type} [Finite ι] {A : O.L.Sub ι}, C.N.field A → g (T.second.old A) = T.second.old (C.N.act (L.proj s).1.1.2 A)
  part : IsPart (⊤ : SubField E')
  old : ∃ k ≤ (T.second.const.comp T.first.const).range.preimage u, k.Rich ∧ ⊤ ≤ old k
  hasSpecialPoints : 𝔰.HasRationalSpecialPoints
  smooth : 𝓜.S.Smooth
  generating : 𝓜.S.Generating
  dense : ∃ᶠ x in 𝓜.S.generic, ∃ g : 𝔾c, g • 𝓜.v.pt = x

variable {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {T : Legs.Tower C.N} (X : Base 𝓜₀ 𝓜 T) (𝒱 : Ultrafilter ℕ)

section
variable [SteinbergRankThree.Datum]

variable {q : Quot C} {S : O.Stretch} {𝒲 : Ultrafilter ℕ} {𝔊 : GroundField S 𝒲}

def _root_.SteinbergForms.Crossing.Fibres.AtPrime.Good (G : AtPrime T q 𝔊) (𝔪 : 𝔰.Marks) : Prop := 𝔊.HasProportionalRate ∧ ∀ᵐ t, ∀ {P : Sheets.Power 𝔊.K (hyperfilter ℕ)} {F : Sheets.Fibre P},
  Local.Off (.range F.pt) Leaf.Roots.up → Theta.HaveSameType 𝔪.far ((P.diag.comp 𝔊.const.toSitedFieldEmbedding).comp 𝔪.k.incl) C.tameFamily (G.c.fixed P.V 0 F.pt (1, t))

omit [IsRich E] in
variable (T q S 𝒲) in
theorem _root_.SteinbergForms.Crossing.Fibres.AtPrime.eventually_good (𝔪 : 𝔰.Marks) : ∀ᶠ 𝔊 in generalGround S 𝒲, ∀ G : AtPrime T q 𝔊, G.Good 𝔪 := by
  have mem (X : 𝔪.k.lin.Sub Unit) := (Integers.constants O.L).incl_mem (𝔪.k.incl X)
  filter_upwards [Local.ae_good C S 𝒲 MeasureTheory.volume 0 q.restricts.le 𝔪.small ((Legs.const C.N).comp 𝔪.k.incl)
    fun X => SubField.sup_left ((legs C.N).fst.range_self (C.N.act.constants_le (mem X))), eventually_swift S 𝒲] with 𝔊 h swift G
  refine ⟨swift, (h G.under).mono fun t h P F off => ?_⟩
  obtain ⟨l, -⟩ := F.exists_twoLegs C q.restricts.le G.splits.toTypical G.lines
  unfold Local.Choice.fixed
  exact h l off (fun X => ((l.fst (C.N.act.constants_le (mem X))).trans (congrArg _ (𝔊.leg_neutral _ (mem X)))).symm) 1

structure FilledFibreOverMultiple (G : AtPrime T q 𝔊) (γ : C.Z) (z : (Full D)ˣ) (j : ℕ) (𝔪 : 𝔰.Marks) where
  P : Sheets.Power 𝔊.K (hyperfilter ℕ)
  [scaled : Filling.IsScaled P.V]
  F : Sheets.Fibre P
  b : (G.below γ).Inner F
  anchor : G.Anchor 𝔰 γ b
  {Outer : Type}
  {out : ℕ × P.J → Outer}
  {pt : Outer → Leaf.Roots SteinbergRankThree.Half.Cl}
  pt_out : ∀ᶠ i in uiter (hyperfilter ℕ) P.inner, pt (out i) = (SteinbergRankThree.Datum.ℓ : ℚ_[SteinbergRankThree.Datum.ℓ]) ^ j • F.pt i
  Y : Filled (leafLattice G.c.𝔭) P.V out pt
  σ : 𝔰.Sym
  σ_eq : σ.1.1.1 = γ⁻¹ ∧ σ.1.2 = z
  emb : SitedFieldEmbedding E' P.V.K
  emb_eq : emb = (b.emb.comp (T.second.act ((γ * G.z * γ⁻¹) ^ j))).comp X.u
  input : Filling.Map.Input Y 𝔪 𝔊.const.toSitedFieldEmbedding 𝓕 (X.ext.emb.comp (𝔰.act σ)) emb
  tubular : Tubular Y {j}
  regular : ∃ π : ℕ × P.J → Finset (Option (Types.Big T.K)), Tendsto π (uiter (hyperfilter ℕ) P.inner) atTop
  flags : Y.toric.Flags
  stationary : Y.Stationary
  irreducible : Y.Irreducible
  dense (a) : (𝔪.generic G.c 𝔊.const.toSitedFieldEmbedding a).IsDense (G.c.tame _) G.c.𝔭.G.subtype
  cheap (a b) : ∀ r > 0, Y.HasFormOfSmallImage (Filling.Chow.Marked.problems 𝔊.K (G.c.tame _) G.c.𝔭.G.subtype a b r)
  sound : Graph.Sound Y

namespace FilledFibreOverMultiple
attribute [instance] scaled
variable {X} {G : AtPrime T q 𝔊} {γ : C.Z} {z : (Full D)ˣ} {j : ℕ} {𝔪 : 𝔰.Marks} (A : FilledFibreOverMultiple X G γ z j 𝔪)

instance : Unbounded (uiter (hyperfilter ℕ) A.P.inner : Filter (ℕ × A.P.J)) := ⟨_, tendsto_fst_uiter.mono_right A.P.free⟩

abbrev map : A.Y.Pt → SitedFieldEmbedding Fn A.P.V.K := A.input.map

structure Gives (c : Sections.Covering 𝓜.v A.Y.toFibre) : Prop where
  out : ∃ (φ : Cover.ToModel A.Y.toric 𝓜 A.emb) (σ : _), (∀ y, (φ.pt y).emb = A.map y) ∧ φ.act = Filling.Map.toModel G.c ∧
    c = haveI := X.generating; covering φ A.input.ergodic σ

end FilledFibreOverMultiple

structure Approach where
  {q : Quot C}
  {S : O.Stretch}
  {𝒲 : Ultrafilter ℕ}
  {𝔊 : GroundField S 𝒲}
  G : AtPrime T q 𝔊
  ready : G.Ready 𝔰
  γ : C.Z
  z : (Full D)ˣ
  mem : (γ⁻¹, z) ∈ CM.conjugations C
  large : CM.torusBound < SteinbergRankThree.Datum.ℓ
  kind : ℕ
  𝔪 : 𝔰.Marks
  good : G.Good 𝔪
  fibre (i : ℕ) : FilledFibreOverMultiple X G γ z kind 𝔪
  M : ℕ → ℝ
  one_le (i) : 1 ≤ M i
  big : Tendsto M 𝒱 atTop
  circle (i) : (fibre i).F.OnCircle (M i)
  diagonal (W : ValuedProd 𝒱 (fun i => (fibre i).P.V.K) M) : ∃ y : SitedFieldEmbedding T.K W.K, Sheets.IsDiagonal T.second T.first.old y ∧
    ∀ {ι : Type} [Finite ι] (B : T.K.Sub ι), y B = W.lim fun i => (fibre i).b.emb B
  width : Width →L[ℝ] Width
  pulls (i) : ∃ c, (fibre i).Gives c ∧ c.Pulls width ∧ c.Wide

end

variable {X 𝒱} in
theorem Approach.swift [SteinbergRankThree.Datum] (A : Approach X 𝒱) : A.𝔊.HasProportionalRate := A.good.1

structure Aimed where
  [datum : SteinbergRankThree.Datum]
  A : Approach X 𝒱
  s : Φ
  first : (X.L.proj s).1.1 = (1, ((A.γ * A.G.z * A.γ⁻¹) ^ A.kind)⁻¹)
  pair : ((X.L.proj s).1.1.2, (X.L.proj s).1.2) ∈ C.pairs

namespace Aimed
variable {X 𝒱} (P : Aimed X 𝒱)

abbrev prime : ℕ := P.datum.ℓ

abbrev Side := letI := P.datum; ∀ i, (P.A.fibre i).Y.Pt → Bool

def HasForm (φ : (Full D)ˣ → ℂ) : Prop := letI := P.datum; ∃ ψ a b, IsForm a ψ ∧ HasTrace P.A.G.c.𝔭 b ψ ∧ ∀ g, ψ (g * (X.L.proj P.s).1.2) = φ g

def IsLevel (Z : P.Side) (φ : (Full D)ˣ → ℂ) (level : Level) : Prop := letI := P.datum; ∃ ψ a b, IsForm a ψ ∧ HasTrace P.A.G.c.𝔭 b ψ ∧
  (∀ g, ψ (g * (X.L.proj P.s).1.2) = φ g) ∧ letI A := labels P.A.G.c.𝔭 ψ P.A.kind level
    Cover.Points.haar P.A.G.c.𝔭 (frontier A) = 0 ∧ ∀ i, ∀ᶠ y in (P.A.fibre i).Y.gauss.mean.ae, Z i y ↔ Cover.Points.label (P.A.fibre i).Y {P.A.kind} y ∈ A

def _root_.SteinbergForms.Canonical.sign (f : Width →L[ℝ] Width) : ℝ := if f (Pi.single 0 1) 1 = 0 then 1 else (-1) ^ m

abbrev sign : ℝ := letI := P.datum; Canonical.sign P.A.width

abbrev Divisor := letI := P.datum; Filling.Divisor n

abbrev div (w : Width) : P.Divisor := letI := P.datum; std n (P.A.width ((X.L.proj P.s).1.scale * w))

abbrev family (B : Fn.Sub Unit) (i : ℕ) := letI := P.datum; fun y => (P.A.fibre i).map y (𝓕.act P.s B)

abbrev far (Z : P.Side) (w : Width) (E : P.Divisor) (B : Fn.Sub Unit) (i : ℕ) : ℝ := letI := P.datum
  (P.A.fibre i).Y.far (SteinbergRankThree.Datum.ℓ ^ P.A.kind) (P.div w) E (P.family B i) (Z i)

abbrev Presented (Z : P.Side) (w : Width) (E : P.Divisor) (l : Filter ℕ) (B : ℕ → Fn.Sub Unit) : Prop := letI := P.datum
  Filling.Presented (SteinbergRankThree.Datum.ℓ ^ P.A.kind) (P.div w) E (l.curry (𝒱 : Filter ℕ)) (fun j => (P.A.fibre j.2).Y.toFibre) (Z ·.2) fun j => P.family (B j.1) j.2

def Avoids (B : SteinbergForms.Frame Fn 𝔾c 𝓜.P) (rel : ℕ → Fn.Sub Unit) : Prop := letI := P.datum
  ∃ U, (∀ i, Disjoint U (P.A.fibre i).Y.sites) ∧ B.sites ⊆ U ∧ ∀ k, On U (rel k)

end Aimed

variable (𝓜) in
abbrev term (B : SteinbergForms.Frame Fn 𝔾c 𝓜.P) (ψ : Cell 𝔾c) (rel : Fn.Sub Unit) : Fn.Sub Unit := B.space ⊓ rel ⊔ B.K 𝓜.v.pt ψ

end SteinbergForms.Canonical
