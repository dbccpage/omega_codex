import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.TropicalDegreeLattices
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.FlatGraphs.ProductMapsFactors
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Frame

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory Equiv Function
open scoped NNReal FinsetFamily

@[elab_as_elim] theorem sums_induction {α : Type*} [SemilatticeSup α] [DecidableEq α] {p : Finset α → Prop} (𝔉) (empty : p ∅) (single : ∀ F, p {F})
    (union : ∀ 𝔉 𝔊, p 𝔉 → p 𝔊 → p (𝔉 ⊻ 𝔊) → p (𝔉 ∪ 𝔊)) : p 𝔉 := by
  induction h : 𝔉.card using Nat.strong_induction_on generalizing 𝔉 with | _ n ih => ?_
  obtain rfl | ⟨F, m⟩ := 𝔉.eq_empty_or_nonempty
  · exact empty
  have l := h ▸ Finset.card_erase_lt_of_mem m
  simpa [m] using union {F} (𝔉.erase F) (single F) (ih _ l _ rfl) (ih _ ((Finset.card_sups_le ..).trans_lt (by simpa using l)) _ rfl)

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {A B κ : Type} [Fintype A]

variable (σ A κ) in
structure ThickGraphForest where
  (parent child : κ → A)
  ψ : κ → Gt → ℝ
  top : Sheaf σ A
  isEdge (e) : IsLogEdge (ψ e)
  parts : Pairwise fun e d => child e = child d →
    parent e = parent d ∧ Disjoint (support (ψ e)) (support (ψ d)) ∧ Sparse logSpread (support (ψ e) ∪ support (ψ d))
  acyclic : ∃ depth : A → ℕ, ∀ e, depth (parent e) < depth (child e)
  tropical : top ∈ Submonoid.closure {θ | ∃ (μ : Line (A → Hs) (A → Γ) (A → G)) (t : ℝ), μ.weight t = θ}
  close : ∃ C, Close C top 1

namespace ThickGraphForest

variable (D : ThickGraphForest σ A κ)

def edge (e : κ) : Sheaf σ A := logWeight (hsMap (D.parent e)) (hsMap (D.child e)) (D.ψ e)

def mono (F : Finset κ) : Sheaf σ A := D.top * ∏ e ∈ F, D.edge e

def Wide (w : A → ℝ) : Prop := ∀ F, Sheaf.Wide (D.mono F) w

variable [DecidableEq A] (T : DisjointFramings K A)

def sections (𝔉 : Finset (Finset κ)) : T.label.Sub := 𝔉.sup fun F => T.ideal (D.mono F)

def test (𝔉 : Finset (Finset κ)) : K.Sub Unit := T.source.sub (D.sections T 𝔉)

def forestLattices [TatePeriod] [Fintype B] (L : Label K (Pt A B) (ProductGroup A B) (Tr A B)) (w : A → ℝ) (𝔉 : Finset (Finset κ)) :
    twists σ (Pt A B) (ProductGroup A B) (Tr A B) → Submodule (UnitBallSubring₆ K) L.Fun := 𝔉.sup fun F => Bundles.twistLattice L (Sheaf.cocycle B w) (Sheaf.weight B w (D.mono F))

end ThickGraphForest

def Curve.perm {S : Set Site} (c : Curve S) : Perm Site := Classical.epsilon fun g : Perm Site => ∀ s : S, g s = c.emb s

omit [Datum] in theorem Curve.perm_apply {S : Set Site} (h : S.Countable) (c : Curve S) : ∀ s : S, c.perm s = c.emb s :=
  have := h.to_subtype
  Classical.epsilon_spec (p := fun g : Perm Site => ∀ s : S, g s = c.emb s) (Site.exists_perm fun _ _ => by simp [Subtype.ext_iff])

structure Grove (T₀ : Framing K) (I : Finset (Curve T₀.source.sites)) where
  (A κ : Type)
  [fintypeA : Fintype A]
  [decA : DecidableEq A]
  [decκ : DecidableEq κ]
  woods : ThickGraphForest σ A κ
  T : DisjointFramings K A
  wide : woods.Wide fun a => (T a).w
  active : I ↪ A
  eq_copy (c : I) : T (active c) = T₀.copy c.1.perm
  full (a) : a ∉ Set.range active → (T a).source.space = ⊤

attribute [instance] Grove.fintypeA Grove.decA Grove.decκ

abbrev Grove.test {T₀ : Framing K} {I} (D : Grove T₀ I) : Finset (Finset D.κ) → K.Sub Unit := D.woods.test D.T

@[reducible] def Grove.row [TatePeriod] {T₀ : Framing K} {I} (D : Grove T₀ I) {τ : Twist K} {Z : τ.Stage I} (d : Disjoint Z.sites D.T.source.sites) : Z.Row D.A :=
  ⟨fun a => (D.T a).label, D.active, D.T.apart, fun a =>
    d.mono_right (Set.subset_iUnion_of_subset a (Set.union_subset (D.T a).source.label_subset (D.T a).source.chart_subset))⟩

def IsPair (T₀ : Framing K) (I : Finset (Curve T₀.source.sites)) (P Q : K.Sub Unit) : Prop := ∃ (D : Grove T₀ I) (𝔉 𝔊 : _), D.test 𝔉 = P ∧ D.test 𝔊 = Q

end SteinbergRankThree.Bundles
