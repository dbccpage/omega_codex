import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.BaseHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.BaseAtDepth
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Tower.BaseIsCover

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations.Laurent Summit.Main
open GaussianFoundations.Laurent.OpHom (ofFEmb)
open Grand.Limit (Divisors)
open Grand.Variety (emb)
open FormsAsCovers.Cover.ClassField (sqMap)
variable {G : Given}

def Model.Hom.followed {P Q R : Type} [Divisors P] [Divisors Q] [Divisors R] {a b c : ℕ} {X : Summit.Model P a} {Y : Summit.Model Q b} {Z : Summit.Model R c} (ρ : Q → P) (σ : R → Q)
    (f : X.Hom Y (· ∘ ρ)) (g : Y.Hom Z (· ∘ σ)) : X.Hom Z (· ∘ ρ ∘ σ) where
  isPull := ⟨fun r => .inl ⟨ρ (σ r), fun _ => rfl⟩, fun c => g.isPull.convex (f.isPull.convex c)⟩
  change := f.change.trans g.change
  exp n := (g.exp n).comp (f.exp n)
  maps n := (f.maps n).andThen (g.maps n)
  val n φ := (g.val n _).trans (congrArg (· ∘ σ) (f.val n φ))
  weak := let ⟨⟨A, p, x⟩, B, q, y⟩ := And.intro f.weak g.weak
    ⟨A * B, mul_pos p q, fun r => (x _).trans ((mul_le_mul_of_nonneg_left (y r) p.le).trans_eq (mul_assoc ..).symm)⟩

namespace Main.Choices
variable (C : Choices G)

def overSquare : C.square.Hom C.top (· ∘ fun q => C.twin (C.down q)) :=
  ((((((C.square.toLine.followed Prod.fst Prod.fst (Model.toLine _)).followed _ Prod.fst (Model.toLine _)).followed _ Prod.fst (Model.toLine _)).followed _ Prod.fst
    (Model.toLine _)).followed _ Prod.fst (Model.toLine _)).followed _ id C.two.line.line.finalBaseChange.toModel :)

def onPlace (i : Fin 2) : C.total.Hom C.top (· ∘ C.place i) := (Model.Hom.followed (Twin.π i) _ (C.atlases.above.over.hom i) C.overSquare :)

theorem square_same (le : C.surface.F.field ≤ C.surface.F.field) (i x) : letI full := C.target.square.full
    (C.target.square.hom i).change.hom (emb (Op C.T.source.Ω) _ (ofFEmb full.hom.emb (ofFEmb (full.source.𝓚.emb none) x))) =
      (C.target.square.hom 0).change.hom (full.hom.change.hom (emb (Op full.source.Ω) _ (ofFEmb ((full.source.𝓚.emb none).comp (sqMap le)) x))) := by
  have e {ι : Type} [Finite ι] (A : C.surface.F.lin.Sub ι) : GaussianFoundations.Galois.SubField.inclusion le A = A := C.surface.F.incl.isometry.injective (by simp)
  have same : sqMap le = .id _ := GaussianFoundations.Galois.SitedFieldEmbedding.ext fun _ _ => Powers.CoverField.ext_legs _ _ (by simp [e]) (by simp [e])
  refine ((C.target.square.hom i).change_emb _).trans (.trans (congrArg _ (Op.graph_inj.1 ?_))
    (((congrArg _ (C.target.square.full.hom.change_emb _)).trans ((C.target.square.hom 0).change_emb _)).symm))
  simp only [graph_ofFEmb, same]
  exact (congrArg _ (C.target.square.full.link.same none _)).trans
    ((C.target.square.emb_base (b := none) nofun i 0 _).trans (congrArg _ (C.target.square.full.link.same none _)).symm)

end Main.Choices

open Prime.Term in
theorem Robustness.Good.Eleven.hasBase {C : Choices G} [C.HasGrids] {Θ} (X : Eleven C Θ) {A : C.base.counted.Atlas} {g : A.model.Hom C.total C.base.pull} (eq : g.change = C.base.hom.change)
    (B : Footing C.toScene A C.surface.F) (i) : Degrees.HasBase (C.onPlace i) X.factor (bareRing B.holds (g.lower.trans C.lower)) := by
  obtain ⟨sub, const, copy, old, -⟩ := bare_spec B.holds (g.lower.trans C.lower)
  refine ⟨sub, const, copy, .range (Far.Halves.onBase (W := C.T.counted) C.target.square.full.fibres), ?_, subset_rfl⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨x, rfl⟩ := C.target.square.full.surjective_square C.receives x
  exact Set.mem_of_eq_of_mem (congrArg C.overSquare.change.hom ((C.square_same B.le i x).trans
    (congrArg (C.target.square.hom 0).change.hom congr($(eq).hom ((Prime.Yoneda.marked B.holds).hom x)).symm))) (old x)

end FormsAsCovers.Summit
