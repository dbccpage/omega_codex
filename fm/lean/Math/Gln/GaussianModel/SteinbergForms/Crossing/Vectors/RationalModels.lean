import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.BaseChange
import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.KunnethForFibres

noncomputable section
namespace SteinbergForms.Lifting.Field
open GaussianFoundations GaussianFoundations.Galois Maass MeasureTheory Filter Descent
open RankTwoForms (ValuedField ValuedPow)
open RankTwoForms.ValuedField

variable {K N Ω : Lin} [Tensor K] [ValuedField K] [Tensor N] [Complete N] [Tensor Ω] [Complete Ω] {n : ℕ} [NeZero n] {U V : Set Site} {G : DimGroup} {P : Type} [MulAction G P]
  {S : Variety Ω G P} {F : S.Ground} {j : PartialFieldEmb F.const K} {X : Frames K n}

structure Frames.Path.HasModel (p : X.Path U j) (f : SitedFieldEmbedding N K) (W : ValuedPow (hyperfilter ℕ) 1 K) : Prop where
  plain : IsPlain X.sites X.cut.parts X.rep
  out {V : Set Site} : V.Countable → Disjoint U V → p.sites ⊆ V → ∃ (O : X.Other W.K) (U' : Set Site),
    Nonempty (p.Joined O (W.diag one_pos) ((W.diag one_pos).compPartialFieldEmb j) U') ∧ Disjoint U' V ∧
      O.frames.IsRational (.id _) (IsLimit f W) U' (W.diag one_pos <| p.rel ·)

end SteinbergForms.Lifting.Field

namespace SteinbergForms.Sections.Mapping
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Filling

variable [SteinbergRankThree.Datum] {K N Ω : Lin} [Tensor K] [ValuedField K] [HasRationals K] [Tensor N] [Complete N] {n : ℕ} [n.AtLeastTwo] {G : DimGroup} [Tensor Ω] [Complete Ω] {P : Type}
  [MulAction G P] {V : Variety Ω G P} {F : V.Ground} {Y : Fibre n K} {μ : Mapping G Y}

def Over.HasModels (o : μ.Over F) (f : SitedFieldEmbedding N K) (W : ValuedPow (hyperfilter ℕ) 1 K) {S q} [NeZero q] {Z} (A : Acting S q Y Z) : Prop :=
  ∀ {U R L β} {w : Fin 2 → ℚ} (ℓ : Line F R) (room : Room S U R Y) (three) (wide : μ.Wide (.std n (w ·))) (long : max n (2 * G.m) < L) (slim),
    (o.path (β := β) A ℓ room three wide long slim).HasModel f W

end SteinbergForms.Sections.Mapping
