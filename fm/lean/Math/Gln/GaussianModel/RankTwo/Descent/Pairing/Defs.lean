import Gln.GaussianModel.RankTwo.Descent.Sides.Defs
import Gln.GaussianModel.RankTwo.Descent.Frames.Defs
import Gln.GaussianModel.RankTwo.Descent.Modules.Basic

namespace RankTwoForms.Descent.Presented
open GaussianFoundations GaussianFoundations.Galois Maass Filter MeasureTheory Points
variable {Ω k K : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] [Tensor K] [ValuedField K] {S : GenericSurface Ω}

def Meaning.Meets {f : SitedFieldEmbedding S.const.lin k} {Y : Presented k S} (M : Y.Meaning f) (X : Sys (Fun k)) (V : Sys Ω) (Λ m ε : ℝ) : Prop :=
  ∃ (T : Set Site) (N A : Ω.Sub Unit) (Z : k.Sub Unit), T.Countable ∧ Disjoint Y.sites T ∧ On T N ∧ On T A ∧ On T Z ∧ Maass.sys N A = V ∧
    Fun.const k Z ≤ fn S f N ∧ Sys.Covers (S.surf.map f).V.const ε X (Maass.sys (Fun.const k Z) (fn S f A)) ∧
    M.SpansAt T A Z Λ (m * exc N A / (1 - rk A))

structure _root_.RankTwoForms.Points.Quadrics.Framed {f : SitedFieldEmbedding S.const.lin K} (Q : Quadrics S f) (F : Sys (Fun K)) (c : Fin 2 → ℝ) (a : ℝ) (p : ℝ × ℝ) (ε : ℝ) : Prop where
  box : ∃ B, Height.IsBox (S.surf.map f).V.height B c ε ε ∧ ∏ i, B i = F
  lattice : ∃ M, Q.IsLattice Q.w F M ∧ ∀ U, MeasurableSet U → Q.HasRect (M.map ValuedField.red) F.rank U a p ((1 - ε) * c 0) ((1 - ε) * c 1) ε

noncomputable def _root_.RankTwoForms.Descent.area (s : ℝ × ℝ) (c : Fin 2 → ℝ) (α β : Lattices.Lat → ℝ) (U : Set Lattices.Lat) : ℝ :=
  ∫ x, (α x + (c 0 + (2 - U.indicator 1 x) * s.1)) * (β x + (c 1 + (1 + U.indicator 1 x) * s.2))

def Fibre.Newton {f : SitedFieldEmbedding S.const.lin K} {Y : Presented K S} (M : Y.Fibre f) (Q : Quadrics S f) (s : ℝ × ℝ) (c : Fin 2 → ℝ) (U : Set Lattices.Lat) (m : ℝ) : Prop :=
  ∃ Λ ≥ 0, ∀ ε > 0, ∃ δ > 0, ∀ τ > 0, ∃ t, Member.total t ≤ τ ∧ ∀ᶠ a in atTop, ∀ᶠ p in late, ∀ X F V, Q.Typed s X U a p δ → Q.Framed F c a p δ →
    V.Over S.const ⊤ → letI Z := X * F * sysOver S f (S.prod t)
    2 * V.rank ≤ Z.rank → Sys.Embeds (S.surf.map f).V.const δ Z (sysOver S f V) → M.Meets Z V Λ (m - ε) ε

end RankTwoForms.Descent.Presented
