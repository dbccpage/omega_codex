import Gln.GaussianModel.RankTwo.Descent.Sides.Defs
import Gln.GaussianModel.RankTwo.Descent.Frames.Defs

noncomputable section
namespace RankTwoForms.Points.Quadrics
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Descent
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Quadrics S f)

def Full (F : Samp K.Res Q.P) (x κ : ℝ) (U : Set Lattices.Lat) (p : ℝ × ℝ) (a b μ ε : ℝ) : Prop :=
  (F * Q.blockFibre p a b).deficit (Q.above U) (κ * μ) ≤ ε * κ * x * (S.prod (blocksOf p a b)).rank

structure IsFlat (q : Sys Ω × ℝ) (T : Samp K Q.P) (p : ℝ × ℝ) (R ε : ℝ) : Prop where
  lattice : Q.IsLattice Q.w (sysOver S f q.1) T
  full : ∀ a ∈ Set.Icc 0 R, ∀ b ∈ Set.Icc 0 R, Q.Full (T.map red) q.1.rank q.2 .univ p a b (a * b) ε

structure FullSides (F : Samp K.Res Q.P) (x κ : ℝ) (U : Set Lattices.Lat) (a : ℝ) (p : ℝ × ℝ) (α β ε : ℝ) : Prop where
  area : Q.Full F x κ U p 0 0 (α * β) ε
  fst : Q.Full F x κ U p 0 a (a * α) (a * ε)
  snd : Q.Full F x κ U p a 0 (a * β) (a * ε)

variable (S f) in
def _root_.RankTwoForms.Descent.roughPads (τ e : ℝ) : Filter (Sys Ω × ℝ) := letI V := (S.surf.map f).V
  ⨅ (X : Sys (Fun K)) (_ : X.Over V.const V.field) (_ : ∀ i, ∀ Λ ≥ 0, (V.height i).tilt X Λ ≤ e⁻¹),
    𝓟 {q | ∀ Λ ∈ Set.Icc 0 e⁻¹, |(sysOver S f q.1 * X).hull V.const (Λ * q.2) / q.2 - V.hull X (fun _ => τ) Λ| ≤ e}

structure Sided (s : ℝ × ℝ) (X : Sys (Fun K)) (U : Set Lattices.Lat) (a : ℝ) (p : ℝ × ℝ) (τ : ℝ) (good : Set (Sys Ω × ℝ)) (e ε : ℝ) : Prop where
  fixed : (S.surf.map f).Fixed X
  degree : ∑ i, (S.surf.map f).degrees X i ≤ s.1 * (2 - (Q.above U).mass) + s.2 * (1 + (Q.above U).mass) + ε
  lattice : ∃ M, Q.IsLattice Q.w X M ∧ ∃ᶠ q in roughPads S f τ e, q ∈ good ∧ (∀ i, ∀ Λ ≥ 0, (S.height i).tilt q.1 Λ ≤ 2 * τ) ∧ ∀ T, Q.IsFlat q T p a 1 →
    Q.FullSides ((M * T).map red) (X.rank * q.1.rank) q.2 U a p s.1 (2 * s.2) ε ∧
      Q.FullSides ((M * T).map red) (X.rank * q.1.rank) q.2 Uᶜ a p (2 * s.1) s.2 ε

end RankTwoForms.Points.Quadrics
