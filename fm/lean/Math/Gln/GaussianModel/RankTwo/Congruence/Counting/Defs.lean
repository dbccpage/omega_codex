import Gln.GaussianModel.RankTwo.Congruence.LatticeDegrees

noncomputable section
namespace RankTwoForms.Congruence
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Fintype ι] (w : Weight P) (cell : P → ι) (V C : Block K P) (Λ : ℝ)
  (B : ι → Set (Block K P × Block K P)) (r κ : ℝ) (M : K.Mod Unit) (A : P → K.Sub Unit) (ψ : ι → ℝ)

def unitHull (θ t : ℝ) : ℝ := w.hullAt θ (t * κ) M A / (κ * r)

structure Block.Off : Prop where
  out : ∃ S T : Set Site, S.Countable ∧ T.Countable ∧ Disjoint S T ∧ Lies S M ∧ (∀ z, On S (A z)) ∧ ∀ z, On T (V.kernel z)

structure Counts (δ η : ℝ) : Prop where
  bounded : M ≲ ball 0
  off (i) : ∀ X ∈ B i, X.1.Off M A ∧ X.2.Off M A ∧ X.2.Off M fun z => A z ⊔ X.1.kernel z
  rankLE : (sampledSystem₂ (span M) A).RankLE w r
  flat : ∃ θ > 0, (∀ i, ∀ X ∈ B i, θ ≤ X.1.e ∧ θ ≤ X.2.e) ∧ (1 - δ) * (κ * r) ≤ w.hullAt θ κ M A
  hull_le (i) : ∃ X ∈ B i, (sampledSystem₂ (span M) A * X.1.sys * X.2.sys).hull w (Λ * (κ * X.1.degree * X.2.degree)) ≤
    (1 + η) * w.prob (cell ⁻¹' {i}) * (κ * X.1.degree * X.2.degree * (r * X.1.rank * X.2.rank))

structure Counted (M : Bool → K.Mod Unit) (δ η : ℝ) : Prop where
  mean : w.IsMean
  prob_pos (i) : 0 < w.prob (cell ⁻¹' {i})
  r_pos : 0 < r
  κ_pos : 0 < κ
  fine (i) : ∀ X ∈ B i, X.1.Fine w Λ ∧ X.2.Fine w Λ ∧ X.1.θ ≤ X.2.e
  counts (j) : Counts w cell Λ B r κ (M j) A (cond j δ 0 + η) η
  compares : Compares w cell Λ B r M A ψ η

structure HasSides (ε : ℝ) : Prop where
  row : ∑ i, max 0 (w.prob (cell ⁻¹' {i}) + ψ i -
    unitHull (w.restrict (cell ⁻¹' {i})) (r * V.rank) (κ * V.degree) M (fun z => A z ⊔ V.kernel z) V.θ Λ) ≤ ε
  column : ∑ i, max 0 (w.prob (cell ⁻¹' {i}) - ψ i -
    unitHull (w.restrict (cell ⁻¹' {i})) (r * C.rank) (κ * C.degree) M (fun z => A z ⊔ C.kernel z) C.θ Λ) ≤ ε
  both : ∑ i, max 0 (w.prob (cell ⁻¹' {i}) - unitHull (w.restrict (cell ⁻¹' {i})) (r * V.rank * C.rank) (κ * V.degree * C.degree) M
    (fun z => A z ⊔ V.kernel z ⊔ C.kernel z) C.θ Λ) ≤ ε

def HasHull (W : Samp K P) (θ x : ℝ) : Prop := ∀ (I : P → K.Sub Unit) [HasLim I] (S : Set Site), Lies S M → (∀ z, On S (A z)) → (∀ z, On Sᶜ (I z)) →
  sampledSystem₂ ⊤ I = W → x ≤ unitHull w r κ M (fun z => A z ⊔ I z) θ Λ

end RankTwoForms.Congruence
