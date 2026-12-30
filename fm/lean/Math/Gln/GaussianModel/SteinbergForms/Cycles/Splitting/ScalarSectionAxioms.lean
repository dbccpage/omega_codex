import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.LeafAxioms
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarProperties

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P I κ : Type} [MulAction G P] [Fintype I] [Fintype κ] {S : Variety Ω G P}
  [S.Smooth] {F : S.Ground} {A B : Ω.Sub Unit} {U : Set Site} {n : ℕ} {t ε : ℝ}

theorem exists_flags {k : SubField Ω} (h : k.Rich) {U : I → Set Site} {N : I → Ω.Sub Unit} {r r' : I → ℝ} (c : ∀ i, (U i).Countable)
    (d : Pairwise fun i j => Disjoint (U i) (U j)) (o : ∀ i, k (N i) ∧ On (U i) (N i)) (l : ∀ i, 0 ≤ r i ∧ r i ≤ r' i ∧ r' i ≤ rk (N i))
    {p : Choice U N r → Prop} {q : Choice U N r' → Prop} (a : ∀ᶠ x in Choice.general k, p x) (b : ∀ᶠ y in Choice.general k, q y) :
    ∃ x y, p x ∧ q y ∧ x.sub ≤ y.sub ∧ x.spare = y.spare :=
  Choice.exists_flags ⟨c, d, (o · |>.2)⟩ h (o · |>.1) (l · |>.1) (l · |>.2.1) (l · |>.2.2) a b

end SteinbergForms.Cycle.Split
