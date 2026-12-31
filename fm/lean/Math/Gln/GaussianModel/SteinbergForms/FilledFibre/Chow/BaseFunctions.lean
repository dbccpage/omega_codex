import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.TaylorJets
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.AnalyticProblems

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology Set Local.Lengths
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Bop (IsProj)
open Local (IsInt square)
open SteinbergForms.Leaf (Pt toC)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} {Γ G : Type} [Group Γ] [Group G] {θ ε r s t : ℝ} {w : Cl}

theorem act_square_le {κ : σ → Type} [∀ i, Fintype (κ i)] {R : Chart κ} {a : ∀ i, Matrix (κ i) (κ i) Cl} (h : IsInt a) {M : K.Mod Unit} (m : M ≤ ball 0) :
    (ordOp K R (square a)).val.act M ≤ ball t ↔ (ordOp K R a).val.act M ≤ ball t :=
  ⟨fun k => act_le_ball_of_vanishing (α := Unit) (fun _ => isInt_square a) h m (fun _ => k) (.of_forall fun _ _ _ d => (approxKernel_square_iff h (small_gt ..).le).1 (d ())),
    fun k => act_le_ball_of_vanishing (α := Unit) (fun _ => h) (isInt_square a) m (fun _ => k) (.of_forall fun _ _ _ d => (approxKernel_square_iff h (small_gt ..).le).2 (d ()))⟩

end SteinbergForms.Filling.Chow
