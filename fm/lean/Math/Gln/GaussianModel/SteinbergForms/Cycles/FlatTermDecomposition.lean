import Gln.GaussianModel.SteinbergForms.Cycles.BundleApproximation.PathSumLimits
import Gln.GaussianModel.SteinbergForms.Cycles.TermBundle

namespace SteinbergForms.Cycle.Term
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι n : Type} [MulAction G P] [Fintype ι] [Finite n] {S : Variety Ω G P} [S.Smooth]
  {F : S.Ground} {U R : Set Site} {v : ℝ} {k b : ℕ} {l : List (Stop Ω G P ι)} {Y : Term Ω G P ι n}

def FlatOnFrames (Y : Term Ω G P ι n) (F : S.Ground) (U : Set Site) (l : List (Stop Ω G P ι)) (v : ℝ) : Prop := ∀ w : ι → ℚ, (∀ i, v ≤ w i) →
  ∃ M : Tuple Ω G P ι, Disjoint (U ∪ sitesOf l) M.sites ∧ (∀ i, M.frame i ∈ F.frames ∧ ∀ a, (M.frame i).width a = w i) ∧
    Y.Flat l M.space ((Y.along l).edgeDiagonal M id 1)

variable (y : Y.Valid F U) (s : Y.IsSlim F v) (p : IsPath F v U l) {w : ℝ} (f : Y.FlatOnFrames F U l w) (lo : 2 * G.m * Fintype.card ι ≤ k) (hi : k < l.length)
include y s p f lo hi

theorem Valid.isGood_part (le : b ≤ k) : (Y.part l k b).IsGood F (max w (pathSize G ι v (l.length + 1))) := by
  have good (a) := ((y.piece_onPath (a := a) s p).isGood (V := ∅) ⟨s, by simp, p.anti (by simpa using y.sites)⟩ le_rfl).mono (le_max_right w _)
  unfold part; split; exact good b
  obtain rfl : 0 + k = b := by omega
  rw [← y.koszul_coker s p (by omega)]
  refine (y.koszul s p).isGood_coker (by simpa using good) lo fun a m x h => (f x fun i => le_of_max_le_left (h i)).imp fun M h => ⟨h.1, h.2.1, ?_⟩
  obtain _ | a := a <;> simp at m
  exact y.gap_koszul s p h.1 h.2.2 (by omega)

theorem Valid.exists_parts [Nonempty n] (u : U.Countable) (r : R.Countable) (d : Disjoint (U ∪ sitesOf l) R) (le : b ≤ k) : ∃ (B : Sheaf Ω G P ι) (V : Set Site),
    B.IsBundle F (reach G ι (max (max w (pathSize G ι v (l.length + 1))) S.bound)) ∧ V.Countable ∧ Disjoint V R ∧ B.Represents (Y.part l k b) F V :=
  (y.isGood_part s p f lo hi le).exists_bundle (by unfold part; split; exacts [y.piece s p, y.syzygy s p]) (u.union (countable_sitesOf l)) r d

end SteinbergForms.Cycle.Term
