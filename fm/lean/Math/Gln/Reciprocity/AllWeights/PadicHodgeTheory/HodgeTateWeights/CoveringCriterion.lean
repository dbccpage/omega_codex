import Gln.Reciprocity.AllWeights.HomologicalAlgebra.CohomologyWithOperators.Functoriality
import Gln.Reciprocity.AllWeights.HomologicalAlgebra.CohomologyWithOperators.CechDoubleComplex
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.GradedPieces
import Gln.Reciprocity.AllWeights.HomologicalAlgebra.CohomologyWithOperators.Decalage

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

theorem hasTwist_graded {P : Pts p} {q : ℕ} (h : HasTwist (-q : ℤ) fun n => ((cO p n).on P).H q) {k j : ℕ} (lt : j < k) :
    HasTwist ((j : ℤ) - q) fun n => Cx.QuotientComplexCohomology ((fil p k n j).on P).bar ((fil p k n (j + 1)).on P).bar q := by
  choose m hm using exists_graded (p := p) lt
  choose s hs using fun n => Coef.exists_bar_sq (fil p k n j) (fil p k n (j + 1)) (fil_le k n j) P q
  have e (K : Coef (testObjectSite p)) : (K.twist j).on P = (K.on P).twist j := rfl
  have h2 : HasTwist (-q + j : ℤ) fun n => (((cO p n).twist j).on P).H q := by
    simp only [e]
    exact hasTwist_twist (K := fun n => (cO p n).on P) h j
  rw [sub_eq_neg_add]
  exact (h2.map (fun n => ((m n).on P).H q) ⟨2 * j, fun n => Coef.Hom.isoUp ((m n).on P) (fun c => hm n c.1) q⟩).map s
    ⟨0, fun n => isoUp_of_bijective (hs n)⟩

theorem hasWeights_of_cover (T : (AinfSetting p).AxTate) {Y P : Pts p} (v : Y.Hom P) (onto : ∀ c, Function.Surjective (v.f.app c))
    (tw : ∀ a q : ℕ, HasTwist (-q : ℤ) fun n => ((cO p n).on (v.pow a)).H q) (k i : ℕ) :
    HasWeights (Finset.Ico (-i : ℤ) k) fun n => ((cA p k n).on P).H i := by
  choose D hB hD using fun n => exists_cech v onto (cA p k n) (fil p k n) (fil_zero k n) (fil_le k n) (fil_last k n)
  choose e he using fun n => ((cA p k n).on P).exists_bar i
  refine HasWeights.comap (N := fun n => ((cA p k n).on P).bar.H i) ?_ e ⟨0, fun n => (isoUp_of_bijective (he n)).1⟩
  rw [show (fun n => ((cA p k n).on P).bar.H i) = fun n => (D n).B.H i from funext fun n => congrArg (Cx.H · i) (hB n).symm]
  refine DoubleComplexDecalage.hasWeights T D (fun a j q lt => ?_) i
  rw [funext fun n => hD n a j (j + 1) q]
  exact hasTwist_graded (tw a q) lt

theorem Pts.Hom.hasTwist {P Q : Pts p} (w : P.Hom Q) (bij : ∀ c, Function.Bijective (w.f.app c)) {j : ℤ} {q : ℕ}
    (h : HasTwist j fun n => ((cO p n).on P).H q) : HasTwist j fun n => ((cO p n).on Q).H q :=
  h.comap (fun n => (w.res (cO p n)).H q) ⟨0, fun _ => isoUp_of_bijective (w.bijective bij _ q)⟩

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
