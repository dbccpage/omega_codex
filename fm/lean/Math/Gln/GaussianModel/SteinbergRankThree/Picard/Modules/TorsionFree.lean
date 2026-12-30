import Gln.GaussianModel.SteinbergRankThree.Adic.OperatorCalculus

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations Lin.Sub

theorem torsionFree_iff {L : Lin} : IsAddTorsionFree L.M ↔ ∀ n : ℕ, n ≠ 0 → (⊥ : L.Sub Unit).comap ((n : ℤ) • 1 : Mat Unit Unit) = ⊥ := by
  have e (n : ℕ) : (⊥ : L.Sub Unit).comap ((n : ℤ) • 1 : Mat Unit Unit) = ⊥ ↔ ∀ x : Unit → L.M, n • x = 0 → x = 0 := by
    simp [eq_bot_iff, SetLike.le_def, -le_bot_iff]
  simp only [e]
  refine ⟨fun _ n z x k => by simpa [z] using k, fun k => ⟨fun n z x y e => ?_⟩⟩
  exact sub_eq_zero.1 (congrFun (k n z (fun _ => x - y) (funext fun _ => by simpa [smul_sub, sub_eq_zero] using e)) ())

theorem torsionFree_of_emb {K Ω : Lin} [Sited K] [Sited Ω] [h : IsAddTorsionFree K.M] (j : Galois.SitedFieldEmbedding K Ω) : IsAddTorsionFree Ω.M :=
  torsionFree_iff.2 fun n z => by simpa using congr(j $(torsionFree_iff.1 h n z))

open Maass RankTwoForms in
theorem torsionFree_of_adic [Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] : IsAddTorsionFree K.M := torsionFree_iff.2 fun n z => by
  have e : algebraMap Half.Cl (Bop K) (n : Half.Cl)⁻¹ * n = 1 := by rw [← map_natCast (algebraMap Half.Cl (Bop K)), ← map_mul]; simp [z]
  refine eq_bot_iff.2 fun x m => ?_
  have k : Bop.val (n : Bop K) x = 0 := by rw [map_natCast, ← nsmul_one n]; change n • x = 0; simpa using m
  generalize (n : Bop K) = b at k e
  simpa [k] using congr(Bop.val $e x).symm

end SteinbergRankThree.Picard.Modules
