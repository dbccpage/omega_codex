import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionNumber.ThickGraph
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.FlatModuleNumbers.Linearity
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.FlatModuleNumber

noncomputable section

namespace SteinbergRankThree.Bundles

open GaussianFoundations Maass RankTwoForms Half Lam Curves Curves.Numbers Number MeasureTheory Finset

variable [Datum] [TatePeriod] {K : Lin} [Tensor K] [ValuedField K] {I : Type} [Fintype I] {T : NefGradedModule (weights I) (UnitBallSubring₆ K)} {n : ℕ}

theorem Curves.State.QuotientLengthDegreeLT.size_quot_uniformizerPowWeight {e} {ρ : State (weights I) (UnitBallSubring₆ K) e} (d : ρ.QuotientLengthDegreeLT T 1) (t : T.Flat) (n : ℕ) :
    ρ.size (T.quot (uniformizerPowWeight I n) 0) = n * ρ.size (T.quot (uniformizerPowWeight I 1) 0) := by
  have l (n : ℕ) := size_twist ρ t (constant_nonneg n) (zero_sub_negConstWeight n)
  have s (m n : ℕ) : ρ.size (T.quot (uniformizerPowWeight I (m + n)) 0) = ρ.size (T.quot (uniformizerPowWeight I m) 0) + ρ.size (T.quot (uniformizerPowWeight I n) 0) := by
    have o (n) := l n 0
    have z := d 1 le_rfl ![uniformizerPowWeight I n] (constant_nonneg m) (zero_sub_negConstWeight m)
    rw [State.diff, show (univ : Finset (Finset (Fin 1))) = {∅, {0}} by decide, sum_pair (by decide), l, l] at z
    simp only [add_zero, ZeroMemClass.coe_zero] at o
    rw [o, o, o, Nat.cast_add, map_add, ((Size.of ρ).cocycle t).add (constant_nonneg m) (constant_nonneg n)]
    simp only [sum_empty, sum_singleton, card_empty, card_singleton, Matrix.cons_val, ZeroMemClass.coe_zero, add_zero] at z
    rw [Pi.add_apply, move_apply, map_add, AddSubmonoid.coe_add, ← zero_sub_negConstWeight]
    exact congrArg₂ _ (by norm_num at z; linarith) (congrArg _ (by rw [ZeroMemClass.coe_zero]; abel))
  simpa using (AddMonoidHom.mk' (fun n => ρ.size (T.quot (uniformizerPowWeight I n) 0)) s).map_nsmul n 1

namespace RealForm

variable (f : RealForm)

theorem state_quotientLengthDegreeLT (t : T.Flat) (d : T.HasDim n) (ε) : ∀ l : List I, (f.state K ε l).QuotientLengthDegreeLT T (n + 1 - 3 * l.length)
  | [] => d.start_quotientLengthDegreeLT t
  | _ :: l => (state_quotientLengthDegreeLT t d ε l).next t _

theorem number_eq_zero (t : T.Flat) (d : T.HasDim n) (l : n < 3 * Fintype.card I) (ε) : f.number ε T = 0 :=
  State.QuotientLengthDegreeLT.size_eq_zero (by simpa [Nat.sub_eq_zero_of_le l] using f.state_quotientLengthDegreeLT t d ε univ.toList) (constant_nonneg 1) (zero_sub_negConstWeight 1)

theorem signedSize_eq {T : NefGradedModule (weights (Fin 2)) (UnitBallSubring₆ K)} (t : T.Flat) (d : T.HasDim 6) :
    signedSize f 0 1 (T.quot (uniformizerPowWeight _ 3) 0) = 3 * ∑ s : ℤˣ, ∑ s' : ℤˣ, s * s' * f.number ![s, s'] T := by
  simp only [signedSize, mul_sum]; refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
  rw [mul_left_comm (3 : ℝ), number, f.size_perm _ t (l' := [1, 0]) (Multiset.coe_eq_coe.1 (by rw [coe_toList]; decide)) (constant_nonneg 1) (zero_sub_negConstWeight 1)]
  exact congrArg _ (State.QuotientLengthDegreeLT.size_quot_uniformizerPowWeight (f.state_quotientLengthDegreeLT t d ![s, s'] [1, 0]) t 3)

end RealForm

end SteinbergRankThree.Bundles
