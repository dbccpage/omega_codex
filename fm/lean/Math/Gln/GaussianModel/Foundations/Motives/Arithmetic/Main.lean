import Gln.GaussianModel.Foundations.Statement.Towers
import Gln.GaussianModel.Foundations.Motives.Arithmetic.KernelFields
import Gln.GaussianModel.Foundations.Motives.Arithmetic.SerreDiscriminantBound
import Gln.GaussianModel.Foundations.Motives.Arithmetic.ChiPolynomials
import Gln.GaussianModel.Foundations.Motives.Arithmetic.RegularRepresentation

namespace GaussianFoundations.Motives
open NumberField Module Real

theorem Arithmetic.one_le_rootDiscr (E : Type*) [Field E] [NumberField E] : 1 ≤ rootDiscr E :=
  rootDiscr_def E ▸ one_le_rpow (mod_cast Int.one_le_abs (discr_ne_zero E)) (by positivity)

theorem Arithmetic.one_le_genus (E : Type*) [Field E] [NumberField E] : 1 ≤ genus E := le_add_of_nonneg_right (log_nonneg (one_le_rootDiscr E))

theorem genus_le (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] (T : Finset ℕ) (h : ∀ p ∉ T, p.Prime → inertia p ≤ E.fixingSubgroup) :
    genus E ≤ 1 + ∑ p ∈ T, log p + log (finrank ℚ E) := by
  have := log_le_log (one_pos.trans_le (Arithmetic.one_le_rootDiscr E)) <| Arithmetic.rootDiscr_le E (T.erase 0) (by simp) fun p hp d =>
    Finset.mem_erase.2 ⟨hp.ne_zero, by_contra fun n => (inertia_le_iff_not_dvd E hp).1 (h p n hp) d⟩
  rw [log_mul (mod_cast finrank_pos.ne') (by simp [Finset.prod_eq_zero_iff]), Nat.cast_prod, log_prod (by simp +contextual), Finset.sum_erase _ (by simp)] at this
  rw [genus]; linarith

namespace System
variable {ℓ r : ℕ} [Fact ℓ.Prime] (S : System ℓ r)

theorem genus_field : ∃ C : ℝ, ∀ N j, genus (S.field N j) ≤ C + j * S.rank N ^ 2 * log ℓ := by
  obtain ⟨n, h⟩ := Filter.eventually_atTop.1 S.pure
  refine ⟨_, fun N j => (genus_le _ (.range n) fun p m hp => Good.inertia_le (h p (by simpa using m) hp) N j).trans (add_le_add le_rfl ?_)⟩
  simpa using log_le_log (Nat.cast_pos.2 finrank_pos) (Nat.cast_le.2 (S.finrank_field_le N j))

theorem exists_exponent : ∃ C : ℕ, ∀ N, S.rank N ≤ (N + 2) ^ C ∧ finrank ℚ (S.field N 1) ≤ (N + 2) ^ C ∧
    ∀ j, genus (S.field N j) ≤ (j + 1) * (N + 2) ^ C := by
  have P (c k : ℕ) : ∀ᶠ C in Filter.atTop, ∀ N, c * S.rank N ^ k ≤ (N + 2) ^ C := (Filter.eventually_ge_atTop (c + (r ^ 2 + 1) * k)).mono fun C l N => by
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) l)
    rw [pow_add, pow_mul]; gcongr
    exacts [(Nat.lt_pow_self (by omega)).le, (S.rank_le N).trans (Nat.pow_le_pow_left (by omega) _)]
  obtain ⟨a, h⟩ := S.finrank_field_one
  obtain ⟨b, k⟩ := S.genus_field
  obtain ⟨c, l⟩ := exists_nat_ge (max b (log ℓ))
  obtain ⟨C, x, y, z⟩ := ((P 1 1).and ((P a (r ^ 2)).and (P c 2))).exists
  refine ⟨C, fun N => ⟨by simpa using x N, (h N).trans (y N), fun j => ?_⟩⟩
  have z : (c * S.rank N ^ 2 : ℝ) ≤ (N + 2) ^ C := mod_cast z N
  have o : (c : ℝ) ≤ c * S.rank N ^ 2 := mod_cast Nat.le_mul_of_pos_right c (pow_pos (S.rank_pos N) 2)
  grw [k, ← z, (max_le_iff.1 l).1, (max_le_iff.1 l).2]; linarith

end System
end GaussianFoundations.Motives
