import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.CostMonotonicity
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Gauss.GaussianStack

namespace RankTwoForms.Falls
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Change Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {c : Ω.Sub Unit → ℝ} {Y G : Ω.Sub Unit} {d : ℕ} {ρ : ℝ}

theorem gauss_le (h : IsMultiplicativeRankFunctionalCost V ⊤ c) (copy : ∀ g, c (perm g Y) = c Y) (s : IsGauss V.const (.ind Y) d ρ G) (r : 0 ≤ ρ) : c G * (2 * ρ * √d) ≤ d * c Y := by
  obtain ⟨g, T, Q, -, -, -, q, i, rfl, small⟩ := s.exists_mix r
  have sort := sum_sorted_le (X := fun i => perm (g i) Y) (j := d) (fun _ => True) c (by simp) (by simp) (fun _ _ => h.submodular trivial trivial) (by simp)
  simp only [copy, sum_const, card_range, nsmul_eq_mul] at sort
  have last : c (sorted (fun i => perm (g i) Y) d (d + 1)) = 0 := by rw [sorted_eq_bot _ d.lt_succ_self, h.const (Class.bot _)]
  have first : c (sorted (fun i => perm (g i) Y) d 0) = 0 := by simpa using h.const V.const.top
  generalize sorted (fun i => perm (g i) Y) d = X at *
  have mix (t : Finset (Fin (d + 2))) : c (t.sup fun j => X j ⊓ (Q j).pow Unit) ≤ ∑ j ∈ t, rk (Q j) * c (X j) := by
    induction t using Finset.cons_induction with
    | empty => simp [h.const V.const.bot]
    | cons j t _ l =>
      rw [sup_cons, sum_cons, ← h.inf trivial (q j) (i j), show (Q j).pow Unit = Q j by simp]
      linarith [h.submodular (A := X j ⊓ Q j) (B := t.sup fun j => X j ⊓ (Q j).pow Unit) trivial trivial, h.nonneg (X j ⊓ Q j ⊓ t.sup fun j => X j ⊓ (Q j).pow Unit)]
  calc _ ≤ ∑ j : Fin (d + 2), c (X j) := ?_
    _ ≤ _ := by rw [Fin.sum_univ_eq_sum_range (c <| X ·), sum_range_succ, sum_range_succ']; simpa [first, last]
  grw [Partition.mix, mix, sum_mul]
  refine sum_le_sum fun j _ => ?_
  obtain z | z | z : j.1 = 0 ∨ j.1 = d + 1 ∨ j.1 ≠ 0 ∧ j.1 ≤ d := by omega
  exacts [by simp [z, first], by simp [z, last], by nlinarith [small j z.1 z.2, h.nonneg (X j)]]

variable (V)

theorem exists_isStack (x : GaussianFoundations.Flag (Ω.Sub Unit)) {a b : ℝ} (l : a ≤ b) : ∃ G, IsStack V.const x a b G := by
  obtain ⟨S, -, c, o⟩ := Nullstellensatz.Shadow.exists_countable (C := x) fun _ => on_univ _
  obtain ⟨u, T, v, k, -, d, i⟩ := V.rich.packings.exists_isUniform c
  exact ⟨_, u, v, k, u.hasIntegral_of_antitone (fun _ _ h => x.antitone (by gcongr)) fun _ => i.off (On.compl (o _) d.symm)⟩

theorem isStack_ind (Y) : IsStack V.const (.ind Y) 0 1 Y := by
  obtain ⟨S, c, o⟩ := exists_on Y
  obtain ⟨u, T, v, k, -, d, i⟩ := V.rich.packings.exists_isUniform c
  have h := u.hasIntegral_flag fun t => i.off ((Flag.isLat_class (On Tᶜ)).ind (On.compl o d.symm) t)
  rw [v.eq h (u.hasIntegral_on i (On.compl o d.symm)) fun t m => by simp [Flag.ind_apply, m.1, m.2.le]] at h
  exact ⟨u, v, k, by simpa⟩

end RankTwoForms.Falls
