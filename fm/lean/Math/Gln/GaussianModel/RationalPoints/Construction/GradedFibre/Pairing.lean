import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.IndependentBits

namespace GaussianFoundations.Points.Construction.Recording
open Finset GaussianFoundations.Flag
variable {L : Lin} [World L] {C η μ : ℝ} {n : ℕ} {ι Λ : Type} [Finite ι] [Fintype Λ] [DecidableEq Λ] {h : HardFlag L C n} {D : Fibre h ι Λ}
  {G : ∀ ρ, Flag (D.Member ρ)}

theorem Fibre.Recorded.pair_le (r : D.Recorded η) (free : ∀ ρ t, D.Free (G ρ t).1)
    (mean : ∀ π, ∑ ρ, (G ρ).meanOn (D.summands ρ π) = Nat.card ι * rk (h.H π) * μ) :
    ∑ ρ, pair (D.F₁ ρ) (G ρ) ≤ Nat.card ι * (h.F.mean * μ) + η * √(Nat.card ι * ∑ ρ, ‖(G ρ).shift (-μ)‖ ^ 2) := by
  have := r (fun ρ => (G ρ).shift (-μ)) 0 (by simp [free]) fun π => by
    simp only [← pair_ind, pair_shift_left]; simp [sum_add_distrib, mean, ← mul_sum, D.sum_weight, mul_comm]
  have z : (parts Unit h.partition).label 0 = 0 := by simpa using (parts Unit h.partition).norm_label 0
  have m : ∑ ρ, 1 * (D.F₁ ρ).mean = Nat.card ι * h.F.mean :=
    (D.grades.mean _).trans ((integrates_mean _).unique (h.F.integrates_mean.mul _) (by simp [mul_sub]))
  simp only [z, pair_zero_right, pair_shift_right, sum_add_distrib, ← mul_sum, one_mul] at this m
  rw [m] at this; linarith

theorem Fibre.meanOn_of_law {π} (law : ∀ t, ∑ ρ, rk (G ρ t ⊓ D.summands ρ π) = rk (h.H π) * ∑ ρ, rk (G ρ t)) :
    ∑ ρ, (G ρ).meanOn (D.summands ρ π) = rk (h.H π) * ∑ ρ, (G ρ).mean :=
  (Integrates.sum _ fun ρ => (G ρ).integrates_meanOn _).unique ((Integrates.sum _ fun ρ => (G ρ).integrates_mean).mul _) fun t => by
    have : ∑ ρ, rk (⊤ : D.Member ρ) = Nat.card ι := by simpa using D.grades.rk_eq ⊤
    simp [law, this, D.sum_weight, mul_sub, mul_comm]

theorem Fibre.moves_F₁ (D : Fibre h ι Λ) (a b) : ∑ ρ, (D.signs ρ).moves (bits a b) (D.F₁ ρ) ^ 2 ≤ Nat.card ι * (8 * C ^ 2 / n) := by
  have e (ρ s) : (D.F₁ ρ).map (D.signs ρ s) = ((h.F.map (Recording.signs Unit h.partition s)).map (powMap ι)).map (D.gr ρ) := by
    refine Flag.ext fun u => Between.ext ?_
    have i := (Recording.signs ι h.partition).isEmb s
    refine Layout.Related.grade ρ (p := (Recording.signs ι h.partition s · = ·)) ⟨by simp, by simp, by simp [i.sup], by simp [i.inf], fun π => ?_, fun ℓ i j => ?_⟩ ?_
    · simpa [D.H_eq, h.partition.mix_single, -signs_mix] using signs_mix (ι := ι) h.partition s fun σ => if σ = π then ⊤ else ⊥
    · rw [← h.partition.mix_const (D.apart (D.off ℓ i j)), signs_mix]
    ext x; simp only [mem_signs, map_apply, powMap_apply, Lin.Sub.mem_pow]
    refine forall_congr' fun i => iff_of_eq (congrArg _ (funext fun _ => ?_))
    simp only [sign, op, Lin.Map.sum_apply, Finset.sum_apply]
    exact sum_congr rfl fun π _ => by split <;> simp [h.proj_eq]
  have l := D.grades.d2_sq_le ((h.F.map (Recording.signs Unit h.partition (bits a b))).map (powMap ι)) (h.F.map (powMap ι))
  rw [d2_of_ranks (y' := fun _ : Unit => h.F.map (Recording.signs Unit h.partition (bits a b))) (z' := fun _ => h.F) (w := fun _ => Nat.card ι)
    (by simp) (by simp [← Lin.Sub.pow_inf])] at l
  simp only [Action.moves, e, one_mul, Fintype.sum_unique] at l ⊢
  exact l.trans (mul_le_mul_of_nonneg_left (h.moves_sq a b) (by simp))

end GaussianFoundations.Points.Construction.Recording
