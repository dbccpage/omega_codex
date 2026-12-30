import Gln.GaussianModel.SteinbergForms.Leaf.Period.Tube

noncomputable section
namespace SteinbergForms.Leaf.Shtuka
open SteinbergRankThree.Datum (ℓ)
open Matrix Finset
open scoped MatrixGroups NNReal

variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {n j : ℕ} [NeZero n] {z : Shtuka K n} {r : ℝ≥0}

theorem near_linear {A ι : Type} [CommRing A] [Algebra ℚ_[ℓ] A] [Fintype ι] (v : Valuation A ℝ≥0) (φ : A → ℂ_[ℓ]) (lo : pw 1 ≤ r) (hi : r ≤ 1)
    (int : ∀ a : ℚ_[ℓ], ‖a‖₊ ≤ pw 1 → v (algebraMap _ _ a) ≤ r) (le : ∀ x, v x ≤ 1 → ‖φ x‖₊ ≤ v x) (add : ∀ x y, v x ≤ 1 → v y ≤ 1 → ‖φ (x + y) - (φ x + φ y)‖₊ ≤ r)
    {b : ι → ℚ_[ℓ]} {x : ι → A} (h : ∀ i, ‖b i‖ ≤ 1) (k : ∀ i, v (x i) ≤ 1) : v (∑ i, b i • x i) ≤ 1 ∧ ‖φ (∑ i, b i • x i) - ∑ i, b i • φ (x i)‖₊ ≤ r := by
  let M : AddSubmonoid (A × ℂ_[ℓ]) := ⟨⟨{p | v p.1 ≤ 1 ∧ ‖φ p.1 - p.2‖₊ ≤ r}, fun a b => ⟨v.map_add_le a.1 b.1, by
    convert nn_add_le (add _ _ a.1 b.1) (nn_add_le a.2 b.2) using 2; simp only [Prod.fst_add, Prod.snd_add]; ring⟩⟩, by simp, by simpa using (le 0 (by simp)).trans (by simp)⟩
  suffices ∀ i, b i • (x i, φ (x i)) ∈ M by simpa [M, Prod.fst_sum, Prod.snd_sum] using M.sum_mem (t := univ) fun i _ => this i
  intro i
  obtain ⟨N, -, m⟩ := PadicInt.exists_mem_range ⟨b i, h i⟩
  have small : ‖b i - N‖₊ ≤ pw 1 := by
    simpa [pw, ← NNReal.coe_le_coe] using (Padic.norm_le_pow_iff_norm_lt_pow_add_one (b i - (N : ℚ_[ℓ])) (-1)).2 (by simpa using! PadicInt.mem_nonunits.1 m)
  have l : v ((b i - N : ℚ_[ℓ]) • x i) ≤ r := by rw [Algebra.smul_def, map_mul]; exact mul_le_of_le_of_le_one (int _ small) (k i)
  rw [← sub_add_cancel (b i) N, add_smul, Nat.cast_smul_eq_nsmul]
  exact add_mem (show _ ∈ M from ⟨l.trans hi, nn_sub_le ((le _ (l.trans hi)).trans l) ((nnnorm_smul ..).trans_le (mul_le_of_le_of_le_one (small.trans lo) ((le _ (k i)).trans (k i))))⟩)
    (nsmul_mem (show _ ∈ M from ⟨k i, by simp⟩) _)

theorem IsDual.le_iff {Q} (h : z.IsDual Q) (j) (l : z.base.blur ≤ r) : ‖z.incidence j‖₊ ≤ r ↔ ‖∑ i, toC (z.period i) ^ ℓ ^ j * z.base.sharp (Q i)‖₊ ≤ r := by
  choose π P using fun i => untilt_surjective (toC (z.period i))
  have c₁ := onCircle_leg Roots.unity_ne; have c₂ := onCircle_leg h.ne
  have p (i) : ‖π i ^ ℓ ^ j‖₊ ≤ 1 := (nnnorm_pow ..).trans_le (pow_le_one' (tilt_le P i) _)
  have q (i) := Leads.lead h.ne (h.le i)
  rw [incidence_le_iff h P j l, c₂.le_iff (c₂.sum fun i => c₂.mul (.teich (p i)) (q i)) (le_trans (by simp [Roots.blur]) l),
    ← c₁.le_iff (c₁.sum fun i => c₁.mul (.teich (p i)) (.teich (q i).1)) (le_trans (by simp [Roots.blur]) l), Roots.leg_unity_eq]
  simp only [map_sum, map_mul, theta_teich, ← P, ← map_pow untilt, Roots.sharp]

variable {b : SL(n, ℚ_[ℓ])} (h : ∀ i j, ‖b.1 i j‖ ≤ 1) (h' : ∀ i j, ‖b⁻¹.1 i j‖ ≤ 1)
include h h'

theorem incidence_le_translate (o : Roots.log z.base ≠ 0) (ne : z.log ≠ 0) : ‖z.incidence j‖₊ ≤ max ‖(z.translate b.1).incidence j‖₊ z.base.blur := by
  have e : (z.translate b.1).base = z.base := by simp [base_translate]
  obtain ⟨Q, k⟩ := exists_isDual (z := z.translate b.1) (e.symm ▸ o)
  have top := (k.le_iff j (e.symm ▸ le_max_right _ z.base.blur)).1 (le_max_left ..)
  have base := k.ne
  obtain ⟨-, kills, le, i, unit⟩ := k
  rw [e] at top base kills le unit
  have lo : pw 1 ≤ z.base.blur := negPower_anti (min_le_left ..)
  have hi := (Roots.blur_lt_one base).le
  have sharp (k) := near_linear z.base.leg z.base.sharp lo hi (fun a l => by
    grw [Roots.leg_algebraMap base, NNReal.rpow_le_rpow l (Roots.size_pos base).le]; simpa [pw] using! negPower_anti (min_le_right 1 z.base.size)) (by simp)
      (fun x y a b => (z.base.sharp_add x y).trans (mul_le_of_le_one_right' (max_le a b))) (h k) le
  have dual : z.IsDual fun k => ∑ i, b.1 k i • Q i := ⟨o, fun i => by
    convert kills i using 2
    simp only [mat_translate, mul_apply, sum_mul, mul_sum, Algebra.smul_def, mul_assoc]; exact sum_comm, (sharp · |>.1), by
    by_contra! no
    refine (z.base.leg.map_sum_lt (s := univ) (f := fun k => b⁻¹.1 i k • ∑ i, b.1 k i • Q i) one_ne_zero fun k _ => ?_).ne (.trans (congrArg _ ?_) unit)
    · rw [Algebra.smul_def, map_mul, Roots.leg_algebraMap base]
      exact (mul_le_of_le_one_left' (NNReal.rpow_le_one (h' i k) (Roots.size_pos base).le)).trans_lt ((sharp k).1.lt_of_ne (no k))
    simp only [smul_sum, smul_smul]; rw [sum_comm]; simp only [← sum_smul, ← mul_apply, ← SpecialLinearGroup.coe_mul, inv_mul_cancel]; simp [adjugate_mul, one_apply]⟩
  have one (k) : ‖toC (z.period k)‖₊ ≤ 1 := NNReal.coe_le_one.1 (by simpa using (norm_le_pi_norm z.period k).trans z.period_spec.1.le)
  have frob (i) := near_linear NormedField.valuation (· ^ ℓ ^ j) lo hi (fun a l => by simpa using l.trans lo)
    (fun x l => (nnnorm_pow ..).trans_le (pow_le_of_le_one zero_le l (NeZero.ne _)))
      (fun x y a b => by
        obtain ⟨c, e⟩ := exists_add_pow_prime_pow_eq (R := (NormedField.valuation (K := ℂ_[ℓ])).integer) ell_prime ⟨x, a⟩ ⟨y, b⟩ j
        rw [show (x + y) ^ ℓ ^ j = x ^ ℓ ^ j + y ^ ℓ ^ j + ℓ * x * y * c from congr(($e).1), add_sub_cancel_left, nnnorm_mul, nnnorm_mul, nnnorm_mul]
        exact mul_le_of_le_of_le_one (mul_le_of_le_of_le_one (mul_le_of_le_of_le_one (le_trans (by
          rw [← map_natCast (algebraMap ℚ_[ℓ] _), nnnorm_algebraMap']; simp [pw, ← NNReal.coe_le_coe]) lo) a) b) c.2) (h · i) one
  obtain ⟨u, small, eq⟩ : ∃ u : ℂ_[ℓ], ‖u‖₊ ≤ 1 ∧ ∀ i, ∑ k, b.1 k i • toC (z.period k) = u * toC ((z.translate b.1).period i) := by
    obtain ⟨⟨-, -, α, a⟩, -, ⟨t, unit⟩, β, c⟩ := And.intro z.period_spec (z.translate b.1).period_spec
    obtain ⟨s, ne⟩ : ∃ s, α s ≠ 0 := by contrapose! ne; ext; simp [a, ne]
    have eq (i) : ∑ k, b.1 k i • toC (z.period k) = toC (β s / α s) * toC ((z.translate b.1).period i) := by
      rw [← map_mul, div_mul_eq_mul_div, ← c, log_translate]; simp [a, ← mul_smul_comm, ← mul_sum, ne, -Algebra.mul_smul_comm]
    exact ⟨_, by simpa only [eq, unit, map_one, mul_one] using! (frob t).1, eq⟩
  rw [dual.le_iff j (le_max_right ..), nn_le_iff (b := ∑ k, toC (z.period k) ^ ℓ ^ j * ∑ i, b.1 k i • z.base.sharp (Q i)),
    show ∑ k, toC (z.period k) ^ ℓ ^ j * ∑ i, b.1 k i • z.base.sharp (Q i) = ∑ i, (∑ k, b.1 k i • toC (z.period k) ^ ℓ ^ j) * z.base.sharp (Q i) by
      simp only [mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]; exact sum_comm, nn_le_iff (b := ∑ i, (∑ k, b.1 k i • toC (z.period k)) ^ ℓ ^ j * z.base.sharp (Q i))]
  · simp only [eq, mul_pow, mul_assoc, ← mul_sum, nnnorm_mul, nnnorm_pow]; exact mul_le_of_le_one_of_le (pow_le_one' small _) top
  all_goals rw [← sum_sub_distrib]; refine le_max_of_le_right (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i _ => ?_)
  · rw [← sub_mul, nnnorm_mul, ← nnnorm_neg, neg_sub]; exact mul_le_of_le_of_le_one (frob i).2 (by simpa using le i)
  rw [← mul_sub, nnnorm_mul, nnnorm_pow]; exact mul_le_of_le_one_of_le (pow_le_one' (one i) _) (sharp i).2

theorem incidence_translate (m : z ∈ tube K n j) (ne : z.log ≠ 0) : ‖(z.translate b.1).incidence j‖₊ = ‖z.incidence j‖₊ := by
  have e : (z.translate b.1).base = z.base := by simp [base_translate]
  have one : (1 : ℝ) < ℓ := Nat.one_lt_cast.2 ell_prime.one_lt
  have pos := Roots.size_pos (exists_isDual m.1).choose_spec.ne
  have lt : z.base.blur < ‖z.incidence j‖₊ := (pw_strictAnti (lt_min (inv_lt_one_of_one_lt₀ one) (by
    rw [← Real.rpow_neg_one, ← Real.lt_logb_iff_rpow_lt one pos]; linarith [(abs_le.1 m.2.1).1, j.cast_nonneg (α := ℝ)]))).trans_le m.2.2
  have back : (z.translate b.1).translate b⁻¹.1 = z := by rw [← translate_mul]; simp [mul_adjugate]
  have a := incidence_le_translate (z := z.translate b.1) (j := j) h' ((inv_inv b).symm ▸ h) (e.symm ▸ m.1) fun k => ne (by rw [← back]; ext; simp only [log_translate (z := z.translate _), k]; simp)
  rw [back, e, max_eq_left lt.le] at a
  exact a.antisymm ((le_max_iff.1 (incidence_le_translate h h' m.1 ne)).resolve_right lt.not_ge)

end SteinbergForms.Leaf.Shtuka
