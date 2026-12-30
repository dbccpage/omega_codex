import Gln.GaussianModel.Foundations.Moduli.PrimeMultiplicityOne.Module
import Gln.GaussianModel.Foundations.Moduli.Regular.Tame
import Gln.GaussianModel.Foundations.Moduli.Regular.Limit

namespace GaussianFoundations.Moduli.Once
open Lin.Sub Filter Topology Galois Sheaf Places MeasureTheory Set GaussianFoundations.Flow SmoothCurve
variable {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) {v : L.Place} {J : L.Place → ℝ} {φ ψ : line → ℝ} {a b r Λ t : ℝ}

theorem exists_bump (p : 0 < r) : ∃ β, c.Tame β ∧ ∫ ξ, β ξ = 1 ∧ tsupport β ⊆ Icc (-r) r := by
  obtain ⟨A, h, s, m⟩ := c.square.energy.exists_mass_one (U := line.pos ⁻¹' Icc (-r) r)
    (line.continuous_pos.continuousAt.preimage_mem_nhds (Icc_mem_nhds (by simpa) (by simpa)))
  exact ⟨fun ξ => A (line.real ξ), c.tame_iff.2 h, (integral_onLine A).symm.trans m,
    closure_minimal (fun ξ z => s (subset_tsupport A z)) isClosed_Icc⟩

theorem exists_plateau (n : 0 ≤ a) (l : a < b) (p : 0 < r) (s t : ℝ) :
    ∃ β, c.Tame β ∧ (∀ ξ, β ξ ≤ b) ∧ (∀ ξ ∈ Icc s t, a ≤ β ξ) ∧ β.support ⊆ Ioo (s - r) (t + r) := by
  obtain ⟨f, one, zero, k, m⟩ := exists_continuous_one_zero_of_isCompact (isCompact_Icc (a := s) (b := t))
    (isOpen_Ioo (a := s - r) (b := t + r)).isClosed_compl (disjoint_compl_right.mono_left (Icc_subset_Ioo (by simpa) (by simpa)))
  have n' := n.trans l.le
  obtain ⟨β, h, le, ge⟩ := c.exists_tame_le (χ := fun ξ => b * f ξ) (fun ξ => mul_nonneg n' (m ξ).1) (by fun_prop) k.mul_left (sub_pos.2 l)
  refine ⟨β, h, fun ξ => (le ξ).trans (mul_le_of_le_one_right n' (m ξ).2), fun ξ i => ?_, fun ξ z => by_contra fun i => z ?_⟩
  · have := ge ξ; simp only [one i, Pi.one_apply] at this; linarith
  · exact le_antisymm (by simpa [zero i] using le ξ) (h.nonneg ξ)

variable {c} {Ω : Lin} [Tensor Ω] {j : SitedFieldEmbedding (Fib v) Ω} {y : c.Valued Ω}

theorem not_le_of_inf {k : ℕ} (p : IsProfile φ) (q : IsProfile ψ) (d : ∀ z, φ z ≠ 0 → ψ z = 0) (m : 0 < ∫ z, ψ z) (l : ∫ z, φ z < k)
    (e : y (c.K k φ ⊓ c.K k ψ) = y (c.K k φ) ⊓ y (c.K k ψ)) : ¬y (c.K k φ) ≤ y (c.K k ψ) := fun h => by
  have s : φ ⊔ ψ = φ + ψ := funext fun z => by by_cases h : φ z = 0 <;> simp [h, d z, p.1 z, q.1 z]
  have r := congrArg rk e
  rw [inf_eq_left.2 h, ← c.K_sup p q, s, y.rk_eq (c.alg_K _ _), y.rk_eq (c.alg_K _ _), c.rk_K p, c.rk_K (p.add q), integral_add' p.2 q.2] at r
  grind

namespace IsEigenvalue
variable (h : IsEigenvalue c v J φ j y)
include h

theorem isRegular : c.IsRegular y := isRegular_iff.2 fun ι _ k C t ψ p => by
  have a := c.alg_of_const t.1; have b ψ : c.Alg ((c.K k ψ).left ι) := Class.left _ (c.alg_K _ _)
  refine (y.exc_point_le₂ a (b ψ)).antisymm (le_of_forall_pos_le_add fun ε pos => ?_)
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt pos (2 * Nat.card ι)
  obtain ⟨χ, tame, near⟩ := c.exists_tame_near p pos
  have q : IsProfile χ := ⟨tame.nonneg, tame.integrable, tame.compact⟩
  have d : dist ((c.K k ψ).left ι) ((c.K k χ).left ι) ≤ Nat.card ι * δ := by grw [dist_left, c.dist_K_le p q, near]
  have e : exc (y C) (y ((c.K k χ).left ι)) = exc C ((c.K k χ).left ι) := by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← h.inf a (c.finiteHeight_of_const t.1) (b χ) (Bdl.left (c.finiteHeight_K_of_fin tame.fin k)), y.rk_eq a, y.rk_eq (Class.inf _ a (b χ))]
    exact .of_forall fun v _ => (val_sup_iff v).2 (eq_of_le_of_rk_le (Lax.inf_le ..) (by simpa using (t.2 v χ q).le))
  linarith [excess_triangle₄ C ((c.K k χ).left ι) ((c.K k ψ).left ι), excess_triangle₄ (y C) (y ((c.K k ψ).left ι)) (y ((c.K k χ).left ι)), y.exc_point_le₂ (b ψ) (b χ),
    dist_eq_excess_add_excess ((c.K k ψ).left ι) ((c.K k χ).left ι), dist_nonneg.trans d]

theorem free (A : c.IsAtom Λ t J) : c.Free (Λ - 2) y := fun u ⟨p, l⟩ m => by
  obtain ⟨τ, m, lo, hi⟩ : ∃ τ, line.real τ ∈ c.periods y ∧ 1 ≤ τ ∧ τ < 1 + u :=
    ⟨⌈1 / u⌉₊ * u, line.real_nat_mul .. ▸ pow_mem m _, (div_le_iff₀ p).1 (Nat.le_ceil _),
      (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity)) p).trans_eq (by field_simp)⟩
  obtain ⟨β, b, one, s⟩ := exists_bump c (r := 1 / 4) (by simp)
  have b' := b.shift τ
  have s' : tsupport (fun ξ => β (ξ - τ)) ⊆ Icc (τ - 1 / 4) (τ + 1 / 4) :=
    closure_minimal (fun ξ z => by have := s (subset_tsupport β z); grind) isClosed_Icc
  have one' := (integral_sub_right_eq_self β τ).trans one
  refine not_le_of_inf (k := 3) b.profile b'.profile (fun z n => by_contra fun n' => ?_) (one_pos.trans_eq (mass_onLine.trans one').symm)
    ((mass_onLine.trans one).trans_lt (by simp)) (h.inf (c.alg_K _ _) (b.bdl 3) (c.alg_K _ _) (b'.bdl 3) ?_) ?_
  · linarith [(s (subset_tsupport β n)).2, (s (subset_tsupport β n')).1]
  · refine (A.apart (k := 3) b b' (fun ξ i ξ' i' => ?_) (by rw [one, one']; norm_num)).mono fun v e z => le_antisymm (le_top.trans (e z).ge) (Lax.sup_le ..)
    have := s i; have := s' i'; grind
  · rw [onLine_shift, c.K_shift b.profile, m _ (c.alg_K _ _)]

theorem period [Regularity c] (A : c.IsAtom Λ t J) : line.real t ∈ c.periods y := by
  by_contra n
  obtain ⟨r, p, far⟩ := Metric.isOpen_iff.1 ((c.isClosed_periods y).preimage line.continuous_real).isOpen_compl t n
  obtain ⟨β, b, one, s⟩ := exists_bump c (r := r / 4) (by simpa)
  obtain ⟨a, big⟩ := (isCompact_Icc (a := -(r / 4)) (b := r / 4)).bddAbove_image (f := fun ξ => β ξ + Real.exp (t - ξ))
    (b.continuous.add (by fun_prop)).continuousOn
  obtain ⟨β', b', -, ge, s'⟩ := exists_plateau c (a := |a| + 1) (r := r / 4) (by positivity) (lt_add_one _) (by simpa) (-(r / 4) - t) (r / 4 - t)
  obtain ⟨k, cross, l⟩ := ((A.crossing b b' fun ξ i => by
    linarith [big ⟨ξ, s i, rfl⟩, ge (ξ - t) (by have := s i; grind), le_abs_self a]).and
      (tendsto_natCast_atTop_atTop.eventually_gt_atTop (∫ z, onLine β' z))).exists
  have apart z z' (n : onLine β' z ≠ 0) (n' : onLine β z' ≠ 0) : z⁻¹ * z' ∉ c.periods y := @far (line.pos (z⁻¹ * z')) (by
    have := s (subset_tsupport β n'); have := s' n
    rw [Real.ball_eq_Ioo, line.pos_mul, line.pos_inv]; grind)
  refine not_le_of_inf b'.profile b.profile (fun z n => by_contra fun n' => apart z z n n' (by simp)) (one_pos.trans_eq (mass_onLine.trans one).symm) l ?_
    (h.le (c.alg_K _ _) (b'.bdl k) (c.alg_K _ _) (b.bdl k) cross)
  rw [← c.K_sup b'.profile b.profile]
  exact h.isRegular.map_K_sup b'.profile b.profile (fun z z' l l' => apart z z' ((b.profile.1 z).trans_lt l).ne' ((b'.profile.1 z').trans_lt l').ne') k

end IsEigenvalue
end GaussianFoundations.Moduli.Once
