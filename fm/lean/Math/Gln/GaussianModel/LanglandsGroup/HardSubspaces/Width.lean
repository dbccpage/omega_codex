import Gln.GaussianModel.LanglandsGroup.HardSubspaces.Defs
import Gln.GaussianModel.LanglandsGroup.HardSubspaces.RandomSigns

namespace LanglandsGroupTheory.Hard
open GaussianFoundations GaussianFoundations.Galois Maass Equiv Finset MeasureTheory
open scoped BigOperators

variable {L L' : Lin} {α β : Type*} [Fintype α] [Fintype β] {R n : ℕ} {A B : Set α} {d : ℝ}

theorem integrable_cuts {w : Set α → ℝ} (z : w ∅ = 0) (u : w .univ = 0) (c : α → ℝ) : Integrable fun τ => w {a | τ < c a} := by
  obtain ⟨M, m⟩ := Finite.exists_le fun a => |c a|
  obtain ⟨K, k⟩ := Finite.exists_le fun A => ‖w A‖
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Set.Icc (-M) M)
    (Measure.integrableOn_of_bounded (by simp) ?_ (.of_forall fun _ => k _)) fun τ h => ?_
  · exact ((measurable_of_finite w).comp (measurable_set_iff.2 fun a => measurable_id.lt measurable_const)).aestronglyMeasurable
  · rcases not_and_or.1 h with h | h
    · convert u; exact Set.eq_univ_of_forall fun a => show τ < _ by linarith [abs_le.1 (m a)]
    · convert z; exact Set.eq_empty_of_forall_notMem fun a (l : τ < _) => by linarith [abs_le.1 (m a)]

theorem failure_le {Λ : Type*} [Lattice Λ] [OrderBot Λ] [RankLattice Λ] (U X A B : Λ) :
    rk U - rk (U ⊓ A) - rk (U ⊓ B) ≤ rk X - rk (X ⊓ A) - rk (X ⊓ B) + dist X U := by
  linarith [rk_le_rk_add_excess (X ⊓ A) (U ⊓ A), rk_le_rk_add_excess (X ⊓ B) (U ⊓ B), excess_inf_right_le X U A, excess_inf_right_le X U B, dist_eq_two_mul_excess X U]

section
variable [Ranked L] (Q : Partition L α) {X U : L.Sub Unit}

theorem summands_coe (s : Finset α) : summands Q s = s.sup Q := by unfold summands; congr; ext; simp

theorem summands_le_iff : summands Q A ≤ X ↔ ∀ a ∈ A, Q a ≤ X := by simp [summands]

@[simp] theorem summands_univ : summands Q .univ = ⊤ := by rw [← coe_univ, summands_coe, Q.sup_eq]

@[simp] theorem summands_empty : summands Q ∅ = ⊥ := by simp [summands]

theorem summands_mem {P : Class L} (h : Q.In P) : P (summands Q A) := P.finsetSup fun a _ => h a

theorem rk_summands : rk (summands Q A) = ∑ a, A.indicator (fun a => rk (Q a)) a := by
  rw [summands, Q.rk_sup, sum_filter]; rfl

theorem rk_summands_compl : rk (summands Q Aᶜ) = 1 - rk (summands Q A) := by simp [rk_summands, Set.indicator_compl, Q.sum_rk]

theorem disjoint_summands : Disjoint (summands Q A) (summands Q Aᶜ) := Q.disjoint_sup (by simp [disjoint_left])

theorem cutWidth_compl : cutWidth Q X Aᶜ = cutWidth Q X A := by simp [cutWidth, sub_right_comm]

theorem cutWidth_nonneg : 0 ≤ cutWidth Q X A := by
  have := rk_sup_add_inf (X ⊓ summands Q A) (X ⊓ summands Q Aᶜ)
  rw [((disjoint_summands Q).mono inf_le_right inf_le_right).eq_bot, rk_bot] at this
  unfold cutWidth; linarith [rk_mono (sup_le inf_le_left inf_le_left : X ⊓ summands Q A ⊔ X ⊓ summands Q Aᶜ ≤ X)]

theorem cutWidth_le : cutWidth Q X A ≤ rk (summands Q A) := by
  unfold cutWidth
  linarith [rk_sup_add_inf X (summands Q Aᶜ), rk_le_one (X ⊔ summands Q Aᶜ), rk_summands_compl Q (A := A), rk_nonneg (X ⊓ summands Q A)]

theorem integrable_cutWidth (X) (c : α → ℝ) : Integrable fun τ => cutWidth Q X {a | τ < c a} :=
  integrable_cuts (by simp [cutWidth, rk_bot]) (by simp [cutWidth, rk_bot]) c

theorem wd_le (h : ∀ A, cutWidth Q U A ≤ cutWidth Q X A + d) (c : α → ℝ) {t : ℝ} (p : 0 < t) :
    wd Q U c ≤ wd Q X c + (2 * t * d + (∑ a, c a ^ 2 * rk (Q a)) / t) := by
  let f (a b r : ℝ) := (Set.Ico a b).indicator fun _ => r
  have i a b r : Integrable (f a b r) := (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico
  have e a b r : ∫ τ, f a b r τ = max (b - a) 0 * r := by simp [f]
  have j a (_ : a ∈ univ) := (i t (c a) (rk (Q a))).fun_add (i (c a) (-t) (rk (Q a)))
  rw [← sub_le_iff_le_add', wd, wd, ← integral_sub (integrable_cutWidth ..) (integrable_cutWidth ..)]
  refine (integral_mono ((integrable_cutWidth ..).sub (integrable_cutWidth ..)) ((i (-t) t d).fun_add (integrable_finsetSum _ j)) fun τ => ?_).trans ?_
  · have z := cutWidth_nonneg Q (X := X) (A := {a | τ < c a})
    simp only [Pi.sub_apply, f, Set.indicator, Set.mem_Ico]
    rcases le_or_gt t τ with l | l
    · have := cutWidth_le Q (X := U) (A := {a | τ < c a})
      simp [rk_summands, Set.indicator] at this; simp [l, l.not_gt, show ¬τ < -t by linarith]; linarith
    rcases le_or_gt (-t) τ with k | k
    · simp [l, k, l.not_ge, k.not_gt]; linarith [h {a | τ < c a}]
    · have := cutWidth_le Q (X := U) (A := {a | τ < c a}ᶜ)
      simp [cutWidth_compl, rk_summands, Set.indicator] at this; simp [k, l.not_ge, k.not_ge]; linarith
  · rw [integral_add (i ..) (integrable_finsetSum _ j), integral_finsetSum _ j, e, sum_div]
    refine add_le_add (by rw [max_eq_left (by linarith)]; linarith) (sum_le_sum fun a _ => ?_)
    rw [integral_add (i ..) (i ..), e, e, ← add_mul, mul_div_right_comm]; gcongr; · simp
    rw [le_div_iff₀ p]; rcases max_cases (c a - t) 0 with h | h <;> rcases max_cases (-t - c a) 0 with k | k <;> rw [h.1, k.1] <;> nlinarith

variable (Q : Partition L (Perm (Fin R))) (y : Fin R → Fin n → Bool)

theorem charge_eq (y' π) : charge y y' π = (∑ i, dot (y' i) (y (π i))) / √(R * n) := rfl

theorem expect_sq_charge (π) : 𝔼 y', charge y y' π ^ 2 ≤ 1 := by
  simp only [charge_eq, div_pow, ← expect_div, expect_sq_sum_dot, Fintype.card_fin]
  rw [Real.sq_sqrt (by positivity)]; exact div_self_le_one _

theorem meanWidth_nonneg : 0 ≤ meanWidth Q y X := expect_nonneg fun _ _ => integral_nonneg fun _ => cutWidth_nonneg Q

theorem meanWidth_le (h : ∀ A, cutWidth Q U A ≤ cutWidth Q X A + d) : meanWidth Q y U ≤ meanWidth Q y X + 4 * √d := by
  have k {t : ℝ} (p : 0 < t) : meanWidth Q y U ≤ meanWidth Q y X + (2 * t * d + 1 / t) := by
    refine (expect_le_expect fun y' _ => wd_le Q h (charge y y') p).trans ?_
    simp only [expect_add_distrib, Fintype.expect_const, ← expect_div, expect_sum_comm, ← expect_mul, meanWidth]; gcongr
    exact (sum_le_sum fun π _ => mul_le_of_le_one_left (rk_nonneg _) (expect_sq_charge y π)).trans Q.sum_rk.le
  suffices (meanWidth Q y U - meanWidth Q y X) / 4 ≤ √d by linarith
  refine le_of_forall_gt_imp_ge_of_dense fun s l => ?_
  have p := d.sqrt_nonneg.trans_lt l
  have a := k (inv_pos.2 p)
  have b : s⁻¹ * d ≤ s := by rw [inv_mul_le_iff₀ p, ← sq]; exact (Real.lt_sq_of_sqrt_lt l).le
  rw [one_div, inv_inv] at a; linarith

end

theorem summands_map [Tensor L] (Q : Partition L α) (f : α → β) (B) : summands (Q.map f) B = summands Q (f ⁻¹' B) := by
  classical exact eq_of_forall_ge_iff fun X => by simp only [summands_le_iff, Partition.map_apply, Finset.sup_le_iff]; aesop

theorem wd_map [Tensor L] (Q : Partition L α) (f : α → β) (X c) : wd (Q.map f) X c = wd Q X (c ∘ f) := by simp only [wd, cutWidth, summands_map]; rfl

theorem meanWidth_mix [Tensor L] {Q : Partition L (Perm (Fin R))} (y : Fin R → Fin n → Bool) {P : Partition L β} {X : β → L.Sub Unit} (q : Q.In P.Off)
    (x : ∀ b, P.Off (X b)) : meanWidth Q y (P.mix X) = ∑ b, rk (P b) * meanWidth Q y (X b) := by
  have (A : Set _) : cutWidth Q (P.mix X) A = ∑ b, rk (P b) * cutWidth Q (X b) A := by
    simp only [cutWidth, P.rk_mix x, P.rk_mix_inf x (summands_mem Q q), mul_sub, sum_sub_distrib]
  simp only [meanWidth, wd, this, integral_finsetSum _ fun b _ => (integrable_cutWidth Q (X b) _).const_mul _, integral_const_mul, expect_sum_comm, mul_expect]

end LanglandsGroupTheory.Hard
