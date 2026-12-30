import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
namespace GaussianFoundations.Points.Construction.Maximum
open Filter Topology
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {h : H → ℝ}

variable (H) in
abbrev Bil := H →L[ℝ] H →L[ℝ] ℝ

def tr : Bil H →L[ℝ] ℝ where
  toFun B := ∑ i, B (stdOrthonormalBasis ℝ H i) (stdOrthonormalBasis ℝ H i)
  map_add' := by simp [Finset.sum_add_distrib]
  map_smul' := by simp [Finset.mul_sum]

theorem tr_eq {I : Type*} [Fintype I] (b : OrthonormalBasis I ℝ H) (B : Bil H) : tr B = ∑ i, B (b i) (b i) := by
  let c := stdOrthonormalBasis ℝ H
  have p (j) : B (c j) (c j) = ∑ i, ⟪b i, c j⟫ * B (b i) (c j) := by simpa using congrArg (B · (c j)) (b.sum_repr' (c j)).symm
  have q (i) : B (b i) (b i) = ∑ j, ⟪b i, c j⟫ * B (b i) (c j) := by simpa [real_inner_comm] using congrArg (B (b i)) (c.sum_repr' (b i)).symm
  change ∑ j, B (c j) (c j) = _
  simp only [p, q]; exact Finset.sum_comm

def Touch (h : H → ℝ) (B : Bil H) : Prop := ∃ (v : H) (ℓ : H →L[ℝ] ℝ), ∀ᶠ y in 𝓝 0, h v + ℓ y + B y y ≤ h (v + y)

theorem gaussian (d : H) {α : ℝ} (p : 0 < α) (far : 4 * Module.finrank ℝ H < α * ‖d‖ ^ 2) :
    ∃ (ℓ : H →L[ℝ] ℝ) (B : Bil H), 0 < tr B ∧ ∀ᶠ y in 𝓝 0, Real.exp (-α * ‖d‖ ^ 2) * (1 + ℓ y + B y y) ≤ Real.exp (-α * ‖d + y‖ ^ 2) := by
  let J : Bil H := innerSL ℝ
  have j (x y) : J x y = ⟪x, y⟫ := rfl
  refine ⟨(-2 * α) • J d, (α ^ 2 / 2) • (J d).smulRight (J d) + (-2 * α) • J, ?_, ?_⟩
  · have a : tr J = Module.finrank ℝ H := by simp [tr, j]
    have b : tr ((J d).smulRight (J d)) = ‖d‖ ^ 2 := by simp [tr, j, ← sq, OrthonormalBasis.sum_sq_inner_left]
    rw [map_add, map_smul, map_smul, a, b, smul_eq_mul, smul_eq_mul]; nlinarith
  have a : ∀ᶠ y : H in 𝓝 0, α * ‖y‖ ^ 2 < 4 := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp)
  have b : ∀ᶠ y : H in 𝓝 0, 2 * α * ⟪d, y⟫ + α * ‖y‖ ^ 2 < 2 := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp)
  filter_upwards [a, b] with y a b
  have k := Real.one_sub_div_pow_le_exp_neg (n := 2) (mod_cast b.le)
  rw [show -α * ‖d + y‖ ^ 2 = -α * ‖d‖ ^ 2 + -(2 * α * ⟪d, y⟫ + α * ‖y‖ ^ 2) by rw [norm_add_sq_real]; ring, Real.exp_add]
  gcongr
  refine le_trans ?_ k
  have : 0 ≤ α * ‖y‖ ^ 2 := by positivity
  simp [j]
  nlinarith [sq_nonneg (α * ⟪d, y⟫ + α * ‖y‖ ^ 2), mul_nonneg this (sub_pos.2 a).le]

theorem eq_zero (c : Continuous h) (p : ∀ x, 0 ≤ h x) (zero : h 0 = 0) (super : ∀ B, Touch h B → tr B ≤ 0) (x) : h x = 0 := by
  refine (p x).antisymm' (not_lt.1 fun pos => ?_)
  obtain ⟨a, pa, lt⟩ := exists_between pos
  obtain ⟨r, pr, near⟩ := Metric.eventually_nhds_iff.1 (c.continuousAt.eventually (lt_mem_nhds lt))
  obtain ⟨α, pα, far⟩ := exists_pos_lt_mul (pow_pos pr 2) (4 * Module.finrank ℝ H : ℝ)
  let b (v) := a * Real.exp (-α * ‖v - x‖ ^ 2)
  have pb : 0 < b 0 := by positivity
  have t : Tendsto b (cocompact H) (𝓝 0) := by
    simpa [b, dist_eq_norm] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (((tendsto_pow_atTop two_ne_zero).comp (tendsto_dist_right_cocompact_atTop x)).const_mul_atTop pα)).const_mul a
  obtain ⟨v, min⟩ := Continuous.exists_forall_le' (f := fun v => h v - b v) (by fun_prop) 0 ((t.eventually (gt_mem_nhds pb)).mono fun v k => by linarith [p v])
  have out : r ≤ ‖v - x‖ := not_lt.1 fun k => by
    have : b v ≤ a := mul_le_of_le_one_right pa.le (by simp; positivity)
    linarith [near ((dist_eq_norm v x).trans_lt k), min 0]
  obtain ⟨ℓ, B, pB, e⟩ := gaussian (v - x) pα (far.trans_le (by gcongr))
  refine (super (b v • B) ⟨v, b v • ℓ, e.mono fun y k => ?_⟩).not_gt (by rw [map_smul]; positivity)
  have := min (v + y)
  rw [sub_add_eq_add_sub] at k
  change h v + b v * ℓ y + b v * B y y ≤ _
  dsimp only [b] at *
  linarith [mul_le_mul_of_nonneg_left k pa.le]

theorem exists_max (c : Continuous h) (p : ∀ x, 0 ≤ h x) : ∃ A : Bil H, (∀ x, A x x ≤ h x) ∧ ∀ B : Bil H, (∀ x, B x x ≤ h x) → tr B ≤ tr A := by
  let K := {B : Bil H | (∀ x y, B x y = B y x) ∧ (∀ x, B x x ≤ h x) ∧ 0 ≤ tr B}
  have z : 0 ∈ K := by simp [K, p]
  have cl : IsClosed K := by
    simp only [K, Set.ofPred_and, Set.ofPred_forall]
    exact .inter (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop))
      (.inter (isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)) (isClosed_le (by fun_prop) tr.continuous))
  have bd : Bornology.IsBounded K := by
    let b := stdOrthonormalBasis ℝ H
    obtain ⟨M, m⟩ := (isCompact_closedBall (0 : H) 2).bddAbove_image c.continuousOn
    replace m (x) (k : ‖x‖ ≤ 2) : h x ≤ M := m ⟨x, by simpa, rfl⟩
    have pM := (p 0).trans (m 0 (by simp))
    obtain ⟨C, pC, hC⟩ := b.toBasis.exists_opNorm_le (F := ℝ)
    obtain ⟨D, pD, hD⟩ := b.toBasis.exists_opNorm_le (F := H →L[ℝ] ℝ)
    refine (isBounded_iff_forall_norm_le (E := Bil H)).2 ⟨D * (C * (Module.finrank ℝ H * M)), fun B ⟨s, le, t⟩ => hD (by positivity) fun i => hC (by positivity) fun j => ?_⟩
    have d (i) : M - B (b i) (b i) ≤ Module.finrank ℝ H * M := by
      have := Finset.single_le_sum (f := fun i => M - B (b i) (b i)) (fun i _ => sub_nonneg.2 ((le _).trans (m _ (by simp)))) (Finset.mem_univ i)
      simp only [Finset.sum_sub_distrib, ← tr_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this
      linarith
    have u := (le (b i + b j)).trans (m _ ((norm_add_le _ _).trans (by norm_num)))
    have v := (le (b i - b j)).trans (m _ ((norm_sub_le _ _).trans (by norm_num)))
    simp [abs_le] at u v ⊢
    constructor <;> linarith [d i, d j, s (b i) (b j)]
  have := FiniteDimensional.proper_real (Bil H)
  obtain ⟨A, a, max⟩ := (Metric.isCompact_of_isClosed_isBounded cl bd).exists_isMaxOn ⟨0, z⟩ (tr (H := H)).continuous.continuousOn
  refine ⟨A, a.2.1, fun B le => (le_total (tr B) 0).elim (·.trans a.2.2) fun t => ?_⟩
  have e : tr ((2⁻¹ : ℝ) • (B + B.flip)) = tr B := by rw [map_smul, map_add, show tr B.flip = tr B from rfl, smul_eq_mul]; ring
  exact e.ge.trans (max ⟨fun x y => by simp; ring, fun x => by simp; linarith [le x], t.trans e.ge⟩)

theorem quadratic (c : Continuous h) (p : ∀ x, 0 ≤ h x) (zero : h 0 = 0) (k : ∀ B, Touch h B → ∃ A : Bil H, tr A = tr B ∧ ∀ x, A x x ≤ h x) :
    ∃ A : Bil H, ∀ x, h x = A x x := by
  obtain ⟨A, le, max⟩ := exists_max c p
  refine ⟨A, fun x => sub_eq_zero.1 (eq_zero (h := fun x => h x - A x x) (by fun_prop) (by simpa) (by simpa) (fun B ⟨v, ℓ, e⟩ => ?_) x)⟩
  obtain ⟨D, t, d⟩ := k (B + A) ⟨v, ℓ + A v + A.flip v, e.mono fun y k => by simp at k ⊢; linarith⟩
  simpa [t] using max D d

end GaussianFoundations.Points.Construction.Maximum
