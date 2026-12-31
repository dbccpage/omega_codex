import Gln.Reciprocity.FontaineMazur.Traces.Poles.ShiftRemoval
import Gln.Reciprocity.FontaineMazur.Traces.Barycentre
import Gln.Reciprocity.FontaineMazur.Traces.PrimesInIntervals
import Gln.Reciprocity.FontaineMazur.Traces.Readings.Sample

noncomputable section

open Finset Real PadicInt CatZeroCone EuclideanCone
open scoped RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Traces.Poles

variable {R : Rep} {n : ℕ} {γ : ℝ} (M : R.Level (R.level n) γ) (S : Digits R.ℓ n)

def IsTranslatedTopReading (x : M.Point (R.Sample n)) : Prop :=
  ∀ g, ∃ c : R.Index → R.Copy, (IsUniform fun v j => S.top (R.read n (c j) g v)) ∧
    M.relabel (R.right n g) x = M.info fun v j => S.top (R.read n (c j) g v)

theorem read_one (c : R.Copy) : R.read n c 1 ((R.r : ZMod (R.ℓ ^ n))⁻¹ • R.vec n c 1) = 1 := by simp

namespace IsTranslatedTopReading

variable {M S} {x : M.Point (R.Sample n)} (hx : IsTranslatedTopReading M S x) {b ν : ℝ}
include hx

theorem isMark : M.IsMark x := by
  obtain ⟨c, uniform, eq⟩ := hx 1
  rw [map_one, M.relabel_one] at eq
  exact eq ▸ M.isMark_info uniform

theorem norm_le : ‖x‖ ≤ Nat.card R.Index * √S.logCardTops := by
  obtain ⟨c, uniform, eq⟩ := hx 1
  have count := logRange_le_log_ncard (Z := fun v j => (S.split (R.read n (c j) 1 v)).2) Set.finite_univ
    fun _ => trivial
  rw [Set.ncard_univ, Nat.card_fun, Nat.cast_pow, log_pow, S.log_card_highDigitSet] at count
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← M.norm_relabel (R.right n 1), eq, M.norm_info_sq uniform, mul_pow, sq_sqrt S.logCardTops_nonneg]
  refine ((logRange_mono fun v v' e => funext fun j => congrArg Subtype.val (congrFun e j)).trans count).trans ?_
  exact mul_le_mul_of_nonneg_right (mod_cast Nat.le_self_pow two_ne_zero _) S.logCardTops_nonneg

theorem inner_nonpos (hb : 0 < b) (hν : 0 < ν) {A α : Type} [Finite A] [Nonempty A]
    {U : R.Sample n × A → α} (hU : IsIndependent Prod.fst U) :
    ⟪M.sum (M.eta (fun p v => R.right n (M.φ p v)) x 1 b ν) 0, M.info U⟫ ≤ 0 := by
  obtain ⟨W, frame⟩ := hU.pair.exists_isFrame
  have test := (M.isBarycentre_eta (fun p v => R.right n (M.φ p v)) x 1 hb hν).sum_zero.test (M.height_info W)
  replace test := (M.integral_nonneg fun p _ v => by
    obtain ⟨c, -, eq⟩ := hx (M.φ p v)
    rw [eq, ← M.info_comp_fst]
    exact M.inner_info_nonneg ..).trans test
  generalize M.eta _ x 1 b ν = h at test ⊢
  have h₁ := inner_add_inner_le (M.sum h 0) (M.info Prod.fst) (M.info U)
  have h₂ := inner_add_inner_le (M.sum h 0) (M.info fun a => (a.1, U a)) (M.info W)
  rw [M.info_coneAdd_info_of_isFrame frame, M.info_pair hU, M.inner_whole, M.mass_sum, M.mass_zero] at h₂
  have mass : ⟪M.sum h (0 : M.Point A), M.info Prod.fst⟫ = M.mass h := by simp [M.info_fst, M.inner_sum]
  linarith [EuclideanCone.inner_comm (M.info W) (M.sum h 0)]

theorem exists_unseen (deep : R.copyLevel ≤ n) {Λ θ : ℝ} (hΛ : γ ≤ Λ) (hb : 0 < b) (hν : Λ ^ R.C₀ ≤ ν)
    (hθ : 0 < θ) {ι Seed : Type} [DecidableEq ι] [Finite ι] [Finite Seed] [Nonempty Seed] (i : ι)
    (c : R.Copy) {p : ℕ} (hp : R.Good p) {u : Seed → ZMod (R.ℓ ^ n)} {K : Set (ZMod (R.ℓ ^ n))}
    (zero : 0 ∈ K) {s : Finset ℕ}
    (unseen : ∀ q, R.Good q → q ≤ 3 * (p * ν) → q ∉ s → ∀ a, toZModPow n (R.trace q 1) * u a ∈ K) :
    ∃ τ : M.Place p → Seed → Equiv.Perm (R.Sample n),
      (∀ v a y, S.top (R.read n c 1 (τ v a y)) =
        S.top (R.read n c 1 y) + S.top (toZModPow n (R.trace p 1) * u a)) ∧
      -(8 * (Nat.card R.Index + 1) * S.carry K + (weight s + Λ⁻¹) * (√(log (Nat.card Seed)) * ‖x‖) +
          θ * log (Nat.card Seed) / 2) ≤
        𝔼 v, (M.atDepth v (θ * (b * ν / (γ + log Λ) ^ R.C₀))).pair
          (M.sum (M.eta (fun p v => R.right n (M.φ p v)) x 1 b ν) 0) (M.noise (kept i (τ v))) := by
  have hγ := M.two_le
  have one_le : 1 ≤ Λ := by linarith
  have hlog := log_nonneg one_le
  have one_le' : 1 ≤ ν := (one_le_pow₀ one_le).trans hν
  have pos : 0 < p * ν := by positivity [hp.1.pos]
  have hK := S.carry_nonneg K
  choose τ top shape using fun (v : M.Place p) a =>
    exists_shift S zero (R.read n c 1) (read_one c) (u a • R.vec n c (M.φ p v))
  refine ⟨τ, fun v a y => by simp [top, R.trMod_of_isConj n (M.isConj hp v), mul_comm], ?_⟩
  have fibre := (M.hasFibres _ (R.level_le_ker_right deep) hx.isMark).of_large hΛ
    (inv_le_one_of_one_le₀ one_le) le_rfl hb hν p hp.1 hp.2 1 le_rfl
  have far := M.isBarycentre_eta (fun p v => R.right n (M.φ p v)) x 1 hb pos
  have hδ : 0 < b * ν / (γ + log Λ) ^ R.C₀ := by positivity
  simp only [pow_one] at fibre
  generalize M.eta _ x 1 b (p * ν) = η, M.eta _ x 1 b ν = h, b * ν / _ = δ at fibre far hδ ⊢
  have norm (v) : ‖M.noise (kept i (τ v))‖ = √(log (Nat.card Seed)) := by
    rw [← norm_noise_kept_sq M.toModel i (τ v), sqrt_sq (EuclideanCone.norm_nonneg _)]
  have test (v : M.Place p) : weight (window 1 (p * ν)) * -(2 * (Nat.card R.Index + 1) * S.carry K) ≤
      ⟪M.noise (kept i (τ v)), M.sum (M.relabel (R.right n (M.φ p v)⁻¹) η) 0⟫ +
        weight s * (√(log (Nat.card Seed)) * ‖x‖) := by
    refine le_trans ?_ (add_le_add ((far.relabel _).sum_zero.test (M.noise_heightLE_infoSubWhole _)) le_rfl)
    rw [← M.integral_const]
    refine M.integral_le_add s (mul_nonneg (sqrt_nonneg _) (EuclideanCone.norm_nonneg _))
      (fun q hq out => expect_le_expect fun v' _ => ?_) fun q _ _ => ?_
    · obtain ⟨prime, ge, lt⟩ := mem_window.1 hq
      have good : R.Good q :=
        ⟨prime, hp.2.trans (Nat.cast_le.1 ((le_mul_of_one_le_right p.cast_nonneg one_le').trans ge))⟩
      obtain ⟨c', uniform, eq⟩ := hx ((M.φ p v)⁻¹ * M.φ q v')
      rw [← M.relabel_mul, ← map_mul, eq]
      refine le_inner_noise_kept M.toModel S _ uniform (fun j a => ?_) (shape v) i
      rw [map_smul, R.read_vec, mul_inv_cancel_left, R.trMod_of_isConj n (M.isConj good v'), smul_eq_mul,
        mul_comm]
      split_ifs
      · exact unseen q good (by nlinarith [exp_one_lt_d9]) out a
      · rwa [zero_mul]
    · rw [Fintype.expect_const]
      refine (neg_nonpos.2 (by positivity)).trans (neg_le_iff_add_nonneg.1 (le_expect univ_nonempty fun v' _ => ?_))
      rw [← Points.innerPairing_pair]
      exact le_of_eq_of_le (by simp [norm]) (Points.Pairing.neg_le_pair ..)
  have each (v : M.Place p) : -(8 * (Nat.card R.Index + 1) * S.carry K +
      weight s * (√(log (Nat.card Seed)) * ‖x‖) + θ * log (Nat.card Seed) / 2) ≤
      (M.atDepth v (θ * δ)).pair (M.sum h 0) (M.noise (kept i (τ v))) +
        √(log (Nat.card Seed)) * (M.atDepth v δ).dis η (M.relabel (R.right n (M.φ p v)) h) := by
    have swap := M.swap v hθ (mul_pos hθ hδ) le_rfl (M.noise (kept i (τ v))) (M.sum h 0)
    have move := le_of_abs_le ((M.atDepth v δ).abs_pair_sub_le_norm_mul_pairingDist (M.noise (kept i (τ v)))
      (M.sum (M.relabel (R.right n (M.φ p v)⁻¹) η) 0) (M.sum h 0))
    rw [Points.Pairing.dis_sum_sum_left, ← Points.Pairing.dis_relabel_relabel _ (R.right n (M.φ p v)), ← M.relabel_mul,
      ← map_mul, mul_inv_cancel, map_one, M.relabel_one, norm] at move
    rw [norm_noise_kept_sq] at swap
    have := (test v).trans (add_le_add ((M.atDepth v δ).inner_le_pair ..) le_rfl)
    linarith [mul_le_mul_of_nonneg_right (Window.weight_le_four le_rfl pos)
      (show 0 ≤ (Nat.card R.Index + 1) * S.carry K by positivity)]
  have mean := le_expect univ_nonempty fun v _ => each v
  grw [expect_add_distrib, ← mul_expect, fibre, div_eq_mul_inv _ Λ] at mean
  linarith

end IsTranslatedTopReading

end FontaineMazurTheory.Traces.Poles
