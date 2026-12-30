import Gln.GaussianModel.TensorProducts.Cycles.ThetaSums.CosetSum
import Gln.GaussianModel.TensorProducts.Cycles.ThetaSums.Defs

noncomputable section
namespace GaussianTensorProducts.Cycle.Sample
open Grand Grand.𝔸 Grand.Limit Finset MeasureTheory
open Matrix hiding vec
open Test (transform cell)
open scoped SchwartzMap FourierTransform RealInnerProductSpace ContDiff

variable {n M : ℕ} {y μ : ℝ} {c : Mat n} {j : Fin n}

def unit {K : Type} [Field K] [DecidableEq K] (A : Matrix (Fin n) (Fin n) K) : GL (Fin n) K := if h : A.det = 0 then 1 else .mkOfDetNeZero A h

theorem val_unit {K : Type} [Field K] [DecidableEq K] {A : Matrix (Fin n) (Fin n) K} (h : A.det ≠ 0) : (unit A).1 = A := by simp [unit, h]

theorem det_ne_of_injective {A : Mat n} (h : Function.Injective A.mulVec) : A.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 h)).ne_zero

theorem norm_ofLp_le (u : Euc (Fin n)) : ‖u.ofLp‖ ≤ ‖u‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (PiLp.norm_apply_le u)

theorem norm_le_ofLp (u : Euc (Fin n)) : ‖u‖ ≤ (n + 1) * ‖u.ofLp‖ := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  grw [sum_le_sum (g := fun _ => ‖u.ofLp‖ ^ 2) fun k _ => by grw [norm_le_pi_norm u.ofLp]]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]; gcongr; nlinarith

theorem inner_eq_dot (u v : Euc (Fin n)) : ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := dotProduct_comm v.ofLp u.ofLp

theorem abs_le_of_bump {x} (h : bump x ≠ 0) : |x| ≤ 1 / 2 := le_of_not_ge (mt bump_zero h)

variable (n) in
def box : 𝓢(Euc (Fin n), ℂ) := HasCompactSupport.toSchwartzMap (f := fun u => ∏ k, plateau (u k))
  (.of_support_subset_isCompact (isCompact_closedBall 0 ((n + 1) * (1 / 2))) fun u h => mem_closedBall_zero_iff.2 <| (norm_le_ofLp u).trans <| by
    gcongr; exact (pi_norm_le_iff_of_nonneg (by simp)).2 fun k => abs_le_of_bump (Complex.ofReal_ne_zero.1 (prod_ne_zero_iff.1 h k (mem_univ k))))
  (contDiff_prod fun k _ => (plateau.smooth ⊤).comp (by fun_prop))

theorem box_apply (u) : box n u = ∏ k, plateau (u k) := rfl

theorem additiveChar_sum {A : Type} (s : Finset A) (f : A → ℝ) : ee (∑ a ∈ s, f a) = ∏ a ∈ s, ee (f a) := by
  induction s using cons_induction <;> simp [*, additiveChar_add]

theorem fourier_box (u) : 𝓕 (box n) u = ∏ k, ker (u k) := by
  simp only [ker, fourier_eq, ← integral_fintype_prod_volume_eq_prod, prod_mul_distrib, ← additiveChar_sum, sum_neg_distrib]
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp']
  simp only [inner_eq_dot]; rfl

theorem fourier_fourier_box (u) : 𝓕 (𝓕 (box n)) u = box n (-u) := by
  conv_rhs => rw [← FourierPair.fourierInv_fourier_eq (F := 𝓢(Euc (Fin n), ℂ)) (box n), SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg]
  rfl

def core (y : ℝ) (c : Mat n) (μ : ℝ) (M : ℕ) (j : Fin n) : Test (Fin n) ℂ :=
  Test.modulate (vec (.toLp 2 (cosetFrequency μ j)) 0) ((Chain.join (unit (shape y c j)) 1)⁻¹ • cell (𝓕 (box n)) 0 M)

def part (y : ℝ) (c : Mat n) (μ : ℝ) (M : ℕ) (j : Fin n) (z : ℂ) : Test (Fin n) ℝ :=
  Test.map Complex.reCLM (z • Test.translate (vec (.toLp 2 (Pi.single j 1)) (Pi.single j 1)) (core y c μ M j))

theorem level_core : (core y c μ M j).level ∣ M := Test.level_modulate_dvd
  ((Test.level_act_dvd (by rw [map_inv]; exact inv_mem ⟨1, (finiteGL_joinGL ..).symm⟩) _).trans (Test.level_cell_dvd _ (zero_mem _) dvd_rfl)) (zero_mem _)

theorem single_mem : Pi.single j 1 ∈ lattice (Fin n) 1 := mem_lattice_one.2 fun k => by rw [Pi.single_apply]; split_ifs <;> simp

theorem mirror_re (φ : Test (Fin n) ℂ) (ξ) : Test.mirror (Test.map Complex.reCLM φ) ξ = ((transform φ ξ).re + (transform φ (-ξ)).re) / 2 := by
  rw [Test.mirror_eq, Test.transform_apply, Test.transform_apply, ← Complex.add_re, ← integral_add (φ.integrable_psi _) (φ.integrable_psi _)]
  refine .trans ?_ (congrArg (· / 2) (integral_re ((φ.integrable_psi _).add (φ.integrable_psi _))))
  rw [← integral_div]; congr; ext x
  simp only [Pi.add_apply, neg_dotProduct, neg_neg, ← conj_psi (ξ ⬝ᵥ x)]
  generalize (psi (ξ ⬝ᵥ x) : ℂ) = z
  simp

section
variable (h : Tight c) (s : Tiny n y) (ne : M ≠ 0)
include h s ne

open Classical in
theorem act_apply (x) : ((Chain.join (unit (shape y c j)) 1)⁻¹ • cell (𝓕 (box n)) 0 M) x =
    if finite x ∈ lattice (Fin n) M then 𝓕 (box n) (.toLp 2 (shape y c j *ᵥ real x)) else 0 := by
  conv_lhs => rw [← vec_real_finite x, Test.act_apply, inv_inv, Chain.join_mulVec, val_unit (det_ne_of_injective (h.injective s)), Test.cell_apply _ _ (by simpa)]
  simp

open Classical in
theorem core_apply (x) : core y c μ M j x = if finite x ∈ lattice (Fin n) M then packet y c μ j (real x) else 0 := by
  rw [core, Test.modulate_apply, act_apply h s ne, psi_dotProduct]
  simp [fourier_box, packet, ee, inner_eq_dot, Prod.mk_zero_zero]

theorem transform_core (ξ) : ∃ r : ℝ, 0 ≤ r ∧ transform (core y c μ M j) ξ = r ∧
    (r ≠ 0 → ∀ u, |(real ξ).ofLp ⬝ᵥ u - cosetFrequency μ j ⬝ᵥ u| ≤ n * ‖shape y c j *ᵥ u‖) := by
  rw [core, Test.transform_modulate, Test.translate_apply, Test.transform_act, Test.transform_cell, Test.smul_apply, Test.cell_apply _ _ (by simpa)]
  split_ifs; swap; · exact ⟨0, by simp⟩
  set g := Chain.join (unit (shape y c j)) 1
  have e : (real (g⁻¹.1ᵀ *ᵥ (ξ - vec (.toLp 2 (cosetFrequency μ j)) 0))).ofLp ᵥ* (unit (shape y c j)).1 = (real ξ).ofLp - cosetFrequency μ j := by
    rw [real_mulVec]
    change ((unit (shape y c j))⁻¹.1ᵀ *ᵥ ((real ξ).ofLp - cosetFrequency μ j)) ᵥ* _ = _
    rw [mulVec_transpose, vecMul_vecMul, Units.inv_mul, vecMul_one]
  generalize real (g⁻¹.1ᵀ *ᵥ _) = v at e
  have := absDet_pos g⁻¹
  have : 0 ≤ ∏ k, bump (v k) := prod_nonneg fun _ _ => bump.nonneg
  refine ⟨absDet g⁻¹ * (((M : ℝ) ^ n)⁻¹ * ∏ k, bump (v k)), by positivity, by simp [fourier_fourier_box, box_apply, plateau_apply, bump.neg], fun z u => ?_⟩
  rw [← sub_dotProduct, ← e, val_unit (det_ne_of_injective (h.injective s)), ← dotProduct_mulVec]
  exact (norm_sum_le_of_le (n := fun _ => 1 * ‖shape y c j *ᵥ u‖) _ fun k m => norm_mul_le_of_le
    ((abs_le_of_bump (prod_ne_zero_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul z)) k m)).trans (by norm_num)) (norm_le_pi_norm (shape y c j *ᵥ u) k)).trans (by simp)

omit ne in
theorem Tight.le_shape (x) : ‖x‖ ≤ y⁻¹ ^ 3 * ‖shape y c j *ᵥ x‖ := by
  have := s.pos
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (h.of_shape (j := j) s le_rfl k).trans ?_
  split_ifs; · rw [inv_pow, div_eq_inv_mul]
  grw [rate, div_inv_eq_mul, s.eps_small, mul_left_comm, mul_comm]
  gcongr; field_simp; linarith [s.pow_le (a := 1) (b := 7), s.small]

theorem seminorm_core (k) : (core y c μ M j).seminorm k ≤ (14 * (1 + (n + 1) * |μ|)) ^ k *
    ((max 1 ((n + 1) * y⁻¹ ^ 3) * max 1 ((n + 1) * (1 + 2 * rate y j))) ^ k * Schwartz.size k (𝓕 (box n))) := by
  have := s.pos
  have := s.rate_pos j
  refine (Test.seminorm_modulate_le ..).trans (mul_le_mul ?_ (Test.Decays.le fun a => ?_) (Test.seminorm_nonneg ..) (by positivity))
  · gcongr; grw [norm_le_ofLp]; gcongr
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun l => by change |cosetFrequency μ j l| ≤ _; unfold cosetFrequency; split_ifs <;> simp
  convert ((((cell (𝓕 (box n)) 0 M).decays k) a).weaken (Test.seminorm_cell_le ..)).linear (toEuclideanCLM (𝕜 := ℝ) (shape y c j))
    (le_max_left ..) (le_max_left ..) (fun u => ?_) (fun u => ?_) using 2
  · rw [act_apply h s ne, Test.cell_apply _ _ (by simpa), sub_zero]; rfl
  · grw [← le_max_right, norm_le_ofLp, ← norm_ofLp_le u, mul_assoc]; gcongr
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => show |(shape y c j *ᵥ u.ofLp) l| ≤ _ from ?_
    obtain a | a := lt_or_ge l j
    · rw [shape_mulVec, ite_eq_left a, abs_mul, abs_of_pos (by positivity)]; gcongr; exacts [by linarith [s.pow_le (a := 0) (b := 3)], norm_le_pi_norm u.ofLp l]
    exact (h.shape_le s (fun l _ => norm_le_pi_norm u.ofLp l) a).trans (by linarith [norm_nonneg u.ofLp])
  grw [← le_max_right, norm_le_ofLp u, h.le_shape (j := j) s, mul_assoc]; gcongr; exact norm_ofLp_le (.toLp 2 _)

theorem tuned_core {m : ℕ} (le : M * y ≤ 1) (small : m * y ≤ 1) {ξ} (z : transform (core y c (m / M) M j) ξ ≠ 0) (l : Fin n) (u) (lt : l < j)
    (near : Window.IsNear (eps n y j) l u) : |M * ⟪real ξ, real u⟫ - if l.1 + 1 = j then (m : ℝ) else 0| < 1 := by
  have p := s.pos
  have q := s.eps_pos j
  obtain ⟨r, -, e, k⟩ := transform_core (μ := m / M) (j := j) h s ne ξ
  have off {k} (a : l < k) : |real u k| ≤ eps n y j := by simpa [a.ne'] using near.high k a.le
  have a : ‖shape y c j *ᵥ real u‖ ≤ y ^ 3 * 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => by
    obtain a | a := lt_or_ge k j
    · rw [shape_mulVec, ite_eq_left a, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]; gcongr
      have := near.low k; have := near.high k; have := (s.eps_small j).trans s.small
      generalize real u k = x at *; grind
    exact (h.shape_eps s (fun k b => off (lt.trans_le b)) a).trans (by linarith [s.pow_le (a := 3) (b := 7)])
  have b := abs_freq_dotProduct_le (μ := m) (j := j) (x := (real u).ofLp - Pi.single l 1) q.le fun k a => by simpa [Pi.single_apply] using near.high k (by omega)
  have f : cosetFrequency m j = (M : ℝ) • cosetFrequency (m / M) j := by ext; simp [cosetFrequency, mul_div_cancel₀, ne]
  rw [dotProduct_sub, dotProduct_single_one, cosetFrequency, f, smul_dotProduct, smul_eq_mul] at b
  grw [abs_sub_le _ (M * cosetFrequency (m / M) j ⬝ᵥ real u), b, ← mul_sub, abs_mul, inner_eq_dot, k (by simpa [e] using z), a, s.eps_le, s.pow_le (a := 2) (b := 10)]
  calc _ = M * y * (n * y) * y * 2 + m * y * y := by simp only [Nat.abs_cast]; ring
    _ < _ := by grw [le, small, s.mul_le, s.small]; norm_num

end

theorem waves_part {ι : Type} {R y : ι → ℝ} {N : ι → ℕ} {c : ι → Mat n} {m : Fin n → ι → ℕ} {z : Fin n → ι → ℂ} (h : ∀ i, Tight (c i)) (s : ∀ i, Tiny n (y i))
    (b : Bounded R fun i => (y i)⁻¹) (large : Bounded (fun i => (y i)⁻¹) R) (ne : ∀ i, 2 * N i ≠ 0) (le : ∀ i, (2 * N i : ℕ) * y i ≤ 1)
    (small : ∀ j i, m j i * y i ≤ 1) (one : ∀ j i, ‖z j i‖ = 1) :
    Waves R (fun i => 2 * N i) (fun i => (y i)⁻¹ ^ 6) (fun j i => eps n (y i) j) m fun j i => part (y i) (c i) (m j i / (2 * N i : ℕ)) (2 * N i) j (z j i) := by
  have p (i) := (s i).pos
  let Θ j i := core (y i) (c i) (m j i / (2 * N i : ℕ)) (2 * N i) j
  have size (j k) : Bounded R fun i => (Θ j i).seminorm k := by
    have : Bounded R fun i => rate (y i) j := by simp only [rate, eps, mul_inv, ← inv_pow]; bounded
    have : Bounded R fun i => (m j i / (2 * N i : ℕ) : ℝ) := b.of_nonneg (fun _ => by positivity) fun i =>
      (div_le_self (by simp) (Nat.one_le_cast_iff_ne_zero.2 (ne i))).trans (by rw [← one_div, le_div_iff₀ (p i)]; exact small j i)
    exact .of_nonneg (by bounded) (fun _ => Test.seminorm_nonneg ..) fun i => seminorm_core (h i) (s i) (ne i) k
  obtain ⟨δ, neg, pos, tail⟩ := Negligible.exists_uniform (R := R) (fun x : {x : ι × (Fin n → ℝ) // (y x.1)⁻¹ ≤ ‖x.2‖} => x.1.1)
    ((negligible_ker.comp (·.1.2)).trans ((large.comp _).trans (Bounded.self.of_nonneg (fun _ => (inv_pos.2 (p _)).le) (·.2))))
  have peak (j i u) (l : δ i < ‖Θ j i u‖) : finite u ∈ lattice (Fin n) (2 * N i : ℕ) ∧ ‖real u‖ + 1 ≤ (y i)⁻¹ ^ 6 ∧ ∀ k ≥ j, |real u k| ≤ eps n (y i) (j + 1) / 8 := by
    rw [core_apply (h i) (s i) (ne i)] at l
    split_ifs at l with mem; swap; · exact (l.not_ge (by simpa using (pos i).le)).elim
    have a : ‖shape (y i) (c i) j *ᵥ real u‖ ≤ (y i)⁻¹ := le_of_not_ge fun a => l.not_ge (by simpa only [packet, norm_mul, norm_additiveChar₂, one_mul] using tail ⟨(i, shape (y i) (c i) j *ᵥ real u), a⟩)
    have := p i
    refine ⟨mem, ?_, fun k o => ((h i).of_shape (s i) a k).trans ?_⟩
    · grw [norm_le_ofLp, (h i).le_shape (j := j) (s i), a]; field_simp
      grw [(s i).pow_le (a := 1) (b := 4), (s i).pow_le (a := 1) (b := 2)]; nlinarith [(s i).le, (s i).small]
    have := (s i).eps_pos (j + 1)
    rw [ite_eq_right o.not_gt, rate]; field_simp; nlinarith [(s i).small]
  have top (j i u) (l : δ i < |part (y i) (c i) (m j i / (2 * N i : ℕ)) (2 * N i) j (z j i) u|) : IsPeak ((y i)⁻¹ ^ 6) (eps n (y i) (j + 1) / 8) j u := by
    obtain ⟨a, b, d⟩ := peak j i (u - vec (.toLp 2 (Pi.single j 1)) (Pi.single j 1)) (l.trans_le ((Complex.abs_re_le_norm _).trans (by simp [one, Θ])))
    simp only [map_sub, finite_vec, real_vec] at a b d
    exact ⟨by simpa using add_mem (lattice_le_one a) (single_mem (j := j)), (norm_le_norm_sub_add _ (.toLp 2 (Pi.single j 1))).trans (by simpa using b),
      by simpa [Pi.single_apply] using d, fun k _ => by simpa [Pi.single_apply] using mem_lattice.1 (lattice_le_of_dvd (dvd_mul_right ..) a) k⟩
  refine ⟨fun j => ⟨fun i => (Test.level_map_dvd ..).trans ((Test.level_smul_dvd ..).trans (Test.level_translate_dvd level_core (one_le_lattice (ne i) single_mem))),
    fun k => ((Bounded.const (2 ^ k)).mul (size j k)).of_nonneg (fun _ => Test.seminorm_nonneg ..) fun i => ?_,
    δ, neg, fun i u l => le_of_not_gt fun a => l.not_ge (top j i u a).le⟩, ⟨δ, neg, top⟩, fun j _ => ⟨fun i => Test.map Complex.reCLM (Θ j i),
    ⟨fun i => (Test.level_map_dvd ..).trans level_core, fun k => (size j k).of_nonneg (fun _ => Test.seminorm_nonneg ..) fun i => (Test.seminorm_map_le ..).trans (by simp),
    δ, neg, fun i u l => le_of_not_gt fun a => by linarith [(peak j i u (a.trans_le (Complex.abs_re_le_norm _))).2.1]⟩, fun i => ⟨fun ξ o => ?_, fun ξ => ?_⟩⟩⟩
  · grw [part, Test.seminorm_map_le, Test.seminorm_smul, Test.seminorm_translate_le]; simp [one, Θ, one_add_one_eq_two]
  · by_cases a : transform (Θ j i) ξ = 0; swap
    · exact ⟨m j i, rfl, mod_cast tuned_core (h i) (s i) (ne i) (le i) (small j i) a⟩
    refine ⟨-m j i, by simp, fun l u lt near => lt_of_eq_of_lt ?_ (tuned_core (ξ := -ξ) (h i) (s i) (ne i) (le i) (small j i) (fun b => o ?_) l u lt near)⟩
    · rw [← abs_neg, map_neg, inner_neg_left]; congr 1; split_ifs <;> push_cast <;> ring
    rw [mirror_re, a, b]; simp
  obtain ⟨r, a, e, -⟩ := transform_core (μ := m j i / (2 * N i : ℕ)) (j := j) (h i) (s i) (ne i) ξ
  obtain ⟨r', a', e', -⟩ := transform_core (μ := m j i / (2 * N i : ℕ)) (j := j) (h i) (s i) (ne i) (-ξ)
  grw [part, mirror_re, mirror_re, abs_div, abs_add_le, Complex.abs_re_le_norm, Complex.abs_re_le_norm]
  simp only [map_smul, Test.transform_translate, Test.smul_apply, Test.modulate_apply, Θ, e, e']
  simp [one, abs_of_nonneg a, abs_of_nonneg a']

def Congr (M : ℕ) (k : GL (Fin n) Zhat) (A : Matrix (Fin n) (Fin n) ℤ) : Prop := ∀ i j, (M : Zhat) ∣ (k.1 * A.map Int.cast - 1 : Matrix _ _ Zhat) i j

theorem dvd_iff_mem {z : Zhat} : (M : Zhat) ∣ z ↔ z.1 ∈ multiples M := by
  simp [mem_multiples, dvd_def, Subtype.ext_iff, Nat.cast_smul_eq_nsmul, eq_comm]

open Classical in
theorem hasSum_matrices (h : Tight c) (s : Tiny n y) (ne : M ≠ 0) (μ : Fin n → ℝ) (g : GL (Fin n) ℝ) (k) :
    HasSum (fun A => if Congr M k A then waves y c μ (g.1 * A.map Int.cast) else 0)
      (∑ b : Fin n → Bool, (∏ j, if b j then 1 else .I) * (∏ j, thetaSum (part y c (μ j) M j (if b j then 1 else -.I)) (Chain.join g k) : ℝ)) := by
  let f j (v : Fin n → ℚ) := core y c (μ j) M j ((Chain.join g k).1 *ᵥ rat v - vec (.toLp 2 (Pi.single j 1)) (Pi.single j 1))
  have sum (j) : Summable (f j) := .of_norm (by simpa only [f, sub_eq_add_neg] using Test.summable_affine _ _ _)
  have e (j v) : f j v = if k.1.map Zhat.subtype *ᵥ ratToFinite v - Pi.single j 1 ∈ lattice (Fin n) M then packet y c (μ j) j (g.1 *ᵥ (v ·) - Pi.single j 1) else 0 := by
    simp only [f]; rw [← vec_real_finite (rat v), Chain.join_mulVec, core_apply h s ne]; rfl
  have int (j) : HasSum (fun v : Fin n → ℤ => f j (v ·)) (∑' v, f j v) := ((Int.cast_injective.comp_left).hasSum_iff fun v no => (e j v).trans <| ite_eq_right fun m => no <| by
    have := add_mem (lattice_le_one m) (single_mem (j := j))
    rw [sub_add_cancel] at this
    choose z e using ratToFinite_mem_lattice.1 ((integralGL_mem_iff ⟨k, rfl⟩).1 this)
    exact ⟨z, funext (by simpa using e)⟩).2 (sum j).hasSum
  have re (j z) : thetaSum (part y c (μ j) M j z) (Chain.join g k) = (z * ∑' v, f j v).re := (Complex.hasSum_re ((sum j).hasSum.mul_left z)).tsum_eq
  convert (of.symm.trans (Equiv.piComm fun _ _ : Fin n => ℤ)).hasSum_iff.2 (hasSum_pi int) using 1
  · ext A
    simp only [Function.comp_apply, e, Fintype.prod_ite_zero]
    refine @if_congr _ _ _ (_) (_) _ _ _ _ (forall_comm.trans (forall_congr' fun j => .trans (forall_congr' fun i => ?_) mem_lattice.symm)) (prod_congr rfl fun j _ => congrArg _ ?_) rfl
    · simp [dvd_iff_mem, mul_apply, mulVec, dotProduct, one_apply, Pi.single_apply, apply_ite Subtype.val, Function.swap]
    ext i; simp [mul_apply, mulVec, dotProduct, one_apply, Pi.single_apply, Function.swap]
  push_cast
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum fun j (b : Bool) => (if b then 1 else .I : ℂ) * thetaSum (part y c (μ j) M j (if b then 1 else -.I)) (Chain.join g k)]
  simp [re, mul_comm Complex.I]

end GaussianTensorProducts.Cycle.Sample
