import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.RealFiniteParts
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.ProductFormula

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations NumberField Filter Topology

variable [Datum] {N : ℕ} {i j k : ℤ} {u : Addr} {v : RealAddress}

open mixedEmbedding.fundamentalCone in
theorem exists_unit_half : ∃ δ > 0, ∀ x : E, x ≠ 0 → mixedEmbedding.norm (mixedEmbedding E x) ≤ δ → ∃ u : (𝓞 E)ˣ, ∀ w : InfinitePlace E, w (u * x) ≤ 1 / 2 := by
  classical
  obtain ⟨C, p, h⟩ := (isBounded_normLeOne E).exists_pos_norm_le
  refine ⟨1 / |2 * C| ^ Module.finrank ℚ E, by positivity, fun x z l => ?_⟩
  obtain ⟨u, m⟩ := exists_unit_smul_mem (x := mixedEmbedding E x) (by simpa)
  have b := h ((2 * C) • u • mixedEmbedding E x) ⟨smul_mem_of_mem m (by positivity), by
    rwa [Set.mem_ofPred, mixedEmbedding.norm_smul, mixedEmbedding.norm_unit_smul, ← le_div_iff₀' (by positivity)]⟩
  rw [mixedEmbedding.norm_eq_sup'_normAtPlace, Finset.sup'_le_iff] at b
  refine ⟨u, fun w => ?_⟩
  have b := b w (Finset.mem_univ w)
  rw [mixedEmbedding.normAtPlace_smul, mixedEmbedding.unitSMul_smul, ← map_mul, mixedEmbedding.normAtPlace_apply, abs_of_pos (by positivity)] at b
  nlinarith

theorem isDilation_beta : IsDilation beta := by
  unfold beta; apply Classical.epsilon_spec
  obtain ⟨π, e : _ = Ideal.span {π}⟩ : (lam.asIdeal ^ Fintype.card (ClassGroup (𝓞 E))).IsPrincipal :=
    let I : nonZeroDivisors (Ideal (𝓞 E)) := ⟨lam.asIdeal, mem_nonZeroDivisors_of_ne_zero lam.ne_bot⟩
    (ClassGroup.mk0_eq_one_iff (I ^ Fintype.card (ClassGroup (𝓞 E))).2).1 (by rw [Subtype.coe_eta, map_pow, pow_card_eq_one])
  have m (v : Ideles.Place E) : π ∈ v.asIdeal ↔ v = lam := by
    rw [← Ideal.span_singleton_le_iff_mem, ← e, Ideal.IsPrime.pow_le_iff Fintype.card_ne_zero]
    exact ⟨fun h => IsDedekindDomain.HeightOneSpectrum.ext (lam.isMaximal.eq_of_le v.isPrime.ne_top h).symm, fun h => h ▸ le_rfl⟩
  have l : 1 < mixedEmbedding.norm (mixedEmbedding E π) := by
    have h := Nat.one_lt_pow (Fintype.card_ne_zero (α := ClassGroup (𝓞 E))) (HeightOneSpectrum.one_lt_absNorm lam)
    rw [← map_pow, e, Ideal.absNorm_span_singleton] at h
    rw [mixedEmbedding.norm_eq_norm, ← Algebra.coe_norm_int]; zify at h; exact mod_cast h
  have z : (π : E) ≠ 0 := fun h => by norm_num [h] at l
  obtain ⟨δ, p, h⟩ := exists_unit_half
  obtain ⟨n, s⟩ := exists_pow_lt_of_lt_one p (inv_lt_one_of_one_lt₀ l)
  obtain ⟨u, h⟩ := h ((π : E)⁻¹ ^ n) (pow_ne_zero _ (inv_ne_zero z)) (by
    rw [map_pow, map_pow]; exact (congrArg (· ^ n) (map_inv₀ (mixedEmbedding.norm.comp (mixedEmbedding E).toMonoidWithZeroHom) _)).trans_le s.le)
  refine ⟨.mk0 _ (mul_ne_zero (Units.coe_ne_zero u) (pow_ne_zero n (inv_ne_zero z))), h, fun v k => ?_⟩
  rw [Units.val_mk0, map_mul, map_pow, map_inv₀, v.valuation_eq_one_iff_notMem.2 (mt (m v).1 k),
    v.valuation_eq_one_iff_notMem.2 (Ideal.notMem_of_isUnit _ u.isUnit)]
  simp

theorem norm_beta {v : Ideles.Place E} (h : v ≠ lam) : ‖algebraMap E (v.adicCompletion E) beta‖ = 1 :=
  (FinitePlace.norm_embedding' v beta.1).trans (by simp [isDilation_beta.unit v h])

def dil : Gt := toGt (Units.map (algebraMap E D).toMonoidHom beta)

theorem val_dil_zpow (k : ℤ) : (dil ^ k).1.1 = addr (algebraMap E D (beta.1 ^ k)) := by
  rw [dil, ← map_zpow, ← map_zpow, ← Units.val_zpow_eq_zpow_val]; rfl
theorem dil_mul_comm (k : ℤ) (u : Addr) : (dil ^ k).1.1 * u = u * (dil ^ k).1.1 := by rw [val_dil_zpow, Alg.of_algebraMap, Algebra.commutes]
theorem mul_dil_eq_smul (u : Addr) (k : ℤ) : u * (dil ^ k).1.1 = algebraMap E Scal (beta.1 ^ k) • u := by
  rw [← dil_mul_comm, val_dil_zpow, Alg.of_algebraMap, Algebra.smul_def]
theorem commute_dil (g : Gt) : Commute dil g := Subtype.ext (Units.ext (by simpa using dil_mul_comm 1 g.1.1))
@[simp] theorem dil_smul (y : CMPoint) : dil • y = y := by
  obtain ⟨g, x, rfl⟩ := y.exists_eq
  rw [smul_smul, commute_dil, mul_smul, Special.smul_point_eq_iff (g := dil) |>.2 ⟨Units.map (algebraMap E D).toMonoidHom beta, x.pt.field.algebraMap_mem beta.1, rfl⟩]
@[simp] theorem dil_zpow_smul (k : ℤ) (y : CMPoint) : dil ^ k • y = y := (MulAction.stabilizer Gt y).zpow_mem (dil_smul y) k
@[simp] theorem dil_zpow_inv_smul (k : ℤ) (y : CMPoint) : (dil ^ k)⁻¹ • y = y := by rw [← zpow_neg, dil_zpow_smul]
theorem mul_dil_mem_multiples : u * (dil ^ k).1.1 ∈ Addr.multiples N ↔ u ∈ Addr.multiples N := by
  simp only [Addr.mem_multiples_iff_fin, mul_dil_eq_smul]
  exact forall₂_congr fun v h => by rw [Addr.fin_smul, map_smul, norm_smul, Away.fin_algebraMap, map_zpow₀, norm_zpow, norm_beta h, one_zpow, one_mul]
theorem mul_dil_mem_lattice : u * (dil ^ k).1.1 ∈ Addr.lattice N ↔ u ∈ Addr.lattice N :=
  and_congr ⟨fun h => by simpa only [Units.mul_inv_cancel_right] using! mem_finite_mul h (dil ^ k).1⁻¹.1, (mem_finite_mul · _)⟩ mul_dil_mem_multiples

def dilRatio : ℝ := (modulus dil.1)⁻¹

theorem two_le_dilRatio : 2 ≤ dilRatio := by
  have h := prod_abs_eq_one beta.ne_zero
  rw [finprod_eq_single _ (.mk lam) fun w n => by
    rw [← w.mk_maximalIdeal] at n ⊢; exact norm_beta fun e => n (e ▸ rfl), show FinitePlace.mk lam beta.1 = _ from (norm_embL _).symm] at h
  have l : ∏ w : InfinitePlace E, w beta ^ w.mult ≤ 1 / 2 := by
    grw [Finset.prod_le_prod₀ (fun _ _ => by positivity) fun w _ => pow_le_pow_left₀ (apply_nonneg ..) (isDilation_beta.small w) w.mult,
      Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    exact pow_le_of_le_one (by simp) (by norm_num) Module.finrank_pos.ne'
  have b : 2 ≤ ‖embL beta‖ := by nlinarith [norm_nonneg (embL beta)]
  rw [show dilRatio = ‖embL beta‖ ^ 3 by simp [dilRatio, dil, modulus_unitAddr, matL_algebraMap, Matrix.algebraMap_eq_diagonal]]
  grw [← b]; norm_num
theorem one_lt_dilRatio : 1 < dilRatio := one_lt_two.trans_le two_le_dilRatio
theorem dilRatio_pos : 0 < dilRatio := one_pos.trans one_lt_dilRatio
theorem modulus_dil_zpow (k : ℤ) : modulus (dil ^ k).1 = (dilRatio ^ k)⁻¹ := by
  rw [dilRatio, inv_zpow, inv_inv, Subgroup.coe_zpow, map_zpow]
theorem sum_dilRatio_le (a b : ℤ) : ∑ k ∈ Finset.Icc a b, dilRatio ^ k ≤ 2 * dilRatio ^ b := by
  have p k := zpow_pos dilRatio_pos k
  obtain h | h := lt_or_ge b a
  · simp [h, (p b).le]
  induction b, h using Int.leInduction with
  | base => simp [p a]
  | succ b h i =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), zpow_add_one₀ dilRatio_pos.ne']
    nlinarith [p b, two_le_dilRatio]

def dilRe (k : ℤ) : RealAddress →L[ℝ] RealAddress := reRight (dil ^ k).1.1

theorem re_dilRe (k v) : re (dilRe k v) = re v * (dil ^ k).1.1 := re_reRight ..
theorem realPart₂_mul_dil (u) (k : ℤ) : realPart₂ (u * (dil ^ k).1.1) = dilRe k (realPart₂ u) := realPart₂_mul_right ..
@[simp] theorem dilRe_zero (v) : dilRe 0 v = v := by simp [dilRe]
@[simp] theorem dilRe_dilRe (i j v) : dilRe i (dilRe j v) = dilRe (i + j) v := by simp [dilRe, add_comm i, zpow_add]
theorem norm_dilRe_apply (k v w) : ‖dilRe k v w‖ = w beta ^ k * ‖v w‖ := by
  have e : dilRe k v w = (realSplit w).val (algebraMap E Scal (beta.1 ^ k)) • v w := by
    rw [← realPart₂_realAddress (dilRe k v), re_dilRe, mul_dil_eq_smul]
    exact ((realSplit w).mat_smul ..).trans (congrArg _ (congrFun (realMat_re v) w))
  rw [e, norm_smul, val_realSplit, Away.inf_algebraMap, mixedEmbedding.mixedEmbedding_apply_isReal, InfinitePlace.norm_embedding_of_isReal, map_zpow₀]
theorem norm_dilRe_le (n : ℕ) (v) : ‖dilRe n v‖ ≤ ‖v‖ / 2 ^ n := (pi_norm_le_iff_of_nonempty _).2 fun w => by
  grw [norm_dilRe_apply, zpow_natCast, isDilation_beta.small, norm_le_pi_norm v]; simp [inv_mul_eq_div]
theorem norm_dilRe_anti (h : i ≤ j) (v) : ‖dilRe j v‖ ≤ ‖dilRe i v‖ := by
  obtain ⟨n, rfl⟩ := Int.le.dest h
  rw [add_comm, ← dilRe_dilRe]; exact (norm_dilRe_le ..).trans (div_le_self (norm_nonneg _) (one_le_pow₀ one_le_two))
theorem size_mul_dil_anti (h : i ≤ j) (u) : size (u * (dil ^ j).1.1) ≤ size (u * (dil ^ i).1.1) := by
  simpa only [size_eq, realPart₂_mul_dil] using norm_dilRe_anti h _
theorem eventually_dilRe_le (r : ℝ) {ε : ℝ} (e : 0 < ε) : ∀ᶠ k in atTop, ∀ v, ‖v‖ ≤ r → ‖dilRe k v‖ ≤ ε := by
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt (r / ε) one_lt_two
  filter_upwards [eventually_ge_atTop (n : ℤ)] with k l v b
  grw [norm_dilRe_anti l, norm_dilRe_le, b]; exact ((div_lt_comm₀ e (by positivity)).1 h).le
theorem exists_norm_le_dilRe (k) : ∃ C > 0, ∀ v, ‖v‖ ≤ C * ‖dilRe k v‖ := (dilRe (-k)).bound.imp fun _ h => ⟨h.1, fun v => by simpa using h.2 (dilRe k v)⟩

theorem mem_shell : v ∈ shell ↔ ‖v‖ ≤ 1 ∧ 1 ≤ ‖dilRe (-1) v‖ := by
  rw [← size_re (dilRe _ _), re_dilRe, ← dil_mul_comm, val_dil_zpow, zpow_neg_one, ← Units.val_inv_eq_inv_val]; rfl
theorem isCompact_shell : IsCompact shell := (isCompact_closedBall 0 1).of_isClosed_subset
  ((isClosed_le continuous_norm continuous_const).and (isClosed_le continuous_const (by fun_prop))) fun _ h => mem_closedBall_zero_iff.2 h.1
theorem zero_notMem_shell : 0 ∉ shell := by simp [mem_shell]
@[simp] theorem neg_mem_shell : -v ∈ shell ↔ v ∈ shell := by simp [mem_shell]
theorem exists_le_norm_shell : ∃ c > 0, ∀ v ∈ shell, c ≤ ‖v‖ := by
  obtain ⟨C, p, h⟩ := (dilRe (-1)).bound
  exact ⟨1 / C, by positivity, fun v m => (div_le_iff₀' p).2 ((mem_shell.1 m).2.trans (h v))⟩
theorem exists_mem_shell_between (a : 1 < ‖dilRe i v‖) (b : ‖dilRe j v‖ ≤ 1) : ∃ k, i < k ∧ k ≤ j ∧ dilRe k v ∈ shell := by
  have l {k} (h : ‖dilRe k v‖ ≤ 1) : i < k := not_le.1 fun l => a.not_ge ((norm_dilRe_anti l v).trans h)
  obtain ⟨k, h, m⟩ := Int.exists_least_of_bdd (P := fun k => ‖dilRe k v‖ ≤ 1) ⟨i, fun _ h => (l h).le⟩ ⟨j, b⟩
  exact ⟨k, l h, m j b, mem_shell.2 ⟨h, le_of_not_ge fun n => by linarith [m _ (dilRe_dilRe .. ▸ n)]⟩⟩
theorem exists_mem_shell (h : v ≠ 0) : ∃ k, dilRe k v ∈ shell := by
  have p := norm_pos_iff.2 h
  obtain ⟨i, a⟩ := (eventually_dilRe_le 1 (half_pos p)).exists
  obtain ⟨j, b⟩ := (eventually_dilRe_le ‖v‖ one_pos).exists
  exact (exists_mem_shell_between (i := -i) (not_le.1 fun l => (half_lt_self p).not_ge (by simpa using a _ l)) (b v le_rfl)).imp fun _ h => h.2.2
theorem shell_nonempty : shell.Nonempty := let ⟨_, h⟩ := exists_ne (0 : RealAddress); let ⟨_, m⟩ := exists_mem_shell h; ⟨_, m⟩

end SteinbergRankThree.Separation
