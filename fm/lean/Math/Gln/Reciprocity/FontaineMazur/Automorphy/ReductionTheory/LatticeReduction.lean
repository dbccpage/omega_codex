import Gln.Reciprocity.FontaineMazur.Automorphy.ReductionTheory.LatticeSlopes
import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Size
import Gln.Reciprocity.FontaineMazur.Automorphy.ShalikaSeries.Unipotent
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.AdelicVectors

noncomputable section

open NumberField Matrix Filter Real
open LocalHarmonicAnalysis.FlathNumberField (LogIdeleNorm eA φK)
open AutomorphicRepresentationsGL (dK)

namespace FontaineMazurTheory.Automorphy

variable {K : Type} [Field K] [NumberField K] {n k l N : ℕ} {μ ν : ℝ} {t : Fin n → ℝ} {g κ : G K n}

namespace Geometry

theorem degree_of_mul (g h : G K n) : degree (g * h) = degree g + degree h := by
  simp only [degree_eq_neg_logIdeleNorm_det]
  rw [Units.val_mul, det_mul, logIdeleNorm_mul₃ (isUnits_det_units g) (isUnits_det_units h), neg_add]

theorem degree_of_rat (γ : GL (Fin n) K) : degree (rat K γ) = 0 := by
  rw [degree_eq_neg_logIdeleNorm_det, neg_eq_zero, ← logIdelicNorm_rat γ.det_ne_zero, RingHom.map_det]; rfl

theorem degree_of_dual (g : G K n) : degree (dual g) = -degree g := by
  rw [degree_eq_neg_logIdeleNorm_det, degree_eq_neg_logIdeleNorm_det, val_dual, det_transpose,
    logIdelicNorm_of_mul_eq_one (z := g.val.det) (by rw [← det_mul, Units.mul_inv, det_one])]

theorem degree_of_rank_zero (g : G K 0) : degree g = 0 := by
  rw [degree_eq_neg_logIdeleNorm_det, det_isEmpty, LocalHarmonicAnalysis.FlathNumberField.lgK.one, neg_zero]

theorem degree_bounded {S : Set (G K n)} (hS : IsCompact S) : ∃ b, ∀ g ∈ S, |degree g| ≤ b := by
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  simp only [degree_eq_neg_logIdeleNorm_det, abs_neg]
  exact (LocalHarmonicAnalysis.FlathNumberField.adK χ).logDet₂_bd hS

theorem eventually_denominator {S : Set (Adele K)} (hS : IsCompact S) :
    ∀ᶠ N : ℕ in divisible, ∀ x ∈ S, ∀ v, ‖at_ v (N • x)‖ ≤ 1 := by
  obtain ⟨D, pos, hD⟩ := RankinSelbergTheory.den_cpt (hS.image continuous_snd)
  filter_upwards [eventually_dvd pos]
  rintro _ ⟨M, rfl⟩ x hx
  have := nsmul_mem (hD _ ⟨x, hx, rfl⟩) M
  rw [← nsmul_eq_mul, ← mul_nsmul] at this
  exact this

theorem eventually_sizeLE {S : Set (Matrix (Fin n) (Fin n) (Adele K))} (hS : IsCompact S) :
    ∀ᶠ N in divisible, ∀ x ∈ S, SizeLE N x := by
  obtain ⟨R, hR⟩ := hS.bddAbove_image continuous_archNorm.continuousOn
  filter_upwards [eventually_ge R, eventually_all.2 fun i => eventually_all.2 fun j =>
    eventually_denominator (hS.image (continuous_id.matrix_elem i j))] with N le int x hx
  exact ⟨fun v i j => int i j _ ⟨x, hx, rfl⟩ v, (hR ⟨x, hx, rfl⟩).trans le⟩

theorem compact_subset_ball {S : Set (G K n)} (hS : IsCompact S) : ∀ᶠ N in divisible, S ⊆ ball K n N := by
  filter_upwards [eventually_sizeLE (hS.image Units.continuous_val), eventually_sizeLE (hS.image Units.continuous_coe_inv)]
    with N h h' g hg
  exact ⟨h _ ⟨g, hg, rfl⟩, h' _ ⟨g, hg, rfl⟩⟩

@[simp] theorem finiteComponent_expIdele (v : Place K) (τ : ℝ) : at_ v (eA τ) = 1 := (AutomorphicRepresentationsGL.ev v).map_one

theorem norm_expIdele (τ : ℝ) : ‖(eA τ : Adele K).1‖ = exp τ := by simpa using LocalHarmonicAnalysis.FlathNumberField.e_norm τ (1 : Adele K)

end Geometry

open Geometry

theorem lines_conj (t : Fin n → ℝ) (g : G K n) (i j : Fin n) :
    ((lines K t)⁻¹ * g * lines K t).val i j = eA ((t i - t j) / dK K) * g.val i j := by
  rw [lines, LocalHarmonicAnalysis.FlathNumberField.aT_conj]; congr 2; ring

@[simp] theorem component_lines (v : Place K) (t : Fin n → ℝ) : component v (lines K t) = 1 := Units.ext <| by
  change (lines K t).val.map (at_ v) = 1
  simp [lines_val]

@[fun_prop] theorem continuous_lines : Continuous (lines K : (Fin n → ℝ) → G K n) :=
  LocalHarmonicAnalysis.FlathNumberField.aT_cont.comp (by fun_prop)

theorem hasLevel_lines (N : ℕ) (t : Fin n → ℝ) : HasLevel N (lines K t) := by
  refine ⟨fun v i j => ?_, lines_neg (K := K) t ▸ fun v i j => ?_⟩ <;> by_cases h : i = j <;> simp [lines_val, h]

theorem lines_mem_ball (hN : 0 < N) (h : ∀ i, |t i| ≤ log N) : lines K t ∈ ball K n N := by
  have key (t : Fin n → ℝ) (h : ∀ i, |t i| ≤ log N) : SizeLE N (lines K t).val := by
    refine ⟨(hasLevel_lines 1 t).integral.nsmul N, (archNorm_le_iff N.cast_nonneg).2 fun i => ?_⟩
    have := one_le_fieldDegree K
    rw [Fintype.sum_eq_single i fun j e => by simp [lines_val, e.symm], lines_val, diagonal_apply_eq, norm_expIdele,
      ← le_log_iff_exp_le (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [h i, neg_le_abs (t i), log_natCast_nonneg N]
  exact ⟨key t h, lines_neg (K := K) t ▸ key (-t) (by simpa)⟩

theorem lines_conj_mem_ball (hg : g ∈ ball K n N) (h : ∀ i j, t j < t i → g.val i j = 0) :
    (lines K t)⁻¹ * g * lines K t ∈ ball K n N := by
  have key {g : G K n} (hg : SizeLE N g.val) (h : g.val.BlockTriangular t) :
      SizeLE N ((lines K t)⁻¹ * g * lines K t).val := by
    refine ⟨fun v i j => ?_, (archNorm_le_iff N.cast_nonneg).2 fun i =>
      (Finset.sum_le_sum fun j _ => ?_).trans ((sum_le_archNorm _ i).trans hg.2)⟩
    · rw [Matrix.smul_apply, lines_conj, ← mul_smul_comm, map_mul, finiteComponent_expIdele, one_mul]
      exact hg.1 v i j
    rw [lines_conj, LocalHarmonicAnalysis.FlathNumberField.e_norm]
    rcases lt_or_ge (t j) (t i) with lt | le
    · simp [h lt]
    · exact mul_le_of_le_one_left (norm_nonneg _)
        (exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
  let := g.invertible
  refine ⟨key hg.1 h, ?_⟩
  rw [show ((lines K t)⁻¹ * g * lines K t)⁻¹ = (lines K t)⁻¹ * g⁻¹ * lines K t by group]
  exact key hg.2 (by simpa using blockTriangular_inv_of_blockTriangular (M := g.val) (b := t) h)

variable (K n) in
theorem exists_reduced : ∃ N > n, ∀ g : G K n, ∃ t : Fin n → ℝ, Monotone t ∧ ∑ i, t i = degree g ∧
    ∃ γ, ∃ κ ∈ ball K n N, rat K γ * g = lines K t * κ := by
  rcases n with _ | n
  · exact ⟨1, one_pos, fun g => ⟨0, monotone_const, by simp [degree_of_rank_zero], 1, 1, one_mem_ball one_pos,
      Subsingleton.elim ..⟩⟩
  have d := one_le_fieldDegree K
  obtain ⟨χ, hχ⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin (n + 1))
  obtain ⟨ω, E, c, hω, hE, ut, h⟩ := LocalHarmonicAnalysis.FlathNumberField.siegel (D := LocalHarmonicAnalysis.FlathNumberField.adK χ) ⟨_, LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ, LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL, hχ⟩
  have cont : Continuous (LocalHarmonicAnalysis.Red.dU : (Fin (n + 1) → (Adele K)ˣ) → G K (n + 1)) := Units.continuous_iff.2
    ⟨Continuous.matrix_diagonal (by fun_prop),
      Continuous.matrix_diagonal (continuous_pi fun i => Units.continuous_coe_inv.comp (continuous_apply i))⟩
  let a : G K (n + 1) := LocalHarmonicAnalysis.FlathNumberField.aT fun i => c * i
  have hS := hω.union (((hE.image cont).mul (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ χ)).image (continuous_const_mul a))
  obtain ⟨b, hb⟩ := degree_bounded hS
  obtain ⟨N, sub, big, large⟩ :=
    ((compact_subset_ball hS).and ((eventually_ge (exp (b + b))).and (eventually_ge_nat (n + 2)))).exists
  have pos : 0 < N := by omega
  refine ⟨N * (N * N), large.trans (Nat.le_mul_of_pos_right _ (by positivity)), fun g => ?_⟩
  obtain ⟨γ, u, hu, s, e, he, κ, hκ, order, eq⟩ := h g
  have mem := Set.mem_union_right ω (Set.mem_image_of_mem (a * ·) (Set.mul_mem_mul (Set.mem_image_of_mem LocalHarmonicAnalysis.Red.dU he) hκ))
  let t (i : Fin (n + 1)) : ℝ := dK K * (c * i - s i)
  have mono : Monotone t := Fin.monotone_iff_le_succ.2 fun i => mul_le_mul_of_nonneg_left (by
    have := order i.castSucc i.succ (Fin.covBy_iff.2 (by simp))
    simp only [Fin.val_castSucc, Fin.val_succ]; push_cast; linarith) (by positivity)
  obtain ⟨y, hy, small, eq⟩ : ∃ y ∈ ball K (n + 1) N, |degree y| ≤ b ∧ rat K γ * g = u * lines K t * y := by
    refine ⟨_, sub mem, hb _ mem, eq.trans ?_⟩
    rw [show LocalHarmonicAnalysis.FlathNumberField.aT s = lines K t * a by
      rw [lines, ← LocalHarmonicAnalysis.FlathNumberField.aT_add]; congr 1; ext i; simp only [t, Pi.add_apply]; field_simp; ring]
    simp only [mul_assoc]
  let δ : Fin (n + 1) → ℝ := fun _ => (degree u + degree y) / (n + 1)
  refine ⟨t + δ, mono.add_const _, ?_, γ, _, mul_mem_ball (inv_mem_ball (lines_mem_ball (t := δ) pos fun _ => ?_))
    (mul_mem_ball (lines_conj_mem_ball (t := t) (sub (.inl hu)) fun i j lt => ?_) hy), by rw [eq, lines_add]; group⟩
  · have := congrArg degree eq
    simp only [degree_of_mul, degree_of_rat, degree_lines] at this
    simp only [Pi.add_apply, Finset.sum_add_distrib, δ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp; linarith
  · rw [abs_div, abs_of_pos (a := (n : ℝ) + 1) n.cast_add_one_pos]
    refine (div_le_self (abs_nonneg _) (by simp)).trans ((abs_add_le ..).trans ?_)
    exact (add_le_add (hb u (.inl hu)) small).trans ((le_log_iff_exp_le (by positivity)).2 big)
  · rw [ut u hu i j (mono.reflect_lt lt).le, one_apply_ne (mono.reflect_lt lt).ne']

def slopes (g : G K n) : Fin n → ℝ := ((exists_reduced K n).choose_spec.2 g).choose

variable (K n) in
def slack : ℝ := 3 * dK K * log (exists_reduced K n).choose

theorem slack_nonneg : 0 ≤ slack K n := by unfold slack; positivity

theorem monotone_slopes (g : G K n) : Monotone (slopes g) := ((exists_reduced K n).choose_spec.2 g).choose_spec.1

theorem sum_slopes (g : G K n) : ∑ i, slopes g i = degree g := ((exists_reduced K n).choose_spec.2 g).choose_spec.2.1

private theorem reduced (g : G K n) :
    ∃ γ, ∃ κ ∈ ball K n (exists_reduced K n).choose, rat K γ * g = lines K (slopes g) * κ :=
  ((exists_reduced K n).choose_spec.2 g).choose_spec.2.2

variable (K n) in
theorem eventually_reduced : ∀ᶠ N in divisible, ∀ g : G K n, ∃ γ, ∃ κ ∈ ball K n N, rat K γ * g = lines K (slopes g) * κ :=
  eventually_divisible.2 ⟨_, (exists_reduced K n).choose_spec.1.pos, fun _ pos d g =>
    let ⟨γ, κ, h, eq⟩ := reduced g
    ⟨γ, κ, ball_mono d pos h, eq⟩⟩

theorem Geometry.eventually_le_log (C : ℝ) : ∀ᶠ N : ℕ in divisible, C ≤ log N :=
  (eventually_ge (exp C)).mono fun _ h => (le_log_iff_exp_le ((exp_pos C).trans_le h)).2 h

theorem SlopesLE.slopes_le (h : SlopesLE μ g) (i : Fin n) : slopes g i ≤ μ + slack K n := by
  obtain ⟨γ, κ, hκ, eq⟩ := reduced g
  rw [← slopesLE_rat_mul γ, eq] at h
  exact slopesLE_lines.1 (h.of_mul_ball hκ (exists_reduced K n).choose_spec.1.le) i

theorem SlopesGE.le_slopes (h : SlopesGE μ g) (i : Fin n) : μ - slack K n ≤ slopes g i := by
  obtain ⟨γ, κ, hκ, eq⟩ := reduced g
  rw [← slopesGE_rat_mul γ, eq] at h
  exact slopesGE_lines.1 (h.of_mul_ball hκ (exists_reduced K n).choose_spec.1.le) i

theorem slopesLE_of_slopes_le (h : ∀ i, slopes g i ≤ μ) : SlopesLE (μ + slack K n) g := by
  obtain ⟨γ, κ, hκ, eq⟩ := reduced g
  rw [← slopesLE_rat_mul γ, eq]
  exact (slopesLE_lines.2 h).mul_ball hκ (exists_reduced K n).choose_spec.1.le

theorem slopesGE_of_le_slopes (h : ∀ i, μ ≤ slopes g i) : SlopesGE (μ - slack K n) g := by
  obtain ⟨γ, κ, hκ, eq⟩ := reduced g
  rw [← slopesGE_rat_mul γ, eq]
  exact (slopesGE_lines.2 h).mul_ball hκ (exists_reduced K n).choose_spec.1.le

theorem SlopesLE.degree_le (h : SlopesLE μ g) : degree g ≤ n * (μ + slack K n) := by
  simpa [sum_slopes, mul_add] using Finset.univ.sum_le_sum fun i _ => h.slopes_le i

theorem SlopesGE.le_degree (h : SlopesGE μ g) : n * (μ - slack K n) ≤ degree g := by
  linarith [SlopesLE.degree_le h, degree_of_dual g]

theorem SlopesLE.slopesGE (h : SlopesLE μ g) : SlopesGE (degree g - (n - 1) * μ - n * slack K n) g := by
  refine (slopesGE_of_le_slopes (μ := degree g - (n - 1) * (μ + slack K n)) fun i => ?_).mono (by linarith)
  have := Finset.single_le_sum (fun i _ => sub_nonneg.2 (h.slopes_le i)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, sum_slopes, Fin.sum_const, nsmul_eq_mul] at this
  linarith

theorem SlopesGE.slopesLE (h : SlopesGE μ g) : SlopesLE (degree g - (n - 1) * μ + n * slack K n) g :=
  (slopesGE_dual.1 (SlopesLE.slopesGE h)).mono (by linarith [degree_of_dual g])

variable (K n) in
theorem eventually_stable_mem_ball : ∀ᶠ N : ℕ in divisible, ∀ (c : ℕ) ν (g : G K n), SlopesLE (ν + c * log N) g →
    SlopesGE (ν - c * log N) g → ∃ γ, ∃ κ ∈ ball K n (N ^ (c + 2)), rat K γ * g = lines K (fun _ => ν) * κ := by
  filter_upwards [eventually_reduced K n, Geometry.eventually_le_log (slack K n), eventually_ge_nat 1]
    with N red big pos c ν g le ge
  obtain ⟨γ, κ, hκ, eq⟩ := red g
  refine ⟨γ, _, mul_mem_ball (lines_mem_ball (t := slopes g - fun _ => ν) (pow_pos pos (c + 1)) fun i => ?_) hκ, ?_⟩
  · simp only [Pi.sub_apply, Nat.pow_eq, Nat.cast_pow, log_pow, abs_le]; push_cast
    constructor <;> linarith [le.slopes_le i, ge.le_slopes i]
  · rw [eq, ← mul_assoc, ← lines_add, add_sub_cancel]

variable (K n) in
theorem eventually_rat_mul_mem_ball : ∀ᶠ N : ℕ in divisible, ∀ (c : ℕ) (g : G K n), SlopesLE (c * log N) g →
    SlopesGE (-(c * log N)) g → ∃ γ, rat K γ * g ∈ ball K n (N ^ (c + 2)) := by
  filter_upwards [eventually_stable_mem_ball K n] with N h c g le ge
  simpa [← Pi.zero_def] using h c 0 g (by simpa) (by simpa)

variable (K n) in
theorem eventually_unipotent_mem_ball : ∀ᶠ N : ℕ in divisible, ∀ u ∈ unipotent n (Adele K),
    ∃ γ ∈ unipotent n K, rat K γ * u ∈ ball K n N := by
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  obtain ⟨ω, hω, ut, h⟩ := (LocalHarmonicAnalysis.FlathNumberField.adK χ).uni_red (ι := Fin n)
  filter_upwards [compact_subset_ball hω] with N sub u hu
  obtain ⟨γ, hγ⟩ := h u (mem_unipotent.1 hu)
  have : rat K γ ∈ unipotent n (Adele K) := (mul_mem_cancel_right hu).1 (mem_unipotent.2 (ut _ hγ))
  exact ⟨γ, mem_unipotent.2 fun i j le => (φK K).injective ((mem_unipotent.1 this i j le).trans (by simp)), sub hγ⟩

structure IsRotation (κ : G K n) : Prop where
  level : HasLevel 1 κ
  mem_ball : ∀ N ≥ n, κ ∈ ball K n N
  degree_eq : degree κ = 0

theorem isRotation_of_mem (hκ : κ ∈ LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K (Fin n)) : IsRotation κ := by
  have int {κ : G K n} (hκ : κ ∈ LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K (Fin n)) : IsIntegral κ.val := fun v =>
    (SymplecticTransfer.mem_integralGLSubgroup.1 ((LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 hκ).2 v)).1
  have size {κ : G K n} (hκ : κ ∈ LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K (Fin n)) {N} (hN : n ≤ N) : SizeLE N κ.val := by
    refine ⟨(int hκ).nsmul N, (archNorm_le_mul zero_le_one fun i j => ?_).trans (by simpa)⟩
    obtain ⟨⟨hR, hC⟩, -⟩ := LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 hκ
    exact max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun w => LocalHarmonicAnalysis.FlathNumberField.norm_entry_le_one_of_mem_UG (hR w) i j)
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun w => LocalHarmonicAnalysis.FlathNumberField.norm_entry_le_one_of_mem_UG (hC w) i j)
  refine ⟨hasLevel_one_iff.2 ⟨int hκ, int (inv_mem hκ)⟩, fun N hN => ⟨size hκ hN, size (inv_mem hκ) hN⟩, ?_⟩
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  obtain ⟨b, hb⟩ := degree_bounded (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ (ι := Fin n) χ)
  have pow (m : ℕ) : degree (κ ^ m) = m • degree κ := by
    induction m with
    | zero => simpa using degree_of_rat (K := K) (n := n) 1
    | succ m ih => rw [pow_succ, degree_of_mul, ih, succ_nsmul]
  by_contra ne
  obtain ⟨m, hm⟩ := exists_lt_nsmul (abs_pos.2 ne) b
  exact hm.not_ge (by simpa [pow] using hb _ (pow_mem hκ m))

theorem exists_upper_mul_diagonal_mul (g : G K n) :
    ∃ (x : _) (d : Fin n → (Adele K)ˣ) (κ : _), IsRotation κ ∧ g = upper x * LocalHarmonicAnalysis.Red.dU d * κ := by
  obtain ⟨b, κ, hκ, tri, rfl⟩ := LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL g
  choose d hd using LocalHarmonicAnalysis.Red.up_unit tri
  obtain ⟨x, hx⟩ := mem_unipotent_iff_exists.1 <| (mem_unipotent (g := b * (LocalHarmonicAnalysis.Red.dU d)⁻¹)).2 fun i j le => by
    refine (mul_diagonal ..).trans ?_
    rcases le.eq_or_lt with rfl | lt
    · simp [← hd]
    · simp [tri lt, lt.ne']
  exact ⟨x, d, κ, isRotation_of_mem hκ, by rw [hx]; group⟩

theorem Geometry.exists_radical_mul_levi {R : Type} [CommRing R] {p : GL (Fin (k + l)) R} (h : p ∈ parabolic R (k + l) k) :
    ∃ x m, p = radical k x * levi m := by
  obtain ⟨A, B, D, eq⟩ : ∃ A B D, p.val.submatrix finSumFinEquiv finSumFinEquiv = fromBlocks A B 0 D := by
    refine ⟨_, _, _, (fromBlocks_toBlocks _).symm.trans (congrArg (fromBlocks _ _ · _) ?_)⟩
    ext i j
    exact mem_parabolic.1 h _ _ (by simp) (by simp)
  obtain ⟨⟨A, rfl⟩, ⟨D, rfl⟩⟩ := isUnit_fromBlocks_zero₂₁.1 (eq ▸ (isUnit_submatrix_equiv _ _).2 p.isUnit)
  refine ⟨Fin.append (fun i => Fin.append 0 ((B * (D⁻¹).val) i)) 0, (A, D),
    Units.ext ((reindex finSumFinEquiv finSumFinEquiv).symm.injective (eq.trans ?_))⟩
  simp only [reindex_symm, reindex_apply, Equiv.symm_symm, Units.val_mul]
  rw [← submatrix_mul_equiv _ _ _ finSumFinEquiv, levi_blocks, radical_blocks, fromBlocks_multiply]
  simp only [Fin.append_left, Fin.append_right, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  change B = B * (D⁻¹).val * D.val
  rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

theorem exists_radical_mul_levi_mul (g : G K (k + l)) : ∃ x m κ, IsRotation κ ∧ g = radical k x * levi m * κ := by
  obtain ⟨b, κ, hκ, tri, rfl⟩ := LocalHarmonicAnalysis.FlathNumberField.iwasawa_adelicGL g
  obtain ⟨x, m, rfl⟩ := Geometry.exists_radical_mul_levi (p := b) (mem_parabolic.2 fun i j hj hi => tri (hj.trans_le hi))
  exact ⟨x, m, κ, isRotation_of_mem hκ, rfl⟩

end FontaineMazurTheory.Automorphy
