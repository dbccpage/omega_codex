import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Topology
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.AdelicVectors

noncomputable section

open NumberField Matrix Filter Topology
open scoped ContDiff

namespace FontaineMazurTheory.Automorphy

variable {K : Type} [Field K] [NumberField K] {n k l N m : ℕ} {g u : G K n}

theorem ad_eq (g : G K n) : RankinSelbergTheory.ad (LocalHarmonicAnalysis.FlathNumberField.tG g) =
    (∏ w, ‖g.val.det.1.1 w‖) * (∏ w, ‖g.val.det.1.2 w‖ ^ 2) * ∏ᶠ v, ‖at_ v g.val.det‖ := by
  refine congrArg₂ _ (congrArg₂ _ (Finset.prod_congr rfl fun w _ => ?_) (Finset.prod_congr rfl fun w _ => ?_))
    (finprod_congr fun v => ?_)
  · exact congrArg (‖·‖) ((LocalHarmonicAnalysis.FlathNumberField.eR w).map_det g.val).symm
  · exact congrArg (‖·‖ ^ 2) ((LocalHarmonicAnalysis.FlathNumberField.eC w).map_det g.val).symm
  · exact congrArg (‖AutomorphicRepresentationsGL.ev v ·‖) ((RingHom.snd (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)).map_det g.val).symm

theorem exp_neg_degree (g : G K n) : Real.exp (-degree g) =
    (∏ w, ‖g.val.det.1.1 w‖) * (∏ w, ‖g.val.det.1.2 w‖ ^ 2) * ∏ᶠ v, ‖at_ v g.val.det‖ := by
  rw [degree, neg_neg, Real.exp_log (RankinSelbergTheory.ad_pos _), ad_eq]

theorem degree_congr {h : G K k} (e : g.val.det = h.val.det) : degree g = degree h := by
  simp only [degree, ad_eq, e]

@[simp] theorem degree_mul (g h : G K n) : degree (g * h) = degree g + degree h := by
  have : LocalHarmonicAnalysis.FlathNumberField.tG (g * h) = LocalHarmonicAnalysis.FlathNumberField.tG g * LocalHarmonicAnalysis.FlathNumberField.tG h :=
    LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by simp only [map_mul, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self])
  simp only [degree, this, RankinSelbergTheory.ad_mul, Real.log_mul (RankinSelbergTheory.ad_pos _).ne' (RankinSelbergTheory.ad_pos _).ne', neg_add]

@[simp] theorem degree_one : degree (1 : G K n) = 0 := by
  have := degree_mul (1 : G K n) 1
  rw [mul_one] at this; linarith

@[simp] theorem degree_inv (g : G K n) : degree g⁻¹ = -degree g := by
  rw [eq_neg_iff_add_eq_zero, ← degree_mul, inv_mul_cancel, degree_one]

@[simp] theorem degree_pow (g : G K n) (k : ℕ) : degree (g ^ k) = k * degree g := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, ih, add_mul]

@[simp] theorem degree_dual (g : G K n) : degree (dual g) = -degree g :=
  (degree_congr (h := g⁻¹) (det_transpose _)).trans (degree_inv g)

@[simp] theorem degree_rat (γ : GL (Fin n) K) : degree (rat K γ) = 0 := by
  rw [degree, show LocalHarmonicAnalysis.FlathNumberField.tG (rat K γ) = AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ from rfl, RankinSelbergTheory.ad_rat]; simp

@[simp] theorem degree_upper (x : Fin n → Fin n → Adele K) : degree (upper x) = 0 := by
  refine (degree_congr (h := (1 : G K n)) ?_).trans degree_one
  change det (of fun i j => if i < j then x i j else if i = j then 1 else 0) = _
  rw [det_of_upperTriangular fun i j (h : j < i) => by simp [h.not_gt, h.ne']]; simp

@[simp] theorem degree_radical (k : ℕ) (x : Fin n → Fin n → Adele K) : degree (radical k x) = 0 := degree_upper _

@[fun_prop] theorem continuous_degree : Continuous (degree : G K n → ℝ) :=
  ((RankinSelbergTheory.ad_cont.comp (LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous_iff.2
    (continuous_id.congr fun g => (LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self g).symm))).log fun _ => (RankinSelbergTheory.ad_pos _).ne').neg

variable (K n) in
theorem exists_abs_degree_le_displacement :
    ∃ C > 0, ∀ u : G K n, HasLevel 1 u → displacement u ≤ 1 / 4 → |degree u| ≤ C * displacement u := by
  obtain ⟨C, pos, hC⟩ := ((isCompact_ball (K := K) (n := n) two_pos).image continuous_degree).isBounded.exists_pos_norm_le
  refine ⟨8 * C, by positivity, fun u lev small => ?_⟩
  have d0 := displacement_nonneg u
  have pow (k : ℕ) (hk : k * displacement u ≤ 1 / 4) : displacement (u ^ k) ≤ 2 * (k * displacement u) := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast at hk ⊢
      have := ih (by linarith)
      rw [pow_succ]; nlinarith [displacement_mul_le (u ^ k) u]
  have le (k : ℕ) (hk : k * displacement u ≤ 1 / 4) : k * |degree u| ≤ C := by
    simpa using hC _ ⟨u ^ k, HasLevel.mem_ball ((levelGroup K n 1).pow_mem lev k) (by linarith [pow k hk]) le_rfl, rfl⟩
  by_contra! big
  have p : 0 < |degree u| := lt_of_le_of_lt (by positivity) big
  have h1 := le 1 (by simpa using small)
  have h2 := (le_div_iff₀ p).1 (Nat.floor_le (div_pos pos p).le)
  have h3 := (div_lt_iff₀ p).1 (Nat.lt_floor_add_one (C / |degree u|))
  refine h3.not_ge (mod_cast le (⌊C / |degree u|⌋₊ + 1) (le_of_mul_le_mul_right ?_ p))
  push_cast at h1 ⊢; nlinarith

theorem HasLevel.degree_eq (hu : HasLevel N u) (hd : displacement u = 0) : degree u = 0 := by
  obtain ⟨C, -, hC⟩ := exists_abs_degree_le_displacement K n
  simpa [hd] using hC u (hu.of_dvd (one_dvd N)) (by simp [hd])

variable (K n) in
theorem eventually_abs_degree_near_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ u ∈ near K n N, |degree u| ≤ ε * (N * displacement u) := by
  obtain ⟨C, -, hC⟩ := exists_abs_degree_le_displacement K n
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 4 (C / ε))] with N hN u hu
  rw [max_le_iff, div_le_iff₀ hε] at hN
  have d0 := displacement_nonneg u
  nlinarith [hC u (hu.1.of_dvd (one_dvd N)) (by nlinarith [hu.2, hN.1]), hN.2]

variable (K n) in
theorem exists_abs_degree_ball_le : ∃ c : ℕ, ∀ N ≥ 2, ∀ g ∈ ball K n N, |degree g| ≤ c * Real.log N := by
  let e := n.factorial + 2 * n
  refine ⟨e * Fintype.card (AutomorphicRepresentationsGL.RP K) + e * 2 * Fintype.card (AutomorphicRepresentationsGL.CP K), fun N hN => ?_⟩
  suffices key : ∀ g ∈ ball K n N, -degree g ≤ _ from fun g hg =>
    abs_le'.2 ⟨by simpa only [degree_inv, neg_neg] using key _ (inv_mem_ball hg), key g hg⟩
  intro g hg
  obtain ⟨y, deg, val⟩ : ∃ y : G K n, degree y = degree g ∧ y.val = N • g.val := by
    refine ⟨rat K (GeneralLinearGroup.scalar _ (.mk0 (N : K) (Nat.cast_ne_zero.2 (by omega)))) * g, by simp, ?_⟩
    change (LocalHarmonicAnalysis.FlathNumberField.φK K).mapMatrix (N : Matrix (Fin n) (Fin n) K) * g.val = _
    rw [map_natCast, nsmul_eq_mul]
  have inf {R : Type} [NormedField R] (φ : Adele K →+* R) (hφ : ∀ x, ‖φ x‖ ≤ ‖x.1‖) : ‖φ y.val.det‖ ≤ (N : ℝ) ^ e := by
    rw [φ.map_det, val]
    refine (det_le (abv := NormedField.toAbsoluteValue R) (x := (N : ℝ) * N) fun i j => (hφ _).trans
      (norm_nsmul_le.trans (by gcongr; exact (le_archNorm ..).trans hg.1.2))).trans ?_
    rw [Fintype.card_fin, nsmul_eq_mul, pow_add, pow_mul, sq]
    gcongr; exact mod_cast (Nat.lt_pow_self hN).le
  have fin (v) : ‖at_ v y.val.det‖ ≤ 1 := by
    have := (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K).subtype.map_det (of fun i j => ⟨(y.val i j).2, fun v => val ▸ hg.1.1 v i j⟩)
    exact (this.trans ((RingHom.snd _ _).map_det y.val).symm ▸ Subtype.prop _ : RingHom.snd _ _ y.val.det ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K) v
  rw [← deg, ← Real.exp_le_exp, exp_neg_degree, Real.exp_nat_mul, Real.exp_log (by positivity)]
  refine (mul_le_of_le_one_right (by positivity) (finprod_induction (· ∈ unitInterval) unitInterval.one_mem
    (fun _ _ => unitInterval.mul_mem) fun v => ⟨norm_nonneg _, fin v⟩).2).trans ?_
  calc _ ≤ (∏ _ : AutomorphicRepresentationsGL.RP K, (N : ℝ) ^ e) * ∏ _ : AutomorphicRepresentationsGL.CP K, ((N : ℝ) ^ e) ^ 2 := by
        gcongr with w _ w
        · exact inf (LocalHarmonicAnalysis.FlathNumberField.eR w) fun x => (norm_le_pi_norm x.1.1 w).trans (norm_fst_le x.1)
        · exact inf (LocalHarmonicAnalysis.FlathNumberField.eC w) fun x => (norm_le_pi_norm x.1.2 w).trans (norm_snd_le x.1)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, ← pow_mul, ← pow_add]

theorem oscillation_comp_degree {χ : ℝ → ℂ} {M Y : ℝ} (hχ : ContDiff ℝ ∞ χ) (hY : 0 ≤ Y)
    (le : ∀ i ≤ m, ∀ t, ‖iteratedDeriv i χ t‖ ≤ M * Y ^ i)
    (hN : ∀ u ∈ near K n N, Y * |degree u| ≤ N * displacement u) : HasOscillation N m M fun g : G K n => χ (degree g) := by
  induction m generalizing χ M with
    (have bound (t) : ‖χ t‖ ≤ M := by simpa using le 0 (Nat.zero_le _) t)
  | zero => exact fun _ => bound _
  | succ m ih =>
    refine ⟨fun _ => bound _, fun u hu => ?_⟩
    have shift : ContDiff ℝ ∞ fun t => χ (t + degree u) := by fun_prop
    refine (ih (M := Y * |degree u| * M) (shift.sub hχ) fun i hi t => ?_).congr (by simp)
      (mul_le_mul_of_nonneg_right (hN u hu) ((norm_nonneg _).trans (bound 0)))
    rw [iteratedDeriv_fun_sub (contDiff_infty.1 shift i).contDiffAt (contDiff_infty.1 hχ i).contDiffAt,
      iteratedDeriv_comp_add_const]
    refine (convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (contDiff_infty.1 hχ (i + 1)).differentiable_iteratedDeriv' i x)
      (fun x _ => iteratedDeriv_succ (f := χ) ▸ le (i + 1) (by omega) x) trivial trivial).trans_eq ?_
    simp; ring

variable (K n) in
theorem eventually_oscillation_weight {χ : ℝ → ℂ} {M : ℝ} (hχ : ContDiff ℝ ∞ χ) (hM : 0 < M) (le : ∀ t, ‖χ t‖ ≤ M)
    (bounded : ∀ i, ∃ C, ∀ t, ‖iteratedDeriv i χ t‖ ≤ C) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ x, HasOscillation N m M fun g : G K n => χ (degree g - x) := by
  have ev (i) : ∀ᶠ Y : ℝ in atTop, ∀ t, ‖iteratedDeriv i χ t‖ ≤ M * Y ^ i := by
    rcases eq_or_ne i 0 with rfl | hi
    · exact .of_forall fun _ => by simpa
    obtain ⟨C, hC⟩ := bounded i
    exact (((tendsto_pow_atTop hi).const_mul_atTop hM).eventually_ge_atTop C).mono fun _ h t => (hC t).trans h
  obtain ⟨Y, hY, pos⟩ := (((Set.finite_le_nat m).eventually_all.2 fun i _ => ev i).and (eventually_gt_atTop 0)).exists
  filter_upwards [eventually_abs_degree_near_le K n (inv_pos.2 pos)] with N hN x
  exact oscillation_comp_degree (χ := fun t => χ (t - x)) (by fun_prop) pos.le
    (fun i hi t => by rw [iteratedDeriv_comp_sub_const]; exact hY i hi _) fun u hu => (le_inv_mul_iff₀ pos).1 (hN u hu)

variable (K n) in
theorem eventually_oscillation_test {α : ℝ → ℝ} {M : ℝ} (hα : Weil.IsTest α) (hM : 0 < M) (le : ∀ t, |α t| ≤ M) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ x, HasOscillation N m M fun g : G K n => (α (x - degree g) : ℂ) := by
  have sm : ContDiff ℝ ∞ fun t => (α (-t) : ℂ) := Complex.ofRealCLM.contDiff.comp (hα.1.comp contDiff_neg)
  have supp : HasCompactSupport fun t => (α (-t) : ℂ) := (hα.2.comp_homeomorph (.neg ℝ)).comp_left Complex.ofReal_zero
  simpa only [neg_sub] using eventually_oscillation_weight K n sm hM (fun t => by simpa using le _) (fun i => by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
      (contDiff_infty.1 sm i).continuous_iteratedFDeriv'.bounded_above_of_compact_support (supp.iteratedFDeriv i)) m

section

variable {R : Type} [CommRing R]

theorem val_levi (g : GL (Fin k) R × GL (Fin l) R) :
    (levi g).val = (fromBlocks g.1.val 0 0 g.2.val).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl

theorem val_levi_sub_one (g : GL (Fin k) R × GL (Fin l) R) : (levi g).val - 1 =
    (fromBlocks (g.1.val - 1) 0 0 (g.2.val - 1)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [← Units.val_one, ← map_one (levi (R := R) (k := k) (l := l))]
  ext i j
  simp only [Matrix.sub_apply, val_levi, submatrix_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp [-fromBlocks_one]

theorem det_levi (g : GL (Fin k) R × GL (Fin l) R) : (levi g).val.det = g.1.val.det * g.2.val.det := by
  simp [val_levi]

theorem dual_levi (g : GL (Fin k) R × GL (Fin l) R) : dual (levi g) = levi (dual g.1, dual g.2) := Units.ext <| by
  rw [val_dual, ← map_inv, val_levi, transpose_submatrix, fromBlocks_transpose]; rfl

theorem map_levi {S : Type} [CommRing S] (φ : R →+* S) (g : GL (Fin k) R × GL (Fin l) R) :
    GeneralLinearGroup.map φ (levi g) = levi (GeneralLinearGroup.map φ g.1, GeneralLinearGroup.map φ g.2) := Units.ext <| by
  change (levi g).val.map φ = _
  rw [val_levi, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ φ.map_zero, Matrix.map_zero _ φ.map_zero]; rfl

end

theorem rat_levi (γ : GL (Fin k) K × GL (Fin l) K) : rat K (levi γ) = levi (rat K γ.1, rat K γ.2) := map_levi _ γ

@[simp] theorem degree_levi (g : G K k × G K l) : degree (levi g) = degree g.1 + degree g.2 := by
  conv_lhs => rw [← Prod.fst_mul_snd g, map_mul, degree_mul]
  exact congrArg₂ _ (degree_congr (by simp [det_levi])) (degree_congr (by simp [det_levi]))

section

variable {x : Matrix (Fin k) (Fin k) (Adele K)} {y : Matrix (Fin l) (Fin l) (Adele K)} {a : G K k} {b : G K l}

private theorem forall_blocks (P : Adele K → Prop) (h0 : P 0) (hx : ∀ i j, P (x i j)) (hy : ∀ i j, P (y i j)) (i j) :
    P (fromBlocks x 0 0 y i j) := by
  rcases i with i | i <;> rcases j with j | j <;> simp [*]

private theorem archNorm_blocks {c : ℝ} (hx : archNorm x ≤ c) (hy : archNorm y ≤ c) :
    archNorm ((fromBlocks x 0 0 y).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) ≤ c := by
  refine (archNorm_le_iff ((archNorm_nonneg x).trans hx)).2 fun i => ?_
  simp only [submatrix_apply]
  rcases finSumFinEquiv.symm i with i | i
  · simpa [Fin.sum_univ_add] using (sum_le_archNorm x i).trans hx
  · simpa [Fin.sum_univ_add] using (sum_le_archNorm y i).trans hy

theorem displacement_levi_le {c : ℝ} (ha : displacement a ≤ c) (hb : displacement b ≤ c) : displacement (levi (a, b)) ≤ c := by
  rw [displacement, val_levi_sub_one]; exact archNorm_blocks ha hb

protected theorem HasLevel.levi (ha : HasLevel N a) (hb : HasLevel N b) : HasLevel N (levi (a, b)) :=
  ⟨fun v i j => by
    rw [val_levi_sub_one]
    exact forall_blocks (‖at_ v ·‖ ≤ ‖(N : v.adicCompletion K)‖) (by simp) (ha.le v) (hb.le v) _ _,
   fun v i j => forall_blocks (‖at_ v ·‖ ≤ 1) (by simp) (ha.inv v) (hb.inv v) _ _⟩

theorem levi_mem_ball (ha : a ∈ ball K k N) (hb : b ∈ ball K l N) : levi (a, b) ∈ ball K (k + l) N :=
  have key {a : G K k} {b : G K l} (ha : SizeLE N a.val) (hb : SizeLE N b.val) : SizeLE N (levi (a, b)).val :=
    ⟨fun v _ _ => forall_blocks (fun x => ‖at_ v (N • x)‖ ≤ 1) (by simp) (ha.1 v) (hb.1 v) _ _, archNorm_blocks ha.2 hb.2⟩
  ⟨key ha.1 hb.1, key ha.2 hb.2⟩

end

theorem HasOscillation.levi_left {M : ℝ} {F : G K (k + l) → ℂ} (hF : HasOscillation N m M F) (b : G K l) : HasOscillation N m M fun a => F (levi (a, b)) :=
  hF.comp _ fun u hu => ⟨levi (u, 1), hu.1.levi (.one N),
    by gcongr; exact displacement_levi_le le_rfl (by simp [displacement_nonneg]), fun _ => by simp [← map_mul]⟩

theorem HasOscillation.levi_right {M : ℝ} {F : G K (k + l) → ℂ} (hF : HasOscillation N m M F) (a : G K k) : HasOscillation N m M fun b => F (levi (a, b)) :=
  hF.comp _ fun u hu => ⟨levi (1, u), (HasLevel.one N).levi hu.1,
    by gcongr; exact displacement_levi_le (by simp [displacement_nonneg]) le_rfl, fun _ => by simp [← map_mul]⟩

end FontaineMazurTheory.Automorphy
