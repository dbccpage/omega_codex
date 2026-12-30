import Gln.Reciprocity.FontaineMazur.DeRham.Sections.RiemannRoch.Defs
import Gln.Reciprocity.FontaineMazur.JetTransfer.Curve.HarderNarasimhanLattice
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.DisjointDepthLattice
import Gln.Reciprocity.FontaineMazur.Ground.Slope.LatticeHarderNarasimhan
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Integral

noncomputable section

open Filter Topology MetricLattice RealFiltration

namespace FontaineMazurTheory.DeRham.Dimension

open Cover

variable {Λ : DepthSpace} {E W B : Bundle Λ} {ι : Type*} {P : PrimeDepths Λ} {s : Finset ι} {a : ι → ℝ} {d R b : ℝ}
  {K : Type} [Group K] [SheetGroup K] {law : FrobeniusLaw K} {V : Cover.Places P law} {S : (Pt K → ℝ) → E.Sub}
  {D : ι → Pt K → ℝ} {y : ι → RealFiltration W.Sub} {L L' : Pt K → ℝ} {x : RealFiltration W.Sub} {δ η : Λ} {M N : W.Lat}

theorem twist_le (h : δ ≤ η) (le : M ≤ N) : δ +ᵥ M ≤ η +ᵥ N :=
  (inf_eq_left.1 (by rw [← Bundle.Lat.inf_vadd, inf_eq_left.2 h]) : δ +ᵥ M ≤ η +ᵥ M).trans
    (inf_eq_left.1 (by rw [← Bundle.Lat.vadd_inf, inf_eq_left.2 le]))

theorem step_eq_top (h : const (-R) ≤ x) (le : b ≤ -R) : x.step b = ⊤ := by
  simpa [step_const, le] using RealFiltration.le_def.1 h b

theorem step_eq_bot (h : x ≤ const 0) (lt : 0 < b) : x.step b = ⊥ := by
  simpa [step_const, lt.not_ge] using RealFiltration.le_def.1 h b

theorem le_filtLat_of_red (hδ : 0 ≤ δ) (hx : x.IsBounded R) (le : M ≤ W.o)
    (h : ∀ r ∈ Set.Ioo 0 R, M ≤ (x.step (-r)).red (r • δ)) : M ≤ filtLat δ x := by
  refine (le_filtLat_iff hδ hx).2 fun b => ?_
  rcases le_or_gt 0 b with hb | hb
  · rw [Bundle.Sub.cut_eq _ le_sup_right le_rfl le_rfl]
    exact le_sup_of_le_right (by simpa using twist_le (smul_nonneg hb hδ) le)
  have nonneg : 0 ≤ (-b) • δ := smul_nonneg (by linarith) hδ
  have key : M ≤ (x.step b).red ((-b) • δ) := by
    rcases le_or_gt b (-R) with low | low
    · rwa [hx.top b low, Bundle.Sub.red_top nonneg]
    · simpa only [neg_neg] using h (-b) ⟨by linarith, by linarith⟩
  rw [Bundle.Sub.red, neg_smul, neg_neg] at key
  rw [Bundle.Sub.cut_eq (Y₀ := W.o) _ le_sup_right (sup_le le (by simpa using Bundle.Lat.neg_vadd_le nonneg W.o)) le_rfl]
  exact le_sup_of_le_left (le_inf key le_sup_left)

theorem excess_eq [W.IsNeutral] (M : W.Lat) (b : ℝ) : slopeExcess M.deg ⊥ ⊤ b = M.deg (M.hn.step b) - b * val (M.hn.step b) := by
  simpa [Bundle.Lat.deg] using (M.slopesGE_step_harderNarasimhan b).slopeExcess_eq (M.slopesLE_step_harderNarasimhan b)

theorem le_excess (M : W.Lat) (b : ℝ) {Y : W.Sub} (hY : Y.FinDeg) : M.deg Y - b * val Y ≤ slopeExcess M.deg ⊥ ⊤ b := by
  simpa [Bundle.Lat.deg] using le_slopeExcess M.deg b hY bot_le le_top

theorem continuous_excess (M : W.Lat) : Continuous (slopeExcess M.deg ⊥ ⊤) :=
  continuous_slopeExcess M.deg (by constructor <;> simp)

theorem sections_anti (h : IsPrecurve V d S) (hL : IsDivisor L) {r r' : ℝ} (hr : 0 ≤ r) (le : r ≤ r') : S (r' • L) ≤ S (r • L) :=
  h.anti (hL.smul hr) (hL.smul (hr.trans le)) (smul_le_smul_of_nonneg_right le hL.nonneg)

open MeasureTheory in
theorem le_val_condition [IsSpace W] (h : IsPrecurve V d S) (t : Tensor E W B) (hL : IsDivisor L) (nonpos : x ≤ const 0) :
    d + deg L * x.mean ≤ d * val (condition t S L x) := by
  have := x.isProbabilityMeasure_law (IsSpace.dim_eq (W := W))
  have mono : Monotone fun b : ℝ => S (max (-b) 0 • L) := fun _ _ le =>
    sections_anti h hL (le_max_right ..) (max_le_max_right _ (neg_le_neg le))
  have le : t.along x (fun b => S (max (-b) 0 • L)) ≤ condition t S L x := iSup_le fun b =>
    le_iSup₂_of_le (max (-b) 0) (le_max_right ..) (inf_le_inf_left _ (t.right_mono (x.antitone_step (neg_le.1 (le_max_left ..)))))
  have null : x.law (Set.Ioi 0) = 0 := (measureReal_eq_zero_iff).1 <| by
    rw [law_real_Ioi, show ⨆ b ∈ Set.Ioi (0 : ℝ), x.step b = ⊥ from iSup₂_eq_bot.2 fun b hb => step_eq_bot nonpos hb,
      Bundle.val_bot]
  have int := (x.memLp_law.integrable one_le_two).const_mul (deg L)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (val_mono le) h.pos.le)
  rw [t.val_along x mono, ← integral_const_mul]
  calc _ = ∫ b, d + deg L * b ∂x.law := by
        rw [integral_add (integrable_const d) int, integral_const_mul, integral_law]; simp
    _ ≤ _ := integral_mono_ae ((integrable_const d).add int) (mono.integrable_val.const_mul d) <| by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 null] with b hb
      have hb : 0 ≤ -b := neg_nonneg.2 (not_lt.1 hb)
      have := h.le_val (hL.smul hb)
      rw [deg_smul] at this
      rw [max_eq_left hb]
      linarith

def cap (s : Finset ι) (D : ι → Pt K → ℝ) (a : ι → ℝ) : Pt K → ℝ := (∑ i ∈ s, a i) • ∑ i ∈ s, D i

variable (m : IsMarked s D y a) (h : IsWeakCurve V d S) (t : Tensor E W B) (X : Scales ℕ) [X.IsFar]
include m

theorem isDivisor_cap : IsDivisor (cap s D a) := (IsDivisor.sum m.divisor).smul (Finset.sum_nonneg m.nonneg)

theorem filtrationInLimit_nonpos : ∀ i ∈ s, (X.farLimit W).filtrationInLimit (y i) ≤ 0 := fun i hi => RealFiltration.le_def.2 fun b => by
  rw [Scales.BundleLimit.step_filtrationInLimit₂]
  rcases le_or_gt b 0 with hb | hb
  · exact le_top.trans (Pairing.isBounded_zero.top b (by linarith)).ge
  · simp only [step_eq_bot (m.mem i hi).2 hb, BotHomClass.map_bot, bot_le]

theorem isBounded_filtrationInLimit₂ {i} (hi : i ∈ s) (le : a i ≤ R) : ((X.farLimit W).filtrationInLimit (y i)).IsBounded R := by
  have hR := (m.nonneg i hi).trans le
  lift R to NNReal using hR
  convert ((X.farLimit W).filtrationInLimit (y i)).isBounded_truncate R using 1
  ext b
  rw [step_truncate, Scales.BundleLimit.step_filtrationInLimit₂]
  split_ifs with h1 h2
  · rw [step_eq_top (m.mem i hi).1 (by linarith), TopHomClass.map_top]
  · rfl
  · rw [step_eq_bot (m.mem i hi).2 (by linarith [R.coe_nonneg]), BotHomClass.map_bot]

theorem all_bounded : ∀ i ∈ s, ((X.farLimit W).filtrationInLimit (y i)).IsBounded (∑ i ∈ s, a i) :=
  fun _ hi => isBounded_filtrationInLimit₂ m X hi (Finset.single_le_sum m.nonneg hi)

variable [law.Along X]

omit m [X.IsFar] in
theorem farDepth_disjoint (hL : IsDivisor L) (hL' : IsDivisor L') (apart : ∀ x, L x = 0 ∨ L' x = 0) :
    X.farDepth V L ⊓ X.farDepth V L' = 0 := by
  rw [← X.farDepth_inf V hL.integrable hL'.integrable, ← X.farDepth_zero V]
  congr 1
  ext x
  rcases apart x with e | e <;> simp [e, show 0 ≤ L x from hL.nonneg x, show 0 ≤ L' x from hL'.nonneg x]

omit [X.IsFar] in
variable (V) in
theorem depths_apart : Depth.Apart s fun i => X.farDepth V (D i) :=
  ⟨fun i hi => X.farDepth_nonneg V (m.divisor i hi), fun i hi j hj ne =>
    farDepth_disjoint X (m.divisor i hi) (m.divisor j hj) (m.apart i hi j hj ne)⟩

omit [X.IsFar] in
theorem cap_disjoint (hL : IsDivisor L) (avoids : ∀ i ∈ s, ∀ x, L x = 0 ∨ D i x = 0) :
    X.farDepth V (cap s D a) ⊓ X.farDepth V L = 0 :=
  farDepth_disjoint X (isDivisor_cap m) hL fun x => or_iff_not_imp_right.2 fun ne => by
    simp [cap, Finset.sum_eq_zero fun i hi => (avoids i hi x).resolve_left ne]

theorem deg_farLat (Y) : (farLat X V s D y).deg Y =
    Y.deg + ∑ i ∈ s, pairing (X.farDepth V (D i)) (indicator Y) ((X.farLimit W).filtrationInLimit (y i)) := by
  rw [Bundle.Lat.deg, farLat, vol_dataLat (depths_apart V m X) (all_bounded m X)]
  exact congrArg _ (Finset.sum_congr rfl fun i hi =>
    (pairing_indicator_eq_vol ((depths_apart V m X).nonneg i hi) (all_bounded m X i hi) Y).symm)

variable [IsSpace W]
include h

theorem farRank_step_nonpos (hL : IsDivisor L) (le : b ≤ deg L - size (X.farDepth V (cap s D a) ⊓ X.farDepth V L) - d) :
    X.farRank d S t (t.left (S L) ⊓ s.inf fun i => condition t S (D i) (y i)) ((farLat X V s D y).hn.step b) ≤ 0 := by
  refine ge_of_tendsto (tendsto_iff_dist_tendsto_zero.1 ((farLat X V s D y).hn.tendsto_step_nhdsLT b)) ?_
  filter_upwards [self_mem_nhdsWithin] with c (lt : c < b)
  refine (h.farRank_le_add t _ _ ((farLat X V s D y).hn.step c)).trans (add_le_of_nonpos_of_le ?_ (Transfer.relVal_le_dist_sub ..))
  have apart := depths_apart V m X
  have R0 := Finset.sum_nonneg m.nonneg
  have eq : X.farDepth V (cap s D a) = (∑ i ∈ s, a i) • ∑ i ∈ s, X.farDepth V (D i) := by
    rw [cap, X.farDepth_smul V _ (IsDivisor.sum m.divisor).integrable, X.farDepth_sum V fun i hi => (m.divisor i hi).integrable]
  have bounded : (farLat X V s D y).BoundedBy (X.farDepth V (cap s D a)) := eq ▸ boundedBy_dataLat apart (all_bounded m X) R0
  have below {M} : M ≤ farLat X V s D y ↔ _ := le_dataLat_iff (Y := M) apart (all_bounded m X) (filtrationInLimit_nonpos m X)
  generalize X.farDepth V (cap s D a) = δ at le eq bounded
  generalize farLat X V s D y = M at bounded below
  have L0 := X.farDepth_nonneg V hL
  obtain ⟨η, hη, deep⟩ : ∃ η, 0 < η ∧ δ + X.farDepth V L ≤ η := ⟨X.ballDepth V 1 1 ⊔ _,
    lt_sup_of_lt_left (X.ballDepth_pos V 1 one_pos), le_sup_right⟩
  have shift : δ ⊓ X.farDepth V L - X.farDepth V L = (δ - X.farDepth V L) ⊓ 0 := by rw [inf_sub, sub_self]
  refine Transfer.farRank_nonpos (c := deg L - size (δ ⊓ X.farDepth V L) - c) h X t hη
    ⟨(δ ⊓ X.farDepth V L - X.farDepth V L) +ᵥ M, ?_, ?_⟩ (fun N hN => ?_) (by linarith) ?_
  · refine le_trans ?_ (twist_le (sub_le_sub_right (le_inf bounded.nonneg L0) _) bounded.ge)
    rw [vadd_vadd]
    exact twist_le ((neg_le_neg deep).trans_eq (by abel)) le_rfl
  · exact (twist_le (sub_nonpos.2 inf_le_right) (below.1 le_rfl).1).trans_eq (zero_vadd ..)
  · change _ ≤ _ +ᵥ M
    rw [shift, Bundle.Lat.inf_vadd, zero_vadd]
    refine le_inf ((hN L ⊥ hL ((le_add_of_nonneg_left bounded.nonneg).trans deep) (le_sup_of_le_left inf_le_left)).trans ?_)
      (below.2 ⟨N.le, fun i hi => le_filtLat_of_red (apart.nonneg i hi) (all_bounded m X i hi) N.le fun r hr => ?_⟩)
    · refine le_trans ?_ (twist_le le_rfl bounded.ge)
      rw [BotHomClass.map_bot, Bundle.Sub.red_bot, vadd_vadd]
      exact twist_le (le_of_eq (by abel)) le_rfl
    have := hN (r • D i) ((y i).step (-r)) ((m.divisor i hi).smul hr.1.le)
    rw [X.farDepth_smul V r (m.divisor i hi).integrable] at this
    refine this (le_trans ?_ ((le_add_of_nonneg_right L0).trans deep)) (inf_le_right.trans ((Finset.inf_le hi).trans
      (iSup₂_le fun r' _ => (le_total r r').elim
        (fun le => le_sup_of_le_left (inf_le_left.trans (t.left_mono (sections_anti h.toIsPrecurve (m.divisor i hi) hr.1.le le))))
        fun le => le_sup_of_le_right (inf_le_right.trans (t.right_mono ((y i).antitone_step (neg_le_neg le)))))))
    rw [eq]
    exact (smul_le_smul_of_nonneg_right hr.2.le (apart.nonneg i hi)).trans
      (smul_le_smul_of_nonneg_left (Finset.single_le_sum apart.nonneg hi) R0)
  refine ⟨le_top, M.finDeg_step_harderNarasimhan c, .top, fun hY h1 h2 => ?_⟩
  have := (M.slopesLE_step_harderNarasimhan c).bound hY h1 h2
  simp only [Bundle.Lat.deg, Bundle.Lat.vadd_vol, size_sub, X.size_farDepth V hL.integrable] at this ⊢
  linarith

theorem val_sub_le (hL : IsDivisor L) (hL' : IsDivisor L')
    (le : b ≤ deg L - size (X.farDepth V (cap s D a) ⊓ X.farDepth V (L + L')) - d) :
    d * val (t.left (S L) ⊓ s.inf fun i => condition t S (D i) (y i)) -
      d * val (t.left (S (L + L')) ⊓ s.inf fun i => condition t S (D i) (y i)) ≤
      slopeExcess (farLat X V s D y).deg ⊥ ⊤ b - slopeExcess (farLat X V s D y).deg ⊥ ⊤ (b + deg L') := by
  have rank {L b} := farRank_step_nonpos (L := L) (b := b) m h t X
  generalize (s.inf fun i => condition t S (D i) (y i)) = U at rank
  generalize farLat X V s D y = M at rank
  have lim (c : ℝ) : Tendsto (fun n : ℕ => slopeExcess M.deg ⊥ ⊤ (c - deg L' / n)) atTop (𝓝 (slopeExcess M.deg ⊥ ⊤ c)) :=
    ((continuous_excess M).tendsto c).comp (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (deg L')).const_sub c)
  refine ge_of_tendsto ((lim _).sub (lim _)) ?_
  filter_upwards [eventually_gt_atTop 0] with n pos
  let g (k : ℕ) := d * val (t.left (S (L + (k / n : ℝ) • L')) ⊓ U) - slopeExcess M.deg ⊥ ⊤ (b + k / n * deg L' - deg L' / n)
  suffices step : ∀ k ∈ Finset.range n, 0 ≤ g (k + 1) - g k by
    have := Finset.sum_nonneg step
    rw [Finset.sum_range_sub] at this
    simp only [g, div_self (Nat.cast_ne_zero.2 pos.ne' : (n : ℝ) ≠ 0), Nat.cast_zero, zero_div, zero_smul, one_smul, zero_mul,
      one_mul, add_zero] at this
    linarith
  intro k hk
  have part : IsDivisor ((k / n : ℝ) • L') := hL'.smul (by positivity)
  have piece : IsDivisor ((1 / n : ℝ) • L') := hL'.smul (by positivity)
  have overlap := size_mono (inf_le_inf_left (X.farDepth V (cap s D a)) (X.farDepth_mono V (hL.add part).integrable
    (hL.add hL').integrable (add_le_add le_rfl (smul_le_of_le_one_left hL'.nonneg
      (div_le_one_of_le₀ (Nat.cast_le.2 (Finset.mem_range_le hk)) n.cast_nonneg)))))
  have h1 := rank (b := b + k / n * deg L') (hL.add part) (by rw [deg_add hL.integrable part.integrable, deg_smul]; linarith)
  have h2 := (h.relVal_le_mul_farRank (X := X) t (hL.add part) piece _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_of_nonpos_right h1) (MeasureTheory.integral_nonneg piece.nonneg))
  have h3 := le_excess M (b + k / n * deg L' - deg L' / n) (M.finDeg_step_harderNarasimhan (b + k / n * deg L'))
  rw [inf_eq_left.2 inf_le_left, relVal, inf_right_comm,
    inf_eq_right.2 (t.left_mono (h.toIsPrecurve.add_le_left (hL.add part) piece)), deg_smul, add_assoc, ← add_smul, ← add_div] at h2
  simp only [g, Nat.cast_succ]
  rw [show b + (k + 1) / n * deg L' - deg L' / n = b + k / n * deg L' by ring, excess_eq M (b + k / n * deg L')]
  linear_combination h2 + h3

theorem excess_le_val (room : ∑ i ∈ s, a i * deg (D i) ≤ d) :
    slopeExcess (farLat X V s D y).deg ⊥ ⊤ (-d) ≤ d * val (s.inf fun i => condition t S (D i) (y i)) := by
  have one : B.dim = 1 := by rw [t.dim_eq, h.dim_eq, IsSpace.dim_eq (W := W), one_mul]
  have count : ∀ u ⊆ s, d + ∑ i ∈ u, deg (D i) * (y i).mean ≤ d * val (u.inf fun i => condition t S (D i) (y i)) := fun u => by
    induction u using Finset.cons_induction with
    | empty => simp [one]
    | cons i u _ ih =>
      rw [Finset.cons_subset, Finset.sum_cons, Finset.inf_cons]
      intro ⟨hi, le⟩
      have := h.pos
      have top := (val_mono (le_top (a := condition t S (D i) (y i) ⊔ u.inf fun i => condition t S (D i) (y i)))).trans_eq one
      linear_combination ih le + le_val_condition h.toIsPrecurve t (m.divisor i hi) (m.mem i hi).2 + d * top -
        d * val_sup_add_val_inf (condition t S (D i) (y i)) (u.inf fun i => condition t S (D i) (y i))
  have nonpos := Bundle.IsNeutral.deg_nonpos ((farLat X V s D y).finDeg_step_harderNarasimhan (-d))
  rw [excess_eq]
  generalize (farLat X V s D y).hn.step (-d) = Y at nonpos
  have eq : dist Y ⊤ = 1 - val Y := by simp [dist_eq_relVal_add_relVal, relVal, IsSpace.dim_eq (W := W)]
  have each : ∀ i ∈ s, pairing (X.farDepth V (D i)) (indicator Y) ((X.farLimit W).filtrationInLimit (y i)) ≤
      deg (D i) * (y i).mean + a i * deg (D i) * dist Y ⊤ := fun i hi => by
    have hδ := X.farDepth_nonneg V (m.divisor i hi)
    have hx := isBounded_filtrationInLimit₂ m X hi le_rfl
    have := le_of_abs_le ((boundedBy_filtLat hδ hx (m.nonneg i hi)).abs_vol_sub_le Y ⊤)
    rw [Bundle.Lat.vol_top, val_filtLat hδ hx, size_smul, X.size_farDepth V (m.divisor i hi).integrable,
      Scales.BundleLimit.mean_filtrationInLimit] at this
    rw [pairing_indicator_eq_vol hδ hx]
    linarith
  have total := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at total
  rw [deg_farLat m X]
  linear_combination total + nonpos + count s subset_rfl + dist Y ⊤ * room + d * eq

variable (hL : IsDivisor L) (avoids : ∀ i ∈ s, ∀ x, L x = 0 ∨ D i x = 0)
include hL avoids

theorem farRank_nonpos :
    X.farRank d S t (t.left (S L) ⊓ s.inf fun i => condition t S (D i) (y i)) ((farLat X V s D y).hn.step (deg L - d)) ≤ 0 :=
  farRank_step_nonpos m h t X hL (by simp [cap_disjoint m X hL avoids])

theorem val_le : d * val (t.left (S L) ⊓ s.inf fun i => condition t S (D i) (y i)) ≤
    slopeExcess (farLat X V s D y).deg ⊥ ⊤ (deg L - d) := by
  refine ge_of_tendsto ((continuous_excess _).continuousWithinAt (s := Set.Iio (deg L - d))) ?_
  filter_upwards [self_mem_nhdsWithin] with b (lt : b < _)
  have δ0 := X.farDepth_nonneg V (isDivisor_cap m)
  obtain ⟨c, c0, int, eq, small⟩ := exists_base_apart V X δ0 h.pos.le (sub_pos.2 lt)
  have hc : IsDivisor (base c : Pt K → ℝ) := ⟨fun _ => c0 _, Pt.integrable_iff.2 (int.comp_fst _)⟩
  have overlap : X.farDepth V (cap s D a) ⊓ X.farDepth V (L + base c) ≤ X.farDepth V (cap s D a) ⊓ X.farDepth V (base c) := by
    refine le_inf inf_le_left ((inf_le_inf_right _ (le_add_of_nonneg_right (X.farDepth_nonneg V hc))).trans_eq ?_)
    rw [X.farDepth_add V hL.integrable hc.integrable, ← inf_add, cap_disjoint m X hL avoids, zero_add]
  have key := val_sub_le (b := b) m h t X hL hc (by linarith [size_mono overlap])
  rw [bot_unique ((h.toIsPrecurve.add_le_right hL hc).trans_eq (h.toIsPrecurve.base_eq_bot int c0 eq.ge)), BotHomClass.map_bot,
    bot_inf_eq, Bundle.val_bot] at key
  have := le_excess (farLat X V s D y) (b + deg (base c : Pt K → ℝ)) .bot
  simp only [Bundle.Lat.deg, Bundle.Sub.deg_bot, Bundle.Lat.vol_bot, Bundle.val_bot] at this
  linarith

theorem val_eq (room : ∑ i ∈ s, a i * deg (D i) ≤ d) : d * val (t.left (S L) ⊓ s.inf fun i => condition t S (D i) (y i)) =
    slopeExcess (farLat X V s D y).deg ⊥ ⊤ (deg L - d) := by
  have key := val_sub_le (L := 0) (b := -d) m h t X ⟨le_rfl, MeasureTheory.integrable_zero ..⟩ hL
    (by simp [cap_disjoint m X hL avoids, Cover.deg])
  rw [zero_add, h.toIsPrecurve.map_zero, TopHomClass.map_top, top_inf_eq, neg_add_eq_sub] at key
  exact (val_le m h t X hL avoids).antisymm (by linarith [excess_le_val m h t X room])

end FontaineMazurTheory.DeRham.Dimension
