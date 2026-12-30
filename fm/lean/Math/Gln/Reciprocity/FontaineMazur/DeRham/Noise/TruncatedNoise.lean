import Gln.Reciprocity.FontaineMazur.DeRham.Noise.Projection

noncomputable section

open Function (Bijective)
open Filter Real Set CatZeroCone EuclideanCone FontaineMazurTheory.Registers FontaineMazurTheory.Registers.Point FontaineMazurTheory.DeRham.Tate
open scoped NNReal

namespace FontaineMazurTheory.DeRham.TruncatedTateFiltrationsNoise

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {V Z ι : Type} [AddCommGroup V] [Finite V] [Finite Z] [Nonempty Z]
  [Fintype ι] {δ : Λ} {h : ℝ}

theorem htLE_lift (f : Z → V) {y : Point G Z} (ht : HtLE y.filt h) : HtLE (lift f y).filt h := by
  have : HtLE (sum (block G V 1) y).filt (0 + h) :=
    ((htLE_point _).filt (G.perm _)).coneAdd (ht.filt (G.perm _))
  exact (this.mono (zero_add h).le).filt (G.perm _)

theorem defect_raise (hδ : 0 ≤ δ) (f : Z → V) (y y' : Point G Z) :
    defect δ (lift f y).filt (lift f y').filt = defect δ y.filt y'.filt := by
  have (y : Point G Z) : ‖lift f y‖ ^ 2 = ‖block G V 1‖ ^ 2 + ‖y‖ ^ 2 :=
    (congrArg (· ^ 2) (G.points.norm_relabel _ _)).trans (G.points.norm_sum_sq _ _)
  simp only [defect, norm_filt, this]
  rw [lift, lift, pairing_relabel hδ, Point.pairing_sum hδ, pairing_self hδ, norm_filt]; ring

omit [Registers G] in
theorem defect_nnreal_smul (hδ : 0 ≤ δ) (a : ℝ≥0) (x y : RealFiltration G.Sub) :
    defect δ (a • x) (a • y) = a * defect ((a : ℝ) • δ) x y := by
  simp only [defect, pairing_smul_left hδ, pairing_smul_right hδ, EuclideanCone.norm_smul, size_smul]; ring

omit [Finite V] [Finite Z] [Nonempty Z] in
theorem scale_eq_prodCongr [AddCommGroup Z] {q : ℕ} (hV : Bijective fun v : V => q • v) (hZ : Bijective fun v : Z => q • v) :
    scale (V × Z) q = (scale V q).prodCongr (scale Z q) := Equiv.ext fun p => by
  rw [scale_apply (hV.prodMap hZ)]
  ext <;> simp [scale_apply hV, scale_apply hZ]

theorem bijective_entries {M q : ℕ} [NeZero M] (h : q.Coprime M) : Bijective fun v : ι → ZMod M => q • v :=
  Nat.Coprime.nsmul_right_bijective (by rw [Nat.card_fun, Nat.card_zmod]; exact h.symm.pow_left _)

theorem exists_dist_truncate_cut_le : ∃ T > (0 : ℝ), ∀ {Λ : DepthSpace} {G : Ground Λ} [Registers G] {V Z : Type}
    [AddCommGroup V] [Finite V] [Finite Z] [Nonempty Z] (f : Z → V) {y : Point G Z} {t : ℝ} {R : ℝ≥0},
    0 < t → 0 < R → Near y.filt 0 t → ‖block G Z 1‖ ≤ t →
    dist (Point.filt (cut G.points f y)) ((Point.filt (cut G.points f y)).truncate R) ≤ T * t ^ 2 / R := by
  obtain ⟨T, pos, hT⟩ := Boxes.exists_isBounded_near_point
  refine ⟨6 * (1 + 2 * T), by positivity, fun {Λ G _ V Z _ _ _ _} f y t R ht hR near le => ?_⟩
  have hR' : (0 : ℝ) < R := hR
  obtain ⟨r, hr, eq⟩ : ∃ r > (0 : ℝ), R = (1 + 2 * T) * r * t := ⟨R / ((1 + 2 * T) * t), by positivity, by field_simp⟩
  have blocks (c : ℝ) (le : ‖block G Z c‖ ≤ t) : Within (block G Z c).filt 0 (T * r * t) (t / r) := by
    have : Within (block G Z c).filt 0 (T * ‖block G Z c‖ ^ 2 / (t / r)) (t / r) := hT _ (by positivity)
    refine this.mono ?_ le_rfl
    have := EuclideanCone.norm_nonneg (block G Z c)
    grw [le]; field_simp; rfl
  have le' : ‖block G Z (-1)‖ ≤ t := le.trans' <| le_of_sq_le_sq
    ((G.points.norm_neg_sq (Ω := Z)).trans (G.points.norm_whole_sq Z).symm).le (EuclideanCone.norm_nonneg _)
  have sum := Within.coneAdd (near r hr) (blocks _ le')
  rw [coneAdd_zero] at sum
  have hz : Within (lift f y ∔ block G _ (-1)).filt 0 (r * t + T * r * t) (t / r + t / r) := by
    have : lift f y ∔ block G _ (-1) = relabel (slide f).symm (Point.sum 0 (y ∔ block G Z (-1))) :=
      raise_coneAdd_neg G.points f y
    rw [this, ← read_std, relabel_read, zero_sum_read]
    exact sum.perm _
  refine (dist_truncate_project_le hz (blocks _ le) (by linarith)).trans (le_of_eq ?_)
  rw [eq]; field_simp; ring

variable {P : PrimeDepths Λ} {M w k : ℕ} [NeZero M] {C n D μ₀ μ : ℝ} {I : Set ℝ} {Y : ℝ → Point G (ι → ZMod M)}

theorem log_card_seeds_le (hY : IsTate P w C n D I Y) (hn : 0 ≤ n) (le : n ≤ D) :
    log (Nat.card (ι → ZMod M)) ≤ Nat.card ι * (1 + |C|) * D := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.cast_pow, log_pow, mul_assoc]
  gcongr
  nlinarith [hY.log_le, le_abs_self C, abs_nonneg C]

theorem exp_le_side (hY : IsTate P w C n D I Y) : exp D ≤ M :=
  (le_log_iff_exp_le (mod_cast NeZero.pos M)).1 hY.le_log

theorem mul_mem_range (k : ℕ) (h : μ ∈ Icc μ₀ (exp n * μ₀)) : k * μ ∈ Icc (k * μ₀) (exp n * (k * μ₀)) :=
  ⟨by grw [h.1], by grw [h.2, mul_left_comm]⟩

theorem agrees_raise (hY : IsTate P w C n D I Y) (hk : 0 < k) (pos : 0 < μ) (mem : k * μ ∈ I) (ξ : ι → V) {q : ℕ}
    (card : log (Nat.card V) ≤ exp n) (primes : ∀ p : ℕ, p.Prime → p ∣ Nat.card V → p ≤ exp n) (prime : q.Prime)
    (large : 3 < q) (le : q ≤ exp n) (coprime : q.Coprime (Nat.card V)) :
    Agrees (μ • P q) (2 * k + 1) (lift (seed ξ) ((k : ℝ≥0) • Y (q * (k * μ))) ∔ block G _ (-1)).filt
      (relabel ((scale V (q ^ w)).prodCongr (scale _ (q ^ w))) (lift (seed ξ) ((k : ℝ≥0) • Y (k * μ))) ∔
        block G _ (-1)).filt := by
  have hδ : 0 ≤ μ • P q := smul_nonneg pos.le (P.nonneg q)
  have on : OnVar (Y (k * μ)) := hY.dependsOnVar _ mem
  refine .trans (y := (lift (seed ξ) ((k : ℝ≥0) • times (q ^ w) (Y (k * μ))) ∔ block G _ (-1)).filt)
    (.of_defect hδ (by positivity) ?_) (.symm (.of_dist hδ ?_))
  · rw [defect_coneAdd_neg hδ, defect_raise hδ, filt_smul, filt_smul, defect_nnreal_smul hδ, smul_smul, size_smul,
      P.size_eq prime, NNReal.coe_natCast]
    grw [hY.congruent _ mem q prime large]
    linarith [show 0 ≤ k ^ 2 * μ * log q by positivity]
  · have := hY.times_lift _ mem ξ q card primes le coprime (hY.coprime q prime large)
    rw [times, scale_eq_prodCongr (coprime.pow_left w).symm.nsmul_right_bijective
      (bijective_entries ((hY.coprime q prime large).pow_left w))] at this
    exact (G.points.dist_coneAdd_neg _ _).le.trans <| (dist_relabel_raise_smul G.points _ _ _ _ (mod_cast hk)
      (fun a => (on.smul a).controls) fun a => ((on.relabel _).smul a).controls).trans this

variable (ι) in
theorem eventually_isTruncatedTateFamilyNoise (hk : 0 < k) (C₁ : ℝ) : ∀ᶠ C : ℝ in atTop, ∀ {Λ : DepthSpace} {G : Ground Λ} [Registers G]
    {P : PrimeDepths Λ} {V : Type} [AddCommGroup V] [Finite V] {M w : ℕ} [NeZero M] {n D μ₀ : ℝ}
    {Y : ℝ → Point G (ι → ZMod M)}, IsTate P w C₁ n D (Icc (k * μ₀) (exp n * (k * μ₀))) Y → 1 ≤ n → n ≤ D → 0 < μ₀ →
    log (Nat.card V) ≤ exp n → (∀ p : ℕ, p.Prime → p ∣ Nat.card V → p ≤ exp n) → ∀ ξ : ι → V,
    IsTruncatedTateFamilyNoise (G := G) P ξ w C n D (Icc μ₀ (exp n * μ₀)) fun μ => cut G.points (seed ξ) ((k : ℝ≥0) • Y (k * μ)) := by
  obtain ⟨T, posT, hT⟩ := exists_dist_truncate_cut_le
  obtain ⟨t, t₀, t₁, t₂⟩ : ∃ t > (0 : ℝ), k * C₁ ≤ t ∧ √(Nat.card ι * (1 + |C₁|)) ≤ t :=
    ((eventually_gt_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _))).exists
  have B := sqrt_nonneg (log (Nat.card (ι → Fin 3)))
  filter_upwards [eventually_ge_atTop (2 * t + 2 * √(log (Nat.card (ι → Fin 3)))), eventually_ge_atTop (T * t ^ 2),
    eventually_ge_atTop (k * t), eventually_ge_atTop (16 * t ^ 2), eventually_ge_atTop (16 * t * (2 * k + 1))]
    with C c₁ c₂ c₃ c₄ c₅ Λ G _ P V _ _ M w _ n D μ₀ Y hY hn le pos card primes ξ
  have hD : 0 < D := by linarith
  have on {μ} (h : μ ∈ Icc μ₀ (exp n * μ₀)) : OnVar ((k : ℝ≥0) • Y (k * μ)) :=
    OnVar.smul (hY.dependsOnVar _ (mul_mem_range k h)) _
  have norm {μ} (h : μ ∈ Icc μ₀ (exp n * μ₀)) : ‖(k : ℝ≥0) • Y (k * μ)‖ ≤ t * √n := by
    grw [EuclideanCone.norm_smul, NNReal.coe_natCast, hY.norm_le _ (mul_mem_range k h), ← mul_assoc, t₁]
  have whole : ‖block G (ι → ZMod M) 1‖ ≤ t * √D := by
    grw [← t₂, ← sqrt_mul (by positivity)]
    exact le_sqrt_of_sq_le ((G.points.norm_whole_sq _).le.trans (log_card_seeds_le hY (by linarith) le))
  have both {μ} (h : μ ∈ Icc μ₀ (exp n * μ₀)) : ‖(k : ℝ≥0) • Y (k * μ)‖ + ‖block G (ι → ZMod M) 1‖ ≤ 2 * t * √D := by
    grw [norm h, whole, le]; linarith
  have ht {μ} (h : μ ∈ Icc μ₀ (exp n * μ₀)) : HtLE (lift (seed ξ) ((k : ℝ≥0) • Y (k * μ))).filt (C * D * μ) := by
    have := pos.trans_le h.1
    refine htLE_lift _ (((hY.htLE _ (mul_mem_range k h)).smul k).mono ?_)
    grw [← c₃, ← t₁, NNReal.coe_natCast]; linarith
  refine ⟨fun μ h => contains_cut G.points _ _ _ (fun _ => absorbs_seed (exp_le_side hY)) ?_,
    fun μ h => (norm_cut_le G.points _ _).trans ((both h).trans (by gcongr; linarith)), fun μ h R hR => ?_,
    fun μ h => ((Boxes.heightLE_filtration_proj (ht h)).coneAdd (htLE_point _)).mono (add_zero _).le, fun μ h => ?_,
    fun μ R R' eq => ?_, fun X hX θ hθ s hs => ?_⟩
  · grw [← c₁]
    nlinarith [norm h, one_le_sqrt.2 hn]
  · refine (hT _ (t := t * √D) (by positivity) hR (fun r hr => ?_) whole).trans ?_
    · have := Within.smul (hY.near _ (mul_mem_range k h) r hr) k
      have key : k * (C₁ * √n) ≤ t * √D := by grw [← mul_assoc, t₁, le]
      rw [EuclideanCone.smul_zero, NNReal.coe_natCast] at this
      exact this.mono (by grw [← key, mul_left_comm]) (by grw [← key, ← mul_div_assoc])
    · grw [mul_pow, sq_sqrt hD.le, ← mul_assoc, c₂]
  · refine (move_cut_le G.points _ _ _ ((on h).sum (on h)).controls (exists_seed_add ξ)).trans ?_
    have : G.points.move (slide id) (G.points.sum ((k : ℝ≥0) • Y (k * μ)) ((k : ℝ≥0) • Y (k * μ))) ≤ k * C₁ := by
      rw [Traces.Points.move, ← G.points.smul_sum, G.points.relabel_smul, dist_smul_smul]
      exact mul_le_mul_of_nonneg_left (hY.shear _ (mul_mem_range k h)) (by positivity)
    linarith
  · exact (relabel_cut G.points _ _ (f' := R ∘ seed ξ) R (.refl _) fun _ => rfl).trans
      (relabel_cut G.points _ _ R' (.refl _) fun _ => by simp [seed, eq]).symm
  · have posX := pos.trans_le hX.1
    have posq (q) (hq : q ∈ s) : (0 : ℝ) < q := mod_cast (hs q hq).1.pos
    have key := sum_defect_project_le ((P.apart s).smul (f := fun q : ℕ => X / q) fun q _ => by positivity)
      (z' := fun q => relabel ((scale V (q ^ w)).prodCongr (scale _ (q ^ w))) (lift (seed ξ) ((k : ℝ≥0) • Y (k * (X / q)))))
      (κ := 2 * k + 1) (t := 2 * t * √D) (by positivity) hθ.le (whole.trans (by gcongr; linarith))
      ((dist_raise_whole_le G.points (seed ξ) _).trans (both hX))
      (fun q hq => by
        refine le_trans (le_of_eq ?_) ((dist_raise_whole_le G.points (seed ξ) _).trans (both (hs q hq).2.2.2))
        exact (congrArg _ (G.points.relabel_whole _).symm).trans (G.points.dist_relabel _ _ _))
      (ht hX) (fun q hq => (ht (hs q hq).2.2.2).filt (G.perm _)) fun q hq => by
        obtain ⟨prime, large, coprime, mem⟩ := hs q hq
        have := posq q hq
        have h := agrees_raise hY hk (by positivity) (mul_mem_range k mem) ξ card primes prime large
          (by nlinarith [(le_div_iff₀ this).1 mem.1, hX.2]) coprime
        rwa [show q * (k * (X / q)) = k * X by field_simp] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun q hq => ?_)) (key.trans ?_)
    · rw [smul_smul, ← mul_div_assoc θ, ← defect_coneAdd_neg (smul_nonneg (by positivity) (P.nonneg q)) (project _)]
      exact congrArg (defect _ _) (congrArg (Point.filt (G := G))
        (relabel_cut_eq G.points (seed ξ) ((k : ℝ≥0) • Y (k * (X / q))) (scale V (q ^ w)) (scale _ (q ^ w))))
    · have : 4 * θ * (2 * t * √D) ^ 2 + 8 * (2 * t * √D) * (2 * k + 1) ≤ C * (θ * D + √D) := by
        rw [mul_pow, sq_sqrt hD.le]
        linear_combination θ * D * c₄ + √D * c₅
      calc _ ≤ ∑ q ∈ s, (C * X * ((θ * D + √D) * θ) * (log q / q) + C * X * D * (q : ℝ)⁻¹) + C * D * X := by
            refine add_le_add (Finset.sum_le_sum fun q hq => ?_) le_rfl
            grw [size_smul, P.size_eq (hs q hq).1, this]
            apply le_of_eq; ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Traces.weight]; ring

end FontaineMazurTheory.DeRham.TruncatedTateFiltrationsNoise
