import Gln.Reciprocity.FontaineMazur.DeRham.Sections.RiemannRoch.PositivePartMean
import Gln.Reciprocity.FontaineMazur.Fibres.Continuity
import Gln.Reciprocity.FontaineMazur.Fibres.Mismatch

noncomputable section

open Real Finset Filter Topology MetricLattice RealFiltration
open scoped BigOperators NNReal

namespace FontaineMazurTheory.DeRham.Roch

open Cover Fibres

variable {Λ : DepthSpace} {W : Bundle Λ} [IsSpace W] {P : PrimeDepths Λ} {K : Type} [Fintype K] [Group K] {bad : Finset ℕ}
  {law : ℕ → K → ℝ} (V : PlaceDepths P bad law) {z : Marking K W} {b M R R' δ ε x x' ρ Γ c : ℝ} {p : ℕ}
  {h h' : RealFiltration W.Sub}

theorem dist_filtLat_le_defects {δ : Λ} (hδ : 0 ≤ δ) (bd : h.IsBounded R) (bd' : h'.IsBounded R') (pos : 0 < ε) :
    2 * ε * dist (filtLat δ h) (filtLat δ h') ≤ ε ^ 2 * size δ + (defect δ h h' + defect δ h' h) := by
  have key {h h' : RealFiltration W.Sub} {R R'} (bd : h.IsBounded R) (bd' : h'.IsBounded R') :
      2 * ε * dist (filtLat δ h) (filtLat δ h') ≤ ε ^ 2 * size δ + 2 * defect δ h h' := by
    have : 0 ≤ defect δ h h' := by apply defect_nonneg hδ
    grw [dist_filtLat_le_defect hδ bd bd']
    rw [IsSpace.dim_eq, one_mul, sqrt_mul (size_nonneg hδ)]
    have sq := sq_nonneg (ε * √(size δ) - √(2 * defect δ h h'))
    rw [sub_sq, mul_pow, sq_sqrt (size_nonneg hδ), sq_sqrt (by positivity)] at sq
    linarith
  have := key bd' bd
  rw [dist_comm] at this
  linarith [key bd bd']

theorem expect_dist_le {h : K → RealFiltration W.Sub} {y : K → K → RealFiltration W.Sub} (hδ : 0 ≤ δ) (pos : 0 < ε)
    (bd : ∀ κ, ∃ R, (h κ).IsBounded R) (bd' : ∀ κ g, ∃ R, (y κ g).IsBounded R)
    (le : 𝔼 κ, mismatch V p δ (h κ) (y κ) ≤ δ * log p * ε ^ 2) :
    𝔼 κ, ∑ g, dist (filtLat (δ • V p g) (h κ)) (filtLat (δ • V p g) (y κ g)) ≤ δ * log p * ε := by
  have each κ : 2 * ε * ∑ g, dist (filtLat (δ • V p g) (h κ)) (filtLat (δ • V p g) (y κ g)) ≤
      ε ^ 2 * (δ * log p) + mismatch V p δ (h κ) (y κ) := by
    grw [← sum_size_places_le V p]
    simp only [mul_sum, mismatch]
    rw [← sum_add_distrib]
    exact sum_le_sum fun g _ => by
      simpa using dist_filtLat_le_defects (smul_nonneg hδ (V.nonneg p g)) (bd κ).choose_spec (bd' κ g).choose_spec pos
  have := expect_le_expect (s := univ) fun κ _ => each κ
  rw [← mul_expect, expect_add_distrib, Fintype.expect_const] at this
  exact le_of_mul_le_mul_left (by linarith) (mul_pos two_pos pos)

theorem isBounded_eta_of_le {s : Finset ℕ} {w : ℝ} (size : HasSize b M z) (hb : 0 < b) (carries : Carries s z x)
    (weight : ∑ p ∈ s, log p / p ≤ w) (κ : K) : (eta V b z x κ).IsBounded (w * M) := by
  rw [eta_eq V hb.le carries.mem carries.prime]
  refine ((isBounded_barycentre (apart_depth V hb x _) fun _ _ => size.isBounded _ _).smul _).mono ?_
  rw [sum_size_depth_mul V _ fun _ => M, Real.coe_toNNReal _ (by positivity), inv_mul_cancel_left₀ (by positivity)]
  exact placeSum_le_mul V (fun _ _ => le_rfl) size.nonneg weight

theorem exists_isBounded_eta (size : HasSize b M z) (hb : 0 < b) (x : ℝ) (κ : K) : ∃ R, (eta V b z x κ).IsBounded R :=
  ⟨_, isBounded_eta_of_le V size hb (size.carries x) le_rfl κ⟩

theorem isBounded_eta (size : HasSize b M z) (hb : 0 < b) (one : 1 ≤ M) (spread : Spread 1 x) (κ : K) :
    (eta V b z x κ).IsBounded (M ^ 2) := by
  rw [sq]
  refine isBounded_eta_of_le V size hb (size.carries x) ((spread.sum_le (v := x + log M) le_rfl (by linarith [log_nonneg one])
    fun p hp => ?_).trans (by linarith [log_le_sub_one_of_pos (one_pos.trans_le one)])) κ
  obtain ⟨mem, prime⟩ := mem_filter.1 hp
  have pos : (0 : ℝ) < p := mod_cast prime.pos
  exact ⟨prime, (le_log_iff_exp_le pos).2 (Nat.ceil_le.1 (mem_Icc.1 mem).1),
    (log_le_iff_le_exp pos).2 ((Nat.le_floor_iff (exp_pos _).le).1 (mem_Icc.1 mem).2)⟩

theorem expect_mul_left (f : K → ℝ) (g : K) : 𝔼 κ, f (g * κ) = 𝔼 κ, f κ := Fintype.expect_equiv (.mulLeft g) _ _ fun _ => rfl

variable {V}

theorem abs_limit_sub_le {C : ℕ} {γ l : ℝ} (fibres : HasFibres V W C γ) (sized : HasSize b M z) (hb : 0 < b) (one : 1 ≤ M)
    (hγ : γ ≤ M) (far : M ^ (2 * C) ≤ exp x) (lim : ∀ κ, Tendsto (fun x => meanAbove (eta V b z x κ) c) atTop (𝓝 l)) :
    |l - 𝔼 κ, meanAbove (eta V b z x κ) c| ≤ 1 / M := by
  have sq : M ≤ M ^ 2 := by nlinarith
  have bd := exists_isBounded_eta V sized hb
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt (mul_pos hb (exp_pos x)) (C * (γ + log (M ^ 2)))
  have mean : Tendsto (fun p : ℕ => 𝔼 κ, meanAbove (eta V b z (x + log p) κ) c) atTop (𝓝 (𝔼 _ : K, l)) := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact (tendsto_finset_sum _ fun κ _ => (lim κ).comp
      (tendsto_atTop_add_const_left _ x (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).div_const _
  rw [Fintype.expect_const] at mean
  refine isClosed_Iic.mem_of_frequently_of_tendsto ((Nat.frequently_atTop_iff_infinite.2
    (Nat.infinite_setOf_prime.diff bad.finite_toSet)).mono fun p (hp : p.Prime ∧ p ∉ bad) => ?_) (mean.sub_const _).abs
  have near := fibres.far hb (hγ.trans sq) (sized.mono hb.le (by linarith) sq) (pow_mul M 2 C ▸ far) hp.1 hp.2 le_rfl hδ.le
    (by linarith)
  simp only [Nat.cast_one, one_mul, pow_one] at near
  replace near := expect_dist_le V (ε := 1 / M) hδ.le (by positivity) (bd _) (fun _ _ => bd _ _) (near.trans_eq (by ring))
  have pos : 0 < δ * log p := mul_pos hδ (log_pos (mod_cast hp.1.one_lt))
  refine le_of_mul_le_mul_left (le_trans ?_ near) pos
  calc _ = |𝔼 κ, ∑ g, size (δ • V p g) * (meanAbove (eta V b z x κ) c - meanAbove (eta V b z (x + log p) (g * κ)) c)| := by
        simp only [expect_sum_comm, ← mul_expect, expect_sub_distrib, size_smul,
          expect_mul_left fun κ => meanAbove (eta V b z (x + log p) κ) c]
        rw [← sum_mul, ← mul_sum, sum_size_places V hp.1 hp.2, abs_mul, abs_of_pos pos, abs_sub_comm]
    _ ≤ _ := (abs_expect_le _ _).trans (expect_le_expect fun κ _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g _ =>
      abs_size_mul_meanAbove_sub_le (smul_nonneg hδ.le (V.nonneg p g)) (bd _ _).choose_spec (bd _ _).choose_spec c))

def follow (Γ c : ℝ) (h : RealFiltration W.Sub) : RealFiltration W.Sub := Γ⁻¹.toNNReal • h.translate (-c) ⊓ const 0

omit [IsSpace W] in
theorem follow_eq : follow Γ c h = Γ⁻¹.toNNReal • (h.translate (-c) ⊓ const 0) := by
  rw [RealFiltration.smul_inf, smul_const, mul_zero, follow]

theorem neg_vol_follow_le {δ : Λ} {h'' : RealFiltration W.Sub} {t R'' : ℝ} (hδ : 0 ≤ δ) (hΓ : 0 < Γ) (ht : 1 ≤ t)
    (bd : h.IsBounded R) (bd' : h'.IsBounded R') (bd'' : h''.IsBounded R'') :
    -(filtLat ((Γ * t) • δ) (follow Γ c h)).vol (h'.step c) ≤
      dist (filtLat δ h) (filtLat δ h'') + size δ * ((t - 1) * (‖h‖ + ‖h'‖) + dist h' h'') := by
  lift t to ℝ≥0 using zero_le_one.trans ht
  rw [follow_eq, filtLat_smul (smul_nonneg (by positivity) hδ) (isBounded_inf_const (Fibres.isBounded_translate bd _) 0),
    Real.coe_toNNReal _ (by positivity), smul_smul, inv_mul_cancel_left₀ hΓ.ne']
  refine (neg_vol_step_le (smul_nonneg t.coe_nonneg hδ) bd bd' c).trans ?_
  rw [← filtLat_smul hδ bd, ← filtLat_smul hδ bd']
  have size := size_nonneg hδ
  have h₁ := relVal_filtLat_le hδ (bd'.smul t) bd''
  have h₂ := relVal_filtLat_le hδ bd (bd.smul t)
  grw [relVal_le_dist, dist_triangle _ h'] at h₁
  grw [relVal_le_dist, dist_comm] at h₂
  rw [dist_smul_self, abs_of_nonneg (sub_nonneg.2 ht)] at h₁ h₂
  rw [dist_eq_relVal_add_relVal (filtLat δ h)]
  linarith [relVal_triangle (filtLat δ (t • h')) (filtLat δ h'') (filtLat δ (t • h)),
    relVal_triangle (filtLat δ h'') (filtLat δ h) (filtLat δ (t • h)), relVal_nonneg (filtLat δ h) (filtLat δ h'')]

theorem expect_neg_vol_le (sized : HasSize b M z) (hb : 0 < b) (one : 1 ≤ M) (hΓ : 1 ≤ Γ) (pos : 0 < ρ) (hρ : ρ ≤ 1)
    (spread : Spread ρ x) (prime : p.Prime) (mem : x' - log p ∈ Set.Ico x (x + ρ))
    (near : 𝔼 κ, mismatch V p (b * exp x / Γ) (eta V b z x κ) (fun g => eta V b z (x + log p) (g * κ)) ≤
      b * exp x / Γ * log p * ρ ^ 2) :
    𝔼 κ, ∑ g, -(filtLat ((b * exp x' / p) • V p g) (follow Γ c (eta V b z x (g⁻¹ * κ)))).vol ((eta V b z x' κ).step c) ≤
      b * exp x' * (31 * M ^ 2 * ρ) * (log p / p) := by
  have bd := exists_isBounded_eta V sized hb
  have hp : (0 : ℝ) < p := mod_cast prime.pos
  have logp := log_natCast_nonneg p
  obtain ⟨t, ge, le, eq⟩ : ∃ t, 1 ≤ t ∧ t - 1 ≤ 2 * ρ ∧ b * exp x' / p = Γ * t * (b * exp x / Γ) := by
    have nonneg := sub_nonneg.2 mem.1
    have := abs_exp_sub_one_le (x := x' - log p - x) (by rw [abs_of_nonneg nonneg]; linarith [mem.2])
    rw [abs_of_nonneg nonneg] at this
    exact ⟨_, one_le_exp nonneg, by linarith [le_of_abs_le this, mem.2], by rw [exp_sub, exp_sub, exp_log hp]; field_simp⟩
  have hδ : 0 ≤ b * exp x / Γ := by positivity
  generalize b * exp x / Γ = δ at *
  replace near := expect_dist_le V hδ pos (bd _) (fun _ _ => bd _ _) near
  calc _ = 𝔼 κ, ∑ g, -(filtLat ((Γ * t) • δ • V p g) (follow Γ c (eta V b z x κ))).vol ((eta V b z x' (g * κ)).step c) := by
        rw [expect_sum_comm, expect_sum_comm]
        exact sum_congr rfl fun g _ => (expect_mul_left _ g).symm.trans (by simp only [inv_mul_cancel_left, eq, smul_smul])
    _ ≤ 𝔼 κ, ∑ g, (dist (filtLat (δ • V p g) (eta V b z x κ)) (filtLat (δ • V p g) (eta V b z (x + log p) (g * κ))) +
          size (δ • V p g) * (2 * ρ * (4 * M ^ 2 + 4 * M ^ 2) + 14 * M ^ 2 * ρ)) := by
        refine expect_le_expect fun κ _ => sum_le_sum fun g _ => ?_
        have nonneg := smul_nonneg hδ (V.nonneg p g)
        have norm := sized.norm_eta_le V IsSpace.dim_eq hb one
        refine (neg_vol_follow_le nonneg (by linarith) ge (bd _ _).choose_spec (bd _ _).choose_spec
          (bd (x + log p) (g * κ)).choose_spec).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (size_nonneg nonneg)))
        refine add_le_add ((mul_le_mul_of_nonneg_left (add_le_add (norm _ _) (norm _ _)) (sub_nonneg.2 ge)).trans (by gcongr)) ?_
        exact sized.dist_eta_le V IsSpace.dim_eq hb one spread hρ (by linarith) (by linarith [mem.1])
          (abs_le.2 ⟨by linarith [mem.1], by linarith [mem.2]⟩) _
    _ ≤ δ * log p * (M ^ 2 * ρ) + δ * log p * (2 * ρ * (4 * M ^ 2 + 4 * M ^ 2) + 14 * M ^ 2 * ρ) := by
        simp only [sum_add_distrib, expect_add_distrib, Fintype.expect_const, size_smul]
        rw [← sum_mul, ← mul_sum]
        grw [near, sum_size_places_le V p]
        gcongr
        exact le_mul_of_one_le_left pos.le (one_le_pow₀ one)
    _ = 1 * 1 * δ * (31 * M ^ 2 * ρ * log p) := by ring
    _ ≤ Γ * t * δ * (31 * M ^ 2 * ρ * log p) := by gcongr
    _ = _ := by rw [← eq]; ring

def extend (z : Marking K W) (x ρ : ℝ) (w : K → RealFiltration W.Sub) : Marking K W :=
  fun v => if v ∈ Set.Ico x (x + ρ) then w else z v

theorem expect_meanAbove_sub_le (sized : HasSize b M z) (hb : 0 < b) (one : 1 ≤ M) (hΓ : 1 ≤ Γ) (pos : 0 < ρ) (hρ : ρ ≤ 1)
    (spread : Spread ρ x) (hx : 0 < x) (far : 2 * x + 1 ≤ x')
    (near : ∀ p : ℕ, p.Prime → p ∉ bad → log p ∈ Set.Icc x x' →
      𝔼 κ, mismatch V p (b * exp x / Γ) (eta V b z x κ) (fun g => eta V b z (x + log p) (g * κ)) ≤ b * exp x / Γ * log p * ρ ^ 2) :
    𝔼 κ, meanAbove (eta V b z x' κ) c -
      𝔼 κ, meanAbove (eta V b (extend z x ρ fun κ => follow Γ c (eta V b z x κ)) x' κ) c ≤ 62 * M ^ 2 * ρ ^ 2 := by
  set z' := extend z x ρ fun κ => follow Γ c (eta V b z x κ) with hz'
  have logM := log_nonneg one
  have zero : ∀ v ∉ Set.Icc (-log M) (x + ρ), z v = 0 := fun v hv => sized.eq_zero v fun h => hv ⟨h.1, by linarith [h.2]⟩
  obtain ⟨s, car, car'⟩ : ∃ s, Carries s z x' ∧ Carries s z' x' := ⟨_, carries_between zero le_rfl le_rfl,
    carries_between (fun v hv => (if_neg fun h => hv ⟨by linarith [h.1], h.2.le⟩).trans (zero v hv)) le_rfl le_rfl⟩
  obtain ⟨R, bd⟩ : ∃ R, ∀ κ, (follow Γ c (eta V b z x κ)).IsBounded R := ⟨_, fun κ =>
    isBounded_inf_const ((Fibres.isBounded_translate (isBounded_eta V sized hb one (spread.mono hρ le_rfl) κ) _).smul _) 0⟩
  have bd' v κ : (z' v κ).IsBounded (max R M) := by
    rw [hz', extend]; split_ifs
    exacts [(bd κ).mono (le_max_left ..), (sized.isBounded v κ).mono (le_max_right ..)]
  have freq := mul_pos hb (exp_pos x')
  refine le_of_mul_le_mul_left ?_ freq
  rw [← expect_sub_distrib, mul_expect]
  refine (expect_le_expect fun κ _ => meanAbove_barycentre_sub_le (apart_depth V hb x' _) (fun _ _ => sized.isBounded _ _)
    (fun _ _ => bd' _ _) freq (eta_eq V hb.le car.mem car.prime κ) (eta_eq V hb.le car'.mem car'.prime κ) c).trans ?_
  simp only [sum_product]
  rw [expect_sum_comm]
  calc _ ≤ ∑ p ∈ s with x' - log (p : ℕ) ∈ Set.Ico x (x + ρ), b * exp x' * (31 * M ^ 2 * ρ) * (log p / p) := by
        rw [sum_filter]
        refine sum_le_sum fun p hp => ?_
        simp only [hz', extend]
        split_ifs with mem
        · refine le_trans (le_of_eq ?_) (expect_neg_vol_le (V := V) (c := c) sized hb one hΓ pos hρ spread (car.prime p hp) mem ?_)
          · refine expect_congr rfl fun κ _ => sum_congr rfl fun g _ => ?_
            rw [sized.eq_zero _ fun h => by linarith [h.2, mem.1], Pi.zero_apply,
              filtLat_zero (smul_nonneg (by positivity) (V.nonneg p g)), Bundle.Lat.o_vol, zero_sub]
          · by_cases good : p ∈ bad
            · simp only [mismatch, V.eq_zero good, smul_zero, defect, pairing_zero_depth, size_zero, zero_mul, sub_zero,
                add_zero, sum_const_zero, Fintype.expect_const]
              positivity
            · exact near p (car.prime p hp) good ⟨by linarith [mem.2], by linarith [mem.1]⟩
        · simp
    _ ≤ b * exp x' * (31 * M ^ 2 * ρ) * (x' - x - (x' - x - ρ) + ρ) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left (spread.sum_le (by linarith) (by linarith) fun p hp => ?_) (by positivity)
        obtain ⟨hp, _, _⟩ := mem_filter.1 hp
        exact ⟨car.prime p hp, by linarith, by linarith⟩
    _ = _ := by ring

end FontaineMazurTheory.DeRham.Roch
