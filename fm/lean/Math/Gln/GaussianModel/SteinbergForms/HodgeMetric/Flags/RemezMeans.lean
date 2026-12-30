import Gln.GaussianModel.SteinbergForms.HodgeMetric.Flags.SkewFibreDensity
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Flags.NormsToMeans

noncomputable section

namespace SteinbergForms.Cover.Flags
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (deg)
open scoped MatrixGroups
open scoped Matrix

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {G : Type} [Group G] (T : Y.Toric G)
  {b : SL(n, ℚ_[ℓ])} {r : Fin 2 → Fin n → ℝ} {D : Divisor n} {L : ℕ} {ε κ θ Θ w : ℝ} {a : Y.Pt → Bop K}

theorem ht_coord (h : b ∈ near n 1) (p : 0 ≤ r) {k} (z : r k 0 = 0) : ht (T.vertex b r) (.coord k 0) = 0 := by
  refine le_antisymm (not_lt.1 fun q => ?_) (by simpa using gauss_le T h p k 0)
  obtain ⟨s, s0, m⟩ := exists_between (lt_min q (T.size_pos k))
  obtain ⟨x, y⟩ := le_min_iff.1 m.le
  have := ((above_iff (T.vertex b r) (k := k) (s := s) 1 0).2 (by simpa using x)).add T (above_mulVec T (f := (1 - Wall.mat k b⁻¹) *ᵥ Pi.single 0 1) fun j _ =>
    ⟨1, by simpa [norm_sub_rev] using inv_mem_near h k j 0, by simpa using y.trans (le_add_of_nonneg_left (p k j))⟩)
  rw [Matrix.mulVec_mulVec, mul_sub, ← map_mul, mul_inv_cancel, mul_one, ← Matrix.add_mulVec, add_sub_cancel, above_iff, ht_basis] at this
  linarith

theorem height_std (h : b ∈ near n 1) (p : 0 ≤ r) (z : ∀ k, r k 0 = 0) (w) : (T.vertex b r).height (.std n w) = 0 := by
  simp [Divisor.std_apply, height_single, ht_coord T h p (z _)]

theorem ord_coord (h : b ∈ near n 1) (p : 0 ≤ r) {k} (z : r k 0 = 0) : ∀ᶠ y in (T.vertex b r).mean.full, Y.ord y (.coord k 0) = 0 := by
  filter_upwards [(T.vertex b r).full_le Y.ord_coord, eventually_all.2 fun i => ae_ord (T.vertex b r) (.coord k i)] with y l e
  obtain ⟨⟨i, x⟩, l⟩ := l k
  have := gauss_le T h p k i
  simp only [Wall.coord_side, one_smul, Pi.zero_apply] at this e x
  exact le_antisymm (by linarith [e i, e 0, ht_coord T h p z]) (l ⟨0, rfl⟩)

variable {T}

theorem IsVal.remez {N : K.Mod (Fin (Y.dim D))} {φ} (V : IsVal T N φ) (L m : ℕ) :
    ∃ b ∈ near n L, φ b (level 0 fun k => (L + m) * T.size k) ≤ φ 1 0 + (L + 2 * (n - 1)) * ∑ k, deg D k * T.size k := by
  have z (k) (j : ℕ) : 0 ≤ j * T.size k := mul_nonneg j.cast_nonneg (T.size_pos k).le
  have p (k) (j : ℕ) : (0 : Fin 2 → ℝ) ≤ Pi.single k (j * T.size k) := Pi.single_nonneg.2 (z k j)
  have l₁ := V.lipschitz 1 _ (z 0 L) (level_add 0 0 0 _)
  have l₂ := V.lipschitz 1 _ (z 1 L) (level_add 0 (Pi.single 0 (L * T.size 0)) 1 _)
  obtain ⟨b, h, l₃⟩ := V.side (k := 0) (L := L) 0 m 1 (fun _ _ _ l => near_anti l (shear_mem _ _ _)) (add_nonneg (p 0 L) (p 1 L)) (by simp) (by simp [level, z])
  obtain ⟨g, h', l₄⟩ := V.side (k := 1) (L := L) 0 m b (fun _ _ _ l => near_anti l (shear_mem _ _ _)) (add_nonneg (add_nonneg (p 0 L) (p 1 L)) (p 0 m)) (by simp)
    (by simp [level, z])
  refine ⟨_, mul_mem h h', (le_of_eq_of_le (by congr 2; ext k; fin_cases k <;> simp [add_mul]) l₄).trans ?_⟩
  simp only [zero_add, level_zero, Fin.sum_univ_two, one_mul] at l₁ l₃ ⊢
  linarith

theorem Rate.remez (R : Rate ε κ) (E : T.Ergodic) (m : Y.Integral (.std n fun _ => w) a) (w0 : 0 < w) (θ0 : 0 < θ) (L0 : 1 ≤ L)
    (l : 4 * θ + 2 * (L + 2 * (n - 1)) * (w * (T.size 0 + T.size 1)) ≤ κ * Θ) :
    ∃ b ∈ near n L, ∀ r, 0 ≤ r → (∀ k, r k 0 = 0) → share Y.gauss θ a ≤ share (T.vertex b r) Θ a + ε := by
  by_contra! h
  choose! r p z bad using h
  have C0 : 0 ≤ (L + 2 * (n - 1)) * (w * (T.size 0 + T.size 1)) := by
    have := T.size_pos 0; have := T.size_pos 1; have : (0 : ℝ) ≤ n - 1 := by simp [NeZero.one_le]
    positivity
  obtain ⟨S, s, cover⟩ := exists_finset T (isCompact_near L) r
  obtain ⟨k, k0, h⟩ := R.exists_power E S
  have ample : (Divisor.std n fun _ => w).Ample := fun _ => by simpa
  replace h := h (r := r) (Θ := fun _ => Θ) ample (Fibre.integral_iff.2 m) (T.vertex_zero ▸ height_std T (one_mem _) le_rfl (fun _ => rfl) _) θ0
    (by linarith [bad 1 (one_mem _), (share_mem (T.vertex 1 (r 1)) Θ a).1]) fun b x => have x := s b x
      ⟨gauss_le T x (p b x), height_std T (near_anti L0 x) (p b x) (z b x) _, pos_of_mul_pos_right (by linarith) R.rate_pos.le, (bad b x).le⟩
  rw [gens_of_le] at h
  · have := Y.rk_frame_pos ample; have := R.pos
    exact h.not_gt (by positivity)
  by_contra x
  obtain ⟨φ, V⟩ := exists_isVal T (fun e => x (e.trans_le bot_le)) (LE.le.within inf_le_left)
  obtain ⟨j, deep⟩ := (S.eventually_all.2 fun b _ => eventually_all.2 fun k => eventually_all.2 fun i =>
    ((tendsto_atTop_add_const_left _ (L : ℝ) tendsto_natCast_atTop_atTop).atTop_mul_const (T.size_pos k)).eventually_ge_atTop (r b k i)).exists
  obtain ⟨b', near, l₁⟩ := V.remez L j
  obtain ⟨b, mb, l₂⟩ := cover b' near
  have l₃ := (V b (r b) (k * κ * Θ)).1 (inf_le_right.trans (Finset.inf_le mb))
  have l₄ := V.mono (le_of_le T b' (r := r b) (r' := level 0 fun k => (L + j) * T.size k) fun k i => by
    by_cases e : i = 0 <;> simp [level, e, z b (s b mb), deep b mb])
  refine x (T.vertex_zero ▸ (V 1 0 _).2 ?_)
  simp only [map_nsmul, Divisor.deg_std, Pi.smul_apply, Fin.sum_univ_two] at l₁
  simp only [nsmul_eq_mul, Nat.cast_succ] at l₁
  linarith [V.mono l₂, mul_le_mul_of_nonneg_left l k.cast_nonneg, mul_le_mul_of_nonneg_left (Nat.one_le_cast.2 k0) C0]

theorem _root_.SteinbergForms.Filling.Fibre.Toric.Ergodic.remez (E : T.Ergodic) : T.RemezUnitEstimate := fun ε ε0 => by
  obtain ⟨e, e0, small⟩ := exists_between (lt_min (by positivity : 0 < ε / 3) one_pos)
  obtain ⟨eε, e1⟩ := lt_min_iff.1 small
  obtain ⟨κ, R⟩ := exists_rate e0
  obtain ⟨θ, θ0, l, θ1⟩ := ((((by fun_prop : Continuous fun θ : ℝ => 4 * θ + 2 * ((1 : ℕ) + 2 * (n - 1)) * (θ * e * (T.size 0 + T.size 1))).tendsto' 0 0
    (by simp)).eventually_le_const (mul_pos R.rate_pos e0)).and (eventually_lt_nhds one_pos)).exists_gt
  refine ⟨θ * e, by positivity, fun c m u => ?_⟩
  obtain ⟨b, near, h⟩ := R.remez E m (by positivity) θ0 le_rfl l
  refine ⟨b, fun r p z => ⟨?_, fun k => ord_coord T near p (z k)⟩⟩
  have split : Y.gauss.length 0 1 c ≤ Y.gauss.mean fun y => θ * (c y).count θ + (1 - θ) := Y.gauss.mean.mono' (by fun_prop) (by fun_prop) fun y => by
    rw [lenIn, len_eq_of_le_right _ (ball_le_ball θ1.le), inf_assoc, ball_inf_ball, max_eq_right θ0.le]
    exact add_le_add (by simpa [Bop.count] using le_mul_rk_lead (c y).lattice θ0.le)
      ((le_mul_rk_lead _ θ1.le).trans (mul_le_of_le_one_right (by linarith) (count_mem ..).2))
  rw [Y.gauss.mean.map_add, Y.gauss.mean.const_mul, show (Y.gauss.mean fun _ => 1 - θ) = 1 - θ by simp] at split
  have : 1 - e ≤ share Y.gauss θ c := le_of_mul_le_mul_left (by unfold share; linarith) θ0
  grw [← length_anti _ _ _ e0.le, ← le_length _ _ e1.le]
  nlinarith [h r p z, (share_mem (T.vertex b r) e c).2]

end SteinbergForms.Cover.Flags
