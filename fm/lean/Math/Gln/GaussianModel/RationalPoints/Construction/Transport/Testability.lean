import Gln.GaussianModel.RationalPoints.Construction.Transport.GradingComparison
import Gln.GaussianModel.RationalPoints.Construction.Transport.MatrixRounding
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.FactorTests

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport.Scene
open Filter SlopeInstability Plane Topology Poincare Construction.Fourier
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N} {D : ℝ}
  {K K₀ : Lin} [Ranked K] [Module k K.M] [Linear k K] [Ranked K₀] [Module k K₀.M] [Linear k K₀] (S : Scene k e D)

theorem scale_div (q : ℕ+) : S.layout.Scale (fun n => (S.unit n).divExact q) (q : ℝ)⁻¹ where
  pos := by positivity
  eq := (S.dvd q).mono fun n d => (eq_inv_mul_iff_mul_eq₀ (by positivity)).2 (mod_cast congrArg PNat.val (PNat.mul_div_exact d))
  dvd r := by filter_upwards [S.dvd q, S.dvd r] with n d using mul_dvd_mul (Dvd.intro_left _ (PNat.mul_div_exact d))

def Reads (f : ∀ n, S.J n → Chern) : Prop := ∀ n j a b, mat .M ((S.seat n j.1).chern j.2) a b = f n j (1, entryOf a b)

variable {S} {Λ : S.stages.Limit (hyperfilter ℕ) k K} {W : FlatSheaf k (Fin 2 → e.ideal) K}

theorem General.rounded (h : S.General) (g : Λ.Gives W) {κ n q : ℕ+} {v Q₀ C δ' δ ρ x f} {ξ : LineBundle (Torus k)} {B : Set Chern} {E} {t : Params}
    (name : IsRoundedMatrix κ n v k q Q₀ C δ' ρ x) (le : δ' ≤ δ) (matrix : ξ.HasMatrix Q₀) (reads : S.Reads f) (event : Λ.To (S.stages.select fun n => f n ⁻¹' B) E)
    (near : ∀ g ∈ B, dist (fun i => g (1, i)) x < ρ) (eq : { t with a := 0, A := 0, s := 0, b := 0, φ := 0 } = chernFormSideParams κ n v name.r) :
    (h.reading g).Rounded E (S.testSpace (fun n => (S.unit n).divExact q) (q * (κ * n) : ℕ+) ξ Λ) t (1 / q ^ 4) C δ := by
  obtain ⟨θ, bijective, neutral, round⟩ := h.exists_round (ℓ := (q * (κ * n) : ℕ+)) g (S.scale_div q) event
    (.of_forall fun n j m a b => by simpa only [reads n j, inv_pow, div_inv_eq_mul] using name.near _ a b (near _ m)) name.pos name.low (fun i => (name.high i).le) matrix name.matrix
  have b := eq ▸ name.bundles (q * (κ * n) : ℕ+) rfl
  have re i : ((name.Q + name.m • 1) i i).re = (name.Q i i).re + name.m := by simp
  have pos i := (re i).symm ▸ (by linarith [name.low i] : 0 < (name.Q i i).re + name.m)
  have covers i : ((S.limit Λ).levelValueSpace S.sub (h.level_axis i) (S.scale_div q)).values.Covers (((h.lines Λ).axis i).scale (κ * n)) (q * (κ * n) : ℕ+) := by
    fin_cases i <;> exact fun _ _ _ _ => (S.limit Λ).values_le S.sub _ _ _ (q * (κ * n))
      ((S.dvd q).mono fun _ d => by rw [← mul_assoc _ q, mul_comm _ q, PNat.mul_div_exact d])
  let P := ![P₁ name.η (q * (κ * n) : ℕ+) name.K, P₂ name.η _ name.K]
  have pull i : (h.reading g).pull (κ * n * 2 * name.K) (P i) = (S.limit Λ).rows S.sub (h.level_axis i) (S.scale_div q) name.η := by
    have sub : Subbundle (P i) := by fin_cases i; exacts [b.fst, b.snd]
    rw [FlatSheafReading.pull]
    erw [Divisible.map_div, LPoint.map_apply _ _ (sub.comp _)]
    case h => exact fun _ _ _ => rfl
    ext y
    rw [Layout.Limit.mem_rows]
    fin_cases i
    exacts [Lines.mem_P₁ (covers 0) name.matrix (pos 0) (re 0 ▸ name.high 0) sub, Lines.mem_P₂ (covers 1) name.matrix (pos 1) (re 1 ▸ name.high 1) sub]
  refine ⟨P, κ * n * 2 * name.K, θ, by push_cast; exact { b with }, bijective, neutral, fun p => ?_,
    fun _ _ e => show P₂ .. = P₂ .. by rw [P₂, P₂, e], fun i => pull i ▸ ⟨(round i).1, ?_⟩⟩
  · exact (name.rank _ p rfl).trans (congrArg (fun t => t.ℓ * t.q₂) eq).symm
  · have := rk_nonneg E
    grw [(round i).2, ← le]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).2 name.small) (rk_nonneg E))
    push_cast; field_simp; ring

variable (S) in
theorem exists_tail (i) : ∃ C : ℝ, ∀ R > 0, ∀ᶠ n in hyperfilter ℕ,
    S.layout.sum n (fun j => S.layout.size n j * max (|((S.seat n j.1).chern j.2).2.1 (axis i)| - R) 0) ≤ C / R ^ 3 := by
  let l := (dirs e (Fin 2)).ev (.inr (axis i))
  obtain ⟨C, moment⟩ := S.moments_near l 4
  refine ⟨2 * C + 1, fun R pos => ((S.tendsto_near l).eventually (ge_mem_nhds (show 0 < 1 / R ^ 2 by positivity))).filter_mono Nat.hyperfilter_le_atTop |>.mono fun n near => ?_⟩
  have key (g h : ℝ) : max (|g| - R) 0 ≤ (2 * |h| ^ 4 + R ^ 2 * (g - h) ^ 2) / R ^ 3 := by
    refine max_le ?_ (by positivity)
    rw [le_div_iff₀ (by positivity), ← sq_abs (g - h)]
    linarith [mul_le_mul_of_nonneg_right (abs_sub_abs_le_abs_sub g h) (pow_pos pos 3).le, sq_nonneg (R * (|g - h| - R / 2)), sq_nonneg (R * (|h| - R / 2)),
      sq_nonneg (|h| ^ 2 - R ^ 2 / 4), pow_pos pos 4]
  refine (S.layout.sum_mono (n := n) fun j => mul_le_mul_of_nonneg_left (key (l ((S.seat n j.1).chern j.2)) (l (S.near n j))) (Chain.rank_nonneg ..)).trans ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left (moment n) two_pos.le) ((le_div_iff₀' (by positivity)).1 near)) (by positivity))
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div, map_sub]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem outside_le {R a l g : ℝ} (pos : 0 ≤ R) (low : R ≤ a) (high : a + R ≤ l) : max (a + g) 0 - min (a + g) l ≤ max (|g| - R) 0 := by grind

private theorem tail_le {q κ n C : ℝ} (p : 0 < q) (p' : 0 < n) (big : κ ^ 2 * C ≤ n ^ 2) : 1 / q ^ 4 * ((q * (κ * n)) ^ 2 * (q ^ 2 * (C / (n ^ 2) ^ 3))) ≤ 1 / n ^ 2 := by
  field_simp; exact big

theorem Splits.General.testable {h : S.Splits} (general : h.General) {Λ₀ : h.scene.stages.Limit (hyperfilter ℕ) k K₀} {W₀} (gives₀ : Λ₀.Gives W₀) (gives : Λ.Gives W)
    {gr : Spec K₀ K} (grades : ∀ {ι : Type} [Finite ι] {X : h.scene.stages.Family ι} {Y}, Λ₀.To X Y → Λ.To (h.degeneration.gr X) (gr Y)) {f₀ f γ g}
    (reads₀ : h.scene.Reads f₀) (reads : S.Reads f) (labels₀ : Λ₀.Labels f₀ γ) (labels : Λ.Labels f g) (m : ℝ) :
    (general.summands.reading gives₀).Testable (general.pieces.reading gives) γ g gr m := fun v => by
  obtain ⟨κ, eq⟩ : ∃ κ : ℕ+, (κ : ℕ) = ⌈‖(v : ℂ)‖⌉₊ + 2 := ⟨⟨_, by omega⟩, rfl⟩
  have two : (2 : ℝ) ≤ κ := by exact_mod_cast (by omega : 2 ≤ (κ : ℕ))
  obtain ⟨ε₀, pos, between⟩ := exists_between (v := v) (κ := κ) (by simpa [eq] using Nat.le_ceil _)
  choose C tail using S.exists_tail
  refine ⟨κ ^ 2, mem_of_superset (Ioo_mem_nhdsGT (show 0 < min (ε₀ / 2) 4⁻¹ by positivity)) fun ε ⟨pos, small⟩ => Eventually.frequently ?_⟩
  rw [lt_min_iff] at small
  filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun i =>
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (κ ^ 2 * C i)] with n one large δ p
  lift n to ℕ+ using one
  obtain ⟨q, Q, diag, ρ, radius, names⟩ := exists_isRoundedMatrix k (κ := κ) (n := n) (R := ε * n ^ 2) (δ := min δ (ε * n ^ 2)) (by omega) n.pos (by positivity) (min_le_right ..)
    (by grw [small.2]; linarith) fun x l => between n (by positivity) x (by grw [l, small.1]; linarith)
  have matrix := LineBundle.HasMatrix.of_cls (Pic.cls_out (Pic.L k Q))
  refine ⟨_, inferInstance, 1 / q ^ 4, ρ, h.scene.testSpace (fun n => (S.unit n).divExact q) (q * (κ * n) : ℕ+) (Pic.L k Q).out Λ₀,
    S.testSpace (fun n => (S.unit n).divExact q) _ (Pic.L k Q).out Λ, by positivity, radius, ?_, fun i => ?_, fun x l => ?_⟩
  · rw [Nat.card_prod, card_torsion]; simp only [params]; push_cast [eq]; field_simp
  · refine (mul_le_mul_of_nonneg_left (general.excess_testSpace_grading_le (S.scale_div q) matrix (gr := gr.toLax) (T := q ^ 2 * (C i / (n ^ 2) ^ 3)) grades
      ((tail i (n ^ 2) (by positivity)).mono fun s tail => ?_)) (by positivity)).trans ?_
    · grw [← tail]
      simp only [Layout.sum, Finset.mul_sum, mul_left_comm (q ^ 2 : ℝ)]
      refine S.layout.sum_mono fun j => mul_le_mul_of_nonneg_left ?_ (Chain.rank_nonneg ..)
      have : 1 ≤ ![(κ ^ 2 - 1 : ℝ), 1] i ∧ ![(κ ^ 2 - 1 : ℝ), 1] i ≤ κ ^ 2 - 1 := by fin_cases i <;> simp <;> nlinarith
      rw [width, diag, inv_pow, div_inv_eq_mul, mul_comm _ (q ^ 2 : ℝ), ← mul_add, PNat.mul_coe, Nat.cast_mul, mul_pow, ← mul_min_of_nonneg _ _ (sq_nonneg _)]
      nth_rw 1 [← mul_zero (q ^ 2 : ℝ)]
      rw [← mul_max_of_nonneg _ _ (sq_nonneg _), ← mul_sub]
      gcongr
      have a := mul_le_mul_of_nonneg_right this.1 (sq_nonneg (n : ℝ))
      have b := mul_le_mul_of_nonneg_right this.2 (sq_nonneg (n : ℝ))
      push_cast
      exact outside_le (sq_nonneg _) (by linarith) (by linarith)
    · have big : (κ ^ 2 * C i : ℝ) ≤ n ^ 2 := large i
      push_cast
      exact tail_le (by positivity) (by positivity) big
  obtain ⟨name⟩ := names (fun i => x (1, i)) ((pi_norm_comp_le x _).trans l)
  refine ⟨fun p => if p.1 = 0 then x p else name.r p.2, (dist_pi_le_iff p.le).2 fun ⟨a, i⟩ => ?_, fun C φ B sub meas => ?_⟩
  · fin_cases a
    exacts [by simpa using p.le, (dist_le_pi_dist _ _ i).trans (name.close.trans (min_le_left ..))]
  have near g (m : g ∈ B) : dist (fun i => g (1, i)) (fun i => x (1, i)) < ρ := (dist_pi_lt_iff radius).2 fun _ => (dist_le_pi_dist ..).trans_lt (sub m)
  exact ⟨fun z => general.summands.rounded gives₀ name (min_le_left ..) matrix reads₀ (labels₀ B meas z) near (by simp [params, Params.shift, chernFormSideParams, eq]),
    fun z => general.pieces.rounded gives name (min_le_left ..) matrix reads (labels B meas z) near (by simp [params, Params.shift, chernFormSideParams, eq])⟩

end GaussianFoundations.Points.Construction.Transport.Scene
