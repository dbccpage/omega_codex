import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.FarLines
import Gln.GaussianModel.RankTwo.Planes.FarLineRegularity
import Gln.GaussianModel.RankTwo.Lattices.ShortIntegerMatrices

noncomputable section
namespace RankTwoForms.Planes.Entropy
open GaussianFoundations Maass Lattices Finset Filter Real Function
open scoped MatrixGroups
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α ι : Type} [Fintype α] [Fintype ι] {f : (ι × α → Problem) → ℝ} {c : Rows ι}
  {m : α → Member} {D : Fin 2 → ℝ} {K : ℕ} {M : ℝ}

theorem _root_.RankTwoForms.Planes.IsCongruenceLipschitz.of_le {f : (α → Problem) → ℝ} {h h' H} (s : IsCongruenceLipschitz W h H f) (p : 0 < h') (l : h' ≤ h) : IsCongruenceLipschitz W h' H f :=
  fun _ _ _ _ Q T _ m z c => s Q T m (fun a => (z a).mono (mul_le_mul_of_nonneg_right l (pos_of_mul_pos_right (z a).pos p.le).le))
    fun j i a t => (c j i a t).mono l

theorem eventually_size (m : Member) (o : 0 < M) (l : ∀ i, 1 ≤ m.scale i) : ∀ᶠ r in atTop, ∀ B, size B ≤ M * fldRoot r →
    (m.problem ⟨B, .real r, 1, 0⟩).Size (m.scale 0 * r * log (2 + size m.g * M * m.scale 1) + r) := by
  have := m.pos 0
  have b := m.pos 1
  have := size_pos m.g
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 + size m.g * M * √(m.scale 0)),
    isLittleO_log_id_atTop.bound (c := (2 * m.scale 1)⁻¹) (by positivity)] with r one big small B z
  have col j : column (m.g * B) j ≤ size m.g * (M * fldRoot r) := by grw [column_mul_le, column_le, z]
  have := column_nonneg (m.g * B) 0
  have := column_nonneg (m.g * B) 1
  refine Problem.size_ordinary.mono ?_
  simp only [mul_one, Leg.coe_mul, Leg.coe_real (one_pos.trans_le one), m.coe_leg]
  rw [div_eq_mul_inv _ (m.scale 1), fldRoot_mul (by positivity) (by positivity), fldRoot_mul (by positivity) (by positivity), fldRoot_inv]
  gcongr _ * log (2 + ?_) + ?_
  · grw [col, ← one_le_fldRoot (l 0), fldRoot_le_sqrt (l 1), sqrt_le_self_iff.2 (.inr (l 1))]
    exact le_of_eq (by field)
  · have : 2 + column (m.g * B) 0 * (fldRoot (m.scale 0) * fldRoot r * (fldRoot (m.scale 1))⁻¹) ≤ r ^ 2 := by
      grw [col, ← one_le_fldRoot (l 1), fldRoot_le_sqrt one, fldRoot_le_sqrt one, fldRoot_le_sqrt (l 0)]
      linear_combination r * big + 2 * one + size m.g * M * √(m.scale 0) * mul_self_sqrt (zero_le_one.trans one)
    grw [this, log_pow, le_norm_self (log r), small, id, norm_of_nonneg (by positivity)]
    exact le_of_eq (by push_cast; field)

theorem exists_net (M : ℝ) : ∀ᶠ K : ℕ in atTop, ∃ S : Finset G, #S ≤ K ^ (20 * fldDeg + 4) ∧ ∀ B, size B ≤ M → ∃ A : S, move (A * B⁻¹) ≤ (K ^ 3 : ℝ)⁻¹ := by
  classical
  have := Fintype.ofFinite ModN
  have := Adele.cellSize_pos
  obtain ⟨R, large⟩ := exists_nat_ge (Adele.cellSize * M)
  filter_upwards [eventually_gt_atTop (4 * R), eventually_ge_atTop (Fintype.card ModN)] with K big card
  have pos : 0 < K := big.pos
  let key (B : G) (z : Fin 2 × Fin 2) := (fun i => ⌊archBasis.repr (B z.1 z.2).1 i * K ^ 4⌋, (B z.1 z.2).2)
  refine ⟨(Fintype.piFinset fun _ => (Fintype.piFinset fun _ => Icc (-(R * K ^ 4 : ℕ) : ℤ) (R * K ^ 4 : ℕ)) ×ˢ univ).image (invFun key), card_image_le.trans ?_,
    fun B z => ⟨⟨invFun key (key B), mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => mem_product.2 ⟨Fintype.mem_piFinset.2 fun j => ?_, mem_univ _⟩)⟩, ?_⟩⟩
  · have : 0 < K ^ 4 := by positivity
    have : 4 * (R * K ^ 4) < K ^ 5 := by rw [pow_succ' K 4, ← mul_assoc]; gcongr
    simp only [Fintype.card_piFinset, prod_const, card_product, card_univ, Fintype.card_prod, Fintype.card_fin]
    grw [card, show #(Icc (-(R * K ^ 4 : ℕ) : ℤ) (R * K ^ 4 : ℕ)) ≤ K ^ 5 by rw [Int.card_Icc]; omega]
    exact le_of_eq (by ring)
  · have := abs_le.1 ((Adele.abs_repr_le (B i.1 i.2) j).trans (c := (R : ℝ)) (by grw [abs_le_size, z, large]))
    exact mem_Icc.2 ⟨Int.le_floor.2 (by grw [← this.1]; simp), Int.cast_le.1 ((Int.floor_le _).trans (by grw [this.2]; simp))⟩
  have e : key (invFun key (key B)) = key B := invFun_eq ⟨B, rfl⟩
  dsimp only
  generalize invFun key (key B) = A at e
  have close i j : ‖A i j - B i j‖ ≤ Adele.cellSize * (1 / K ^ 4) := by
    obtain ⟨a, b⟩ := Prod.mk.inj (congrFun e (i, j))
    refine max_le ((Adele.exists_cellSize.choose_spec.2.1 _).trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_) this.le))
      (by rw [Prod.snd_sub, b, sub_self, norm_zero]; positivity)
    simpa [le_div_iff₀ (by positivity : (0 : ℝ) < K ^ 4), ← sub_mul, -one_div] using (Int.abs_sub_lt_one_of_floor_eq_floor (congrFun a k)).le
  calc _ = nrm ((A.1 - B.1) * B⁻¹.1) := by simp only [move, sub_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
    _ ≤ (∑ _ : Fin 2, ∑ _ : Fin 2, Adele.cellSize * (1 / K ^ 4 : ℝ)) * M :=
      (nrm_mul_le ..).trans (mul_le_mul (sum_le_sum fun i _ => sum_le_sum fun j _ => close i j) ((size_inv B).trans_le z) (nrm_nonneg _) (by positivity))
    _ ≤ _ := by simp only [Fin.sum_univ_two]; field_simp; rify at big; linarith

theorem exists_balanced_slopes : ∃ M > 0, ∀ᶠ N : ℝ in atTop, ∃ (J : Type) (_ : Fintype J) (γ : J → IntMat), N / M ≤ Fintype.card J ∧ Different γ ∧
    ∀ j, size (ofInt (γ j)) ≤ M * fldRoot N ∧ ∀ q : RayPrime, N / 25 ≤ q → q ≤ N → ∃ k : FldInt, size (ofInt (γ j) * dil q.leg * slide (k : Adele)) ≤ M := by
  obtain ⟨c, c0, C, C0, H⟩ := exists_slopes
  obtain ⟨E, E0, red⟩ := Lattices.exists_reduced
  have one := Leg.one_le_maxSkew
  obtain ⟨M, a, b, d⟩ := ((eventually_ge_atTop c⁻¹).and ((eventually_ge_atTop (C * Leg.maxSkew)).and (eventually_ge_atTop (E * (C * Leg.maxSkew ^ 2 * fldRoot 25))))).exists
  refine ⟨M, (inv_pos.2 c0).trans_le a, ?_⟩
  filter_upwards [(tendsto_fldRoot.const_mul_atTop (one_pos.trans_le one)).eventually H, eventually_gt_atTop 0] with N ⟨S, card, inj, H⟩ N0
  have ne (γ : S) : γ.1 1 1 ≠ 0 := fun z => ((H γ γ.2).2.1 (Classical.arbitrary _)).not_gt (by simp [z]; positivity)
  refine ⟨S, inferInstance, (↑), ?_, ⟨ne, fun γ δ n e => n (Subtype.ext (inj γ.2 δ.2 ?_))⟩, fun ⟨γ, m⟩ => ⟨by grw [(H γ m).1, ← b, mul_assoc], fun q lo hi => ?_⟩⟩
  · grw [Fintype.card_coe, ← card, ← one, one_mul, fldRoot_pow N0, ← a, div_inv_eq_mul, mul_comm]
  · exact (div_eq_div_iff (by simpa using ne γ) (by simpa using ne δ)).2 (by simpa [mul_comm] using congrArg (algebraMap _ Fld) e.symm)
  have val v := q.leg⁻¹.norm_root_apply v
  simp only [Leg.skew_inv, Leg.coe_inv, q.coe_leg, fldRoot_inv] at val
  have := q.leg.skew_pos
  have big v : _ ≤ markAt (mark (ofInt γ)) v := ((H γ m).2.1 v).trans (by simpa [mark, ofInt_apply, IntMat.leg, (H γ m).2.2] using le_markAt (mark (ofInt γ)) 1 v)
  refine (red (ofInt γ * dil q.leg) _ (fun v => ?_) fun v => ?_).imp fun _ => d.trans'
  all_goals rw [mark_mul_dil, markAt_smul]; have := markAt_nonneg (mark (ofInt γ)) v
  · grw [← (val v).1, ← big v, q.skew_le, fldRoot_le_fldRoot (prime_pos q) hi]
    exact le_of_eq (by field)
  · grw [(val v).2, markAt_le, norm_mark_le, (H γ m).1, q.skew_le, fldRoot_le_fldRoot N0 ((div_le_iff₀ (by simp)).1 lo), fldRoot_mul (prime_pos q) (by simp)]
    exact le_of_eq (by field)

abbrev table (m : α → Member) (z : ι × α) : Entry ι := (.inr z.1, m z.2)

theorem card_table [DecidableEq ι] (i : ι) : #(inRow (table m) i) = Fintype.card α := by
  simp [show inRow (table m) i = {i} ×ˢ univ from ext fun _ => by simp [inRow, -singleton_product]]

def BeyondField (K : ℕ) : Prop := 9 * exists_balanced_slopes.choose ≤ K ∧ 250 * (fldDeg * Fintype.card RayClass : ℝ) ≤ K ∧
  ∃ S : Finset G, #S ≤ K ^ (20 * fldDeg + 4) ∧ ∀ B, size B ≤ exists_balanced_slopes.choose → ∃ A : S, move (A * B⁻¹) ≤ (K ^ 3 : ℝ)⁻¹

theorem eventually_beyond : ∀ᶠ K in atTop, BeyondField K :=
  (tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and ((tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and (exists_net _))

variable (score : IsCongruenceLipschitz W (K : ℝ)⁻¹ 0 f) (big : (1000 : ℝ) ≤ K) (card : Fintype.card α ≤ K) (hD : ∀ i, 1 ≤ D i ∧ log (D i) ≤ K)
  (hm : ∀ a, size (m a).g ≤ K ∧ ∀ i, (m a).scale i ∈ Set.Icc 1 (D i))
include big hD hm

omit [Fintype α] in
theorem eventually_short (a) : ∀ᶠ r in atTop, ∀ B, size B ≤ K * fldRoot (D 0 * K ^ 4 * r) → ((m a).problem ⟨B, .real r, 1, 0⟩).Size (10 * K * D 0 * r) := by
  have d := (hD 0).1
  have d' := (hD 1).1
  have k : (1 : ℝ) ≤ K := by linarith
  filter_upwards [eventually_size (M := K * fldRoot (D 0 * K ^ 4)) (m a) (by positivity) fun i => ((hm a).2 i).1, eventually_gt_atTop 0] with r h o B z
  refine (h B (by rwa [mul_assoc, ← fldRoot_mul (by positivity) o])).mono ?_
  have := size_pos (m a).g
  have := (m a).pos 0
  have := (m a).pos 1
  have : 2 + size (m a).g * (K * fldRoot (D 0 * K ^ 4)) * (m a).scale 1 ≤ K ^ 7 * D 0 * D 1 := by
    grw [(hm a).1, ((hm a).2 1).2, fldRoot_le_sqrt (by bound), sqrt_le_self_iff.2 (.inr (by bound))]
    nlinarith [show 1 ≤ K ^ 6 * D 0 * D 1 by bound]
  have : log (2 + size (m a).g * (K * fldRoot (D 0 * K ^ 4)) * (m a).scale 1) ≤ 9 * K := by
    grw [this, log_mul, log_mul, log_pow, (hD 0).2, (hD 1).2, log_le_self] <;> first | positivity | (push_cast; linarith)
  grw [this, ((hm a).2 0).2]
  nlinarith [show 1 ≤ K * D 0 by bound]

include score card

theorem exists_bounded (large : 9 * exists_balanced_slopes.choose ≤ K) (deg : 250 * (fldDeg * Fintype.card RayClass : ℝ) ≤ K) : ∃ d : Rows ι, D 0 * d.s ≤ d.w ∧ d.w ≤ D 0 * K ^ 4 * d.s ∧
    (∀ i, ∃ k : FldInt, size (d.B i * slide (k : Adele)) ≤ exists_balanced_slopes.choose) ∧
    f (d.array (table m)) ≤ f (c.array (table m)) + 12 * (Fintype.card (ι × α) + Fintype.card ι + 1) := by
  classical
  obtain ⟨M0, slopes⟩ := exists_balanced_slopes.choose_spec
  generalize exists_balanced_slopes.choose = M at *
  have := (hD 0).1
  have := fldDeg_pos
  have k : (0 : ℝ) < (K : ℝ)⁻¹ := by positivity
  have sq : Tendsto (D 0 * K ^ 4 * ·) atTop atTop := tendsto_id.const_mul_atTop (by positivity)
  obtain ⟨r, ⟨J, _, γ, many, ne, z⟩, ⟨S, mem, principal, mass⟩, far, short, ratio⟩ := ((sq.eventually slopes).and <|
    ((tendsto_atTop_add_const_right _ (-3) (tendsto_log_atTop.comp sq)).eventually exists_principal_primes).and <|
    (tendsto_real_leg.eventually (eventually_farLegs.1 (IsCongruenceLipschitz.far W k c (table m) 1))).and <|
    (eventually_all.2 (eventually_short big hD hm)).and (eventually_ge_atTop (D 1))).exists
  dsimp only [comp] at mem
  have := (hD 1).1.trans ratio
  have coe := Leg.coe_real (one_pos.trans_le this)
  have n0 : 0 < D 0 * K ^ 4 * r := by positivity
  generalize e : D 0 * K ^ 4 * r = N at *
  obtain ⟨δ, A⟩ := far 1
  obtain ⟨j, B⟩ := score.directions (c := ⟨1, .real r, 1⟩) (x := table m) (γ := γ) (s := D 0 * r) k
    (fun a => by dsimp only; grw [((hm _).2 1).2, ← ((hm _).2 0).1, coe]; simpa) ne one_pos (by bound)
    (fun a => by simpa using ((hm _).2 1).1) (fun a => by dsimp only; grw [((hm _).2 0).2, coe])
    (fun i => by grw [card_table, card, ← many, ← e]; field_simp; linarith) δ
  replace mem q (i : q ∈ S) : N / 25 ≤ (q : ℝ) ∧ (q : ℝ) ≤ N := by
    have : 3 ≤ log 25 := by rw [le_log_iff_exp_le (by simp), show (3 : ℝ) = (3 : ℕ) by simp, ← exp_one_pow]; grw [exp_one_lt_d9]; norm_num
    rw [← log_le_log_iff (by positivity) (prime_pos q), ← log_le_log_iff (prime_pos q) (by positivity), log_div (by positivity) (by simp)]
    constructor <;> linarith [mem q i]
  have ample : 10 * K ^ 2 * D 0 * r ≤ ∑ q ∈ S, ddeg (power W q (K : ℝ)⁻¹) := calc
    _ ≤ (K : ℝ)⁻¹ * (N / 25) / fldDeg * ∑ q ∈ S, log q / q := by grw [← mass, ← e]; field_simp; linarith
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun q i => by have := prime_pos q; grw [(mem q i).1, divisorDegree_power]; exact le_of_eq (by field)
  let d : Rows ι := ⟨fun i => ofInt (γ (j i)), .real r, 1⟩
  obtain ⟨q, i, C⟩ := score.exists_le (c := Fintype.card (ι × α)) (P := d.array (table m)) (l := fun _ => 10 * K ^ 2 * D 0 * r)
    (fun q : RayPrime => (d.stretch (q.leg ^ 0) (q.leg ^ 1)).array (table m)) univ (moduli_power S fun _ => k) (nonempty_of_sum_ne_zero (mass.trans_lt' (by positivity)).ne')
    (fun a => (short a.2 _ ((z (j a.1)).1.trans (by gcongr; linarith))).mono (le_of_eq (by field)))
    (by rw [sum_const, card_univ, nsmul_eq_mul, zero_add]; gcongr)
    fun q i a _ => have := principal q i; d.frobenius q 0 1 _ k.le nofun fun _ => power_mono (by grw [← ((hm _).2 1).1]; simp [d])
  obtain ⟨lo, hi⟩ := mem q i
  rw [pow_zero, pow_one, card_univ] at C
  refine ⟨d.stretch 1 q.leg, ?_, by simpa only [d, Rows.stretch, one_mul, mul_one, coe, e, q.coe_leg], fun i => by simpa [d] using (z (j i)).2 q lo hi, ?_⟩
  · simp only [d, Rows.stretch, one_mul, mul_one, coe, q.coe_leg]; grw [← lo, ← e, ← big]; nlinarith
  · specialize A score
    simp only [Pi.one_apply, one_mul, mul_one] at A B
    linarith [(Fintype.card ι).cast_nonneg (α := ℝ)]

theorem exists_few_directions (large : BeyondField K) : ∃ (J : Type) (_ : Fintype J) (Q : J → α → Problem) (j : ι → J), Fintype.card J ≤ D 0 * D 1 * K ^ (20 * fldDeg + 12) ∧
    f (fun z => Q (j z.1) z.2) ≤ f (c.array (table m)) + 16 * (Fintype.card (ι × α) + Fintype.card ι + 1) := by
  classical
  obtain ⟨large, deg, S, few, net⟩ := large
  obtain ⟨d, lo, hi, z, A⟩ := exists_bounded (c := c) score big card hD hm large deg
  choose n z using z
  choose B near using fun i => net _ (z i)
  have := (hD 0).1
  have := (hD 1).1
  have : (1 : ℝ) ≤ K := by linarith
  have s := d.s.pos
  have w := d.w.pos
  have k : (0 : ℝ) < (K : ℝ)⁻¹ := by positivity
  have C := score.near (P := d.array (table m))
      (Q := Rows.array ⟨fun i => B i * ofInt (IntMat.slide (-n i) * .fricke), d.w, d.s⟩ (table fun a => (m a).mirror)) k fun a => by
    have u := d.near_of_move (B := fun i => B i * slide (-toAdele (n i))) (h := (K ^ 3)⁻¹) (by positivity)
      (fun i => by simpa [mul_assoc, slide_inv] using near i) (table m a)
    have := size_pos (m a.2).g
    simpa [Rows.array, Rows.row, mul_assoc] using (u.trans Near.mirror.symm).mono (h' := (K : ℝ)⁻¹) (by grw [(hm _).1]; exact le_of_eq (by field))
  obtain ⟨j, E⟩ := score.directions (c := ⟨fun i => B i, d.w, d.s⟩) (x := table fun a => (m a).mirror) (γ := fun j : Fin ⌊D 0 * D 1 * K ^ 8⌋₊ => .upper j.1)
    (s := D 1 * d.w) k (fun a => show (m _).scale 0 * d.s ≤ (m _).scale 1 * d.w by grw [((hm _).2 0).2, ← ((hm _).2 1).1, lo, one_mul])
    ⟨by simp, fun _ _ _ => by simp; omega⟩ s (by nlinarith) (fun a => le_mul_of_one_le_left s.le ((hm _).2 _).1)
    (fun a => mul_le_mul_of_nonneg_right ((hm _).2 1).2 w.le)
    (fun i => by
      have : 9 * (D 0 * D 1 * K ^ 7) ≤ ⌊D 0 * D 1 * K ^ 8⌋₊ := by nlinarith [Nat.lt_floor_add_one (D 0 * D 1 * K ^ 8), show 1 ≤ D 0 * D 1 * K ^ 7 by bound]
      grw [card_table, card, Fintype.card_fin, ← this, hi]; field_simp; norm_num) fun i => IntMat.slide (-n i) * .fricke
  refine ⟨S × Fin _, inferInstance, fun z a => (m a).mirror.problem ⟨z.1 * ofInt (.upper z.2.1), d.w, d.s, 0⟩, fun i => (B i, j i), ?_,
    E.trans (by linarith [(Fintype.card ι).cast_nonneg (α := ℝ)])⟩
  grw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, few, Nat.cast_mul, Nat.floor_le (by positivity)]
  exact le_of_eq (by push_cast; ring)

end RankTwoForms.Planes.Entropy
