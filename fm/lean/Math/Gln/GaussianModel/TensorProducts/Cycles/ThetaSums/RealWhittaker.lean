import Gln.GaussianModel.TensorProducts.Cycles.ThetaSums.PartitionOfUnity

noncomputable section
namespace GaussianTensorProducts.Cycle.Sample
open Grand Grand.Limit Finset Matrix Filter Topology
open scoped ContDiff

variable {n M : ℕ} {y B B' : ℝ} {c g t u : Mat n} {μ : Fin n → ℝ}

theorem exists_inverse {K : Type} [CommRing K] {u : Matrix (Fin n) (Fin n) K} (h : IsUnipotent u) : ∃ U ∈ unipotents n K, U.1 = u :=
  ⟨((isUnit_iff_isUnit_det u).2 (det_unipotent h ▸ isUnit_one)).unit, h, rfl⟩

theorem unipotent_map {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) {u : Matrix (Fin n) (Fin n) K} (h : IsUnipotent u) : IsUnipotent (u.map f) :=
  ⟨h.1.map f, by simp [h.2]⟩

theorem unipotent_upper (M) (V : Upper n) : IsUnipotent (upper M V) := ⟨fun k j (l : j < k) => by simp [upper, pad, l.ne', l.not_gt], by simp [upper, pad]⟩

theorem unipotent_real (M) (V : Upper n) : IsUnipotent ((upper M V).map Int.cast : Mat n) := unipotent_map (Int.castRingHom ℝ) (unipotent_upper M V)

def Reduced (B : ℝ) (t : Mat n) : Prop := ∃ (g : GL (Fin n) ℝ) (u : Mat n), IsSmall B g ∧ IsUnipotent u ∧ g.1 * u = t

theorem Reduced.of_mul (un : IsUnipotent u) : Reduced B (t * u) → Reduced B t := by
  rintro ⟨g, _, s, a, e⟩
  obtain ⟨U, m, rfl⟩ := exists_inverse un
  exact ⟨g, _, s, unipotent_mul a (inv_mem m), by rw [← mul_assoc, e, U.mul_inv_cancel_right]⟩

theorem Lower.diag (a : Lower c) (b : Lower g) (k) : (c * g) k k = c k k * g k k :=
  Fintype.sum_eq_single k fun _ h => h.lt_or_gt.elim (fun l => mul_eq_zero_of_right _ (b _ _ l)) fun l => mul_eq_zero_of_left (a _ _ l) _

theorem Lower.inv_mul {c : GL (Fin n) ℝ} (a : Lower c.1) (b : Lower g) : Lower (c⁻¹.1 * g) := fun k j l => by
  have := c.invertible
  simpa using (blockTriangular_inv_of_blockTriangular (M := c.1) (b := OrderDual.toDual) a).mul (N := g) b l

theorem Near.within (h : Near y g) (s : Tiny n y) : Within (2 * (8 * gap n)) g := fun k j => ((h.le k j).trans (s.eps_small _)).trans <| by
  unfold gap; field_simp; linarith [s.le]

theorem inPatch_iff (s : Tiny n y) (low : Lower g) (un : IsUnipotent u) : InPatch y (g * u) ↔ Near y g := by
  refine ⟨fun ⟨c, v, near, a, e⟩ => ?_, fun h => ⟨g, u, h, un, rfl⟩⟩
  obtain ⟨U, m, rfl⟩ := exists_inverse un
  obtain rfl : c * (v * U⁻¹.1) = g := by rw [← mul_assoc, e, U.mul_inv_cancel_right]
  have val := (near.within s).val_unit
  have l := Lower.inv_mul (c := unit c) (val.symm ▸ near.lower) low
  rw [← mul_assoc, Units.inv_mul_of_eq val, one_mul] at l
  have := unipotent_mul a (inv_mem m)
  rwa [show v * U⁻¹.1 = 1 from ext fun k j => by
    obtain h | rfl | h := lt_trichotomy k j
    exacts [(l _ _ h).trans (one_apply_ne h.ne).symm, (this.2 k).trans (one_apply_eq k).symm, (this.1 h).trans (one_apply_ne h.ne').symm], mul_one]

open Classical in
def truncatedWaveAverage (y : ℝ) (c : Mat n) (μ : Fin n → ℝ) (t : Mat n) : ℂ := if InPatch y t then waves y c μ t else 0

theorem of_truncatedWaveAverage (s : Tiny n y) {a : GL (Fin n) ℝ} (small : IsSmall B a) (h : truncatedWaveAverage y c μ (a⁻¹.1 * t) ≠ 0) :
    Reduced (n * (B * 2)) t ∧ Real.log t.det ≤ Real.log a.1.det + 1 / 100 := by
  obtain ⟨g, u, near, un, e⟩ : InPatch y (a⁻¹.1 * t) := by by_contra no; exact h (by simp only [truncatedWaveAverage, no, ↓reduceIte])
  obtain rfl := a.eq_inv_mul_iff_mul_eq.1 e
  have w := near.within s
  have p (k) := one_half_pos.trans_le (w.half_le k)
  refine ⟨⟨_, u, small_mul small w.small, un, by rw [Units.val_mul, w.val_unit, mul_assoc]⟩, ?_⟩
  rw [det_mul, det_mul, det_unipotent un, mul_one, det_of_isLowerTriangular g near.lower, Real.log_mul a.det_ne_zero (prod_pos fun k _ => p k).ne',
    Real.log_prod fun k _ => (p k).ne']
  grw [sum_le_sum (g := fun _ => y) fun k _ => (Real.log_le_sub_one_of_pos (p k)).trans (le_of_abs_le (by simpa using (near.le k k).trans (s.eps_small _)))]
  simpa using s.mul_le

def averagingKernel (y : ℝ) (g c : Mat n) : ℂ := ∏ k, ∏ j, if k < j then 1 else ker (rate y j * (g k j - c k j))

variable (n) in
def volume (y : ℝ) (M : ℕ) : ℝ := leads (.of fun _ _ : Fin n => y ^ 3 * M)

theorem le_leads (h : ∀ k, 1 / 4 ≤ g k k) : ((1 / 4) ^ n) ^ n ≤ leads g := by
  simp only [← Fin.prod_const, leads, lead]; gcongr; split_ifs; exacts [h _, by norm_num]

open Classical in
theorem hasSum_cut (s : Tiny n y) (lc : Lower c) (w : Within (2 * (8 * gap n)) c) (low : Lower g) (un : IsUnipotent u) (pos : 0 < M) (le : M * y ≤ 1)
    (int : ∀ j, ∃ m : ℤ, M * μ j = m) (small : ∀ j, |μ j| * y ≤ 1) :
    HasSum (fun V => (volume n y M / leads c : ℝ) * truncatedWaveAverage y c μ ((unit c)⁻¹.1 * (g * u * (upper M V).map Int.cast)))
      (if Near y ((unit c)⁻¹.1 * g) then phase μ u / leads g * averagingKernel y g c else 0) := by
  have l := Lower.inv_mul (c := unit c) (w.val_unit.symm ▸ lc) low
  have e : c * ((unit c)⁻¹.1 * g) = g := by rw [← mul_assoc, Units.mul_inv_of_eq w.val_unit, one_mul]
  simp only [← mul_assoc]
  generalize (unit c)⁻¹.1 * g = a at *
  subst e
  simp only [truncatedWaveAverage, mul_assoc a, inPatch_iff s l (unipotent_mul un (unipotent_real M _))]
  split_ifs with near; swap; · simp
  simp only [← mul_assoc a]
  convert (hasSum_waves ⟨lc, w.le⟩ s near un pos le int small).mul_left _ using 1
  rw [mul_left_comm, div_eq_mul_inv, mul_assoc, averagingKernel, Finset.prod_comm]
  simp only [volume, leads, lead, ← prod_div_distrib, Complex.ofReal_prod, ← prod_inv_distrib, ← prod_mul_distrib, lc.diag l, Fin.val_fin_lt, of_apply]
  congr! 3 with j _ k
  split_ifs; swap; · simp
  have := Complex.ofReal_ne_zero.2 s.pos.ne'
  have := Nat.cast_ne_zero (R := ℂ).2 pos.ne'
  push_cast; field_simp

theorem near_of_le (s : Tiny n y) (lc : Lower c) (w : Within (2 * (8 * gap n)) c) (low : Lower g) (le : ∀ k j, |rate y j * (g k j - c k j)| ≤ y⁻¹) :
    Near y ((unit c)⁻¹.1 * g) := by
  refine ⟨Lower.inv_mul (w.val_unit.symm ▸ lc) low, fun k j => ?_⟩
  have := s.pos
  have p := s.rate_pos j
  have := s.eps_pos (j + 1)
  have : ‖c *ᵥ (((unit c)⁻¹.1 * g - 1) · j)‖ ≤ y⁻¹ / rate y j := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => by
    change |(c * ((unit c)⁻¹.1 * g - 1)) k j| ≤ _
    rw [mul_sub_one, ← mul_assoc, Units.mul_inv_of_eq w.val_unit, le_div_iff₀' p]; simpa [abs_of_pos p] using le k j
  refine (norm_le_pi_norm (((unit c)⁻¹.1 * g - 1) · j) k).trans ?_
  grw [Tight.le_norm ⟨lc, w.le⟩, this, rate]; field_simp; nlinarith [s.small]

theorem sum_piece {S : Finset (Arr n)} {w : Arr n → ℂ} {δ δ' : ℝ} (s : Tiny n y) (low : Lower g) (un : IsUnipotent u) (pos : 0 < M) (le : M * y ≤ 1)
    (int : ∀ j, ∃ m : ℤ, M * μ j = m) (small : ∀ j, |μ j| * y ≤ 1) (lc : ∀ c ∈ S, Lower (.of c)) (supp : ∀ c, w c ≠ 0 → Within (2 * (8 * gap n)) (.of c))
    (approx : ‖w (of.symm g) - ∑ c ∈ S, averagingKernel y g (.of c) * w c‖ ≤ δ) (z : 0 ≤ δ')
    (tail : ∀ c k j, ¬k < j → y⁻¹ ≤ |rate y j * (g k j - c k j)| → ‖averagingKernel y g (.of c) * w c‖ ≤ δ') :
    ∃ a, HasSum (fun V => ∑ c ∈ S, w c * ((volume n y M / leads (.of c) : ℝ) * truncatedWaveAverage y (.of c) μ ((unit (.of c))⁻¹.1 * (g * u * (upper M V).map Int.cast)))) a ∧
      ‖phase μ u / leads g * w (of.symm g) - a‖ ≤ (4 ^ n) ^ n * (δ + #S * δ') := by
  classical
  have := (norm_nonneg _).trans approx
  refine ⟨phase μ u / leads g * ∑ c ∈ S, if Near y ((unit (.of c))⁻¹.1 * g) then averagingKernel y g (.of c) * w c else 0, ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine hasSum_sum fun c m => ?_
    by_cases e : w c = 0; · simp [e]
    convert (hasSum_cut s (lc c m) (supp c e) low un pos le int small).mul_left (w c) using 1
    split_ifs <;> ring
  by_cases h : ∀ k, 1 / 4 ≤ g k k; swap
  · have far (c) (m : c ∈ S) (near : Near y ((unit (.of c))⁻¹.1 * g)) : w c = 0 := of_not_not fun e => h fun k => by
      have := (lc c m).diag near.lower k
      rw [← mul_assoc, Units.mul_inv_of_eq (supp c e).val_unit, one_mul] at this
      nlinarith [(supp c e).half_le k, (near.within s).half_le k]
    rw [show w (of.symm g) = 0 from of_not_not fun e => h fun k => le_trans (by norm_num) ((supp _ e).half_le k),
      sum_eq_zero fun c m => ite_eq_right_iff.2 fun near => mul_eq_zero_of_right _ (far c m near), mul_zero, sub_self, norm_zero]
    positivity
  rw [← mul_sub]
  refine norm_mul_le_of_le ?_ ((norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add approx ?_))
  · grw [norm_div, Complex.norm_real, ← (le_leads h).trans (Real.le_norm_self _)]; simp [phase]
  rw [← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const]
  refine norm_sum_le_of_le _ fun c m => ?_
  by_cases e : w c = 0; · simpa [e]
  split_ifs with near; · simpa
  by_contra no
  refine near (near_of_le s (lc c m) (supp c e) low fun k j => ?_)
  by_cases l : k < j; · rw [low k j l, lc c m k j l]; simpa using s.pos.le
  exact le_of_not_ge fun a => no (by simpa using tail c k j l a)

theorem norm_kers_le_norm_ker_mul_pow (k j) (l : ¬k < j) : ‖averagingKernel y g c‖ ≤ ‖ker (rate y j * (g k j - c k j))‖ * max 1 (SchwartzMap.seminorm ℝ 0 0 ker) ^ (n * n) := by
  rw [averagingKernel, ← Fintype.prod_prod_type', ← mul_prod_erase _ _ (mem_univ (k, j)), norm_mul, norm_prod]
  gcongr; · simp [l]
  trans ∏ _ ∈ univ.erase (k, j), max 1 (SchwartzMap.seminorm ℝ 0 0 ker)
  · gcongr; split_ifs; exacts [by simp, le_max_of_le_right (ker.norm_le_seminorm ℝ _)]
  rw [prod_const]; exact pow_le_pow_right₀ (le_max_left ..) (by simp)

def Averages (M : ℕ) (H δ : ℝ) (f Ψ : Mat n → ℂ) : Prop := ∀ t, ∃ p ∈ Set.Icc (0 : ℝ) 1, (Reduced H t → p = 1) ∧
  ∃ a, HasSum (fun V => Ψ (t * (upper M V).map Int.cast)) a ∧ ‖p * f t - a‖ ≤ δ

variable {ι : Type} {R H : ι → ℝ}

theorem exists_real {f : ι → Mat n → ℂ} (high : Bounded R H) (one : ∀ i, 1 ≤ H i)
    (mild : Mild (fun x : ι × GL (Fin n) ℝ => R x.1) (fun x (X : Arr n) => f x.1 ((1 + .of X) * x.2.1)) fun _ => 0) :
    ∃ C : ℕ, ∀ {y : ι → ℝ} {M : ι → ℕ} {μ : ι → Fin n → ℝ}, (∀ i, Tiny n (y i)) → (Bounded R fun i => (y i)⁻¹) → (∀ i, big (R i) ^ (C + 1) ≤ (y i)⁻¹) →
      (∀ i, 0 < M i ∧ M i * y i ≤ 1) → (∀ i j, ∃ m : ℤ, M i * μ i j = m) → (∀ i j, |μ i j| * y i ≤ 1) →
      (∀ i t u, IsUnipotent u → f i (t * u) = phase (μ i) u * f i t) →
      ∃ (S : ι → Finset (ℕ × Arr n)) (g : ι → ℕ × Arr n → GL (Fin n) ℝ) (z : ι → ℕ × Arr n → ℂ) (Z δ : ι → ℝ), (Bounded R fun i => (#(S i) : ℝ)) ∧ Bounded R Z ∧
        Negligible R δ ∧ (∀ i, ∀ x ∈ S i, Tight (.of x.2) ∧ IsSmall (n * (H i * 2)) (g i x) ∧ f i (g i x) ≠ 0 ∧ ‖z i x‖ ≤ Z i) ∧
        ∀ i, Averages (M i) (H i) (δ i) (f i) fun t => ∑ x ∈ S i, z i x * truncatedWaveAverage (y i) (.of x.2) (μ i) ((g i x)⁻¹.1 * t) := by
  obtain ⟨r, rp, radius⟩ := exists_radius n
  choose τ small net using fun i => exists_net n (one i) rp
  let m i := #(cube n ((n + 1) * H i / r * H i + 1))
  have few : Bounded R fun i => (m i : ℝ) := bounded_cube (by bounded)
  let w i b := piece (τ i) b (f i)
  have p : 0 < 8 * gap n := by linarith [gap_pos (n := n)]
  have supp (i b c) (h : w i b c ≠ 0) : Within (2 * (8 * gap n)) (.of c) := within_two_mul_of_tent_ne_zero p fun e => h (by simp [w, piece, e])
  have smooth : Mild (fun x : (Σ i, Fin (m i)) × Arr n => R x.1.1) (fun x => piece (τ x.1.1) x.1.2 (f x.1.1)) Prod.snd := by
    refine mild_piece (ι := (Σ i, Fin (m i)) × Arr n) (H := (H ·.1.1)) (high.comp _) (.of_nonneg (b := (m ·.1.1)) (few.imp fun _ h _ => h _) (fun _ => Nat.cast_nonneg _) fun x => Nat.cast_le.2 x.1.2.2.le)
      (small ·.1.1) (fun t => ?_) _
    exact (mild.reindex fun x => (x.1.1, t x) :)
  obtain ⟨C, bound⟩ := smooth.power.exists
  choose A Az bound using fun k => ((eventually_ge_atTop 0).and (bound k)).exists
  have sup (i b) (l : b < m i) (c) : ‖w i b c‖ ≤ A 0 * big (R i) ^ C := by simpa using bound 0 0 le_rfl (⟨i, b, l⟩, c)
  refine ⟨C, fun {y M μ} s inv large level int slow twist => ?_⟩
  have yp (i) := (s i).pos
  obtain ⟨K, grid⟩ := sample_lower n
  choose G card low sample using fun i => grid (Λ := rate (y i)) (D := ⌈2 * ∑ j : Fin n, rate (y i) j⌉₊) (pow_pos (big_pos (R i)) (C + 1)) fun j =>
    ⟨(large i).trans (inv_anti₀ (inv_pos.1 ((s i).rate_pos j)) ((mul_le_of_le_one_left ((s i).eps_pos _).le ((s i).pow_le (a := 0) |>.trans_eq (pow_zero _))).trans
      ((s i).eps_small _))), by grw [← Nat.le_ceil, ← single_le_sum (fun j _ => ((s i).rate_pos j).le) (mem_univ j)]⟩
  have count : Bounded R fun i => (#(G i) : ℝ) := by
    refine .of_nonneg ?_ (fun _ => Nat.cast_nonneg _) fun i => Nat.cast_le.2 (card i)
    simp only [rate, eps, mul_inv, ← inv_pow]; push_cast; bounded
  obtain ⟨δ, neg, δp, approx⟩ := exists_negligible (R := R)
      (Q := fun i δ => ∀ b < m i, ∀ g, Lower g → ‖w i b (of.symm g) - ∑ c ∈ G i, averagingKernel (y i) g (.of c) * w i b c‖ ≤ δ)
      (fun _ _ _ l h b x g y => (h b x g y).trans l) fun k => ⟨|K (k + C)| * A (k + C + 1), fun i b l g lg => by
    refine (sample i (K := k + C) (B := A (k + C + 1) * (big (R i) ^ C) ^ (k + C + 1 + 1)) (w := w i b)
      (g := of.symm g) (contDiff_iff_contDiffAt.2 fun c => smooth.1 (⟨i, b, l⟩, c)) (fun c => bound (k + C + 1) _ le_rfl (⟨i, b, l⟩, c))
      (fun c h => (supp i b c h).abs_le) lg).trans ?_
    have := Az (k + C + 1); have o := one_le_big (R i)
    calc _ = K (k + C) * A (k + C + 1) / big (R i) ^ (k + 1) := by field_simp; ring
      _ ≤ _ := by gcongr; exacts [le_abs_self _, k.le_succ]⟩
  obtain ⟨ε, neg', εp, tail⟩ := Negligible.exists_uniform (R := R) (fun x : {x : ι × ℝ // (y x.1)⁻¹ ≤ |x.2|} => x.1.1) (f := fun x => ker x.1.2) <| by
    refine .trans (by simpa using (negligible_ker (n := 1)).comp fun (x : {x : ι × ℝ // (y x.1)⁻¹ ≤ |x.2|}) _ => x.1.2) (Bounded.self.of_abs_le fun x => ?_)
    exact (abs_le_big _).trans ((le_self_pow₀ (one_le_big _) C.succ_ne_zero).trans ((large _).trans x.2))
  refine ⟨fun i => {x ∈ range (m i) ×ˢ G i | w i x.1 x.2 ≠ 0}, fun i x => τ i x.1 * unit (.of x.2), fun i x => w i x.1 x.2 * (volume n (y i) (M i) / leads (.of x.2) : ℝ),
    fun i => A 0 * big (R i) ^ C * (1 / ((1 / 4) ^ n) ^ n),
    fun i => m i * ((4 ^ n) ^ n * (δ i + #(G i) * (ε i * max 1 (SchwartzMap.seminorm ℝ 0 0 ker) ^ (n * n) * (A 0 * big (R i) ^ C)))),
    (few.mul count).of_nonneg (fun _ => Nat.cast_nonneg _) fun i => by grw [card_filter_le]; simp, by bounded, by bounded, fun i x mem => ?_, fun i t => ?_⟩
  · simp only [mem_filter, mem_product, mem_range] at mem
    have c := supp _ _ _ mem.2
    refine ⟨⟨low i _ mem.1.2, c.le⟩, small_mul (small _ _) c.small, by rw [Units.val_mul, c.val_unit]; exact right_ne_zero_of_mul mem.2,
      norm_mul_le_of_le (sup _ _ mem.1.1 _) ?_⟩
    rw [Complex.norm_real, norm_div]; gcongr; swap
    · exact (le_leads fun k => le_trans (by norm_num) (c.half_le k)).trans (le_abs_self _)
    have := yp i
    have : ‖y i ^ 3 * M i‖ ≤ 1 := by grw [Real.norm_of_nonneg (by positivity), (s i).pow_le (a := 1) (b := 3)]; linarith [level i]
    simp only [volume, leads, lead, norm_prod]
    trans ∏ _ : Fin n, ∏ _ : Fin n, 1; swap; · simp
    gcongr; split_ifs; exacts [this, by simp]
  refine ⟨∑ b ∈ range (m i), share (τ i) b t, by simp [sum_share, bump.nonneg, bump.le_one], ?_, ?_⟩
  · rintro ⟨g, u, sm, un, rfl⟩
    obtain ⟨b, l, h⟩ := net i g sm
    rw [sum_share, bump_zero, sub_zero]
    grw [← le_abs_self, total, ← single_le_sum (fun _ _ => by exact prod_nonneg fun _ _ => prod_nonneg fun _ _ => bump.nonneg) (mem_range.2 l), ← mul_assoc,
      minors_mul un, matrixTentFunction_eq_one gap_pos (radius _ h)]
    norm_num
  have := δp i; have := εp i; have := Az 0; have := big_pos (R i)
  have each (b) (l : b ∈ range (m i)) : ∃ a, HasSum (fun V => ∑ c ∈ G i, w i b c * ((volume n (y i) (M i) / leads (.of c) : ℝ) *
      truncatedWaveAverage (y i) (.of c) (μ i) ((unit (.of c))⁻¹.1 * ((τ i b)⁻¹.1 * t * (upper (M i) V).map Int.cast)))) a ∧ ‖share (τ i) b t * f i t - a‖ ≤
      (4 ^ n) ^ n * (δ i + #(G i) * (ε i * max 1 (SchwartzMap.seminorm ℝ 0 0 ker) ^ (n * n) * (A 0 * big (R i) ^ C))) := by
    rw [mem_range] at l
    by_cases h : ∃ g u, Lower g ∧ IsUnipotent u ∧ g * u = (τ i b)⁻¹.1 * t; swap
    · refine ⟨0, hasSum_zero.congr_fun fun V => sum_eq_zero fun c mem => of_not_not fun ne => h ?_, ?_⟩
      · obtain ⟨g, u, near, un, e⟩ := (@ite_ne_right_iff _ _ (_) _ _).1 (right_ne_zero_of_mul (right_ne_zero_of_mul ne)) |>.1
        obtain ⟨U, k, val⟩ := exists_inverse (unipotent_real (M i) V)
        rw [Units.eq_inv_mul_iff_mul_eq, (supp _ _ _ (left_ne_zero_of_mul ne)).val_unit, ← val, ← Units.mul_inv_eq_iff_eq_mul] at e
        exact ⟨.of c * g, _, fun _ _ l => BlockTriangular.mul (M := .of c) (N := g) (b := OrderDual.toDual) (low i c mem) near.lower l,
          unipotent_mul un (inv_mem k), by simpa only [mul_assoc] using e⟩
      rw [show share (τ i) b t = 0 from of_not_not fun ne => h ((exists_of_share ne).imp fun _ => .imp fun _ => .imp_right (·.2))]
      simp only [Complex.ofReal_zero, zero_mul, sub_self, norm_zero]; positivity
    obtain ⟨g, u, lg, un, e, close⟩ : ∃ g u, Lower g ∧ IsUnipotent u ∧ g * u = (τ i b)⁻¹.1 * t ∧ (share (τ i) b t = 0 ∨ Within (8 * gap n) g) := by
      by_cases z : share (τ i) b t = 0; · simpa only [z, true_or, and_true]
      obtain ⟨g, u, a, b, c, d⟩ := exists_of_share z; exact ⟨g, u, a, c, d, .inr b⟩
    rw [← e]
    convert sum_piece (s i) lg un (level i).1 (level i).2 (int i) (slow i) (low i) (supp i b) (approx i b l g lg)
      (δ' := ε i * max 1 (SchwartzMap.seminorm ℝ 0 0 ker) ^ (n * n) * (A 0 * big (R i) ^ C)) (by positivity) fun c k j a o =>
      norm_mul_le_of_le ((norm_kers_le_norm_ker_mul_pow k j a).trans (mul_le_mul_of_nonneg_right (tail ⟨(i, _), o⟩) (by positivity))) (sup i b l c) using 6
    obtain rfl := (τ i b).eq_inv_mul_iff_mul_eq.1 e
    rw [← mul_assoc, share_mul un] at close ⊢
    obtain z | near := close; · simp [w, piece, z]
    have : (leads g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (lt_of_lt_of_le (by positivity) (le_leads fun k => le_trans (by norm_num)
      (Within.half_le (fun k j => (near k j).trans (by linarith)) k))).ne'
    simp only [w, piece, Equiv.apply_symm_apply, matrixTentFunction_eq_one p near, twist i _ _ un]; push_cast; field_simp
  choose! a sum le using each
  refine ⟨_, (hasSum_sum sum).congr_fun fun V => ?_, ?_⟩
  · beta_reduce
    rw [sum_filter_of_ne fun _ _ h => left_ne_zero_of_mul (left_ne_zero_of_mul h), sum_product]
    simp only [_root_.mul_inv_rev, Units.val_mul, mul_assoc]
  rw [Complex.ofReal_sum, Finset.sum_mul, ← sum_sub_distrib]
  exact (norm_sum_le_of_le _ le).trans_eq (by rw [sum_const, card_range, nsmul_eq_mul])

theorem negligible_rest {y : ι → ℝ} {c : ι → Mat n} {T : ι → GL (Fin n) ℝ} (h : ∀ i, Tight (c i)) (s : ∀ i, Tiny n (y i)) (large : Bounded (fun i => (y i)⁻¹) R)
    (high : Bounded R H) (small : ∀ i, IsSmall (H i) (T i)) (μ : ι → Fin n → ℝ) (P : ι → Matrix (Fin n) (Fin n) ℤ → Prop) [∀ i, DecidablePred (P i)] :
    Negligible R fun i => ∑' A, if P i A then (waves (y i) (c i) (μ i) - truncatedWaveAverage (y i) (c i) (μ i)) ((T i).1 * A.map Int.cast) else 0 := by
  let Z (x : ι × Matrix (Fin n) (Fin n) ℤ) j := shape (y x.1) (c x.1) j *ᵥ (((T x.1).1 * x.2.map Int.cast - 1 : Mat n) · j)
  have inv : Bounded (fun x => max (y x.1)⁻¹ ‖Z x‖) fun x => (y x.1)⁻¹ := Bounded.self.of_nonneg (fun _ => (inv_pos.2 (s _).pos).le) fun _ => le_max_left ..
  have size : Bounded (fun x => max (y x.1)⁻¹ ‖Z x‖) fun x => ‖Z x‖ := Bounded.self.of_nonneg (fun _ => norm_nonneg _) fun _ => le_max_right ..
  have scale := (large.comp Prod.fst).trans inv
  have key : Negligible (fun x : Arr n => ‖x‖) fun x => ∏ j, ∏ k, ker (x j k) := fun K => by
    obtain ⟨M, le⟩ := negligible_ker (n := n) K
    refine ⟨2 ^ K * ∏ _ : Fin n, M, fun x => ?_⟩
    have o (s : Finset (Fin n)) : 1 ≤ ∏ k ∈ s, big ‖x k‖ := prod_induction _ _ (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ => one_le_big _
    have l : ‖x‖ ≤ ∏ k, big ‖x k‖ := (pi_norm_le_iff_of_nonneg (zero_le_one.trans (o _))).2 fun k => by
      rw [← mul_prod_erase _ _ (mem_univ k)]; exact (le_big _).trans (le_mul_of_one_le_right (big_pos _).le (o _))
    have : big ‖x‖ ≤ 2 * ∏ k, big ‖x k‖ := max_le (by linarith [o univ]) (by linarith [o univ, abs_norm x])
    grw [pow_le_pow_left₀ (big_pos _).le this, mul_pow, mul_assoc, norm_prod, ← prod_pow, ← prod_mul_distrib]
    gcongr; exacts [fun _ _ => mul_nonneg (pow_pos (big_pos _) _).le (norm_nonneg _), le _]
  refine .tsum ((Zero.counted_int (Fin n × Fin n)).comp (e := fun (A : Matrix (Fin n) (Fin n) ℤ) p => A p.1 p.2) fun _ _ e => ext fun k j => congrFun e (k, j))
    (fun K => (key K).imp fun M le x => ?_) scale ?_
  · refine le_trans ?_ (le (Z x))
    have := big_pos ‖Z x‖
    simp only [Pi.sub_apply, truncatedWaveAverage]
    split_ifs with _ a
    rotate_left
    · rw [max_eq_right (le_of_not_ge fun l => a (inPatch (h _) (s _) fun j => (norm_le_pi_norm (Z x) j).trans l))]; simp [waves, packet, Z]
    all_goals simp only [sub_self, norm_zero, mul_zero]; positivity
  have := (high.comp Prod.fst).trans scale
  refine .of_nonneg (b := fun x => |n * (H x.1 * ((y x.1)⁻¹ ^ 3 * ‖Z x‖ + 1))|) (by bounded) (fun _ => norm_nonneg _) fun x =>
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun p => le_trans ?_ (le_abs_self _)
  have := (s x.1).pos
  have := abs_mul_le (t := (T x.1).1 * x.2.map Int.cast) (H' := (y x.1)⁻¹ ^ 3 * ‖Z x‖ + 1) (small x.1 · · |>.2) (fun k j =>
    (norm_le_norm_sub_add (E := ℝ) _ ((1 : Mat n) k j)).trans (add_le_add ((norm_le_pi_norm (((T x.1).1 * x.2.map Int.cast - 1 : Mat n) · j) k).trans
      (((h x.1).le_shape (j := j) (s x.1) _).trans (by gcongr; exact norm_le_pi_norm (Z x) j))) abs_one_le)) p.1 p.2
  rwa [Units.inv_mul_cancel_left] at this

end GaussianTensorProducts.Cycle.Sample
