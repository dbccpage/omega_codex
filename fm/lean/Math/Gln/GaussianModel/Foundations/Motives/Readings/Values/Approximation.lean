import Gln.GaussianModel.Foundations.Motives.Readings.Values.Digits
import Gln.GaussianModel.Foundations.Motives.Readings.Values.CentralLimit
import Gln.GaussianModel.Foundations.Motives.Readings.ExistenceClasses

noncomputable section
namespace GaussianFoundations.Motives.Readings.Values
open Set Function _root_.GaussianFoundations.Flag Filter Topology
variable {L : Lin} [World L] {κ : ℝ}

def Bits.lists (B : Bits L) (pos : 0 < κ) (rate : Tendsto (fun n => B.var n / n) atTop (𝓝 κ)) : Lists L Site Bool where
  gate := B.gate
  value T := (√κ)⁻¹ • B.value T
  same h := by rw [aut_smul, B.gate_smul_value_of_eqOn_iff h]
  near ε p := by
    obtain ⟨C, h⟩ : BddAbove (range fun n => |B.var n / κ - n| - ε ^ 2 / 2 * n) := IsBoundedUnder.bddAbove_range <| isBoundedUnder_of_eventually_le (a := 0) <| by
      filter_upwards [Metric.tendsto_nhds.1 (rate.div_const κ) (ε ^ 2 / 2) (by positivity), eventually_gt_atTop 0] with n l q
      grw [← l, show B.var n / κ - n = (B.var n / n / κ - κ / κ) * n by field_simp]; simp [Real.dist_eq]
    have c : 0 ≤ C := (h ⟨0, rfl⟩).trans' (by simp)
    refine ⟨√(2 * C), fun S T l => ?_⟩
    have le : (S.card : ℝ) ≤ T.card := by gcongr
    grw [d2_smul _ _ (by positivity), Real.le_sqrt_of_sq_le (B.d2_value l), inv_mul_eq_div, ← Real.sqrt_div' _ pos.le]
    refine sqrt_le_add (by positivity) (by positivity) ?_
    grw [← pow_add_pow_le (by positivity) (by positivity) two_ne_zero, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by simp), Real.sq_sqrt (by linarith), sub_div]
    linarith [(abs_le.1 (sub_le_iff_le_add.1 (h ⟨S.card, rfl⟩))).1, (abs_le.1 (sub_le_iff_le_add.1 (h ⟨T.card, rfl⟩))).2, mul_le_mul_of_nonneg_left le (sq_nonneg ε)]

instance hasRough : HasRough := ⟨fun {L} _ B ℓ two => by
  have := Fin.nontrivial_iff_two_le.2 two.out
  obtain ⟨B, κ, ⟨pos, -⟩, rate⟩ := (exists_bits B).some.exists_rate
  have site := Nat.pairEquiv.toEmbedding.trans (Infinite.natEmbedding Site)
  choose N big c le small using fun n : ℕ => exists_powers two.out (δ := 1 / (n + 1) / (n + 1)) (by positivity) (n + 1)
  have N0 n : 0 < N n := n.succ_pos.trans_le (big n)
  replace big : Tendsto N atTop atTop := tendsto_atTop_mono big (tendsto_add_atTop_nat 1)
  choose G E mul fin rare same using fun n => exists_stage site (.range n) (le n)
  have card N T : (block site N T).card = T.card * N := by simp [block]
  have sub (T : Finset ℕ) : ∀ᶠ n in atTop, T ⊆ .range n := tendsto_finset_range.eventually_ge_atTop T
  have gateOn_image (γ : Gate ℕ (Fin ℓ)) : ∀ᶠ n in atTop, GateOn (Finset.range n) γ.1 := let ⟨T, h⟩ := Gate.exists_finset γ; (sub T).mono fun _ l => h.mono l
  refine ⟨fun n γ => B.gate (G n γ), fun γ δ => ?_, fun n T => (√(κ * N n))⁻¹ • B.value (block site (N n) T), fun n T => ((B.centred_value _).smul _).neutral,
    site, fun n i => (((B.centred_value _).smul _).mono (by simp [block, Set.subset_def])).lies,
    fun i f C h k => by simpa [card] using B.gaussian pos rate (T := fun n => block site (N n) {i}) (by simpa [card]) C h k, fun {S T} d => ?_, fun {γ S T} h => ?_⟩
  · filter_upwards [gateOn_image γ, gateOn_image δ] with n h k; rw [mul n γ δ h k, map_mul]
  · have lim (k : ℕ) : Tendsto (fun n => B.var (k * N n) / (κ * N n)) atTop (𝓝 k) := by
      obtain rfl | p := k.eq_zero_or_pos
      · simpa using ((tendsto_natCast_atTop_atTop.comp big).const_mul_atTop pos).const_div_atTop (B.var 0)
      convert ((rate.comp (big.const_mul_atTop' p)).div_const κ).mul_const (k : ℝ) using 2 <;> simp [field]
    refine squeeze_zero (fun _ => d2_nonneg ..) (fun n => ?_) (by simpa using (((lim (S.card + T.card)).sub (lim S.card)).sub (lim T.card)).sqrt)
    grw [← Flag.smul_add _ _ (by positivity), d2_smul _ _ (by positivity), show block site (N n) (S ∪ T) = block site (N n) S ∪ block site (N n) T by simp [block, Finset.map_union],
      Real.le_sqrt_of_sq_le (B.d2_add_value (by simp [block, Finset.disjoint_product, d])), inv_mul_eq_div, ← Real.sqrt_div' _ (by positivity)]
    simp only [card, sub_div, add_mul, le_rfl]
  have r : Reads (S.restrict : (ℕ → Fin ℓ) → _) T.card := .of_iff_gate_eqOn fun x y => restrict_eq_iff_eqOn.trans (h x y)
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨η, p, l⟩ := exists_pos_mul_lt p √T.card
  let V := B.lists pos rate
  obtain ⟨δ, q, C, key⟩ := V.usually p
  filter_upwards [gateOn_image γ, sub S, sub T, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const q,
    ((Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp big)).const_div_atTop C).eventually_lt_const (sub_pos.2 l)] with n g s t q l
  have k := key (.digits (block site (N n) S)) ((Reads.digits (block site (N n) T)).gate (G n γ)) (fin n)
    (by grw [rare, small, ← q, Finset.card_range, ← mul_comm_div]; exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by simp) (by positivity)))
    fun x y a b => by simpa only [restrict_eq_iff_eqOn] using (same n γ g S s T t h x y a b).2
  rw [V.flag_eq (γ := 1) (k := Finset.restrict _) fun _ _ => restrict_eq_iff_eqOn, V.flag_eq (γ := G n γ) fun _ _ => restrict_eq_iff_eqOn, ← d2_aut (V.gate (G n γ)), card, card,
    ((Reads.digits S).le r .rfl).antisymm (r.le (.digits S) .rfl), inv_one, map_one, one_smul, map_inv, smul_inv_smul, sub_self] at k
  have e T : (√(κ * N n))⁻¹ • B.value T = (√(N n))⁻¹ • V.value T := .trans (by simp) (Flag.smul_smul _ (by positivity) (by positivity)).symm
  have := N0 n
  grw [Real.dist_0_eq_abs, abs_of_nonneg (d2_nonneg ..), e, e, aut_smul, d2_smul _ _ (by positivity), show B.gate = V.gate from rfl, k]
  exact (lt_sub_iff_add_lt'.1 l).trans_eq' (by simp [field])⟩

end GaussianFoundations.Motives.Readings.Values
