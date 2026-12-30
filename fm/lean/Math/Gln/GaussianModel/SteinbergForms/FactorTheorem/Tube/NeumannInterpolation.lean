import Gln.GaussianModel.SteinbergForms.FactorTheorem.Tube.PoincareSeries
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Tube.DiagonalIdealPower
import Gln.GaussianModel.SteinbergForms.Lamination.NormalCrossings

namespace SteinbergForms.Lam.Tube

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Factor Factor.Koszul Filter Topology MeasureTheory MulOpposite Finset
open SteinbergRankThree (AdicField Bop)
open scoped NNReal

noncomputable section

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V : Set Gd} {B : Set LeafGroup} {δ : D'ˣ} {ι : Type} [Fintype ι]
  {L : Label K ProductSquare (Fin 2 → Γ) TubeGroup} {w : Fin 2 → Width} {η : Width} {c : ι → Hs₂} {n : σ → ℕ}

def slot (k j : Fin 2) : Slot ProductSquare (Hs m) := (Slot.pi k).comp (.pi j)

theorem isAxis (k) (c : Hs₂) (j) : (slot k j).IsAxis (fun _ => c j) fun z => gap (c j) (z k j) := by
  convert Edge.isAxis ⟨.inr (1, c), k⟩ (by simp) 1 j <;> simp [Edge.dist, Edge.base, Edge.slot, slot]

theorem mem_box {L : Cuts K ProductSquare TubeGroup} {k c s} (o : L.only .univ s = s) :
    s ∈ box L (· k) c η ↔ (slot k 1).along L (fun _ => c 1) (η 1) ((slot k 0).along L (fun _ => c 0) (η 0) s) = 0 := by
  rw [← (isAxis k c 1).mem_iff (by rw [(isAxis k c 0).only_along, o]), ← (isAxis k c 0).mem_sup_iff
    (fun s m => (isAxis k c 0).along_mem_vanishTo m (by simp) (by simp [slot]) _) o, box, boxIdeal, ← sup_univ_eq_iSup]
  simp [univ_fin2]

theorem isClosed_box {L : Cuts K ProductSquare TubeGroup} {Z} (z : MeasurableSet Z) (k c η) : IsClosed {s | L.only Z s ∈ box L (· k) c η} := by
  simp only [mem_box (only_univ_cut z _)]
  exact isClosed_eq ((Jets.continuous_app ((isAxis k c 1).isOper _)).comp ((Jets.continuous_app ((isAxis k c 0).isOper _)).comp (continuous_only _)))
    continuous_const

def spikeRelativeSize (y : Hs m) : ℝ≥0 := ‖standardVertexPeak y‖₊ / canon y ^ peakDeg m

theorem one_le_dip_mul_height_pow (z : Hs m) : 1 ≤ spikeRelativeSize z * height z ^ (2 * (m + 1) * peakDeg m) := by
  obtain ⟨y, r⟩ := exists_vertex (m := m)
  obtain ⟨δ, e⟩ := exists_bump_eq m 1
  have l (γ) : ‖logForm γ y‖₊ ≤ ‖logForm γ z‖₊ * height z ^ (m + 1) := by
    have := prod_le_prod (s := univ) fun i _ => z.form_le_height (γ i)
    simp only [← mem_region_zero.1 r, prod_mul_distrib, prod_const, card_fin] at this
    have p := z.prod_row_pos γ
    grw [nnnorm_logForm γ z, this, div_mul_eq_div_div_swap, div_mul_cancel₀ _ (by simp [(height_pos z).ne']), nnnorm_logForm]
  have := prod_le_prod (s := univ) fun i _ => l (δ i)
  rw [prod_mul_distrib, ← nnnorm_prod, ← nnnorm_prod, ← e, ← e, ← standardVertexPeak, nnnorm_spike r, prod_const, card_fin] at this
  grw [spikeRelativeSize, div_mul_eq_mul_div, le_div_iff₀ (by simp), canon_le, this]; exact le_of_eq (by ring)

theorem isNef_metric_mul_prod_dip_pow (p : η.Pos) (l : ∀ j, peakDeg m * (7 * η j) ≤ w 0 j) :
    IsNef fun (i : σ) g z => metric₂ w i g z * ∏ j, spikeRelativeSize (z 0 j) ^ (7 * expo (η j) i) := by
  have N (j) : IsNef fun (_ : σ) (_ : TubeGroup) (z : ProductSquare) => canon (z 0 j) := (isNef_canon j).eval (P := fun _ => Hs₂) 0
  have S (j) : IsNef fun (_ : σ) (_ : TubeGroup) (z : ProductSquare) => ‖standardVertexPeak (z 0 j)‖₊ := ((isFn_spike (𝕜 := ⊥)).comp (isFn_entry 0 j)).nef.isNef
  refine (((isNef_metric (w 1)).eval (P := fun _ => Hs₂) (H := fun _ => LeafGroup) 1).mul (.prod (s := univ) fun j _ =>
    ((N j).power (n := fun i => expo (w 0 j) i - peakDeg m * (7 * expo (η j) i)) (by ordinary)).mul
      ((S j).power (n := fun i => 7 * expo (η j) i) (by ordinary)))).congr
    ((IsMetric.pi fun _ => isMetric_metric _).1.mul (.prod fun j _ =>
      ((S j).1.div (((isMetric_canon j).eval (P := fun _ => Hs₂) 0).pow _)).power (by ordinary))) fun _ g => ?_
  filter_upwards [eventually_all.2 fun j => (scaledExponent_mono (l j)).and ((eventually_exponent_nat_mul (peakDeg m) (7 * η j)).and (eventually_exponent_nat_mul 7 (η j)))] with i e z _
  simp only [metric₂, piWeight]
  rw [Fin.prod_univ_two fun a => metric .., mul_comm (metric (w 0) ..), mul_assoc]; congr 1
  rw [metric, ← prod_mul_distrib]; refine prod_congr rfl fun j _ => ?_
  have := e j; push_cast at this
  rw [pow_sub₀ _ (by simp) (by rw [← this.2.2, ← this.2.1]; exact this.1), spikeRelativeSize, div_pow]; ring

theorem keeps₂ (w) : (canonical₂ (σ := σ) w).Keeps (metric₂ w) := .pi fun _ => keeps_metric _

theorem isMetric₂ (w) : IsMetric (metric₂ (σ := σ) w) := .pi fun _ => isMetric_metric _

def beyond (r : ℕ) (ε : D'ˣ) (z : ProductSquare) : ℝ≥0 := ∏ j, 1 ⊔ (ℓ : ℝ≥0) ^ (-r : ℤ) * spread (z 0 j) (other ε z j)

theorem isNef_beyond (r ε) : IsNef fun (_ : σ) (_ : TubeGroup) => beyond r ε :=
  .prod fun j _ => (Nef.one.sup ((Nef.ell _).mul (nef_spread (𝕜 := ⊥) (isFn_entry 0 j) (isFn_other ε j)))).isNef

def gauge (w : Fin 2 → Width) (r : ℕ) (n b : σ → ℕ) (j : Fin 2) (ε : D'ˣ) (i : σ) (g : TubeGroup) (z : ProductSquare) : ℝ≥0 :=
  metric₂ w i g z * (beyond r ε z ^ n i * cross (z 0 j) (other ε z j) ^ b i)

theorem isWeight_gauge {b} (a : IsCount n) (k : IsCount b) (w r j ε) : IsWeight (gauge w r n b j ε) := (isMetric₂ w).1.mul <|
  ((isNef_beyond r ε).1.power a).mul <| .power (.of_bounded fun R => (exists_nef_le (nef_spread (𝕜 := ⊥) (isFn_entry 0 j) (isFn_other ε j) R)).imp
    fun _ h z m => (cross_le_spread ..).trans (h z m)) k

variable (ι) in
def order (η : ℝ) (i : σ) : ℕ := (Fintype.card ι - 1) * (3 * expo η i)

theorem isCount_order (η) : IsCount (order (σ := σ) ι η) := ((IsCount.expo η).const_mul 3).const_mul _

variable (b : Thin 1 B) (v : MeasurableSet V) (s : ∀ j, Spaced (c · j)) (p : η.Pos) (l : ∀ j, peakDeg m * (7 * η j) ≤ w 0 j)
include b v s p l

theorem exists_nearly (a : IsCount n) (r j) {e : ℝ} (q : 0 < e) (le : ∀ j, e ≤ η j) {k : σ → ℕ} (o : IsCount k) {u : ι → L.Fun}
    (h : ∀ x, L.Le (u x) fun i g z => (∏ j, height (z 0 j)) ^ k i * gauge w r n (order ι (η j)) j δ i g z) :
    ∃ Φ ∈ tubes L (canonical₂ w) V, (∀ ε, L.Le (Φ ε) (gauge w r n (order ι (η j)) j ε)) ∧
      ∃ y, (L.Le y fun i g z => (height (z 0) / ℓ) ^ expo e i * gauge w r n (order ι (η j)) j δ i g z) ∧
        ∀ x, L.only (strip B V δ) (Φ δ - y - u x) ∈ box L.toCuts (· 0) (c x) η := by
  classical
  have Z := measurable_strip b.1 v δ
  choose φ bound near far using fun x => step ((isNef_metric_mul_prod_dip_pow p l).mul ((isNef_beyond r δ).power a)) (isFn_apply 0) (isFn_other δ j) s x j p
    (n := fun i => k i + 2 * (m + 1) * peakDeg m * (7 * (expo (η 0) i + expo (η 1) i))) (by ordinary) <| (h x).trans fun i g z => by
      have : 1 ≤ ∏ j, spikeRelativeSize (z 0 j) ^ (7 * expo (η j) i) * height (z 0 j) ^ (2 * (m + 1) * peakDeg m * (7 * (expo (η 0) i + expo (η 1) i))) :=
        one_le_prod fun j _ => (one_le_pow₀ (n := 7 * expo (η j) i) (one_le_dip_mul_height_pow (z 0 j))).trans <| by
          rw [mul_pow, ← pow_mul]; refine mul_le_mul_right (pow_le_pow_right₀ (by simp) ?_) _; gcongr; fin_cases j <;> simp
      rw [prod_mul_distrib, prod_pow] at this
      exact (le_mul_of_one_le_right' this).trans_eq (by simp only [gauge, order, pow_add]; ring)
  obtain ⟨Φ, t, A, E⟩ := exists_series (δ := δ) (j := canonical₂ w) (L := L) (isWeight_gauge a (isCount_order (ι := ι) (η j)) w r j)
    (fun γ => (keeps₂ w γ).mono fun i k g z => by
      have move (j) : z 0 j = unitMat (γ 0).1 j • (γ⁻¹ • z) 0 j := by simp [smul_eq_unitMat]
      rw [gauge, gauge, ← mul_assoc, k]
      simp only [beyond, other_turn, move, smul_eq_unitMat (γ 0), show ∀ (a : LocalGL₂) (y : Hs₂) j, (a • y) j = a j • y j from fun _ _ _ => rfl, spread_smul, cross_smul])
    b v q (φ := L.only (strip B V δ) (∑ x, φ x)) (by rw [only_only Z Z, Set.inter_self]) <|
      (Le.sum fun x _ => bound x).only Z fun _ => (eventually_all.2 fun j => scaledExponent_mono (le j)).mono fun i le g _ z _ => by
        have : ∏ j, spikeRelativeSize (z 0 j) ^ (7 * expo (η j) i) * height (z 0 j) ^ (6 * expo (η j) i) ≤ (height (z 0))⁻¹ ^ expo e i := by
          have := height_pos (z 0)
          grw [height_le_prod (z 0), ← prod_inv_distrib, ← prod_pow]; refine prod_le_prod fun j _ => ?_
          have := height_pos (z 0 j)
          grw [← pow_le_pow_of_le_one (by simp) (inv_le_one_of_one_le₀ (by simp)) (le j), spikeRelativeSize, (le_div_iff₀ this).2 (spike_mul_height (z 0 j))]
          exact le_of_eq (by simp only [div_pow, inv_pow]; field_simp; ring)
        grw [← this]; exact le_of_eq (by simp only [gauge, order, prod_mul_distrib]; ring)
  refine ⟨Φ, t, A, _, E, fun x => ?_⟩
  have := only_mem_boxIdeal Z (sub_mem (sum_mem (t := univ.erase x) fun y m => far y x (ne_of_mem_erase m).symm) (near x))
  simpa [only_only Z Z, box, -map_sum] using this

theorem exists_exactly (a : IsCount n) (r j) {u : ι → L.Fun}
    (h : ∀ x, L.Le (u x) fun i g z => (∏ j, height (z 0 j)) ^ n i * gauge w r n (order ι (η j)) j δ i g z) :
    ∃ Φ ∈ tubes L (canonical₂ w) V, (∀ x, L.only (strip B V δ) (Φ δ - u x) ∈ box L.toCuts (· 0) (c x) η) ∧
      ∀ ε R t, (∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, ∀ z ∈ region ProductSquare R, gauge w r n (order ι (η j)) j ε i g z ≤ size t i) → Φ ε ∈ L.ball R t := by
  obtain ⟨e, q, le⟩ : ∃ e > 0, ∀ j, 2 * e ≤ η j := ⟨(η 0 ⊓ η 1) / 2, half_pos (lt_min (p 0) (p 1)), by simp [mul_div_cancel₀]⟩
  have W := isWeight_gauge a (isCount_order (ι := ι) (η j)) w r j
  let k (i) := n i + expo (2 * e) i
  let D := {u : ι → L.Fun // ∀ x, L.Le (u x) fun i g z => (∏ j, height (z 0 j)) ^ k i * gauge w r n (order ι (η j)) j δ i g z}
  have one (z : ProductSquare) : 1 ≤ ∏ j, height (z 0 j) := one_le_prod (by simp)
  choose Φ T A y Y E using fun u : D => exists_nearly b v s p l a r j (mul_pos two_pos q) le (a.add (.expo _)) u.2
  let f (u : D) : D := ⟨fun _ => -(op (dilate K e) • y u), fun _ => .neg <| le_congr (le_dilate.2 (Y u)) <|
    (inv_pow_exponent_le_size (s := 2 * e) (t := -e) (by linarith)).mono fun i l g z => by
      grw [div_eq_inv_mul, mul_pow, l, ← mul_assoc, size_neg, mul_inv_cancel_left₀ (size_ne_zero _ _)]
      exact mul_le_mul_left (pow_le_pow (height_le_prod _) (one z) (by simp [k])) _⟩
  let U (N : ℕ) : D := f^[N] ⟨u, fun x => (h x).trans fun i g z => mul_le_mul_left (pow_le_pow_right₀ (one z) (by simp [k])) _⟩
  have lim := tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (neg_lt_zero.2 q)
  obtain ⟨Ψ, S⟩ : Summable fun N : ℕ => op (dilate K (N * -e)) • Φ (U N) := Pi.summable.2 fun ε =>
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (Nat.cofinite_eq_atTop ▸ tendsto_zero_of_le (W ε) (fun N => le_dilate.2 (A _ ε)) lim)
  have S := S.tendsto_sum_nat
  refine ⟨Ψ, isClosed_tubes.mem_of_tendsto S (.of_forall fun _ => sum_mem fun _ _ => Submodule.smul_mem _ _ (T _)), fun x => ?_, fun ε R t k => ?_⟩
  · have := ((tendsto_pi_nhds.1 S δ).sub_const (u x)).add (tendsto_zero_of_le (((IsWeight.prod fun j _ =>
      ((nef_height ⊥).comp (isFn_entry 0 j)).isWeight).power (a.add (.expo _))).mul (W δ)) (fun N => le_dilate.2 ((U N).2 x)) lim)
    rw [add_zero] at this
    refine (isClosed_box (measurable_strip b.1 v δ) 0 (c x) η).mem_of_tendsto this (.of_forall fun N => ?_)
    induction N with
    | zero => simp [U]
    | succ N i =>
      have := add_mem i (Submodule.smul_mem _ (op (dilate K (N * -e))) (E (U N) x))
      rw [← map_smul, ← map_add] at this
      rw [Set.mem_ofPred_eq]; convert this using 2
      simp only [U, Function.iterate_succ_apply', sum_range_succ, Pi.add_apply, Pi.smul_apply, smul_sub]
      simp only [f, smul_neg, smul_smul, ← op_mul, ← dilate_add, show e + (N + 1 : ℕ) * -e = N * -e by push_cast; ring]; abel
  · refine (AddSubgroup.isClosed_of_isOpen _ (AddSubgroup.isOpen_of_mem_nhds _ (L.ball_mem_nhds R t))).mem_of_tendsto (tendsto_pi_nhds.1 S ε)
      (.of_forall fun _ => ?_)
    rw [Finset.sum_apply]
    exact sum_mem fun N _ => (le_dilate.2 (A _ ε)).bdd (k.mono fun i k g x z y =>
      mul_le_of_le_one_of_le (size_le_one.2 (mul_nonpos_of_nonneg_of_nonpos (by simp) (by linarith))) (k g x z y))

end

end SteinbergForms.Lam.Tube
