import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.PrimeTransport
import Gln.GaussianModel.Foundations.MovingDivisors.RegularDivisors.Main

noncomputable section
namespace SteinbergRankThree.Constants.Images
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Sheaf Filter Topology MeasureTheory Set

variable {L : Lin} [World L] [Sheaves L] [Places L] {M : SubField L} {J K : L.Place → ℝ} {I : L.Sheaf Unit} {S T : Set L.Place}

theorem regular_zero : Regular M 0 := ⟨_, fun _ => Class.top _, Vanishing.top_zero⟩

theorem regular_add : Regular M J → Regular M K → Regular M (J + K) := fun ⟨I, r, h⟩ ⟨I', r', h'⟩ => by
  choose g s using fun n => exists_apart (I n) (I' n)
  exact ⟨_, fun n => images_smul (fun g _ => M.perm_mem g) (r n) (images_move (fun _ => M.perm_mem _) (r' n)), h.mul (h'.move g) s⟩

theorem regular_sup : Regular M J → Regular M K → Regular M (J ⊔ K) :=
  fun ⟨_, r, h⟩ ⟨_, r', h'⟩ => ⟨_, fun n => Class.inf _ (r n) (r' n), h.inf h'⟩

theorem integrable_regular : Regular M J → Integrable J := fun ⟨_, _, h⟩ => h.1

theorem signed_regular (h : Regular M J) : Signed M J := ⟨integrable_regular h, fun _ e => ⟨J, 0, h, regular_zero, by simpa⟩⟩

theorem signed_quantile {t} (h : images M.toClass I) (l : sheafCorank I < t) : Signed M (quantile I t) :=
  let ⟨_, e⟩ := Vanishing.exists_separate_all I
  signed_regular ⟨_, fun _ => Class.sorted _ fun _ _ => images_move (fun _ => M.perm_mem _) h, Vanishing.tendsTo_sorted e l⟩

theorem integral_abs_le {f : L.Place → ℝ} (i : Integrable J) (j : Integrable K) (h : ∀ v, |f v| ≤ |J v| + |K v|) :
    ∫ v, |f v| ≤ (∫ v, |J v|) + ∫ v, |K v| :=
  (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (i.abs.add j.abs) (.of_forall h)).trans_eq (integral_add i.abs j.abs)

theorem integrable_error {U V} (u : Regular M U) (v : Regular M V) (h : Signed M J) : Integrable fun v => U v - V v - J v :=
  ((integrable_regular u).sub (integrable_regular v)).sub h.1

theorem signed_closed (i : Integrable J) (h : ∀ ε > 0, ∃ K, Signed M K ∧ ∫ v, |K v - J v| < ε) : Signed M J := ⟨i, fun ε e => by
  obtain ⟨K, k, a⟩ := h _ (half_pos e)
  obtain ⟨U, V, u, v, b⟩ := k.near _ (half_pos e)
  exact ⟨U, V, u, v, (integral_abs_le (K := fun v => K v - J v) (integrable_error u v k) (k.1.sub i) fun _ => abs_sub_le ..).trans_lt (by linarith)⟩⟩

theorem signed_congr (h : Signed M J) (e : J =ᵐ[volume] K) : Signed M K :=
  signed_closed (h.1.congr e) fun _ p => ⟨J, h, (integral_eq_zero_of_ae (e.mono fun _ e => by simp [e])).trans_lt p⟩

theorem signed_sub (j : Signed M J) (k : Signed M K) : Signed M (J - K) := ⟨j.1.sub k.1, fun ε e => by
  obtain ⟨U, V, u, v, a⟩ := j.near _ (half_pos e)
  obtain ⟨U', V', u', v', b⟩ := k.near _ (half_pos e)
  exact ⟨_, _, regular_add u v', regular_add v u',
    (integral_abs_le (integrable_error u v j) (integrable_error u' v' k) fun _ => by dsimp; grind).trans_lt (by linarith)⟩⟩

theorem signed_sup (j : Signed M J) (k : Signed M K) : Signed M (J ⊔ K) := ⟨j.1.sup k.1, fun ε e => by
  obtain ⟨U, V, u, v, a⟩ := j.near _ (half_pos e)
  obtain ⟨U', V', u', v', b⟩ := k.near _ (half_pos e)
  exact ⟨_, _, regular_sup (regular_add u v') (regular_add v u'), regular_add v v',
    (integral_abs_le (integrable_error u v j) (integrable_error u' v' k) fun _ => by dsimp; grind).trans_lt (by linarith)⟩⟩

variable (M) in
def group : AddSubgroup (L.Place → ℝ) := .ofSub {J | Signed M J} ⟨0, signed_regular regular_zero⟩ fun J j K k => sub_eq_add_neg J K ▸ signed_sub j k

theorem signed_add : Signed M J → Signed M K → Signed M (J + K) := (group M).add_mem
theorem signed_neg : Signed M J → Signed M (-J) := (group M).neg_mem
theorem signed_zsmul (h : Signed M J) (n : ℤ) : Signed M (n • J) := (group M).zsmul_mem h n
theorem signed_inf (j : Signed M J) (k : Signed M K) : Signed M (J ⊓ K) := by simpa [neg_sup] using signed_neg (signed_sup (signed_neg j) (signed_neg k))

theorem signed_limit {U : ℕ → L.Place → ℝ} (h : ∀ n, Signed M (U n)) (i : Integrable J) (le : ∀ n v, |U n v - J v| ≤ |J v|)
    (e : ∀ v, ∀ᶠ n in atTop, U n v = J v) : Signed M J := signed_closed i fun ε p => by
  have := tendsto_integral_of_dominated_convergence (F := fun n v => |U n v - J v|) (f := fun _ => 0) _ (fun n => ((h n).1.sub i).abs.1) i.abs
    (fun n => .of_forall (by simpa using le n)) (.of_forall fun v => tendsto_nhds_of_eventually_eq ((e v).mono fun _ e => by simp [e]))
  obtain ⟨n, l⟩ := (this.eventually_lt_const (u := ε) (by simpa)).exists
  exact ⟨_, h n, l⟩

variable (M) in
@[implicit_reducible] def sets : MeasurableSpace L.Place where
  MeasurableSet' S := MeasurableSet S ∧ ∀ J, Signed M J → Signed M (S.indicator J)
  measurableSet_empty := ⟨.empty, fun _ _ => by rw [indicator_empty]; exact (group M).zero_mem⟩
  measurableSet_compl S h := ⟨h.1.compl, fun J j => by rw [indicator_compl]; exact signed_sub j (h.2 J j)⟩
  measurableSet_iUnion S h := ⟨.iUnion fun n => (h n).1, fun J j => by
    classical
    refine signed_limit (U := fun n => (accumulate S n).indicator J) (fun n => ?_) (j.1.indicator (.iUnion fun n => (h n).1)) (fun n v => ?_) fun v => ?_
    · induction n with
      | zero => simpa using (h 0).2 J j
      | succ n k =>
        convert signed_add k ((h (n + 1)).2 _ (signed_sub j k)) using 1
        ext v; by_cases a : v ∈ accumulate S n <;> by_cases b : v ∈ S (n + 1) <;> simp [-mem_accumulate, a, b]
    · have := @accumulate_subset_iUnion _ _ S _ n v
      simp only [indicator_apply]; split_ifs <;> first | tauto | simp
    · by_cases m : ∃ n, v ∈ S n
      · obtain ⟨n, m⟩ := m
        exact (eventually_ge_atTop n).mono fun k l => (indicator_of_mem (mem_accumulate.2 ⟨n, l, m⟩) J).trans (indicator_of_mem (mem_iUnion.2 ⟨n, m⟩) J).symm
      · exact .of_forall fun _ => by simp [not_exists.1 m]⟩

theorem sets_le : sets M ≤ MeasureSpace.toMeasurableSpace := fun _ h => h.1

theorem sets_congr (h : MeasurableSet[sets M] S) (m : MeasurableSet T) (e : ∀ᵐ v, v ∈ S ↔ v ∈ T) : MeasurableSet[sets M] T :=
  ⟨m, fun J j => signed_congr (h.2 J j) (indicator_ae_eq_of_ae_eq_set (eventuallyEqSet_iff.2 e))⟩

theorem sets_pos (k : Signed M K) (m : Measurable K) : MeasurableSet[sets M] {v | 0 < K v} := by
  have s := measurableSet_lt (measurable_const (a := 0)) m
  refine ⟨s, fun J j => ?_⟩
  have p (n : ℕ) := signed_zsmul (signed_sup k (group M).zero_mem) n
  refine signed_limit (fun n => signed_sup (signed_inf j (p n)) (signed_neg (p n))) (j.1.indicator s) (fun n v => ?_) fun v => ?_ <;>
    obtain h | h := le_or_gt (K v) 0
  · simp [h]
  · have : 0 ≤ n * K v := by positivity
    simp [h, h.le]; grind
  · simp [h]
  · filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const h).eventually_ge_atTop |J v|] with n l
    simp [h, h.le]; grind

theorem sets_lt (j : Signed M J) (k : Signed M K) (m : Measurable J) (m' : Measurable K) : MeasurableSet[sets M] {v | J v < K v} := by
  simpa only [Pi.sub_apply, sub_pos] using sets_pos (signed_sub k j) (m'.sub m)

theorem measurable_ratio (j : Signed M J) (k : Signed M K) (m : Measurable J) (m' : Measurable K) (p : ∀ v, 0 ≤ K v) :
    Measurable[sets M] fun v => J v / K v := measurable_of_Ioi fun c => by
  have h (r : ℚ) := (MeasurableSet.const (c < r)).inter (sets_lt (signed_zsmul k r.num) (signed_zsmul j r.den) (m'.const_smul r.num) (m.const_smul (r.den : ℤ)))
  convert ((sets_pos k m').inter (.iUnion h)).union ((sets_pos k m').compl.inter (.const (c < 0))) using 1
  ext v
  obtain e | l := (p v).eq_or_lt
  · simp [← e]
  have (r : ℚ) : r.num * K v < r.den * J v ↔ r < J v / K v := by rw [Rat.cast_def, div_lt_div_iff₀ (by positivity) l, mul_comm (J v)]
  simpa [l, this] using ⟨exists_rat_btwn, fun ⟨_, a, b⟩ => a.trans b⟩

theorem measurable_slope (i : images M.toClass I) (j : Signed M J) (m : Measurable J) (p : 0 ≤ J) :
    Measurable[sets M] fun v => tail I v (J v) := measurable_of_Ioi fun c => by
  obtain l | l := lt_or_ge c (sheafCorank I)
  · convert @MeasurableSet.univ _ (sets M); exact eq_univ_of_forall fun v => l.trans_le (corank_le_tail ..)
  refine sets_congr (.iUnion fun r : {r : ℚ // c < r} => sets_lt j (signed_quantile i (l.trans_lt r.2)) m (measurable_quantile ..))
    (measurable_id.tail m measurableSet_Ioi) ((ae_lt_quantile_iff I).mono fun v h => mem_iUnion.trans ⟨fun ⟨r, k⟩ => ?_, fun k => ?_⟩)
  · exact r.2.trans ((h _ (l.trans_lt r.2) _ (p v)).1 k)
  · obtain ⟨r, a, b⟩ := exists_rat_btwn (show c < _ from k); exact ⟨⟨r, a⟩, (h _ (l.trans_lt a) _ (p v)).2 b⟩

theorem ae_val_eq {X Y : L.Sub Unit} (a : Bdl X) (b : Bdl Y) :
    ∀ᵐ v : L.Place, tail (sheaf X ⊔ sheaf Y) v 0 = 1 - (rk X + rk Y) / 2 ↔ val v X = val v Y :=
  (ae_tail_zero (sheaf X ⊔ sheaf Y)).mono fun v h => by simp [h, share_sup v a b]

theorem sets_val_eq {X Y : L.Sub Unit} (x : M X) (y : M Y) (a : Bdl X) (b : Bdl Y) : MeasurableSet[sets M] {v | val v X = val v Y} :=
  sets_congr (measurable_slope (Class.sup _ (images_sheaf x) (images_sheaf y)) (group M).zero_mem measurable_const le_rfl (.singleton _))
    (by simpa only [dist_eq_zero] using measurableSet_eq_fun (continuous_dist_val X Y).measurable (measurable_const (a := 0))) (ae_val_eq a b)

theorem signed_nat_mul {k : L.Place → ℕ} (j : Signed M J) (m : Measurable[sets M] k) (i : Integrable fun v => k v * J v) : Signed M fun v => k v * J v := by
  refine signed_limit (U := fun n v => if k v < n then k v * J v else 0) (fun n => ?_) i (fun n v => by split_ifs <;> simp [-abs_mul])
    fun v => (eventually_gt_atTop _).mono fun _ l => ite_eq_left l
  induction n with
  | zero => exact (group M).zero_mem
  | succ n h =>
    convert signed_add h ((m (.singleton n)).2 _ (signed_zsmul j n)) using 1
    ext v; by_cases e : k v = n <;> simp [e, Nat.le_iff_lt_or_eq]

variable (M) in
def Divisible (T : Set L.Place) : Prop := ∀ ε > 0, ∃ K, Signed M K ∧ Measurable K ∧ (∀ v, 0 ≤ K v) ∧ ∫ v, K v < ε ∧ ∀ᵐ v, v ∈ T → 0 < K v

theorem Divisible.signed {ψ : L.Place → ℝ} (h : Divisible M T) (j : Signed M J) (m : Measurable J) (z : ∀ v ∉ T, J v = 0) (s : Measurable[sets M] ψ)
    (p : ∀ v, 0 ≤ ψ v * J v) (i : Integrable fun v => ψ v * J v) : Signed M fun v => ψ v * J v := signed_closed i fun ε e => by
  obtain ⟨K, k, m', nonneg, small, pos⟩ := h ε e
  have n : Measurable[sets M] fun v => ⌊ψ v * (J v / K v)⌋₊ := Nat.measurable_floor.comp (s.mul (measurable_ratio j k m m' nonneg))
  have le : ∀ᵐ v, |⌊ψ v * (J v / K v)⌋₊ * K v - ψ v * J v| ≤ K v := pos.mono fun v pos => by
    by_cases t : v ∈ T
    · rw [← mul_div_assoc, abs_le]
      have a := (le_div_iff₀ (pos t)).1 (Nat.floor_le (div_nonneg (p v) (nonneg v)))
      have b := (div_lt_iff₀ (pos t)).1 (Nat.lt_floor_add_one (ψ v * J v / K v))
      constructor <;> linarith
    · simp [z v t, nonneg]
  have := (n.mono sets_le le_rfl)
  exact ⟨_, signed_nat_mul k n (integrable_of_norm_sub_le ((measurable_from_nat.comp this).mul m').aestronglyMeasurable i k.1
    (le.mono fun _ h => (abs_sub_comm ..).trans_le h)), (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) k.1 le).trans_lt small⟩

end SteinbergRankThree.Constants.Images
