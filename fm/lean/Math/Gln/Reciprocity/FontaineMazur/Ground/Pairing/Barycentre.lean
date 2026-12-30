import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Liouville

noncomputable section

open Set Filter Topology MetricLattice RealFiltration EuclideanCone
open scoped NNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {E : Bundle Λ} {y u u' η η' : RealFiltration E.Sub} {h C : ℝ}
  {f f' : RealFiltration E.Sub → ℝ}

structure IsBarycentre (f : RealFiltration E.Sub → ℝ) (η : RealFiltration E.Sub) : Prop where
  le_inner : ∀ {y h}, HtLE y h → f y - h ≤ ⟪y, η⟫
  htLE : HtLE η (f η - ‖η‖ ^ 2)

namespace IsBarycentre

variable (hη : IsBarycentre f η)
include hη

theorem norm_sq_le : ‖η‖ ^ 2 ≤ f η := sub_nonneg.1 hη.htLE.nonneg

theorem htLE_iff : HtLE η h ↔ f η - ‖η‖ ^ 2 ≤ h :=
  ⟨fun ht => by linarith [hη.le_inner ht, inner_self η], hη.htLE.mono⟩

theorem dist_sq_le (hy : HtLE y h) : dist y η ^ 2 ≤ ‖η‖ ^ 2 + ‖y‖ ^ 2 - 2 * (f y - h) := by
  linarith [dist_sq_eq y η, hη.le_inner hy]

theorem dist_sq_le_sub (hη' : IsBarycentre f' η') : dist η η' ^ 2 ≤ f η - f η' - f' η + f' η' := by
  linarith [dist_sq_eq η η', hη.le_inner hη'.htLE, hη'.le_inner hη.htLE, EuclideanCone.inner_comm η η']

theorem dist_le (hη' : IsBarycentre f' η') (hC : 0 ≤ C) (le : f η - f η' - f' η + f' η' ≤ dist η η' * C) :
    dist η η' ≤ C := by
  by_contra! lt
  nlinarith [hη.dist_sq_le_sub hη']

theorem unique (hη' : IsBarycentre f η') : η = η' :=
  dist_le_zero.1 (hη.dist_le hη' le_rfl (by linarith))

theorem norm_le (hC : 0 ≤ C) (le : f η ≤ C * ‖η‖) : ‖η‖ ≤ C := by
  by_contra! lt
  nlinarith [hη.norm_sq_le]

end IsBarycentre

theorem exists_isBarycentre [E.IsNeutral] (continuous : Continuous f) (bound : ∀ y, f y ≤ C * ‖y‖)
    (smul : ∀ (t : ℝ≥0) y, f (t • y) = t * f y)
    (add : ∀ {x y h k}, HtLE x h → HtLE y k → HtLE (x ∔ y) (h + k + (f (x ∔ y) - f x - f y))) :
    ∃ η, IsBarycentre f η := by
  let T : Set ℝ := {q | ∃ y h, HtLE y h ∧ q = ‖y‖ ^ 2 - 2 * (f y - h)}
  have bdd : BddBelow T := ⟨-C ^ 2, by
    rintro _ ⟨y, h, hy, rfl⟩; nlinarith [bound y, hy.nonneg, sq_nonneg (‖y‖ - C)]⟩
  have key {x y : RealFiltration E.Sub} {h k a b : ℝ} (hx : HtLE x h) (hy : HtLE y k) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      sInf T ≤ (a * ‖x‖) ^ 2 + (b * ‖y‖) ^ 2 + 2 * (a * b * ⟪x, y⟫) - 2 * (a * (f x - h) + b * (f y - k)) := by
    lift a to ℝ≥0 using ha
    lift b to ℝ≥0 using hb
    refine csInf_le bdd ⟨_, _, add (hx.smul a) (hy.smul b), ?_⟩
    rw [norm_coneAdd_sq, inner_smul_smul, EuclideanCone.norm_smul, EuclideanCone.norm_smul, smul, smul]; ring
  obtain ⟨q, anti, lim, mem⟩ := exists_seq_tendsto_sInf (S := T) ⟨_, 0, 0, htLE_zero, rfl⟩ bdd
  choose y h hy hq using mem
  have cauchy : CauchySeq y := by
    refine cauchySeq_of_le_tendsto_0' (fun n => √(4 * (q n - sInf T))) (fun n m le => Real.le_sqrt_of_sq_le ?_)
      (by simpa only [sub_self, mul_zero, Real.sqrt_zero] using ((lim.sub_const (sInf T)).const_mul 4).sqrt)
    linarith [key (hy n) (hy m) one_half_pos.le one_half_pos.le, dist_sq_eq (y n) (y m), hq n, hq m, anti le]
  obtain ⟨η, hη⟩ := cauchySeq_tendsto_of_complete cauchy
  have norm : Tendsto (fun n => ‖y n‖) atTop (𝓝 ‖η‖) := hη.dist tendsto_const_nhds
  have ht : HtLE η (f η + (sInf T - ‖η‖ ^ 2) / 2) :=
    .of_tendsto hη (((continuous.tendsto η).comp hη).add ((lim.sub (norm.pow 2)).div_const 2))
      (.of_forall fun n => (hy n).mono (by simp only [Function.comp, hq]; linarith))
  refine ⟨η, fun {z k} hz => ?_, ht.mono ?_⟩
  · rw [← sub_nonpos, ← mul_zero ‖z‖]
    exact Real.le_mul_of_forall_two_mul_le_sq_add_sq (EuclideanCone.norm_nonneg z) le_rfl fun t => by
      linarith [key hz ht t.coe_nonneg zero_le_one]
  · by_contra! lt
    have gap : 0 < sInf T + ‖η‖ ^ 2 := by linarith
    obtain ⟨t, small, pos, le⟩ := ((((continuous_mul_const (‖η‖ ^ 2)).tendsto' 0 0 (zero_mul _)).eventually_lt_const
      gap).filter_mono nhdsWithin_le_nhds |>.and (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
    linarith [key ht ht (sub_nonneg.2 le) le_rfl, mul_lt_mul_of_pos_left small pos]

variable {ι : Type*} {s s' : Finset ι} {δ : ι → Λ}

def barycentre (s : Finset ι) (δ : ι → Λ) (x : ι → RealFiltration E.Sub) : RealFiltration E.Sub :=
  Classical.epsilon (IsBarycentre fun y => ∑ i ∈ s, pairing (δ i) y (x i))

theorem IsBarycentre.barycentre_eq {x : ι → RealFiltration E.Sub}
    (hη : IsBarycentre (fun y => ∑ i ∈ s, pairing (δ i) y (x i)) η) : barycentre s δ x = η :=
  (Classical.epsilon_spec ⟨η, hη⟩).unique hη

theorem barycentre_eq_barycentre {κ : Type*} {t : Finset κ} {δ' : κ → Λ} {x : ι → RealFiltration E.Sub}
    {x' : κ → RealFiltration E.Sub} (eq : ∀ y, ∑ i ∈ s, pairing (δ i) y (x i) = ∑ j ∈ t, pairing (δ' j) y (x' j)) :
    barycentre s δ x = barycentre t δ' x' := by simp only [barycentre, eq]

theorem barycentre_congr {x x' : ι → RealFiltration E.Sub} (h : ∀ i ∈ s, CongruentMod (δ i) (x i) (x' i)) :
    barycentre s δ x = barycentre s δ x' :=
  barycentre_eq_barycentre fun y => Finset.sum_congr rfl fun i hi => h i hi y

variable (nonneg : ∀ i ∈ s, 0 ≤ δ i) (apart : Depth.Apart s δ) (x x' : ι → RealFiltration E.Sub)
include nonneg

theorem barycentre_smul (t : ι → ℝ≥0) :
    barycentre s δ (fun i => t i • x i) = barycentre s (fun i => (t i : ℝ) • δ i) x :=
  barycentre_eq_barycentre fun _ => Finset.sum_congr rfl fun i hi => pairing_smul_right (nonneg i hi) ..

theorem barycentre_subset (sub : s' ⊆ s) (zero : ∀ i ∈ s, i ∉ s' → x i = 0) :
    barycentre s' δ x = barycentre s δ x :=
  barycentre_eq_barycentre fun _ => Finset.sum_subset sub fun i hi h => by
    rw [zero i hi h, pairing_zero_right (nonneg i hi)]

theorem sum_pairing_le_mul_norm (y : RealFiltration E.Sub) :
    ∑ i ∈ s, pairing (δ i) y (x i) ≤ (∑ i ∈ s, size (δ i) * ‖x i‖) * ‖y‖ := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => le_of_abs_le (abs_pairing_le (nonneg i hi) y (x i))

variable [E.IsNeutral]
omit nonneg
include apart

theorem isBarycentre_barycentre : IsBarycentre (fun y => ∑ i ∈ s, pairing (δ i) y (x i)) (barycentre s δ x) :=
  Classical.epsilon_spec <| exists_isBarycentre
    (continuous_finset_sum _ fun i hi => continuous_iff_continuousAt.2 fun _ =>
      tendsto_id.pairing tendsto_const_nhds (apart.nonneg i hi))
    (sum_pairing_le_mul_norm apart.nonneg x)
    (fun t y => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => pairing_smul_left (apart.nonneg i hi) ..)
    (HtLE.coneAdd_sum_pairing apart x)

theorem norm_barycentre_le : ‖barycentre s δ x‖ ≤ ∑ i ∈ s, size (δ i) * ‖x i‖ :=
  (isBarycentre_barycentre apart x).norm_le
    (Finset.sum_nonneg fun i hi => mul_nonneg (size_nonneg (apart.nonneg i hi)) (EuclideanCone.norm_nonneg _))
    (sum_pairing_le_mul_norm apart.nonneg x _)

theorem barycentre_zero : barycentre s δ (fun _ => (0 : RealFiltration E.Sub)) = 0 :=
  EuclideanCone.norm_eq_zero.1 (le_antisymm ((norm_barycentre_le apart _).trans (by simp)) (EuclideanCone.norm_nonneg _))

theorem htLE_barycentre : HtLE (barycentre s δ x) ((∑ i ∈ s, size (δ i) * ‖x i‖) ^ 2 / 4) :=
  (isBarycentre_barycentre apart x).htLE.mono (by
    linarith [sum_pairing_le_mul_norm apart.nonneg x (barycentre s δ x),
      sq_nonneg (∑ i ∈ s, size (δ i) * ‖x i‖ - 2 * ‖barycentre s δ x‖)])

theorem sum_inner_le_inner_barycentre (hu : HtLE u h) :
    ∑ i ∈ s, size (δ i) * ⟪u, x i⟫ ≤ ⟪u, barycentre s δ x⟫ + h := by
  linarith [(isBarycentre_barycentre apart x).le_inner hu,
    Finset.sum_le_sum fun i hi => inner_le_pairing (apart.nonneg i hi) u (x i)]

theorem inner_barycentre_of_splits (opposite : IsOpposite u u') (hu : HtLE u 0) (hu' : HtLE u' 0)
    (splits : ∀ i ∈ s, Splits u u' (x i)) : ⟪u, barycentre s δ x⟫ = ∑ i ∈ s, size (δ i) * ⟪u, x i⟫ := by
  have a := sum_inner_le_inner_barycentre apart x hu
  have b := sum_inner_le_inner_barycentre apart x hu'
  simp only [EuclideanCone.inner_comm u, EuclideanCone.inner_comm u'] at a b ⊢
  rw [Finset.sum_congr rfl fun i hi => by rw [(splits i hi).inner_eq_neg, mul_neg], Finset.sum_neg_distrib] at b
  linarith [opposite.inner_add_inner_nonpos (barycentre s δ x)]

theorem splits_barycentre (opposite : IsOpposite u u') (hu : HtLE u 0) (hu' : HtLE u' 0)
    (splits : ∀ i ∈ s, Splits u u' (x i)) : Splits u u' (barycentre s δ x) := by
  rw [Splits, EuclideanCone.inner_comm _ u, EuclideanCone.inner_comm _ u',
    inner_barycentre_of_splits apart x opposite hu hu' splits,
    inner_barycentre_of_splits apart x opposite.symm hu' hu fun i hi => (splits i hi).symm,
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i hi => by
    rw [EuclideanCone.inner_comm u, EuclideanCone.inner_comm u', (splits i hi).inner_eq_neg]; ring

theorem mean_barycentre : (barycentre s δ x).mean = ∑ i ∈ s, size (δ i) * (x i).mean := by
  have a := sum_inner_le_inner_barycentre apart x (htLE_const 1)
  have b := sum_inner_le_inner_barycentre apart x (htLE_const (-1))
  simp only [EuclideanCone.inner_comm (const _ : RealFiltration E.Sub), inner_const_right, one_mul, neg_mul, mul_neg,
    Finset.sum_neg_distrib] at a b
  linarith

theorem dist_barycentre_le_defect : dist (barycentre s δ x) (barycentre s δ x') ≤
    ∑ i ∈ s, √(size (δ i) * (2 * defect (δ i) (x i) (x' i))) := by
  refine (isBarycentre_barycentre apart x).dist_le (isBarycentre_barycentre apart x')
    (by positivity) ?_
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => le_of_abs_le (pairing_four_points (apart.nonneg i hi) ..)

theorem dist_barycentre_le :
    dist (barycentre s δ x) (barycentre s δ x') ≤ ∑ i ∈ s, size (δ i) * dist (x i) (x' i) := by
  refine (isBarycentre_barycentre apart x).dist_le (isBarycentre_barycentre apart x')
    (Finset.sum_nonneg fun i hi => mul_nonneg (size_nonneg (apart.nonneg i hi)) dist_nonneg) ?_
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => le_of_abs_le (pairing_four_points_dist (apart.nonneg i hi) ..)

theorem dist_barycentre_subset_le [DecidableEq ι] (sub : s' ⊆ s) :
    dist (barycentre s δ x) (barycentre s' δ x) ≤ ∑ i ∈ s \ s', size (δ i) * ‖x i‖ := by
  rw [barycentre_congr (s := s') (x' := fun i => if i ∈ s' then x i else 0) fun i hi => by rw [if_pos hi],
    barycentre_subset apart.nonneg _ sub fun _ _ hi => if_neg hi, Finset.sdiff_eq_filter, Finset.sum_filter]
  exact (dist_barycentre_le apart ..).trans (Finset.sum_le_sum fun i _ => by split_ifs <;> simp [norm_def])

variable {x} in
theorem tendsto_barycentre {κ : Type*} {l : Filter κ} {w : κ → ι → RealFiltration E.Sub}
    (lim : ∀ i ∈ s, Tendsto (w · i) l (𝓝 (x i))) :
    Tendsto (fun n => barycentre s δ (w n)) l (𝓝 (barycentre s δ x)) := by
  refine tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_barycentre_le apart (w n) x) ?_)
  simpa using tendsto_finset_sum s fun i hi => (tendsto_iff_dist_tendsto_zero.1 (lim i hi)).const_mul (size (δ i))

theorem barycentre_translate (c : ι → ℝ) : barycentre s δ (fun i => (x i).translate (c i)) =
    (barycentre s δ x).translate (∑ i ∈ s, size (δ i) * c i) := by
  have hη := isBarycentre_barycentre apart x
  have right (y : RealFiltration E.Sub) : ∑ i ∈ s, pairing (δ i) y ((x i).translate (c i)) =
      ∑ i ∈ s, pairing (δ i) y (x i) + (∑ i ∈ s, size (δ i) * c i) * y.mean := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [pairing_translate_right (apart.nonneg i hi)]; ring
  generalize ∑ i ∈ s, size (δ i) * c i = a at right
  refine IsBarycentre.barycentre_eq ⟨fun hy => ?_, (hη.htLE.translate a).mono ?_⟩
  · rw [right, inner_translate]; linarith [hη.le_inner hy]
  · rw [right, Finset.sum_congr rfl fun i hi => pairing_translate_left (apart.nonneg i hi) (barycentre s δ x) (x i) a,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← mean_barycentre apart, ← inner_self, ← inner_self,
      inner_translate, EuclideanCone.inner_comm (RealFiltration.translate _ a), inner_translate]
    linarith

theorem barycentre_coneAdd_of_splits (opposite : IsOpposite u u') (hu : HtLE u 0) (hu' : HtLE u' 0)
    (splits : ∀ i ∈ s, Splits u u' (x i)) (c : ι → ℝ≥0) {a : ℝ≥0} (ha : a = ∑ i ∈ s, size (δ i) * c i) :
    barycentre s δ (fun i => x i ∔ c i • u) = barycentre s δ x ∔ a • u := by
  have splits' i hi := (splits i hi).coneAdd opposite (opposite.splits_left.smul (c i))
  refine eq_coneAdd_of_dist_le ((dist_barycentre_le apart ..).trans (le_of_eq ?_)) (le_of_eq ?_)
  · simp only [dist_comm (_ ∔ _ : RealFiltration E.Sub), dist_self_coneAdd, EuclideanCone.norm_smul, ha, Finset.sum_mul, mul_assoc]
  · have : ⟪u, barycentre s δ (fun i => x i ∔ c i • u)⟫ = ⟪u, barycentre s δ x⟫ + a * ‖u‖ ^ 2 := by
      rw [inner_barycentre_of_splits apart _ opposite hu hu' splits',
        inner_barycentre_of_splits apart _ opposite hu hu' splits, ha, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(splits i hi).inner_left_coneAdd opposite (opposite.splits_left.smul (c i)), EuclideanCone.inner_smul_right,
        inner_self]
      ring
    rw [CatZeroCone.inner_smul_left, CatZeroCone.inner_smul_left, this, EuclideanCone.norm_smul]; ring

end FontaineMazurTheory
