import Gln.GaussianModel.QuaternionForms.Completion.Kernels.ClosedIdeals
import Gln.GaussianModel.QuaternionForms.Disc.Configurations.Theorems

noncomputable section
namespace QuaternionForms.Kernels
open GaussianFoundations.Laurent Set Function Filter Topology PowerSeries MulOpposite
open scoped ENNReal MvPowerSeries.WithPiTopology

variable {F κ : Type} [VField F] [Fintype κ] (h : ConstResidue F) {K : RIdeal (𝒪 F)⟦X⟧} {N : RIdeal (Const F)⟦X⟧}

theorem mem_push_red {f} : f ∈ K.push h.red.series ↔ ∃ g ∈ K, h.red.series g = f := by
  refine ⟨fun m => ?_, fun ⟨g, m, e⟩ => e ▸ RIdeal.mem_push _ m⟩
  induction m using Submodule.span_induction with
  | mem _ m => exact m
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b => obtain ⟨a, m, rfl⟩ := a; obtain ⟨b, n, rfl⟩ := b; exact ⟨_, add_mem m n, by simp⟩
  | smul c _ _ a =>
    obtain ⟨a, m, rfl⟩ := a
    exact ⟨_, RIdeal.mul_mem m ((𝒪.ofConst F).series c.unop), by rw [map_mul]; congr 1; exact PowerSeries.ext (by simp)⟩

theorem le_push_red [VComplete F] (c : IsClosed (K : Set (𝒪 F)⟦X⟧)) (z : SRk N (K.push h.red.series) = 0) : N ≤ K.push h.red.series := by
  intro f m
  have (n : ℕ) : ∃ e : Const F, ‖1 - e‖ ≤ 2⁻¹ ^ n ∧ f * C e ∈ K.push h.red.series := by
    have := (le_along Rk (fun _ : Unit => f) (X := (Const F)ᵐᵒᵖ ∙ 1) (I := N) (J := K.push h.red.series)
      fun r _ => by simpa [comb_apply] using RIdeal.mul_mem m _).trans_lt (c := .ofReal (2⁻¹ ^ n)) (z.trans_lt (by positivity))
    simp only [Rk_span, iInf_lt_iff, ENNReal.ofReal_lt_ofReal_iff'] at this
    obtain ⟨a, m, l, -⟩ := this
    obtain ⟨b, q⟩ := OpField.regular a
    refine ⟨a * b, ?_, by simpa [comb_apply, mul_assoc, C] using RIdeal.mul_mem (Submodule.mem_comap.1 m) (C b)⟩
    rw [rank_one_sub (by rw [← mul_assoc, q]), rank_mul_quasi q]; exact l.le
  choose e l m using this
  have (n : ℕ) : ∃ g ∈ K, h.red.series g = f * C (e (n + 1) - e n) ∧ ∀ i, ‖(coeff i g).val‖ ≤ 2⁻¹ ^ n + 2⁻¹ ^ (n + 1) := by
    obtain ⟨g, k, r⟩ := (mem_push_red h).1 (sub_mem (m (n + 1)) (m n))
    obtain ⟨b, q⟩ := OpField.regular (e (n + 1) - e n)
    refine ⟨_, RIdeal.mul_mem k (C (𝒪.ofConst F (b * (e (n + 1) - e n)))), ?_, fun i => ?_⟩
    · rw [map_mul, r, NHom.series_C₁, h.red_const, ← mul_sub, ← map_sub, mul_assoc, ← map_mul, ← mul_assoc, q]
    · grw [coeff_mul_C, 𝒪.coe_mul, rank_mul_le_right, 𝒪.coe_ofConst, Const.rank_coe, rank_mul_le_right, ← l, ← l, ← norm_sub_le]; simp
  choose g k r b using this
  have s : Summable fun n => (2⁻¹ : ℝ) ^ n := summable_geometric_of_lt_one (by simp) (by norm_num)
  obtain ⟨G, t⟩ : Summable g := (MvPowerSeries.WithPiTopology.summable_iff_summable_coeff ..).2 fun i => 𝒪.summable fun _ =>
    (s.add ((summable_nat_add_iff 1).2 s)).of_nonneg_of_le (by simp) fun n => (rks_le_rank ..).trans (by simpa only [coeff_def rfl] using b n (i ()))
  suffices h.red.series G = f - f * C (e 0) by
    simpa [this] using add_mem (RIdeal.mem_push h.red.series (c.mem_of_tendsto t (.of_forall fun _ => K.sum_mem fun n _ => k n))) (m 0)
  have u : Tendsto e atTop (𝓝 1) := by simpa using (squeeze_zero_norm l s.tendsto_atTop_zero).const_sub 1
  have d : Continuous h.red := continuous_of_tendsto_nhds_zero _ (tendsto_zero_iff_norm_tendsto_zero.2 (by simpa using tendsto_zero_iff.1 tendsto_id 0))
  refine PowerSeries.ext fun i => tendsto_nhds_unique (l := atTop) (f := fun n => coeff i f * (e n - e 0)) ?_ ?_
  · refine (((d.comp (MvPowerSeries.WithPiTopology.continuous_coeff _ (.single () i))).tendsto G).comp t.tendsto_sum_nat).congr fun n => ?_
    change coeff i (h.red.series (∑ i ∈ .range n, g i)) = _
    simp only [map_sum, r, coeff_mul_C]; rw [← Finset.mul_sum, Finset.sum_range_sub]
  · simpa [mul_one_sub] using (u.sub_const (e 0)).const_mul (coeff i f)

variable {p : κ → Const F} {b : κ → (Const F)⟦X⟧}

theorem exists_coordinates (B : IsBasisMod C N p b) (l : N ≤ K.push h.red.series) (n : ℕ) (f : (𝒪 F)⟦X⟧) :
    ∃ r ∈ Submodule.pi univ fun i => img (𝒪.ofConst F (p i)), f - comb (fun i => (𝒪.ofConst F).series (b i)) r ∈ K ⊔ img (X ^ n) := by
  let t : (𝒪 F)⟦X⟧ →+ Fin n → 𝒪 F := .mk' (fun f i => coeff i f) fun _ _ => rfl
  have ta (f i) : t f i = coeff i f := rfl
  let Y : Submodule (𝒪 F)ᵐᵒᵖ (Fin n → 𝒪 F) := {
    carrier := {x | ∃ r ∈ Submodule.pi univ fun i => img (𝒪.ofConst F (p i)), ∃ g ∈ K, t (comb (fun i => (𝒪.ofConst F).series (b i)) r + g) = x}
    zero_mem' := ⟨0, zero_mem _, 0, by simp⟩
    add_mem' := by rintro _ _ ⟨r, m, g, k, rfl⟩ ⟨r', m', g', k', rfl⟩; exact ⟨_, add_mem m m', _, add_mem k k', by simp [add_add_add_comm]⟩
    smul_mem' := by
      rintro c _ ⟨r, m, g, k, rfl⟩
      exact ⟨_, Submodule.smul_mem _ c m, _, RIdeal.mul_mem k (C c.unop), funext fun i => by simp [ta, add_mul]; exact coeff_mul_C ..⟩ }
  suffices ⊤ ≤ Y by
    obtain ⟨r, m, g, k, e⟩ := this (x := t f) trivial
    refine ⟨r, m, Submodule.mem_sup.2 ⟨g, k, _, mem_img.2 (X_pow_dvd_iff.2 fun i l => ?_), add_sub_cancel ..⟩⟩
    rw [sub_sub, map_sub, sub_eq_zero]; exact (congrFun e ⟨i, l⟩).symm
  refine nakayama Module.Finite.fg_top fun x _ => ?_
  obtain ⟨f, rfl⟩ : ∃ f, t f = x := ⟨mk fun i => if l : i < n then x ⟨i, l⟩ else 0, funext (by simp [ta])⟩
  obtain ⟨g, k, e⟩ := (mem_push_red h).1 (l (B.sub_rem (h.red.series f)))
  refine Submodule.mem_sup.2 ⟨_, mem_rad_top_pi.2 fun i => ?_, _, ⟨fun i => 𝒪.ofConst F (B.rem (h.red.series f) i),
    fun i _ => mem_img.2 (map_dvd _ ⟨_, (B.idem_rem _ i).symm⟩), g, k, rfl⟩, sub_add_cancel ..⟩
  have (f : (Const F)⟦X⟧) : h.red.series ((𝒪.ofConst F).series f) = f := PowerSeries.ext (by simp)
  rw [← h.rank_red, ← map_sub t, ta, ← NHom.coeff_series₁]
  simp [-NHom.series_series, -NHom.coeff_series₁, comb_apply, e, this, C]

theorem isBasisMod_of_levels [VComplete F] (c : IsClosed (K : Set (𝒪 F)⟦X⟧)) (B : IsBasisMod C N p b) (l : N ≤ K.push h.red.series)
    (long : ∀ s, .ofReal s * SRk ⊤ N ≤ ⨆ n : ℕ, SLen ⊤ (K ⊔ deep s ⊔ img (X ^ n))) :
    IsBasisMod C K (fun i => 𝒪.ofConst F (p i)) fun i => (𝒪.ofConst F).series (b i) := by
  have span := exists_coordinates h B l
  have idem (i) : 𝒪.ofConst F (p i) * 𝒪.ofConst F (p i) = 𝒪.ofConst F (p i) := by rw [← map_mul, B.idem]
  have mul (i) : (𝒪.ofConst F).series (b i) * C (𝒪.ofConst F (p i)) = (𝒪.ofConst F).series (b i) := by
    simpa using congrArg (𝒪.ofConst F).series (B.mul i)
  set U := Submodule.pi univ fun i => img (𝒪.ofConst F (p i))
  set b' := fun i => (𝒪.ofConst F).series (b i)
  have anti : Antitone fun n : ℕ => img (X ^ n : (𝒪 F)⟦X⟧) := fun _ _ l => img_le_img.2 (pow_dvd_pow _ l)
  have bound (s n r i) (u : r ∈ U) (m : comb b' r ∈ K ⊔ img (X ^ n)) :
      poleAt s (r i : F) + SLen ⊤ (K ⊔ deep s ⊔ img (X ^ n)) ≤ .ofReal s * SRk ⊤ N := by
    let W := Submodule.pi univ fun _ : κ => mulϖ s (⊤ : RIdeal (𝒪 F))
    calc _ ≤ Len ((𝒪 F)ᵐᵒᵖ ∙ r) W + Len U ((𝒪 F)ᵐᵒᵖ ∙ r ⊔ W) := add_le_add ?_ (along_le Len b' (fun f _ => ?_) ?_)
      _ = Len U W := by rw [← Gauge.sup_left, sup_of_le_right ((Submodule.span_singleton_le_iff_mem ..).2 u)]
      _ ≤ _ := by
        rw [Gauge.pi, seriesRank_eq_sum_of_isBasisMod B, Finset.mul_sum]; gcongr with i
        grw [Len_img_mulϖ, poleAt_le_of_le_v (r := 0) (𝒪.v_nonneg _), sub_zero, ENNReal.ofReal_mul' (rks_nonneg ..), rks_le_rank]; rfl
    · have := Len.map_le (.proj i) ((𝒪 F)ᵐᵒᵖ ∙ r) W
      rw [Submodule.map_span, image_singleton] at this
      refine (Len_img_mulϖ ..).ge.trans (le_trans ?_ this)
      exact Gauge.anti_right _ (Submodule.map_le_iff_le_comap.2 fun _ m => m i trivial)
    · exact (span n f).imp fun _ x => ⟨x.1, sup_le_sup_right (le_sup_left (a := K)) _ x.2⟩
    · change _ ⊔ W ≤ (K ⊔ deep s ⊔ img (X ^ n)).comap (comb b')
      refine sup_le ((Submodule.span_singleton_le_iff_mem ..).2 ?_) fun r m => ?_
      · exact sup_le_sup_right (le_sup_left (a := K)) _ m
      · refine Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ => mem_deep.2 fun n => ?_))
        rw [MvPowerSeries.coeff_mul_C]; exact (mem_mulϖ_top.1 (m i trivial)).trans (v_le_mul_left (𝒪.v_nonneg _) _)
  have small {β : Type} {l : Filter β} {n : β → ℕ} (r : β → κ → 𝒪 F) (t : Tendsto n l atTop) (u : ∀ j, r j ∈ U)
      (m : ∀ j, comb b' (r j) ∈ K ⊔ img (X ^ n j)) (i) : Tendsto (r · i) l (𝓝 0) := tendsto_zero_iff.2 fun s => by
    have fin : .ofReal (s + 1) * SRk ⊤ N ≠ ∞ := ENNReal.mul_ne_top (by simp) (by simp [seriesRank_eq_sum_of_isBasisMod B])
    have := ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_atTop_iSup (f := fun n : ℕ => SLen ⊤ (K ⊔ deep (s + 1) ⊔ img (X ^ n)))
      fun _ _ l => Gauge.anti_right _ (sup_le_sup_left (anti l) _)) (.inl fin)
    rw [tsub_eq_zero_of_le (long _)] at this
    refine squeeze_zero (by simp) (fun j => ?_) ((ENNReal.tendsto_toReal (by simp)).comp (this.comp t))
    have := bound (s + 1) _ _ i (u j) (m j)
    refine (ENNReal.ofReal_le_iff_le_toReal (ENNReal.sub_ne_top fin)).1 (le_trans ?_ (ENNReal.le_sub_of_add_le_right ?_ this))
    · simpa using le_of_add_le_right (add_le_poleAt (s := s) (r := s + 1) (by simp) (r j i : F))
    · exact ne_top_of_le_ne_top fin (le_of_add_le_right this)
  refine ⟨idem, mul, fun f => ?_, fun r m i => ?_⟩
  · choose r u m using fun n => span n f
    have (i : κ) : CauchySeq (r · i) := (IsUniformAddGroup.cauchy_map_iff_tendsto ..).2 ⟨inferInstance,
      small (n := fun n : ℕ × ℕ => min n.1 n.2) (fun n => r n.1 - r n.2)
        (tendsto_atTop.2 fun n => ((eventually_ge_atTop n).prod_mk (eventually_ge_atTop n)).mono (by simp +contextual))
        (fun _ => sub_mem (u _) (u _)) (fun n => by
          simpa using sub_mem (sup_le_sup_left (anti (min_le_right n.1 n.2)) K (m n.2)) (sup_le_sup_left (anti (min_le_left n.1 n.2)) K (m n.1))) i⟩
    choose x t using fun i => cauchySeq_tendsto_of_complete (this i)
    simp only [sup_comm K, mem_img_sup] at m
    choose g m using m
    have z : Tendsto (fun n => X ^ n * g n) atTop (𝓝 0) := (MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ..).2 fun i =>
      tendsto_const_nhds.congr' ((eventually_gt_atTop (i ())).mono fun n l => by simp [← coeff_def rfl, coeff_X_pow_mul', l])
    exact ⟨x, by simpa [C] using c.mem_of_tendsto (((tendsto_finsetSum .univ fun i _ =>
      ((MvPowerSeries.WithPiTopology.continuous_C.tendsto _).comp (t i)).const_mul (b' i)).const_sub f).sub z) (.of_forall m)⟩
  · refine tendsto_const_nhds_iff.1 (small (l := atTop) (fun _ i => 𝒪.ofConst F (p i) * r i) tendsto_id (fun _ _ _ => mul_mem_img _ _) (fun _ => ?_) i)
    exact Submodule.mem_sup_left (show ∑ i, (𝒪.ofConst F).series (b i) * C _ ∈ K by simpa only [map_mul, ← mul_assoc, mul] using m)

end QuaternionForms.Kernels
