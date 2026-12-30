import Gln.Motives.AbelianVarieties.Covers.Curve.Twist
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace AbelianMotives.Cloth
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Crossings GaussianFoundations.Graphs GaussianFoundations.Places MeasureTheory Set Filter
open GaussianFoundations.Motives (Onto constIndicatorProfile GalQ Qbar)
open GaussianFoundations.Flag (extendedHeight)
open ShtukaTheory.Positive.Cover (CompositumGroupData URep Embeds HasCoords)
variable {L : Lin} [World L] [Sheaves L] [Places L] {𝒵 𝒵' : Flow} {c : Curve L 𝒵} [MovingDivisors c] [Graphs c] [GraphBoxes c]
  {G₀ : QGroup} {Γ : Type} [Group Γ]

section
variable {π : Onto 𝒵 𝒵'} {a b ξ h : ℝ} {U : Set 𝒵'} {B C : 𝒵' → ℝ} {q : Nat.Primes}

theorem ae_pos_ne (𝒵 : Flow) (a : ℝ) : ∀ᵐ z : 𝒵, 𝒵.pos z ≠ a := by
  simpa [ae_iff, preimage] using 𝒵.volume_preimage_pos (measurableSet_singleton a)

theorem profile_comp (π : Onto 𝒵 𝒵') (b : IsProfile B) : IsProfile (B ∘ π) :=
  ⟨fun _ => b.1 _, (π.measurePreserving.integrable_comp b.2.1).2 b.2,
    .intro (π.isProperMap.isCompact_preimage b.3) fun _ n => image_eq_zero_of_notMem_tsupport (f := B) n⟩

theorem approx_comp (π : Onto 𝒵 𝒵') {g : ℕ → 𝒵' → ℝ} (x : Approx g B) : Approx (g · ∘ π) (B ∘ π) := by
  refine ⟨fun n => profile_comp π (x.1 n), profile_comp π x.2, x.3.congr fun n => ?_⟩
  have m := ((x.1 n).2.sub x.2.2).abs.1
  rw [← π.measurePreserving.map_eq] at m
  rw [Flow.dist₁, ← π.measurePreserving.map_eq]
  exact integral_map π.measurePreserving.aemeasurable m

theorem approx_shift {g : ℕ → 𝒵' → ℝ} (x : Approx g B) (u) : Approx (fun n => 𝒵'.shift u (g n)) (𝒵'.shift u B) :=
  ⟨fun n => (x.1 n).shift u, x.2.shift u, by simpa using x.3⟩

theorem InPeriod.comp (i : InPeriod q ξ h B) (π : Onto 𝒵 𝒵') : InPeriod q ξ h (B ∘ π) :=
  ⟨profile_comp π i.1, fun _ => i.2 _, fun {z} n => π.pos_hom z ▸ i.3 n⟩

theorem InPeriod.sup (i : InPeriod q ξ h B) (j : InPeriod q ξ h C) : InPeriod q ξ h (B ⊔ C) :=
  ⟨i.1.sup j.1, fun z => max_le (i.2 z) (j.2 z), fun {z} n => by
    by_cases e : B z = 0
    · exact j.3 fun e' => n (by simp [e, e'])
    · exact i.3 e⟩

theorem lift_mul (u : 𝒵) : lift π h ((· * (π u)⁻¹) ⁻¹' U) = 𝒵.shift u (lift π h U) := by
  ext z; rw [Flow.shift, lift_apply, lift_apply, map_mul, map_inv]; rfl

theorem exists_open_approx (π : Onto 𝒵 𝒵') (m : MeasurableSet U) (o : ∀ z ∈ U, 𝒵'.pos z ∈ Icc a b) : ∃ V : ℕ → Set 𝒵',
    (∀ n, IsOpen (V n) ∧ ∀ z ∈ V n, 𝒵'.pos z ∈ Icc a b) ∧ ∀ h ≥ 0, Approx (fun n => lift π h (V n)) (lift π h U) := by
  have fin : volume U ≠ ⊤ := ((measure_mono o).trans_lt (𝒵'.isCompact_setOf_pos_mem_Icc a b).measure_lt_top).ne
  choose W sub op _ lt using fun n : ℕ => m.exists_isOpen_sdiff_lt fin (ENNReal.ofReal_pos.2 n.one_div_pos_of_nat).ne'
  have op' n : IsOpen (W n ∩ 𝒵'.pos ⁻¹' Ioo a b) := (op n).inter (isOpen_Ioo.preimage 𝒵'.continuous_pos)
  have mem n : ∀ z ∈ W n ∩ 𝒵'.pos ⁻¹' Ioo a b, 𝒵'.pos z ∈ Icc a b := fun z k => Ioo_subset_Icc_self k.2
  refine ⟨_, fun n => ⟨op' n, mem n⟩, fun h p => .of_le (a := h) (fun n => profile_lift (op' n).measurableSet (mem n) p) (profile_lift m o p) fun n => ?_⟩
  have m' := (op' n).measurableSet.diff m
  have : 𝒵.dist₁ (lift π h (W n ∩ 𝒵'.pos ⁻¹' Ioo a b)) (lift π h U) = mass (lift π h ((W n ∩ 𝒵'.pos ⁻¹' Ioo a b) \ U)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_ne 𝒵 a, ae_pos_ne 𝒵 b] with z x y
    by_cases k : π z ∈ U
    · have := o _ k
      rw [π.pos_hom] at this
      simp [lift, constIndicatorProfile, indicator, k, sub n k, this.1.lt_of_ne' x, this.2.lt_of_ne y]
    · rw [lift_apply, lift_apply, lift_apply, if_neg k, sub_zero]
      by_cases k' : π z ∈ W n ∩ 𝒵'.pos ⁻¹' Ioo a b
      · rw [if_pos k', if_pos ⟨k', k⟩, abs_of_nonneg p]
      · rw [if_neg k', if_neg fun m => k' m.1, abs_zero]
  rw [this, mass_lift m']
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal n.one_div_pos_of_nat.le
    ((measure_mono (sdiff_subset_sdiff_left inter_subset_left)).trans (lt n).le)) p

theorem exists_continuous_approx (p : IsProfile B) (o : ∀ {z}, B z ≠ 0 → 𝒵'.pos z ∈ Icc a b) : ∃ g : ℕ → 𝒵' → ℝ,
    Approx g B ∧ ∀ n, Continuous (g n) ∧ ∀ z, g n z ≠ 0 → 𝒵'.pos z ∈ Ioo a b := by
  have op : IsOpen (𝒵'.pos ⁻¹' Ioo a b) := isOpen_Ioo.preimage 𝒵'.continuous_pos
  choose g k co s lt using fun n : ℕ => (p.indicator op.measurableSet).exists_continuous op support_indicator_subset n.one_div_pos_of_nat
  refine ⟨g, .of_le (a := 1) k p fun n => ?_, fun n => ⟨co n, fun z m => s n (subset_tsupport _ m)⟩⟩
  rw [one_mul, Flow.dist₁_comm]
  refine (integral_congr_ae ?_).trans_le (lt n).le
  filter_upwards [ae_pos_ne 𝒵' a, ae_pos_ne 𝒵' b] with z x y
  by_cases e : B z = 0
  · simp [indicator, e]
  · rw [indicator_of_mem]; exact ⟨(o e).1.lt_of_ne' x, (o e).2.lt_of_ne y⟩

theorem abs_sub_min_le (a b c d : ℝ) : |a - min a b - (c - min c d)| ≤ |a - c| + |b - d| := by
  have := le_abs_self (a - c); have := neg_abs_le (a - c); have := le_abs_self (b - d); have := neg_abs_le (b - d)
  have := abs_nonneg (a - c); have := abs_nonneg (b - d)
  rw [min_def, min_def, abs_le]
  split_ifs <;> constructor <;> linarith

theorem lift_eq : lift π h U = constIndicatorProfile h U ∘ π := rfl

theorem inPeriod_slab_of_pos_mem_Icc (m : MeasurableSet U) (o : ∀ z ∈ U, 𝒵'.pos z ∈ Icc ξ (ξ + Real.log q)) (n : 0 ≤ h) : InPeriod q ξ h (constIndicatorProfile h U) :=
  ⟨.const m ((𝒵'.isCompact_preimage_pos isCompact_Icc).isBounded.subset o) n, fun _ => indicator_apply_le' (fun _ => le_rfl) fun _ => n,
    fun k => o _ (mem_of_indicator_ne_zero (f := fun _ => h) k)⟩

theorem half_lt_log (q : Nat.Primes) : 1 / 2 < Real.log q :=
  lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (two_le q))

end

variable [Arith c] {p q : Nat.Primes} {π : Onto 𝒵 𝒵'} {θ : L.Place → 𝒵'} (f : IsFrob c π q θ)

theorem ae_level : ∀ᵐ v ∂above c q, ∀ n : ℤ, n ≠ 0 → ∀ ξ, Real.exp ξ / Real.exp (-(n * Real.log q)) * (c.κ v).real (level 𝒵 (-(n * Real.log q))) =
    Real.log q * Real.exp (min ξ (ξ + n * Real.log q)) * c.ord q v := by
  refine ae_above_iff.2 ?_
  filter_upwards [ae_over c q, ae_all_iff.2 fun j => eventually_imp_distrib_left.2 (level_eq c (j := j) q)] with v o e pos n nz ξ
  have P := log_pos q
  obtain ⟨j, rfl | rfl⟩ := n.eq_nat_or_neg
  · have := (o pos).real_inv (S := level 𝒵 (j * Real.log q)) subset_rfl
    rw [level_inv, e j (by simpa using nz)] at this
    rw [Int.cast_natCast, min_eq_left (le_add_of_nonneg_right (by positivity)), Real.exp_neg, div_inv_eq_mul, mul_right_comm (Real.log q), ← this]
    ring
  · rw [Int.cast_neg, Int.cast_natCast, neg_mul, neg_neg, e j (by simpa using nz), ← sub_eq_add_neg, min_eq_right (sub_le_self _ (by positivity)), Real.exp_sub]
    ring

include f

theorem ae_zpow : ∀ᵐ v ∂above c q, Over c q v ∧ ∀ u ∈ c.stab v, ∀ n : ℤ, 𝒵.pos u = n * Real.log q → π u = θ v ^ n := by
  refine ae_above_iff.2 ?_
  filter_upwards [ae_over c q, f.2] with v o h p
  refine ⟨o p, fun u k n d => ?_⟩
  obtain ⟨x, m, e⟩ := (o p).length.mem
  simpa [h p x m e, div_eq_one] using h p (u / x ^ n * x) (mul_mem (div_mem k (zpow_mem m n)) m) (by simp [e, d])

theorem ae_vanishes : ∀ᵐ v ∂above c q, ∀ (ξ b U) (n : ℤ) (h h' Δ), MeasurableSet U → (∀ z ∈ U, 𝒵'.pos z ∈ Icc ξ b) → 0 ≤ h → h ≤ h' →
    Δ ≤ (h' - h) * Real.log q * Real.exp (min ξ (ξ + n * Real.log q)) →
    c.Vanishes (lift π h' ((· * (θ v ^ n)⁻¹) ⁻¹' U)) (lift π h U) v (Δ * c.ord q v) := by
  filter_upwards [ae_zpow f, ae_level, ae_ord_pos] with v ⟨o, pw⟩ lev pos ξ b U n h h' Δ m s p l le
  have p' := p.trans l
  obtain rfl | nz := eq_or_ne n 0
  · simpa using Curve.Vanishes.refl (profile_lift m s p) (profile_lift m s p') (lift_mono subset_rfl p' l)
  obtain ⟨u, e⟩ := π.surjective (θ v ^ n)
  obtain ⟨V, k, x⟩ := exists_open_approx π m s
  rw [← e, lift_mul]
  refine .of_approx (x h p) (approx_shift (x h' p') u) fun i => ?_
  have nz' : -(n * Real.log q) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (mod_cast nz) (log_pos q).ne')
  refine (o.crosses (h := (h' - h) * Real.exp ξ) (open_lift (k i).1 (k i).2 p) ((open_lift (k i).1 (k i).2 p').shift u) nz'
    (mul_nonneg (sub_nonneg.2 l) (Real.exp_pos ξ).le) fun y m' e' z z0 => ?_).of_le ?_
  · have mem : π z ∈ V i := by by_contra no; simp [lift, constIndicatorProfile, indicator, no] at z0
    have lo : Real.exp ξ ≤ 𝒵.exp z := Real.exp_le_exp.2 (π.pos_hom z ▸ ((k i).2 _ mem).1)
    have : (h' - h) * Real.exp ξ / 𝒵.exp z ≤ h' - h := (div_le_iff₀ (𝒵.exp_pos z)).2 (mul_le_mul_of_nonneg_left lo (sub_nonneg.2 l))
    have e'' : π (z * y⁻¹ * u⁻¹) = π z := by simp [e, pw y m' (-n) (by simp [e'])]
    simp only [lift, constIndicatorProfile, Flow.shift, indicator, mem_preimage, e'', mem, ite_true]
    linarith
  · rw [mul_div_assoc, mul_assoc, lev n nz, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right le pos.le

theorem ae_cross (d : Drawn c p) : ∀ᵐ v ∂above c q, ∀ (ξ U) (n : ℤ) (h h' Δ w), MeasurableSet U → (∀ z ∈ U, 𝒵'.pos z ∈ Icc ξ (ξ + 1 / 2)) →
    0 ≤ h → w ∈ Icc (h * Real.log q) 1 → 0 < Δ → Δ ≤ (h' - h) * Real.log q * Real.exp (min ξ (ξ + n * Real.log q)) →
    excessUpToDepth (kf c p (lift π h' ((· * (θ v ^ n)⁻¹) ⁻¹' U)) w) (kf c p (lift π h U) w) v (Δ * c.ord q v) = 0 := by
  have cut : ∀ᵐ v ∂above c q, ∀ ξ h B C w a, InPeriod q ξ h B → IsProfile C → mass B < h * Real.log q → w ∈ Icc (h * Real.log q) 1 →
      c.Vanishes C B v a → excessUpToDepth (kf c p C w) (kf c p B w) v a = 0 := by
    obtain rfl | ne := eq_or_ne p q
    · exact (ae_cut d).mono fun v k ξ h B C w a i j lt m => k B C w a i.1 j ⟨lt.trans_le m.1, m.2⟩
    refine (ae_unit ne).mono fun v k ξ h B C w a i j lt m van => le_antisymm ?_ (excessUpToDepth_nonneg ..)
    have x := (k ξ h w B i m).2.excTo_cut (c.kernel 1 C) a
    rwa [van.excessUpToDepth_kernel_eq_zero (j := 1) i.1 j (by simpa using lt.trans_le (m.1.trans m.2)), ← kf, ← kf] at x
  filter_upwards [cut, ae_vanishes f] with v cut van ξ U n h h' Δ w m s p0 mw pos le
  have half := half_lt_log q
  have l : h ≤ h' := sub_nonneg.1 (pos_of_mul_pos_left (pos_of_mul_pos_left (pos.trans_le le) (Real.exp_pos _).le) (log_pos q).le).le
  have k : IsProfile (lift π h' ((· * (θ v ^ n)⁻¹) ⁻¹' U)) := by
    obtain ⟨u, e⟩ := π.surjective (θ v ^ n)
    rw [← e, lift_mul]; exact (profile_lift m s (p0.trans l)).shift u
  obtain rfl | hp := p0.eq_or_lt
  · exact excTo_of_le (kf_anti (profile_lift m s p0) k (fun z => by simpa [lift, constIndicatorProfile] using k.1 z) w)
  refine cut ξ h _ _ w _ (inPeriod_lift m (fun z x => ⟨(s z x).1, by linarith [(s z x).2]⟩) p0) k ?_ mw (van ξ _ U n h h' Δ m s p0 l le)
  rw [mass_lift m]
  refine mul_lt_mul_of_pos_left (lt_of_le_of_lt (ENNReal.toReal_le_of_le_ofReal one_half_pos.le ((measure_mono s).trans ?_)) half) hp
  exact (𝒵'.volume_pos_mem_Icc ξ _).trans_le (by simp)

theorem ae_crossTail : ∀ᵐ v ∂above c q, ∀ (ξ h) (B C : 𝒵' → ℝ), InPeriod q ξ h B → InPeriod q ξ h C →
    c.crossTail (B ∘ π) (C ∘ π) v 0 = mass (B ∘ π ⊓ C ∘ π) := by
  filter_upwards [ae_zpow f] with v ⟨o, pw⟩ ξ h B C i j
  obtain ⟨g, x, k⟩ := exists_continuous_approx i.1 i.3
  obtain ⟨g', x', k'⟩ := exists_continuous_approx j.1 j.3
  have ap {g g' : ℕ → 𝒵' → ℝ} {B C} (x : Approx g B) (x' : Approx g' C) : Approx (fun n => g n - g n ⊓ g' n) (B - B ⊓ C) :=
    x.op x' (fun a b => a - min a b) (fun b k => b.sub (b.inf k) inf_le_left) abs_sub_min_le
  have z : c.crossTail ((B - B ⊓ C) ∘ π) ((C - C ⊓ B) ∘ π) v 0 = 0 := by
    refine tendsto_nhds_unique (((approx_comp π (ap x x')).crossTail (approx_comp π (ap x' x)) v 0).congr fun n => ?_) tendsto_const_nhds
    refine crossTail_of_apart (π.isOpenProfile (.of_continuous ((ap x x').1 n) ((k n).1.sub ((k n).1.inf' (k' n).1))))
      (π.isOpenProfile (.of_continuous ((ap x' x).1 n) ((k' n).1.sub ((k' n).1.inf' (k n).1)))) fun a b pa pb m => ?_
    simp only [Function.comp_apply, Pi.sub_apply, Pi.inf_apply, sub_pos, min_lt_iff, lt_self_iff_false, false_or] at pa pb
    have ha := (k n).2 _ (((x'.1 n).1 _).trans_lt pa).ne'
    have hb := (k' n).2 _ (((x.1 n).1 _).trans_lt pb).ne'
    rw [π.pos_hom] at ha hb
    have e := pw _ m 0 (by simpa using o.length.short _ m (by rw [𝒵.pos_mul, 𝒵.pos_inv, abs_lt]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]))
    rw [zpow_zero, map_mul, map_inv, inv_mul_eq_one] at e
    rw [e] at pa
    exact pa.not_gt pb
  have b := profile_comp π i.1; have k := profile_comp π j.1
  have b' := b.sub (b.inf k) inf_le_left; have k' := k.sub (b.inf k) inf_le_right
  obtain ⟨F, l, l'⟩ := ((Cross.wide_gt (C := c.square) (mass (B ∘ π ⊔ C ∘ π))).and (Cross.wide_gt (mass (B ∘ π ⊓ C ∘ π) +
    mass ((B ∘ π - B ∘ π ⊓ C ∘ π) ⊔ (C ∘ π - B ∘ π ⊓ C ∘ π))))).exists
  have e := excAt_add F (b.inf k) b' k' l'.le v 0
  have cs (B C D : 𝒵' → ℝ) : (D - B ⊓ C) ∘ π = D ∘ π - B ∘ π ⊓ C ∘ π := rfl
  rw [inf_comm C, cs, cs] at z
  rw [add_sub_cancel, add_sub_cancel, excAt_kernel F b k l.le, mass_sub b (b.inf k), z] at e
  linarith

theorem ae_clean (d : Drawn c p) : ∀ᵐ v ∂above c q, ∀ (ξ h w) (B C : 𝒵' → ℝ), InPeriod q ξ h B → InPeriod q ξ h C →
    w ∈ Icc (h * Real.log q) 1 → Clean (kf c p (B ∘ π) w) (kf c p (C ∘ π) w) v := by
  have tw : ∀ᵐ v ∂above c q, ∀ ξ h w B C, InPeriod q ξ h B → InPeriod q ξ h C → w ∈ Icc (h * Real.log q) 1 →
      excessAtDepth (kf c p C w) (kf c p B w) v 0 = mass B - c.crossTail B C v 0 := by
    obtain rfl | ne := eq_or_ne p q
    · exact (ae_twist d).mono fun v k ξ h w B C i j m => k B C w i.1 j.1 ⟨(i.sup j).mass_le.trans m.1, m.2⟩ 0
    refine (ae_unit ne).mono fun v k ξ h w B C i j m => ?_
    obtain ⟨e, cl⟩ := k ξ h w _ (j.sup i) m
    rw [Curve.kernel, Factor.K_sup _ j.1 i.1] at e cl
    have x := excAt_of_excTo (r := 1) (r' := 1) (fun a => congrArg (1 * ·) (cl.excTo_cut_eq e a)) 0
    rw [← excAt_kernel (c.factor 1) i.1 j.1 (((i.sup j).mass_le.trans (m.1.trans m.2)).trans_eq width_one.symm), width_one, ← x, one_mul, kf, kf]
  filter_upwards [tw, ae_crossTail f] with v tw cr ξ h w B C i j m
  have e := cr ξ h B C i j
  replace i := i.comp π; replace j := j.comp π
  have l := (i.sup j).mass_le.trans m.1; have l' := j.mass_le.trans m.1
  have m' : w ∈ Icc 0 1 := ⟨(mass_nonneg j.1).trans l', m.2⟩
  refine .symm (le_of_eq ?_)
  rw [tw ξ h w _ _ i j m, e, excess_eq_rank_sub_rank_inf₂, inf_comm, ← kf_sup i.1 j.1, rk_kf j.1 m', rk_kf (i.1.sup j.1) m', min_eq_right l, min_eq_right l']
  linarith [mass_sup_add_inf i.1 j.1]

theorem ae_split (d : Drawn c p) : ∀ᵐ v ∂above c q, ∀ (ι : Type) (s : Finset ι) (U : ι → Set 𝒵') (ξ h w a),
    (∀ i ∈ s, MeasurableSet (U i) ∧ ∀ z ∈ U i, 𝒵'.pos z ∈ Icc ξ (ξ + Real.log q)) → 0 ≤ h → w ∈ Icc (h * Real.log q) 1 → 0 < a →
    ∀ (R : Type) [CompleteLattice R] [GaussianFoundations.RankLattice R] [CompleteSpace R] (r : GaussianFoundations.Flag.Map (L.Sub Unit) R), IsRed v a r →
      r (fil c p w) ⊓ s.inf (fun i => r (kf c p (lift π h (U i)) w)) ≤ r (kf c p (lift π h (⋃ i ∈ s, U i)) w) := by
  filter_upwards [ae_clean f d] with v cl ι s U ξ h w a k n m pos R _ _ _ r red
  induction s using Finset.cons_induction with
  | empty =>
    have e : lift π h (⋃ i ∈ (∅ : Finset ι), U i) = 0 := by ext; simp [lift_apply]
    rw [e, kf, Curve.kernel, Factor.K_zero, top_inf_eq]; exact inf_le_left
  | cons i s ni ih =>
    have k' j (x : j ∈ s) := k j (Finset.mem_cons_of_mem x)
    obtain ⟨mi, si⟩ := k i (Finset.mem_cons_self ..)
    have ms : MeasurableSet (⋃ j ∈ s, U j) := s.measurableSet_biUnion fun j x => (k' j x).1
    have ss : ∀ z ∈ ⋃ j ∈ s, U j, 𝒵'.pos z ∈ Icc ξ (ξ + Real.log q) := fun z x => by
      obtain ⟨j, x, y⟩ := mem_iUnion₂.1 x; exact (k' j x).2 z y
    have c' := cl ξ h w _ _ (inPeriod_slab_of_pos_mem_Icc mi si n) (inPeriod_slab_of_pos_mem_Icc ms ss n) m
    rw [← lift_eq, ← lift_eq] at c'
    have e : ⋃ j ∈ Finset.cons i s ni, U j = U i ∪ ⋃ j ∈ s, U j := by ext; simp
    rw [e, lift_union n, kf_sup (profile_lift mi si n) (profile_lift ms ss n), red.inf pos c', Finset.inf_cons, inf_left_comm]
    exact inf_le_inf_left _ (ih k')

end AbelianMotives.Cloth
