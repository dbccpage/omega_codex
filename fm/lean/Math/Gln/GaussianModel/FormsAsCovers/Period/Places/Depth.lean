import Gln.GaussianModel.Foundations.Motives.Crossings.Main

namespace FormsAsCovers.Period.Fast
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Rules Lin.Sub Filter Topology MeasureTheory Set

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {A B C : Z → ℝ} {J J' V : L.Place → ℝ} {k : ℕ} {z : Z} {c : Curve L Z}

theorem Regular.integrable (h : c.Regular J) : Integrable J := h.choose_spec.2.integrable
theorem Regular.nonneg (h : c.Regular J) : 0 ≤ᵐ[volume] J := h.choose_spec.2.nonneg

theorem Regular.integral_pos (j : c.Regular J) (h : ∃ᵐ v, 0 < J v) : 0 < ∫ v, J v :=
  (integral_pos_iff_support_of_nonneg_ae (nonneg j) (integrable j)).2 (pos_iff_ne_zero.2 (frequently_ae_iff.1 (h.mono fun _ => ne_of_gt)))

variable (c) in
structure Catches (V : L.Place → ℝ) (z : Z) (J : L.Place → ℝ) : Prop where
  regular ⦃t : ℝ⦄ : 0 ≤ t → c.Regular (t • J)
  pos : ∃ U ∈ 𝓝 z, ∀ᵐ v, 0 < V v → ∀ u ∈ c.stab v, u ∈ U → 0 < J v

theorem Catches.inf : Catches c V z J → Catches c V z J' → Catches c V z (J ⊓ J') := fun ⟨r, _, n, h⟩ ⟨r', _, n', h'⟩ =>
  ⟨fun _ l => c.C.regularLaws.congr (c.C.regularLaws.inf (r l) (r' l)) (.of_forall fun _ => (mul_min_of_nonneg _ _ l).symm), _, inter_mem n n',
    (h.and h').mono fun _ h p u s m => lt_min (h.1 p u s m.1) (h.2 p u s m.2)⟩

variable [MovingDivisors c] [Graphs c]

variable (c) in
def Divides (J : L.Place → ℝ) (B C : Z → ℝ) : Prop := ∃ t > (0 : ℝ), ∀ k, excMod (t • J) (c.K k C) (c.K k B) = 0

theorem Divides.of_le (b : IsProfile B) (q : IsProfile C) (l : B ≤ C) : Divides c J B C :=
  ⟨1, one_pos, fun k => by simp [excMod, excTo_of_le (c.K_anti b q l k)]⟩

theorem Divides.mono (h : Divides c J B C) (i : Integrable J) (l : J' ≤ᵐ[volume] J) : Divides c J' B C := h.imp fun t ⟨p, h⟩ =>
  ⟨p, fun k => le_antisymm (h k ▸ excMod_mono_left (i.smul t) (l.mono fun _ l => mul_le_mul_of_nonneg_left l p.le) _ _) (by simp)⟩

theorem sub_le_excAt (b : IsProfile B) (q : IsProfile C) (m : mass B ≤ k) (v a) : mass B - mass C ≤ excessAtDepth (c.K k C) (c.K k B) v a := by
  unfold mass at *
  grw [excessAtDepth_swap, ← excAt_nonneg, c.rk_K b, c.rk_K q, max_eq_left (sub_nonneg.2 m), ← le_max_left]; linarith

theorem Divides.mass_le (h : Divides c J B C) (j : c.Regular J) (p : 0 < ∫ v, J v) (b : IsProfile B) (q : IsProfile C) : mass B ≤ mass C := by
  obtain ⟨t, n, h⟩ := h
  have i := (Regular.integrable j).smul t
  refine sub_nonpos.1 (nonpos_of_mul_nonpos_right ?_ (mul_pos n p))
  rw [← h ⌈mass B⌉₊, ← integral_const_mul, ← integral_mul_const]
  exact integral_mono_ae (i.mul_const _) (integrable_excessUpToDepth _ _ i) ((Regular.nonneg j).mono fun v l =>
    le_trans (by simp [mul_nonneg n.le l]) (setIntegral_mono (integrableOn_const (by simp)) (integrableOn_excessAtDepth ..) (sub_le_excAt b q (Nat.le_ceil _) v)))

variable [GraphBoxes c]

theorem excTo_of_vanishes {v a} (h : c.Vanishes C B v a) (b : IsProfile B) (q : IsProfile C) (j) : excessUpToDepth (c.K j C) (c.K j B) v a = 0 := by
  obtain ⟨k, m⟩ := exists_nat_ge (mass (B ⊔ C) ⊔ (mass B ⊔ j))
  obtain ⟨m, n, le⟩ : mass (B ⊔ C) ≤ k ∧ mass B ≤ k ∧ j ≤ k := by simpa using m
  have e x (l : x ∈ Ico 0 a) : excessAtDepth (c.K k C) (c.K k B) v x = 0 := by
    simpa [h x l] using excAt_curve (c := c) (k := k) .zero b q (by simpa [mass] using m) v x
  obtain l | l := lt_or_ge (mass B) j
  · exact le_antisymm (c.comap_widen_K le C ▸ (excTo_widen le b l _).trans_eq (excTo_eq_zero.2 e)) (by simp)
  refine excTo_eq_zero.2 fun x m => le_antisymm ((excessAt_le_excess ..).trans ((excess_le_rk₂ ..).trans ?_)) (by simp)
  rw [c.rk_K q]
  exact max_le ((sub_le_sub_right l _).trans ((sub_le_excAt b q n v x).trans_eq (e x m))) le_rfl

theorem exists_divides (r : Catches c V z V) (b : Zeros.Within univ B) (q : Zeros.Within univ C) {j : ℤ} (l : ∀ x ∈ tsupport B, B x < C (x * z ^ j)) :
    ∃ J, Catches c V z J ∧ Divides c J B C := by
  have le {C : Z → ℝ} (n : 0 ≤ C) (l : ∀ x ∈ tsupport B, B x < C x) : B ≤ C := fun x =>
    (em _).elim (l x · |>.le) fun m => (image_eq_zero_of_notMem_tsupport m).trans_le (n x)
  obtain e | ne := eq_or_ne (z ^ j) 1
  · exact ⟨V, r, .of_le b.profile q.profile (le q.nonneg (by simpa [e] using l))⟩
  have := b.continuous; have := q.continuous
  have near : ∀ᶠ y : Z × ℝ in 𝓝 (z ^ j, 0), ∀ x ∈ tsupport B, c.Below (C (x * y.1)) (B x) (y.2 / Z.exp x) :=
    b.compact.eventually_forall_of_forall_eventually fun x m => (Curve.Below.of_lt (b.nonneg x) (l x m)).eventually
      (fun _ l => ContinuousAt.eventually_lt continuousAt_const (by fun_prop) l) (Continuous.tendsto' (by fun_prop) _ _ rfl)
      (Continuous.tendsto' (Continuous.div_exp (by fun_prop) (by fun_prop)) _ _ (by simp))
  obtain ⟨U, n, W, w, near⟩ := mem_nhds_prod_iff.1 near
  obtain ⟨h, pos, w⟩ := Eventually.exists_gt w
  obtain ⟨S, n, sub, k⟩ := local_compact_nhds (inter_mem n (compl_singleton_mem_nhds ne))
  have one := sub.trans inter_subset_right
  obtain ⟨A, tame, lt, van⟩ := Inside.vanishes (c := c) (C := fun _ => h) ⟨q.isOpen, ⟨b.compact, b.continuous, b.nonneg⟩,
    ⟨k, continuous_const, fun _ => pos.le⟩, fun x m y s => near (a := (y, h)) ⟨(sub s).1, w⟩ x m⟩ (one · rfl)
  refine ⟨fun v => (c.κ v).real S, ⟨fun t l => ?_, _, (continuous_zpow j).tendsto z (interior_mem_nhds.2 n), ?_⟩, h, pos, fun w => integral_eq_zero_of_ae ?_⟩
  · exact c.C.regularLaws.congr (regular_real c k.measurableSet (c.crosses_total.radon.finite k one).ne l) (.of_forall fun _ => mul_comm ..)
  · filter_upwards [c.isLocal] with v h _ u m i
    exact ENNReal.toReal_pos (h.pos (zpow_mem m j) (one (interior_subset i)) (mem_of_superset (mem_interior_iff_mem_nhds.1 i) fun _ s _ => s)).ne'
      (h.radon.finite k one).ne
  filter_upwards [c.isLocal] with v h
  exact excTo_of_vanishes (((van v _ h.1).mono tame.fin.profile q.profile b.profile q.profile (le tame.nonneg lt) le_rfl).of_le (by simp [mul_comm]))
    b.profile q.profile w

end FormsAsCovers.Period.Fast
