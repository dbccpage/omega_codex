import Gln.GaussianModel.Foundations.Motives.Crossings.InertiaFrobenius

noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square GaussianFoundations.Cross Places Graphs MeasureTheory Set Metric
variable {Z : Flow} {a b h t s r x y δ η : ℝ} {z u : Z} {p : Nat.Primes} {B C : Z → ℝ} {κ : Measure Z} {k : ℕ}

variable (Z) in
def intervalSlab (h a b : ℝ) : Z → ℝ := Motives.constIndicatorProfile h (Z.pos ⁻¹' Ioo a b)

theorem intervalSlab_apply : intervalSlab Z h a b z = if a < Z.pos z ∧ Z.pos z < b then h else 0 := by simp [intervalSlab, Motives.constIndicatorProfile, indicator]

theorem intervalSlab_le (n : 0 ≤ h) : intervalSlab Z h a b z ≤ h := by grind [intervalSlab_apply]

theorem pos_mem_Ioo_of_band_ne_zero (n : intervalSlab Z h a b z ≠ 0) : a < Z.pos z ∧ Z.pos z < b := by grind [intervalSlab_apply]

theorem tsupport_band_subset : tsupport (intervalSlab Z h a b) ⊆ Z.pos ⁻¹' Icc a b :=
  closure_minimal (fun _ m => Ioo_subset_Icc_self (pos_mem_Ioo_of_band_ne_zero m)) (isClosed_Icc.preimage Z.continuous_pos)

theorem isOpenProfile_band (n : 0 ≤ h) : IsOpenProfile (intervalSlab Z h a b) :=
  ⟨indicator_nonneg fun _ _ => n, (isOpen_Ioo.preimage Z.continuous_pos).lowerSemicontinuous_indicator n,
    ⟨h, forall_mem_range.2 fun _ => intervalSlab_le n⟩, (Z.isCompact_setOf_pos_mem_Icc a b).of_isClosed_subset (isClosed_tsupport _) tsupport_band_subset⟩

theorem isProfile_band (n : 0 ≤ h) : IsProfile (intervalSlab Z h a b) := (isOpenProfile_band n).profile

theorem integral_band_eq : ∫ z, intervalSlab Z h a b z ∂κ = κ.real (Z.pos ⁻¹' Ioo a b) * h := integral_indicator_const _ (Z.measurable_pos measurableSet_Ioo)

theorem mass_intervalSlab (l : a ≤ b) : mass (intervalSlab Z h a b) = (b - a) * h := by simp [mass, integral_band_eq, Measure.real, Z.volume_preimage_pos, l]

theorem shift_band_eq : Z.shift u (intervalSlab Z h a b) = intervalSlab Z h (a + Z.pos u) (b + Z.pos u) := by ext; simp [Flow.shift, intervalSlab_apply]

variable (Z) in
abbrev disc (h δ t : ℝ) : Z → ℝ := intervalSlab Z h (t - δ) (t + δ)

theorem near_level (co : Continuous B) {f : ℝ → ℝ} (cf : Continuous f) (l : ∀ z ∈ level Z t, f 0 < B z) :
    ∀ᶠ δ in 𝓝 0, ∀ z, |Z.pos z - t| ≤ δ → f δ ≤ B z := by
  obtain ⟨m, lt, le⟩ := (isCompact_level t).exists_forall_le' co.continuousOn l
  obtain ⟨m', lt, lt'⟩ := exists_between lt
  have := (Z.isProperMap_pos.isClosedMap _ (isClosed_le co (continuous_const (y := m')))).compl_mem_nhds (x := t) fun ⟨z, h, e⟩ => lt'.not_ge ((le z e).trans h)
  filter_upwards [eventually_closedBall_subset this, cf.continuousAt.eventually (ge_mem_nhds lt)] with δ s l z d
  exact l.trans (le_of_not_ge fun h => s d ⟨z, h, rfl⟩)

variable {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] {v : L.Place}

theorem inf_of_apart (b : IsOpenProfile B) (q : IsOpenProfile C) (h : ∀ x y, 0 < B x → 0 < C y → x⁻¹ * y ∉ c.stab v) : mass (B ⊔ C) = mass B + mass C := by
  have : B ⊓ C = 0 := funext fun z => le_antisymm (le_of_not_gt fun l => h z z (lt_min_iff.1 l).1 (lt_min_iff.1 l).2 (by simp)) ((b.inf q).1 z)
  simpa [this] using mass_sup_add_inf b.profile q.profile

theorem clean_of_apart (b : IsOpenProfile B) (q : IsOpenProfile C) (h : ∀ x y, 0 < B x → 0 < C y → x⁻¹ * y ∉ c.stab v) :
    ∀ᶠ k in atTop, Clean (c.K k B) (c.K k C) v := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (mass (B ⊔ C))] with k l
  have := excAt_curve (c := c) (k := k) .zero b.profile q.profile (by simpa) v 0
  rw [zero_add, zero_add, crossTail_of_apart b q h] at this
  refine .symm (le_of_le_of_eq ?_ this.symm)
  rw [excess_eq_rank_sub_rank_inf₂, inf_comm, ← c.K_sup b.profile q.profile, c.rk_K q.profile, c.rk_K (b.sup q).profile]
  have := inf_of_apart b q h; have := mass_nonneg b.profile; unfold mass at *; grind

theorem K_band_eq_inf_of_adjacent (n : 0 ≤ h) (l : a ≤ s) (l' : s ≤ b) (short : ∀ u ∈ c.stab v, |Z.pos u| < b - a → Z.pos u = 0) :
    ∀ᶠ k in atTop, Clean (c.K k (intervalSlab Z h a s)) (c.K k (intervalSlab Z h s b)) v ∧ c.K k (intervalSlab Z h a b) = c.K k (intervalSlab Z h a s) ⊓ c.K k (intervalSlab Z h s b) := by
  have ap x y (p : 0 < intervalSlab Z h a s x) (q : 0 < intervalSlab Z h s b y) : x⁻¹ * y ∉ c.stab v := fun m => by
    have := pos_mem_Ioo_of_band_ne_zero p.ne'; have := pos_mem_Ioo_of_band_ne_zero q.ne'; have := short _ m; rw [Z.pos_mul, Z.pos_inv] at this; grind
  refine (clean_of_apart (isOpenProfile_band n) (isOpenProfile_band n) ap).mono fun k cl => ⟨cl, ?_⟩
  have p {a b} := isProfile_band (Z := Z) (a := a) (b := b) n
  rw [← c.K_sup p p]
  refine eq_of_le_of_rk_le (c.K_anti (p.sup p) p (fun z => by simp only [Pi.sup_apply, intervalSlab_apply]; grind) k) ?_
  rw [c.rk_K (p.sup p), c.rk_K p, ← mass, ← mass, inf_of_apart (isOpenProfile_band n) (isOpenProfile_band n) ap, mass_intervalSlab l, mass_intervalSlab l', mass_intervalSlab (l.trans l')]
  gcongr 2; linarith

theorem Over.real_Ioo (o : Over c p v) (l : r ∈ Ioc 0 (Real.log p)) :
    (c.κ v).real (Z.pos ⁻¹' Ioo (Real.log p - r) (Real.log p + r)) = Real.log p * c.ord p v := by
  obtain ⟨u, m, e⟩ := o.length.mem
  refine (measureReal_congr (o.ae_mem.mono fun z k => propext ?_)).trans (log_mul_ord c p v).symm
  have := o.length.short _ (div_mem k m); rw [Z.pos_div, e] at this
  change _ ∧ _ ↔ _ = _; grind

variable [Arith c]

variable (c) in
theorem square_finite_band (n : 0 ≤ h) : c.square.Fin (intervalSlab Z h a b) := by
  have one a : c.square.Fin (intervalSlab Z h a (a + 1)) := by
    convert (((show c.square.Fin (intervalSlab Z 1 0 1) from Arith.slabFinite).shift (Z.real a)).1.smul n).1 using 1
    ext; simp [shift_band_eq, intervalSlab_apply, add_comm]
  obtain ⟨k, l⟩ : ∃ k : ℕ, b - a ≤ 1 + k / 2 := (exists_nat_ge (2 * (b - a))).imp fun _ _ => by linarith
  have short {a} (l : b - a ≤ 1) : c.square.Fin (intervalSlab Z h a b) := by
    convert ((one a).lattice (one (b - 1))).2.1 using 1; ext; simp only [Pi.inf_apply, intervalSlab_apply]; grind
  induction k generalizing a with
  | zero => exact short (by simpa using l)
  | succ k ih =>
    refine (le_total ..).elim short fun _ => ?_
    convert ((one a).lattice (ih (a := a + 1 / 2) (by push_cast at l; linarith))).1 using 1; ext; simp only [Pi.sup_apply, intervalSlab_apply]; grind

theorem vanishes_disc (lim : c.IsLimit v κ) (n : 0 ≤ η) (q : 0 ≤ y) (nz : s ≠ 0) :
    c.Vanishes (disc Z (η + y * Real.exp δ) δ (t + s)) (disc Z η δ t) v (κ.real (level Z s) * (y * Real.exp t)) := by
  refine (binomial c).vanishes lim (isOpenProfile_band n) (isOpenProfile_band (by positivity)) (isCompact_level s) (one_notMem_level nz) (by positivity) fun z p u (e : _ = s) => ?_
  have := pos_mem_Ioo_of_band_ne_zero p.ne'
  grw [disc, intervalSlab_le n, disc, intervalSlab_apply, ite_eq_left (by rw [Z.pos_mul]; grind), mul_div_assoc, Flow.exp, ← Real.exp_sub]; gcongr; linarith

theorem bound_disc (lim : c.IsLimit v κ) (n : 0 ≤ η) (q : 0 ≤ h) (l : 2 * δ < r) (l' : r < s) (lt : Real.exp δ * (η + h) < x) :
    c.crossTail (disc Z η δ t) (disc Z h δ (t + s)) v (κ.real (Z.pos ⁻¹' Ioo (s - r) (s + r)) * (x * Real.exp t)) = 0 := by
  have : 0 < x := lt.trans_le' (by positivity)
  obtain ⟨B, C, b, k, l₁, l₂, -, -, z⟩ := Inside.bound (c := c) (P := disc Z (x * Real.exp t) r s) (B := fun _ => Real.exp (t + δ) * η) (C := fun _ => h)
    ⟨isOpenProfile_band (by positivity), ⟨(Z.isCompact_setOf_pos_mem_Icc (t - δ) (t + δ)).inv, continuous_const, fun _ => by dsimp; positivity⟩,
      ⟨Z.isCompact_setOf_pos_mem_Icc (t + s - δ) (t + s + δ), continuous_const, fun _ => q⟩, fun a i b j => (binomial c).below (by positivity)
        (div_nonneg q (Z.exp_pos a).le) (by
          have le := i.2; simp only [Set.mem_inv, mem_ofPred_eq, Z.pos_inv] at i j
          grw [disc, intervalSlab_apply, ite_eq_left (by rw [Z.pos_mul]; grind), div_eq_mul_inv, ← Z.exp_inv, Flow.exp, le, Real.exp_add]
          linarith [mul_lt_mul_of_pos_right lt (Real.exp_pos t)])⟩ fun m => (tsupport_band_subset m).1.not_gt (by simpa)
  rw [← integral_band_eq]
  refine ((crossTail_mono (isProfile_band n) (isProfile_band q) b.self.profile k.self.profile (fun z => ?_) fun z => ?_).trans (z v κ lim).le).antisymm
    (crossTail_nonneg (isProfile_band n) (isProfile_band q)) <;> rw [intervalSlab_apply] <;> split_ifs with m
  · have := l₁ z⁻¹ (inv_mem_inv.2 ⟨m.1.le, m.2.le⟩)
    grw [← m.2.le, Flow.adj, Z.exp_inv, inv_inv, inv_inv] at this; exact le_of_mul_le_mul_left this.le (Z.exp_pos z)
  exacts [b.nonneg z, (l₂ z ⟨m.1.le, m.2.le⟩).le, k.nonneg z]

end GaussianFoundations.Crossings
