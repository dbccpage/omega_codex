import Gln.GaussianModel.Foundations.Motives.Crossings.Bands

noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square GaussianFoundations.Cross Sheaf Places Graphs MeasureTheory Set Metric
variable {Z : Flow} {a b d h t r x ξ : ℝ} {p : Nat.Primes} {A B P C₁ C₂ : Z → ℝ}
  {L : Lin} [World L] [Sheaves L] [Places L] {v : L.Place} {J : L.Place → ℝ}

theorem excAt_sup_indep {X Y Q : L.Sub Unit} (x : Bdl X) (y : Bdl Y) (q : Bdl Q) (i : Indep Q X) (j : Indep Q Y) (a) :
    excessAtDepth X (Q ⊔ Y) v a = (1 - rk Q) * excessAtDepth X Y v a := by
  rw [excAt_eq x (Bdl.sup q y), excAt_eq x y, sheaf_sup_indep j q y, sup_left_comm, tail_sup ((apart_sheaf i).sup_right (apart_sheaf j)),
    tail_sheaf, sheafCorank_sheaf q, j.rk_sup]; simp; ring

variable (c : Curve L Z) [MovingDivisors c] [Graphs c]

def Kills (J : L.Place → ℝ) (B : Z → ℝ) (v : L.Place) (d : ℝ) : Prop := ∀ k : ℕ, mass B < k → excessUpToDepth (c.σ.van k J) (c.K k B) v d = 0

variable {c}

theorem Kills.eventually (h : Kills c J B v d) : ∀ᶠ k in atTop, excessUpToDepth (c.σ.van k J) (c.K k B) v d = 0 :=
  (tendsto_natCast_atTop_atTop.eventually_gt_atTop _).mono h

variable [GraphBoxes c]

theorem Kills.of_le (b : IsProfile B) {e : ℕ → ℝ} (t : Tendsto e atTop (𝓝 0)) (h : ∀ᶠ k in atTop, excessUpToDepth (c.σ.van k J) (c.K k B) v d ≤ e k) :
    Kills c J B v d := fun j m => le_antisymm (ge_of_tendsto t (h.mp ((eventually_ge_atTop j).mono fun k l => le_trans <| by
  simpa only [c.σ.vanLaws.comap_widen] using excTo_widen (c := c) l b m (c.σ.van k J)))) (excessUpToDepth_nonneg ..)

theorem width_mul_excess_sections_van_le (f : Frame c) {X Y : L.Sub Unit} (x : f.Good X) (y : f.Good Y) (J : c.regulars) :
    f.factor.width * exc (f.factor.Γ X ⊔ f.factor.Γ Y) (f.factor.van J) ≤ lenMod J.1 (sheaf X ⊔ sheaf Y) := by
  have dom := Class.sup _ (f.dom_sheaf x) (f.dom_sheaf y)
  have le {X} (x : f.Good X) l := (f.Γ_eq x le_rfl rfl).trans_le (f.sec_mono (f.dom_sheaf x) dom l)
  grw [← c.σ.vanLaws.excess_le_lenMod (f.dom dom) J.2 f.k, ← f.mul_exc_put_put (f.off_Γ dom) (Class.left _ (f.off_van J.1)), f.place_left_eq_pack]
  exact mul_le_mul_of_nonneg_left (excess_mono₃ (sup_le (le x le_sup_left) (le y le_sup_right)) le_rfl) f.pos.le

theorem excess_vanishing_le (cr : Crossing c.square 0 A P) (hid : c.square.cross 0 A P ≤ ∫ v, c.crossLen A P v) (J : c.regulars)
    (bound : ∀ᵐ v, c.crossTail A P v (J.1 v) = 0) {H : Factor c.square} (l : mass (0 + A + P) < H.width) (f : Frame c)
    (dis : Disjoint H.sites f.factor.sites) (wide : ∫ v, J.1 v ≤ f.factor.width) :
    f.factor.width * exc (f.factor.van J) (f.factor.Γ (H.K A) ⊔ f.factor.Γ (H.K P)) ≤ h1 ⊥ (H.K A ⊓ H.K P) f.factor.width := by
  obtain ⟨top, len, -⟩ := cr.plain H l
  have bA := H.bundle_kernel_of_finite cr.2; have bP := H.bundle_kernel_of_finite cr.3; have j : c.Regular J.1 := J.2
  have mod : height (sheaf (H.K A) ⊔ sheaf (H.K P)) ≤ (∫ v, J.1 v) - lenMod J.1 (sheaf (H.K A) ⊔ sheaf (H.K P)) := by
    refine le_of_mul_le_mul_left (len.trans_le (hid.trans_eq ?_)) H.width_pos
    rw [lenMod, ← integral_sub j.integrable (integrable_lenTo _ j.integrable), ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [bound, j.nonneg] with v z n
    simp [crossLen_eq cr.2.profile cr.3.profile z, crossTo, ← width_mul_tail_sub_cork_eq_crossTail H cr l, lenTo_eq _ v n, integral_const_mul, sheafCorank, top, -Hom.map_sup]
  have near := width_mul_excess_sections_van_le f ⟨⟨H.reg_K A, On.compl (H.on_K A) dis.symm⟩, bA⟩ ⟨⟨H.reg_K P, On.compl (H.on_K P) dis.symm⟩, bP⟩ J
  generalize f.factor = F at dis wide near ⊢
  have rv : _ = F.width - ∫ v, J.1 v := (F.rk_van J).trans (max_eq_left (sub_nonneg.2 wide))
  rw [Hom.map_sup, sat_sheaf bA, sat_sheaf bP] at top
  have r := congrArg (F.width * ·) (rk_sup_add_inf (F.Γ (H.K A)) (F.Γ (H.K P))); have r' := congrArg (F.width * ·) (rk_sup_add_inf (H.K A) (H.K P))
  simp only [mul_add] at r; simp only [top, rk_top, Nat.card_unique, Nat.cast_one] at r'
  rw [← F.Γ_inf, F.rk_Γ (H.K A), F.rk_Γ (H.K P), F.rk_Γ (H.K A ⊓ H.K P), h0_eq, h0_eq, h0_eq] at r
  rw [excess_swap₂]; linarith [height_sheaf_sup bA bP, h1_nonneg (isSubbundlePair_bot₂ bA) F.width, h1_nonneg (isSubbundlePair_bot₂ bP) F.width]

theorem kills_of_crossing (cr : Crossing c.square 0 A P) (hid : c.square.cross 0 A P ≤ ∫ v, c.crossLen A P v) (J : c.regulars)
    (bound : ∀ᵐ v, c.crossTail A P v (J.1 v) = 0) (b : c.square.Fin B) (q₁ : c.square.Fin C₁) (q₂ : c.square.Fin C₂) (pos : 0 < mass C₁)
    (f₁ : Fits c.square.box A C₁ B) (f₂ : Fits c.square.box P C₂ B) (n : 0 ≤ d) (van : c.Vanishes C₂ C₁ v d) : Kills c J.1 B v d := by
  obtain ⟨H, dis, l₁, l₂, l₃⟩ := ((wide_disjoint (C := c.square) c.σ.countable).and <| (wide_gt (mass (0 + A + P))).and <|
    (wide_gt (mass (C₁ ⊔ C₂))).and (wide_gt (mass C₁))).exists
  have m : 0 < 1 - rk (H.K C₁) := pos_of_mul_pos_right (by linarith [rk_K_eq H q₁.profile l₃.le]) H.width_pos.le
  have t := (((tendsto_h1 (isSubbundlePair_bot₂ (Bdl.inf (H.bundle_kernel_of_finite cr.2) (H.bundle_kernel_of_finite cr.3)))).comp tendsto_natCast_atTop_atTop).mul_const d).div_const (1 - rk (H.K C₁))
  rw [zero_mul, zero_div] at t
  refine .of_le b.profile t ?_
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually_ge_atTop (∫ v, J.1 v)] with k p wide
  obtain ⟨f, rfl, dis'⟩ := Rules.exists_frame c p H.countable
  have e a : excessAtDepth (c.σ.van f.k J.1) (c.K f.k B) v a = f.factor.width * excessAtDepth (f.factor.van J) (f.factor.K B) v a :=
    (mul_div_cancel₀ _ f.pos.ne').symm.trans (congrArg _ (excAt_const f (c.σ.vanLaws.const _ J.1) (c.σ.vanLaws.on ..) b v a).symm)
  replace dis : Disjoint H.sites f.factor.sites := disjoint_union_right.2 ⟨dis.symm, dis'.symm⟩
  rw [le_div_iff₀ m]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (excess_vanishing_le cr hid J bound l₁ f dis wide) n)
  simp only [excessUpToDepth, e]
  generalize f.factor = F at dis ⊢
  have tri {P C} (p : c.square.Fin P) (q : c.square.Fin C) (f : Fits c.square.box P C B) : F.Γ (H.K P) ≤ H.K C ⊔ F.K B := by
    simpa using Factor.triangle dis p.1 q.profile b.profile f .zero .zero
  have z : excessUpToDepth (F.Γ (H.K A) ⊔ F.Γ (H.K P)) (H.K C₁ ⊔ F.K B) v d ≤ 0 := by
    grw [(Clean.of_sheaf (F.neutral_Γ _).1 (F.neutral_Γ _).1 (sheaf_sup (F.neutral_Γ _) (F.neutral_Γ _))).excTo_sup, excTo_of_le (tri cr.2 q₁ f₁),
      tri cr.3 q₂ f₂, (Clean.of_sheaf (H.bundle_kernel_of_finite q₂) (F.bundle_kernel_of_finite b) (sheaf_sup_indep H.indep (H.bundle_kernel_of_finite q₂) (F.bundle_kernel_of_finite b))).excTo_sup,
      excTo_of_le (le_sup_right (b := F.K B)), ← le_sup_left (a := H.K C₁), (vanishes_iff H q₁.profile q₂.profile l₂.le).1 van]; simp
  have le := excessUpToDepth_le (F.van J) (H.K C₁ ⊔ F.K B) (F.Γ (H.K A) ⊔ F.Γ (H.K P)) (H.K C₁ ⊔ F.K B) v n
  grw [z, excess_self₃] at le
  simp only [excessUpToDepth, excAt_sup_indep (F.neutral_van J).1 (F.bundle_kernel_of_finite b) (H.bundle_kernel_of_finite q₁) (On.indep (H.on_K _) (F.on_van J) dis) (On.indep (H.on_K _) (F.on_K _) dis),
    integral_const_mul] at le ⊢
  linarith [mul_le_mul_of_nonneg_left le F.width_pos.le]

theorem kills_band_of_short (l : Z.HasLength (c.stab v) r) (n : 0 ≤ h) {δ : ℝ} (q : 0 < δ) (k : ∀ a ≥ ξ, ∀ b ≤ a + δ, Kills c J (intervalSlab Z h a b) v d)
    (le : b ≤ ξ + r) : Kills c J (intervalSlab Z h ξ b) v d := by
  obtain ⟨i, lt⟩ := exists_lt_nsmul q (b - ξ)
  induction i generalizing b with
  | zero => exact k _ le_rfl _ (by simp at lt; linarith)
  | succ i ih =>
    refine (le_total ..).elim (k _ le_rfl _) fun _ => .of_le (isProfile_band n) tendsto_const_nhds ?_
    filter_upwards [(ih (b := b - δ) (by linarith) (by rw [succ_nsmul] at lt; linarith)).eventually, (k (b - δ) (by linarith) b (by simp)).eventually,
      K_band_eq_inf_of_adjacent (a := ξ) (s := b - δ) (b := b) n (by linarith) (by linarith) fun u m _ => l.short u m (by linarith)] with k h₁ h₂ h
    grw [h.2, h.1.excTo_inf, h₁, h₂, add_zero]

theorem Over.kills [Arith c] (o : Over c p v) (pt : 0 < t) (n : 0 ≤ h) (l : h ≤ x) (lt : x + h / Real.exp t < r) (le : b ≤ ξ + Real.log p) :
    Kills c (fun v => (c.κ v).real (level Z t) * r) (intervalSlab Z h ξ b) v ((x - h) * Real.exp ξ * (c.κ v).real (level Z t)) := by
  have nx := n.trans l; have nr : 0 < r := lt.trans_le' (by positivity); have := sub_nonneg.2 l
  have nd : 0 ≤ (x - h) * Real.exp ξ * (c.κ v).real (level Z t) := by positivity
  obtain ⟨g, w, lim⟩ := exists_outer (isCompact_level (Z := Z) (-t)) (by simpa using pt.ne')
  have q i := (w i).1.smul (t := Real.exp t * r) (by positivity)
  have key i : Kills c (fun v => ∫ z, ((Real.exp t * r) • g i) z ∂c.κ v) (intervalSlab Z h ξ b) v ((x - h) * Real.exp ξ * (c.κ v).real (level Z t)) := by
    obtain ⟨A, P, a, k, l₁, l₂, z, hid, bound⟩ := Inside.bound (c := c) (B := fun _ => h) (C := fun _ => x * Real.exp t)
      ⟨(q i).isOpen, ⟨isCompact_level 0, continuous_const, fun _ => n⟩, ⟨isCompact_level (-t), continuous_const, fun _ => by dsimp; positivity⟩,
        fun a (e : _ = _) b m => (binomial c).below n (div_nonneg (by positivity) (Z.exp_pos a).le) (by
          simp [Flow.exp, e, (w i).2 (a * b) (by simpa [e] using m)]; field_simp at lt; linarith)⟩ ((q i).4 · rfl)
    obtain ⟨δ, pδ, h₁, h₂⟩ := ((near_level (t := 0) a.2 (f := fun δ => δ + Real.exp δ * h) (by fun_prop) fun z (e : _ = _) => by
      simpa [Flow.adj, Flow.exp, e] using l₁ z⁻¹).and (near_level k.2 (f := fun δ => δ + (x - h) * Real.exp t + Real.exp (δ + t) * h) (by fun_prop)
        fun z m => by simp; linarith [l₂ z m])).exists_gt
    have n₂ : 0 ≤ δ + (x - h) * Real.exp t := by positivity
    refine kills_band_of_short o.length n pδ (fun s ge b le => ?_) le
    have fits {P : Z → ℝ} {η t} (p : 0 ≤ η) (k : ∀ z, |Z.pos z - -t| ≤ δ → η + Real.exp (δ + t) * h ≤ P z) :
        Fits c.square.box P (intervalSlab Z η (s - t) (s + δ - t)) (intervalSlab Z h s b) := fun y z => by
      simp only [intervalSlab_apply, Z.pos_mul]; split_ifs <;> try simp
      refine (binomial c).box p (mul_nonneg (inv_pos.2 (Z.exp_pos y)).le n) (le_trans ?_ (k y (by grind)))
      rw [Flow.exp, ← Real.exp_neg]; gcongr; grind
    refine kills_of_crossing ⟨.zero, a.1, k.1, z⟩ hid ⟨_, regular_within (q i)⟩ (c.isLocal.mono (bound · _ ·.1)) (square_finite_band c n) (square_finite_band c pδ.le)
      (square_finite_band c n₂) (by rw [mass_intervalSlab (by linarith)]; simp [pδ.ne']) (fits (t := 0) pδ.le (by simpa using h₁)) (fits n₂ h₂) nd
      ((o.crosses (h := (x - h) * Real.exp t * Real.exp ξ) (isOpenProfile_band pδ.le) (isOpenProfile_band n₂) pt.ne' (by positivity) fun θ _ e z p => ?_).of_le
        (by apply le_of_eq; field_simp))
    have := pos_mem_Ioo_of_band_ne_zero p.ne'
    grw [intervalSlab_le pδ.le, intervalSlab_apply, ite_eq_left (by rw [Z.pos_mul, Z.pos_inv]; grind), add_le_add_iff_left, div_le_iff₀ (Z.exp_pos z), Flow.exp]; gcongr; linarith
  intro k m
  have fin := c.crosses_total.radon.level pt.ne'
  have j := regular_real c (measurableSet_level t) fin nr.le
  have e : ∫ v, (c.κ v).real (level Z t) * r = Real.exp t * r * c.κTotal.real (level Z (-t)) := by
    rw [← integral_real c (measurableSet_level _) (c.crosses_total.radon.level (neg_ne_zero.2 pt.ne')), ← integral_const_mul]
    exact integral_congr_ae (c.isLocal.mono fun v h => by dsimp only; rw [← h.real_inv subset_rfl, level_inv]; ring)
  have to0 := (((lim _ c.crosses_total.radon).const_mul (Real.exp t * r)).sub_const (Real.exp t * r * c.κTotal.real (level Z (-t)))).mul_const
    ((x - h) * Real.exp ξ * (c.κ v).real (level Z t))
  rw [sub_self, zero_mul] at to0
  refine le_antisymm (ge_of_tendsto' to0 fun i => ?_) (excessUpToDepth_nonneg ..)
  have j' := regular_within (c := c) (q i)
  refine (excessUpToDepth_le _ _ _ (c.K k (intervalSlab Z h ξ b)) v nd).trans ((congrArg (· + _) (key i k m)).trans_le ?_)
  grw [excess_self₃, zero_add, add_zero, c.σ.vanLaws.exc_le j j', ← e, ← integral_const_mul]
  refine mul_le_mul_of_nonneg_right (le_of_eq ((integral_congr_ae ?_).trans ((integral_sub j'.integrable j.integrable).trans
    (congrArg (· - _) (integral_total (c.crosses_total.radon.integrable (q i))).2.2.symm)))) nd
  filter_upwards [c.isLocal] with v h
  refine max_eq_left (sub_nonneg.2 (le_trans ?_ (setIntegral_le_integral (s := level Z (-t)) (h.radon.integrable (q i)) (.of_forall (q i).3))))
  rw [setIntegral_congr_fun (g := fun _ => Real.exp t * r) (measurableSet_level _) fun z m => by simp [(w i).2 z m], ← h.real_inv subset_rfl, level_inv]
  simp [mul_assoc]

end GaussianFoundations.Crossings
