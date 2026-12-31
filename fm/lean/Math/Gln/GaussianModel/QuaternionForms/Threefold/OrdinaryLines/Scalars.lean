import Gln.GaussianModel.QuaternionForms.Walls.Main
import Gln.GaussianModel.QuaternionForms.Zeros.Series.Theorems

noncomputable section
namespace QuaternionForms.Threefold
open GaussianFoundations.Laurent Walls Variety Set Function Filter Topology MeasureTheory Products
open scoped ENNReal NNReal

variable {B R R' ι : Type} [NRing B] [NRing R] [NRing R'] [Fintype ι] (Z : Variety B R ι) {y : Pt B} [y.IsAnchored]

theorem zeros_empty (W : Variety B R Empty) (ψ) : W.zeros y ψ = ((y.hom.comp (Series.constantCoeffHom Empty B)).toAct.comp W.act).measure := by
  rw [zeros_eq_common (n := nofun) (n' := nofun) (a := nofun) nofun nofun nofun]
  refine Resultant.common_eq ⟨inferInstance, (Act.ae_mem_support _).mono fun x m =>
    (Act.comap_of_support (z := W.act) (y := y.hom) m fun c p => by simp [W.act_alg p]).trans (by simp), fun g b _ _ _ p => ?_⟩
  have e (f : MvPowerSeries Empty (𝒪 y.Field)) : f = .C f.constantCoeff := by ext1 d; simp [Subsingleton.elim d 0]
  rw [← Act.len_apply (by apart), Variety.length, iSup_insert, iSup_range, iSup_of_empty, sup_bot_eq, ← Len_top_img,
    Len.along_eq_pull le_top fun f _ => ⟨f.constantCoeff, by simp [← e]⟩]
  congr 1; ext c
  rw [RIdeal.mem_pull, mem_img, mem_img, e (y.hom.series _)]
  exact ⟨fun h => by simpa using map_dvd (MvPowerSeries.C (σ := Empty)) h, fun h => by simpa using map_dvd MvPowerSeries.constantCoeff h⟩

theorem exists_sheets (W : Variety R R' Empty) : ∃ (P : Variety B R' ι) (π : Z.Hom P),
    Z.IsTower W P (.emptySum _ _) ∧ π.base = .id B ∧ π.line = .refl ι ∧ π.ring = W.alg := by
  have := Z.hasConst_base
  obtain ⟨h, p⟩ := exists_apart_copy W.act Z.act
  have u := tower_base (ρ := Z.act) (τ := h • W.act) (.emptySum _ _) (f := W.alg) (by simp [← Germ.smul_germ])
  have c : Products.Carries (germ Z.act) (germ (tower Z.act (h • W.act) (.emptySum _ _))) (.id B) W.alg (.refl ι) := ⟨1, by rw [one_smul]; exact u⟩
  exact ⟨mkVariety (Z.serves.trans W.serves) _ (by simp [Germ.comap_comp, u]) (leg Z (.id B) W.alg) c.fits fun _ _ => c.legs,
    mkHom c (fun _ => rfl) (fun _ _ _ => param_leg (φ := .id B)) (by simp),
    ⟨fun _ => rfl, fun {j} => j.elim, fun k => (param_leg (φ := .id B)).2 ⟨_, k, rfl⟩, tower_act _ p (k := 1) (one_smul ..).symm⟩, rfl, rfl, rfl⟩

omit [y.IsAnchored] in
theorem exists_continuous {φ : Z.space y → ℝ} {K} (c : Continuous φ) (k : IsCompact K) : ∃ F : Pt R → ℝ, Continuous F ∧ ∀ x ∈ K, F x.1 = φ x := by
  have := isCompact_iff_compactSpace.1 k
  obtain ⟨F, e⟩ := ContinuousMap.exists_extension' (e := fun x : K => x.1.1)
    (Continuous.isClosedEmbedding (by fun_prop) (Subtype.val_injective.comp Subtype.val_injective)) ⟨fun x => φ x, by fun_prop⟩
  exact ⟨F, F.continuous, fun x m => congrFun e ⟨x, m⟩⟩

omit [y.IsAnchored] in
theorem exists_baire {φ : Z.space y → ℝ} (c : Continuous φ) (k : HasCompactSupport φ) : ∃ F : Pt R → ℝ, Baire F ∧ (fun x => F x.1) = φ := by
  choose d p l using exists_deep k
  obtain ⟨F, c, e⟩ := exists_continuous Z c (Z.isCompact_deep y p)
  refine ⟨(⋂ i, Z.depth i ⁻¹' Ici (d i)).indicator F, Measurable.indicator c.baire (.iInter fun i => (Z.continuous_depth i).baire measurableSet_Ici), ?_⟩
  ext x
  by_cases m : ∀ i, d i ≤ Z.depth i x
  · simp [m, e x m]
  · rw [indicator_of_notMem (by simpa using m), image_eq_zero_of_notMem_tsupport fun s => m fun i => l i x s]

def clip (C : ℝ≥0) (h : ℝ≥0∞) : ℝ := (min h (2 * C + 1 : ℝ≥0)).toReal * Real.smoothTransition (2 * C + 1 - (min h (2 * C + 1 : ℝ≥0)).toReal)

theorem truncation_le {C s : ℝ≥0} (l : s ≤ C) (h : ℝ≥0∞) : .ofReal |clip C h - s| + 2 * min h s ≤ h + s := by
  obtain rfl | n := eq_or_ne h ⊤
  · simp
  lift h to ℝ≥0 using n
  rw [clip, ENNReal.ofReal, ← ENNReal.coe_min, ENNReal.coe_toReal]
  norm_cast
  rw [← NNReal.coe_le_coe] at l ⊢
  push_cast [Real.coe_toNNReal _ (abs_nonneg _)]
  have := s.2; have := C.coe_nonneg; have := s.coe_nonneg
  obtain k | k := le_total (h : ℝ) (2 * C)
  · rw [Real.smoothTransition.one_of_one_le] <;> grind
  have p : 0 ≤ min (h : ℝ) (2 * C + 1) := by positivity
  have a := mul_nonneg p (Real.smoothTransition.nonneg (2 * C + 1 - min (h : ℝ) (2 * C + 1)))
  have b := mul_le_of_le_one_right p (Real.smoothTransition.le_one (2 * C + 1 - min (h : ℝ) (2 * C + 1)))
  generalize _ * Real.smoothTransition _ = r at a b
  grind

theorem lintegral_abs_clip_coord_sub_le [HasConst B] [Nontrivial B] {F : SeriesFamily B Empty Unit} {b} (e : F () = .C b) {C s : ℝ≥0} {δ} (l : s ≤ C)
    (k : y.len b = s) (d : s - δ ≤ y.lenTo s b) (ψ) : ∫⁻ x, .ofReal |clip C (F.coord () x) - s| ∂F.variety.zeros y ψ ≤ 2 * .ofReal δ := by
  have p : F.fn () ⫫ (y.hom.comp (Series.constantCoeffHom Empty B)).toAct.comp F.variety.act := .of_fixed (by simp)
  have a := Act.len_apply p
  have c := Act.lenTo_pad_le p s
  have one : F.variety.zeros y ψ univ = 1 := by simp [zeros_empty]
  rw [← zeros_empty _ ψ] at a c
  generalize F.variety.zeros y ψ = μ at *
  have : IsProbabilityMeasure μ := ⟨one⟩
  replace a : ∫⁻ x, F.coord () x ∂μ = s := a.symm.trans (by simpa [e] using k)
  replace c : s ≤ ∫⁻ x, min (F.coord () x) s ∂μ + .ofReal δ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    refine (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.1 (d.trans (le_trans (by simp [e]) c)))).trans (ENNReal.ofReal_add_le.trans ?_)
    rw [ofReal_integral_eq_lintegral_ofReal ((IsBasicPotential.lenTo _ _).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (.of_forall (IsBasicPotential.lenTo _ _).nonneg)]
    gcongr with x
    exact le_min (x.lenTo_le_len ..) (ENNReal.ofReal_le_ofReal (x.lenTo_le s.2 _))
  have m := lintegral_mono (μ := μ) fun x => truncation_le l (F.coord () x)
  have n : ∫⁻ x, min (F.coord () x) s ∂μ ≠ ⊤ := ne_top_of_le_ne_top (a ▸ ENNReal.coe_ne_top) (lintegral_mono fun _ => min_le_left ..)
  rw [lintegral_add_right _ (by fun_prop), lintegral_add_right _ (by fun_prop), lintegral_const_mul _ (by fun_prop), a, lintegral_const, one, mul_one] at m
  exact (ENNReal.add_le_add_iff_right (by finiteness)).1 (m.trans ((add_le_add c c).trans_eq (by ring)))

variable [Nontrivial B] (y) in
theorem exists_near_zeros {u} (h : IsBasicPotential u) {ε : ℝ} (pos : 0 < ε) : ∃ (R' : Type) (_ : NRing R') (P : Variety B R' ι) (π : Z.Hom P) (G : Pt R' → ℝ),
    π.base = .id B ∧ π.line = .refl ι ∧ (∀ x, SmoothAt (P.coords y) (fun x => G x.1) x) ∧ ∀ (n : ι → ℝ≥0) (ψ : ι → _) (φ : Pt R → ℝ≥0∞),
      (∀ i, Z.Proper y i (n i) (ψ i)) → Baire φ → ∫⁻ x, φ (x.comap π.ring) * .ofReal |G x - u (x.comap π.ring)|
        ∂P.zeros y (fun i x => ψ i (x.comap π.ring)) ≤ (∫⁻ x, φ x ∂Z.zeros y ψ) * .ofReal (3 * ε) := by
  have := Z.hasConst
  have := (alg_injective Z).nontrivial
  obtain ⟨a, C, w, near⟩ := (h.isContinuousPotential₂ (K := Z.space y)).exists_len (‹y.IsAnchored›.out.preimage Z.alg) (fun _ m => m.1) pos
  obtain ⟨M, large, one⟩ := ((((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop pos).eventually_ge_atTop (max C 0)).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨b, pow⟩ : ∃ b, IsPow a M b := ⟨_, isPow_tensorPower (Classical.arbitrary _) M a⟩
  obtain ⟨F, e⟩ : ∃ F : SeriesFamily R Empty Unit, F () = .C b := ⟨⟨fun _ => .C b, by simp⟩, rfl⟩
  obtain ⟨P, π, t, base, l, r⟩ := exists_sheets Z F.variety
  let D : ℝ≥0 := M * C.toNNReal
  refine ⟨_, _, P, π, fun x => clip D (F.coord () x) / M, base, l, fun x => .div_const ?_, fun n ψ φ p k => ?_⟩
  · refine smoothAt_coords (t := fun (_ : Unit) (x : P.space y) => F.coord () x) (Φ := fun t => t () * Real.smoothTransition (2 * D + 1 - t ()))
      (fun _ => (Coord.scalar (F.smul_fn · ())).mem) (by fun_prop) (by fun_prop) fun t => ?_
    obtain k | k := le_total (t ()) (2 * D + 1) <;> simp [k]
  have c : Continuous fun x => clip D (F.coord () x) := by
    have : Continuous fun x => (min (F.coord () x) (2 * D + 1 : ℝ≥0)).toReal :=
      ENNReal.continuousOn_toReal.comp_continuous (by fun_prop) fun _ => (min_lt_of_right_lt ENNReal.coe_lt_top).ne
    exact this.mul (Real.smoothTransition.continuous.comp (continuous_const.sub this))
  have q : Continuous fun x => ENNReal.ofReal |clip D (F.coord () x) / M - u (x.comap π.ring)| :=
    ENNReal.continuous_ofReal.comp ((c.div_const _).sub (h.continuous.comp (Pt.continuous_comap _))).abs
  rw [(t.fubini (m := nofun) p nofun (by simp [r]) (Measurable.fun_mul (k.comp_continuous (Pt.continuous_comap π.ring)) q.baire)).2,
    ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (ae_mem_space.mono fun z m => ?_)
  have : z.IsAnchored := .of_comap m.1
  replace w := (w z m.1).mono le_rfl (le_max_left C 0)
  obtain ⟨s, len⟩ : ∃ s : ℝ≥0, lenTo (max C 0) (z a) = s := ⟨⟨_, lenTo_nonneg ..⟩, rfl⟩
  have len' : z.len a = s := by simpa [len] using len_eq_lenTo (w.rks_eq_one le_rfl)
  have low := (Potential.isPow_pt pow z).le_lenTo (by simp) (le_max_right C 0) (M * s)
  rw [len, min_self] at low
  have main := lintegral_abs_clip_coord_sub_le (y := z) (C := D) (s := M * s) (δ := M * ε) e
    (mul_le_mul' le_rfl (NNReal.coe_le_coe.1 (len ▸ lenTo_le (le_max_right ..) _))) (by simp [z.len_isPow pow, len'])
    (by rw [← Pt.lenTo_hom]; refine le_trans (sub_le_sub_left ((mul_le_mul_of_nonneg_right large (by positivity)).trans_eq ?_) _) low
        rw [comp_apply, mul_assoc, Real.mul_self_sqrt M.cast_nonneg, mul_comm])
  have close : |s - u z| ≤ ε := by
    obtain ⟨p, q⟩ := near z m
    have := h.nonneg z
    rw [len', ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (by positivity)] at p q
    grind
  calc _ ≤ ∫⁻ x, φ z * (.ofReal |clip D (F.coord () x) - (M * s : ℝ≥0)| * .ofReal (M : ℝ)⁻¹ + .ofReal ε) ∂_ := by
        refine lintegral_mono_ae (ae_mem_space.mono fun x k => ?_)
        rw [r, show x.comap _ = z from k.1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) pos.le]
        gcongr
        refine (abs_sub_le _ (s : ℝ) _).trans (add_le_add (le_of_eq ?_) close)
        rw [← abs_of_nonneg (a := (M : ℝ)⁻¹) (by positivity), ← abs_mul]; congr 1; push_cast; field_simp
    _ ≤ φ z * (2 * .ofReal (M * ε) * .ofReal (M : ℝ)⁻¹ + .ofReal ε) := by
        rw [lintegral_const_mul _ (by unfold clip; fun_prop), lintegral_add_right _ (by fun_prop), lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        gcongr
        exacts [main _, by simp [zeros_empty]]
    _ = _ := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by simp), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) pos.le]
        congr 2; field_simp; ring

variable [Nontrivial B] (y) in
theorem exists_near_inter {u : Pt R → ℝ} (b : IsBasicPotential u) {ε : ℝ} (pos : 0 < ε) : ∃ (R' : Type) (_ : NRing R') (P : Variety B R' ι) (π : Z.Hom P)
    (e : y.comap π.base = y) (G : P.space y → ℝ), π.base = .id B ∧ Surjective π.line ∧ (∀ x, SmoothAt (P.coords y) G x) ∧
    ∀ ⦃K φ d⦄ (h : Multiset (Z.space y → ℝ)), IsCompact K → Continuous φ → 0 ≤ φ → (∀ x ∈ tsupport φ, K ∈ boxes (Z.coords y) x) →
      (∀ f ∈ h, AffineOn (Z.coords y) f K) → Continuous d → (∀ x, d x ∈ Icc 0 |G x - u (π.map e x)|) →
        P.inter y (φ ∘ π.map e * d) ((h.map .sq).map (.comap (π.map e))) ≤ Z.inter y φ (h.map .sq) * (3 * ε) := by
  obtain ⟨_, _, P, π, G, base, l, s, near⟩ := exists_near_zeros Z y b pos
  have e := Hom.comap_eq base y
  have onto : Surjective π.line := l ▸ surjective_id
  refine ⟨_, _, P, π, e, _, base, onto, s, fun K φ d h k c p box a cd le => ?_⟩
  by_cases! n : h.card ≠ Fintype.card ι
  · rw [(Z.isInter y).card (by simpa), (P.isInter y).card (by simpa), zero_mul]
  obtain ⟨f, rfl⟩ := Product.exists_family n
  replace a i := a (f i) (by simp)
  have t : IsTest φ := .of_continuous c (k.of_isClosed_subset (isClosed_tsupport _) fun x m => mem_of_mem_boxes (box x m))
  have t' := (t.comp (π.isProperMap e onto)).mul_continuousOn cd.continuousOn
  have sub {x} (m : x ∈ tsupport (φ ∘ π.map e * d)) := tsupport_comp_subset_preimage φ (π.continuous_map e) (tsupport_mul_subset_left m)
  have A i x (m : x ∈ tsupport φ) : AffineAt (Z.coords y) (f i) x := ⟨K, box x m, a i⟩
  have S x m i : SmoothAt (Z.coords y) (-(f i * f i)) x := ((A i x m).smoothAt.mul (A i x m).smoothAt).neg
  have ex (n : ℕ) i : ∃ ψ, Z.IsForm y K (1 / (n + 1)) i (-(f i * f i)) ψ := by
    obtain ⟨p, a, b⟩ := concOn_comp (t := fun _ : Unit => f i) k (fun _ => a i) isOpen_univ
      ((even_two.convexOn_pow (𝕜 := ℝ)).comp_linearMap (.proj ())).neg (by simp) (1 / (n + 1)) (by positivity)
    exact Concave.exists_isForm k a (by simpa [sq] using b) i
  choose ψ form using ex
  have key := le_of_tendsto_of_tendsto' ((P.isInter y).zeros (f := fun i => (-(f i * f i)) ∘ π.map e) (ψ := fun n i x => ψ n i (x.comap π.ring))
    ((c.comp (π.continuous_map e)).mul cd) t'.compact
    (fun x m => ⟨(π.pulls e).tendsto x (box _ (sub m)), fun i => (π.pulls e).smoothAt (S _ (sub m) i)⟩) tendsto_one_div_add_atTop_nhds_zero_nat
    fun n i => by simpa only [l, Embedding.refl_apply] using Product.isForm_comap π e (form n i))
    (((Z.isInter y).zeros c t.compact (fun x m => ⟨box x m, S x m⟩) tendsto_one_div_add_atTop_nhds_zero_nat form).mul_const (3 * ε)) fun n => ?_
  · have e₁ := Concave.hess_squares (Z.isInter y).1 A Finset.univ.val (tests_zero_iff_isTest.2 t)
    have e₂ := Concave.hess_squares (P.isInter y).1 (fun i x m => (π.pulls e).affineAt (A i _ (sub m))) Finset.univ.val (tests_zero_iff_isTest.2 t')
    simp only [add_zero, ← Pi.neg_comp, neg_neg] at e₁ e₂ key
    rw [e₁, mul_assoc] at key
    simp only [Multiset.map_map]
    exact le_of_mul_le_mul_left (e₂.ge.trans key) (by positivity)
  choose m proper using fun i => Product.proper (form n i).minimum
  obtain ⟨F, b, rfl⟩ := exists_baire Z c t.compact
  rw [integral_eq_lintegral_of_nonneg_ae (f := _ ∘ π.map e * d) (.of_forall fun x => mul_nonneg (p _) (le x).1) t'.measurable.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (integral_nonneg p) (by positivity)) ?_
  rw [ENNReal.ofReal_mul (integral_nonneg p), ofReal_integral_eq_lintegral_ofReal (c.integrable_of_hasCompactSupport t.compact) (.of_forall p),
    Concave.lintegral_zerosOn fun x => .ofReal (F x)]
  refine le_trans ?_ (near m _ _ proper (Measurable.ennreal_ofReal b))
  rw [← Concave.lintegral_zerosOn]
  exact lintegral_mono fun x => (ENNReal.ofReal_mul (p _)).trans_le (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (le x).2))

end QuaternionForms.Threefold
