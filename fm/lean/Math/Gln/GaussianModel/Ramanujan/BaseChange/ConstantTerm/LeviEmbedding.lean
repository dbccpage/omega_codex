import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.WeightedNorms

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Constant
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal Pointwise
variable {n a b : ℕ} {E : Type} [Field E] [NumberField E]

theorem lintegral_embedded {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [SFinite ν] {ι : Ω → GA n E} (mι : Measurable ι) {V D} (mV : MeasurableSet V)
    (mD : MeasurableSet D) {C} (le : ∀ y, ν {p | (ι p)⁻¹ * y ∈ V} ≤ C) (inj : ∀ γ, ∀ p ∈ D, ∀ q ∈ D, global γ * ι p = ι q → γ = 1)
    (move : ∀ γ, ∀ p ∈ D, ∀ q ∈ D, ∀ g ∈ V / V, global γ * ι p = ι q * g → ∃ T, MeasurePreserving T ν ν ∧ ∀ p, ι (T p) = global γ * ι p)
    {f : GA n E → ℝ≥0∞} (m : Measurable f) (left : ∀ γ g, f (global γ * g) = f g) :
    ∫⁻ g in V, ∫⁻ p in D, f (ι p * g) ∂ν ∂.haar ≤ C * ∫⁻ g, f g ∂vol n E := by
  let S := {q : GA n E × Ω | (ι q.2)⁻¹ * q.1 ∈ V}
  have mS : MeasurableSet S := mV.preimage (by fun_prop)
  let w (y) := ν.restrict D (Prod.mk y ⁻¹' S)
  have mw : Measurable w := measurable_measure_prodMk_left mS
  have key (y) : ∑' γ, w (global γ * y) ≤ C := by
    by_cases! z : ∀ γ, w (global γ * y) = 0
    · simp [z]
    obtain ⟨δ, z⟩ := z
    rw [← (Equiv.mulRight δ).tsum_eq]
    simp only [Equiv.coe_mulRight, map_mul, mul_assoc]
    generalize global δ * y = y at z
    rw [← tsum_subtype_support]
    have ex {y} (z : w y ≠ 0) := nonempty_of_measure_ne_zero ((Measure.restrict_apply' mD).symm.trans_ne z)
    obtain ⟨p, v, d⟩ := ex z
    choose T t e using fun γ : (fun γ => w (global γ * y)).support => (ex γ.2).elim fun q h => move γ p d q h.2 _ (Set.div_mem_div h.1 v) (by
      simp only [div_eq_mul_inv]; group)
    refine .trans (le_of_eq (tsum_congr fun γ => ?_)) ((tsum_measure_le_measure_univ (μ := ν.restrict {p | (ι p)⁻¹ * y ∈ V})
      (fun γ => ((t γ).measurable mD).nullMeasurableSet) fun γ δ ne => Disjoint.aedisjoint (Set.disjoint_left.2 fun p h h' => ne ?_)).trans (by simpa using le y))
    · simp only [w]
      rw [Measure.restrict_apply' mD, Measure.restrict_apply ((t γ).measurable mD), ← (t γ).measure_preimage ((measurable_prodMk_left mS).inter mD).nullMeasurableSet]
      congr 1; ext; simp [S, e, mul_assoc, and_comm]
    · exact Subtype.ext (mul_inv_eq_one.1 (inj _ _ h' _ h (by simp [e, mul_assoc])))
  calc _ = ∫⁻ p in D, ∫⁻ y, S.indicator (f ·.1) (y, p) ∂.haar ∂ν := by
        rw [lintegral_lintegral_swap (by fun_prop)]
        refine lintegral_congr fun p => ?_
        rw [← lintegral_mul_left_eq_self (μ := .haar) _ (ι p), ← lintegral_indicator mV]
        classical simp [S, Set.indicator_apply]
    _ = ∫⁻ y, f y * w y ∂.haar := by
        rw [← lintegral_lintegral_swap (by exact ((m.comp measurable_fst).indicator mS).aemeasurable)]
        exact lintegral_congr fun y => lintegral_indicator_const (measurable_prodMk_left mS) (f y)
    _ ≤ _ := by
        rw [← Change.lintegral_unfold (by fun_prop), ← lintegral_const_mul _ m]
        simp only [left, ENNReal.tsum_mul_left, mul_comm C]
        gcongr; exact key _

def para (p : Levi a b E × Rad a b E) : GA (a + b) E := levi p.1 * radical p.2

@[fun_prop] theorem measurable_leviAuxMap : Measurable (para (a := a) (b := b) (E := E)) := by unfold para; fun_prop

variable (a b E) in
abbrev haar₂ : Measure (Levi a b E) := .prod .haar .haar

theorem preserving_haar₂ (m : Levi a b E) : MeasurePreserving (m * ·) (haar₂ a b E) (haar₂ a b E) :=
  (measurePreserving_mul_left _ m.1).prod (measurePreserving_mul_left _ m.2)

theorem exists_move (q : Levi a b E × Rad a b E) :
    ∃ T, MeasurePreserving T ((haar₂ a b E).prod volume) ((haar₂ a b E).prod volume) ∧ ∀ p, para (T p) = para q * para p := by
  refine ⟨_, (preserving_haar₂ q.1).skew_product (g := fun m x => m⁻¹ • q.2 + x) ((continuous_fst.inv.smul continuous_const).add continuous_snd).measurable
    (.of_forall fun _ => map_add_left_eq_self ..), fun p => ?_⟩
  simp only [para, map_mul, radical_add, mul_assoc]
  rw [← mul_assoc (levi p.1), levi_radical, smul_inv_smul, mul_assoc]

theorem measure_preimage_para_lt_top {K} (c : IsCompact K) : (haar₂ a b E).prod volume (para ⁻¹' K) < ⊤ := by
  let l (g : GA (a + b) E) := g.1.submatrix (Fin.castAdd b) (Fin.castAdd b)
  let r (g : GA (a + b) E) := g.1.submatrix (Fin.natAdd a) (Fin.natAdd a)
  have := ((Units.isClosedEmbedding_embedProduct.prodMap Units.isClosedEmbedding_embedProduct).prodMap .id).isCompact_preimage (c.image
    (f := fun g => (((l g, .op (l g⁻¹)), r g, .op (r g⁻¹)), flat (l g⁻¹ * g.1.submatrix (Fin.castAdd b) (Fin.natAdd a)))) (by fun_prop))
  refine this.measure_lt_top.trans_le' (measure_mono fun p m => ⟨_, m, ?_⟩)
  have k (A B C D) : (blocks A B C D : Matrix (Fin (a + b)) _ (Adele E)).submatrix (Fin.castAdd b) (Fin.castAdd b) = A ∧
      (blocks A B C D).submatrix (Fin.castAdd b) (Fin.natAdd a) = B ∧ (blocks A B C D).submatrix (Fin.natAdd a) (Fin.natAdd a) = D := by simp [← Matrix.ext_iff]
  simp only [l, r, para, _root_.mul_inv_rev, ← radical_neg, ← map_inv]
  simp [k, -coe_units_inv, -map_inv, ← Matrix.mul_assoc, Prod.map]

def centre₁ (t : Idele E) : Levi a b E := (.scalar _ t, 1)

theorem centre₁_comm (t : Idele E) (m : Levi a b E) : Commute (centre₁ t) m := .prod (GeneralLinearGroup.scalar_commute ..) (.one_left _)

theorem exists_deep_cusp {V : Set (GA (a + b) E)} {K : Set (Levi a b E)} (v : IsCompact V) (k : IsCompact K) : ∃ B, ∀ t, B < inorm t → ∀ m ∈ K, ∀ m' ∈ K, ∀ g ∈ V,
    ∀ γ x x', global γ * para (centre₁ t * m, x) = para (centre₁ t * m', x') * g → ∃ m x, γ = levi m * radical x := by
  let low (g : GA (a + b) E) := g.1.submatrix (Fin.natAdd a) (Fin.castAdd b)
  obtain ⟨B, l⟩ := exists_inorm_le (isCompact_iUnion fun i : Fin b × Fin a => ((k.prod k).prod v).image
    (f := fun q => (q.1.2.2.1 * low q.2 * q.1.1.1⁻¹.1) i.1 i.2) (.matrix_elem (by fun_prop) ..))
  refine ⟨B, fun t lt m h m' h' g hg γ x x' e => ?_⟩
  obtain ⟨⟨A, B, C, D, p⟩, A', B', C', D', q⟩ := exists_blocks γ.1, exists_blocks g.1
  replace e := congr($(e).1)
  rw [Units.val_mul, show (global γ).1 = γ.1.map _ from rfl, p] at e
  simp only [para, Units.val_mul, q, map_blocks, coe_levi, coe_radical, blocks_mul, blocks_inj] at e
  have r : m'.2.1 * low g = t.1 • (C.map (algebraMap E (Adele E)) * m.1.1) := by
    rw [show low g = C' by ext; simp [low, q]]
    simpa [centre₁, ← smul_eq_diagonal_mul] using e.2.2.1.symm
  obtain rfl : C = 0 := Matrix.ext fun i j => by_contra fun ne => lt.not_ge (by
    simpa [inorm_diag] using l (t * GaussianFoundations.Ideles.diag (.mk0 _ ne)) (Set.mem_iUnion.2 ⟨(i, j), ((m, m'), g), ⟨⟨h, h'⟩, hg⟩, by
      simp only [r, Matrix.smul_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]; rfl⟩))
  exact exists_parabolic p

theorem enorm_res (φ : GA (a + b) E → ℂ) (m) : ‖res φ m‖ₑ ^ 2 = .ofReal (-2 * rho m).exp * ‖φ (levi m)‖ₑ ^ 2 := by
  rw [res, enorm_mul, mul_pow, ← enorm_pow, ← ofReal_norm]
  simp [-Complex.ofReal_exp, ← Real.exp_nat_mul]

theorem exists_cusp {V : Set (GA (a + b) E)} (v : IsCompact V) : ∃ C < ⊤, ∀ K : Set (Levi a b E), IsCompact K → ∃ B, ∀ t, B < inorm t →
    ∀ φ : GA (a + b) E → ℂ, Measurable φ → (∀ γ g, φ (global γ * g) = φ g) →
    ∫⁻ g in V, ∫⁻ m in K, ‖res (const fun x => φ (x * g)) (centre₁ t * m)‖ₑ ^ 2 ∂vol₂ a b E ∂.haar ≤ C * ∫⁻ g, ‖φ g‖ₑ ^ 2 ∂vol (a + b) E := by
  have v' : IsCompact (V / V) := div_eq_mul_inv V V ▸ v.mul v.inv
  refine ⟨_, measure_preimage_para_lt_top v', fun K k => (exists_deep_cusp (v'.insert 1) k).imp fun B deep t lt φ mφ left => ?_⟩
  let M := ((centre₁ t)⁻¹ * ·) ⁻¹' (K ∩ region a E ×ˢ region b E)
  have mM : MeasurableSet M := measurable_const_mul _ (k.measurableSet.inter (measurableSet_region.prod measurableSet_region))
  let D := {p : Levi a b E × Rad a b E | p.1 ∈ M ∧ p.1 • p.2 ∈ Set.univ.pi fun _ => domain E}
  have mT : MeasurableSet (Set.univ.pi fun _ : Fin a × Fin b => domain E) := .univ_pi fun _ => measurableSet_domain
  have mD : MeasurableSet D := (measurable_fst mM).inter (continuous_smul.measurable mT)
  have par (γ) (p) (hp : p ∈ D) (q) (hq : q ∈ D) (g) (hg) (e : global γ * para p = para q * g) :=
    deep t lt _ hp.1.1 _ hq.1.1 g hg γ p.2 q.2 (by simpa only [mul_inv_cancel_left])
  refine .trans (lintegral_mono fun g => ?_) (lintegral_embedded (ν := (haar₂ a b E).prod volume) measurable_leviAuxMap v.measurableSet mD (fun y => ?_)
    (fun γ p hp q hq e => ?_) (fun γ p hp q hq g hg e => ?_) (by fun_prop) (by simp [left]))
  · rw [← lintegral_indicator mD, lintegral_prod _ (Measurable.indicator (by fun_prop) mD).aemeasurable, vol₂, vol, vol, Measure.prod_restrict,
      Measure.restrict_restrict k.measurableSet, ← (preserving_haar₂ (centre₁ t)).lintegral_comp_emb (measurableEmbedding_mulLeft _)]
    refine (setLIntegral_mono' (k.measurableSet.inter (measurableSet_region.prod measurableSet_region)) fun m h => ?_).trans (setLIntegral_le_lintegral ..)
    replace h : centre₁ t * m ∈ M := by simpa only [M, Set.mem_preimage, inv_mul_cancel_left]
    generalize centre₁ t * m = m at h
    have mf : Measurable fun x : Rad a b E => φ (radical x * levi m * g) := by fun_prop
    grw [enorm_res, const, enorm_integral_le_lintegral_enorm, ← eLpNorm_one_eq_lintegral_enorm mf.aestronglyMeasurable,
      eLpNorm_le_eLpNorm_of_exponent_le one_le_two, eLpNorm_sq mf, cell_eq, ← lintegral_indicator mT, ← lintegral_levi]
    classical simp only [Set.indicator_apply, D, Set.mem_ofPred_eq, h, true_and, para, levi_radical, le_rfl]
  · obtain z | ⟨q, h⟩ := {p | (para (a := a) (b := b) p)⁻¹ * y ∈ V}.eq_empty_or_nonempty
    · simp [z]
    obtain ⟨T, t, e⟩ := exists_move q
    refine (t.measure_preimage (v.measurableSet.preimage (f := fun p => (para p)⁻¹ * y) (by fun_prop)).nullMeasurableSet).ge.trans ?_
    exact measure_mono fun p m => ⟨_, h, _, m, by simp only [e, div_eq_mul_inv]; group⟩
  · obtain ⟨⟨γ, δ⟩, ξ, rfl⟩ := par γ p hp q hq 1 (.inl rfl) (by rwa [mul_one])
    obtain ⟨u, w⟩ := parabolic_inj (m := (global γ, global δ) * p.1) (x := p.1⁻¹ • rat ξ + p.2) (.trans (by
      rw [map_mul, radical_add, mul_assoc, ← mul_assoc (levi p.1), levi_radical, smul_inv_smul]
      simp only [map_mul, map_levi, global_radical, para, mul_assoc]; rfl) e)
    have hq' := hq.1.2
    simp only [← u, (centre₁_comm t _).inv_left.left_comm (b := (global γ, global δ))] at hq'
    obtain rfl : γ = 1 := (existsUnique_region _).unique hq'.1 (by rw [map_one, one_mul]; exact hp.1.2.1)
    obtain rfl : δ = 1 := (existsUnique_region _).unique hq'.2 (by rw [map_one, one_mul]; exact hp.1.2.2)
    obtain rfl : ξ = 0 := (existsUnique_rat (p.1 • p.2)).unique (by simpa only [← u, ← w, map_one, Prod.mk_one_one, one_mul, smul_add, smul_inv_smul] using hq.2)
      (by simpa only [map_zero, zero_add] using hp.2)
    simp [Prod.mk_one_one]
  · obtain ⟨m, ξ, rfl⟩ := par γ p hp q hq g (.inr hg) e
    rw [map_mul, map_levi, global_radical]; exact exists_move (_, _)

end RamanujanBound.Change.Constant
