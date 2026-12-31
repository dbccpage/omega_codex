import Gln.GaussianModel.RankTwo.Square.NormalClosure.Curve

noncomputable section
namespace RankTwoForms.Square.Closure
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Boxes GaussianFoundations.Curve.Point Lin.Sub Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {O : Θ.Over} (R : Closure O) {ψ φ' φ : Posn → ℝ}

theorem van_eq {J} (r : R.curve.Regular J) (k) : R.big.σ.van k J = R.curve.σ.van k J := by
  obtain ⟨I, d, t, -⟩ := Vanishing.exists_dom R.curve.σ r Set.countable_empty
  exact tendsto_nhds_unique (Vanishing.tendsto_van (σ := R.big.σ)
    (fun n => ⟨R.big.C.sheaves_mono (fun _ => R.big.reg_of_alg (R.alg _)) (d n).1, (d n).2⟩) t k) (Vanishing.tendsto_van d t k)

theorem ratio_le : ∀ᶠ y in R.big.generic, ∀ y', Restricts y y' →
    (∀ v, 0 < y'.unit v → ∀ a, excessAtDepth R.curve.B (y' (R.curve.tr (y'.offset v) R.curve.B)) v (y'.unit v * a) = R.curve.drift R.curve.B R.curve.B a) →
    ∀ v ∈ y.Ω O.part.S, ∀ w ∈ y.Ω O.part.S, 0 < y.unit v → 0 < y'.unit v → 0 < y.unit w → 0 < y'.unit w → y.unit v / y'.unit v ≤ y.unit w / y'.unit w := by
  have alg := R.curve.alg_of_expr R.curve.expr_B
  filter_upwards [R.big.excessAt_eq_drift (R.alg_le alg) (R.alg_le alg)] with y e y' r e' v m w n p p' q q'
  have key {v} (m : v ∈ y.Ω O.part.S) (p : 0 < y.unit v) (p' : 0 < y'.unit v) a :
      R.curve.S.s 1 (y.unit v / y'.unit v * a) = R.curve.S.γ - R.big.drift R.curve.B R.curve.B a := by
    rw [R.curve.s_eq, inv_one, Curve.tr_one, ← e' v p', r.apply, (r.pure (pure_of_unit p) (offset_mem m)).offset_eq, R.tr_curve (offset_mem m) alg,
      ← mul_assoc, mul_div_cancel₀ _ p'.ne']
    simpa using e v p 1 (y.offset v) a
  obtain ⟨t, l, l'⟩ := exists_between R.curve.S.t₁_lt
  have pos := R.curve.S.q_one_pos l l'
  have h := R.curve.S.s_q_le l 1
  rw [← mul_div_cancel₀ (R.curve.S.q t 1) (div_pos p p').ne', key m p p', ← key n q q'] at h
  exact le_of_mul_le_mul_right ((mul_div_cancel₀ _ (div_pos p p').ne').trans_le (R.curve.S.q_le (by positivity) h)) (by positivity)

theorem eventually_graph {p : R.curve.Point → Prop} (h : ∀ᶠ y in R.curve.generic, p y) :
    ∀ᶠ y in R.big.generic, ∃ y', Restricts y y' ∧ p y' ∧ ∀ φ, y.graph (O.pull φ) =ᵐ[volume] y'.graph (φ ∘ posFlow.out) := by
  have alg := R.curve.alg_of_expr R.curve.expr_B
  filter_upwards [R.ratio_le, R.big.normal, R.eventually_Ω (h.and (R.curve.normal.and (R.curve.excessAt_eq_drift alg alg)))]
    with y le n ⟨y', r, same, h, n', e⟩
  replace le := le y' r fun v p a => by simpa using e v p 1 (y'.offset v) a
  have pos := same ▸ n'.ae_unit_pos
  obtain ⟨w, ⟨q, k⟩, q'⟩ := ((n.frequently O.part.isOpen.measurableSet (O.part.isOpen.measure_ne_zero _ ⟨1, one_mem _⟩)).and_eventually pos).exists
  replace k : w ∈ y.Ω O.part.S := ⟨_, k, pure_of_unit q⟩
  replace q' := q' k
  have key φ : y.graph (O.pull φ) =ᵐ[volume] fun v => classDeg * (y.unit w / y'.unit w) * y'.graph (φ ∘ posFlow.out) v := by
    filter_upwards [n.ae_unit_pos, pos] with v p p'
    by_cases m : v ∈ y.Ω O.part.S
    · replace p := p (y.Ω_mono (Set.subset_univ _) m)
      replace p' := p' m
      rw [← (le v m w k p p' q q').antisymm (le w k v m q q' p p')]
      simp [graph, (r.pure (pure_offset m) (offset_mem m)).offset_eq, O.pull_of_mem (offset_mem m), field]
    rw [graph, graph, y'.unit_eq_zero (v := v) (same ▸ m)]
    obtain m | m := not_and_or.1 (mt (Set.ext_iff.1 (y.Ω_eq _) v).2 m)
    · simp [y.unit_eq_zero m]
    · simp [O.pull_of_notMem m]
  obtain ⟨t, l, l'⟩ := exists_between R.curve.S.t₁_lt
  obtain ⟨φ, b, pos⟩ : ∃ φ, Profile φ ∧ 0 < ∫ z, φ (posFlow.out z) :=
    ⟨R.curve.S.bump t ∘ posFlow.of, isProfile_comp_out.1 (R.curve.S.isProfile_bump l), R.curve.S.integral_bump_pos l l'⟩
  have one := integral_congr_ae (key φ).symm
  rw [integral_const_mul, n'.integral_graph b.raw.integrable.1, n.integral_graph (O.integrable_pull b.integrable).1,
    O.integral_pull b.integrable.1, ← posFlow.integral_out φ] at one
  exact ⟨y', r, h, by simpa [(mul_eq_right₀ pos.ne').1 one] using key⟩

theorem K_eq (p : Profile φ) (k) : R.big.K k (O.pull φ) = R.curve.K k (φ ∘ posFlow.out) := by
  obtain ⟨y, f, y', r, f', e⟩ := (R.big.fine.and (R.eventually_graph R.curve.fine)).exists
  have q := O.isProfile_pull p
  rw [← y.emb.eq_iff (f.dom_K q k) (r.dom (f'.dom_K p.raw k)), f.apply_K q, ← r.apply, f'.apply_K p.raw, ← R.van_eq (f'.regular p.raw)]
  exact Vanishing.van_congr _ (e φ) k

variable (O) in
theorem boxIntegral_pull {ℓ} (F : IsEven ℓ) (h : Profile ψ) (p' : Profile φ') (p : Profile φ) :
    boxIntegral ℓ (O.pull ψ) (O.pull φ') (O.pull φ) = boxIntegral ℓ (ψ ∘ posFlow.out) (φ' ∘ posFlow.out) (φ ∘ posFlow.out) := by
  have m := posFlow.measurePreserving_of.comp O.measurePreserving_proj
  replace m := m.prod m
  have i := (F.integrable h.raw p'.raw p.raw).1
  change ∫ x, integrand ℓ _ _ _ x = ∫ x, integrand ℓ _ _ _ x
  rw [Measure.volume_eq_prod posFlow, ← m.map_eq] at i ⊢
  rw [integral_map m.aemeasurable i, Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict, integral_smul_measure, integral_smul_measure,
    ← integral_smul, ← integral_smul, ← integral_indicator (O.part.isOpen.prod O.part.isOpen).measurableSet]
  refine integral_congr_ae (.of_forall fun (σ, θ) => ?_)
  by_cases k : σ ∈ O.part.S ∧ θ ∈ O.part.S
  · have e : posFlow.exp (posFlow.of (O.proj σ)) = O.Z.exp σ := congrArg Real.exp (O.proj_fst k.1)
    rw [Set.indicator_of_mem (by exact k)]
    simp only [integrand, O.pull_of_mem k.1, O.pull_of_mem k.2, O.pull_of_mem (mul_mem k.1 k.2), mul_left_comm _ (classDeg : ℝ)]
    rw [F.smul (Nat.cast_pos.2 classDeg_pos) (h.nonneg _) (mul_nonneg (inv_pos.2 (O.Z.exp_pos _)).le (p'.nonneg _)) (p.nonneg _)]
    simp [-posFlow.exp_of, e, O.proj_mul k.1 k.2]; ring
  have a := (O.isProfile_pull h).nonneg σ
  have b := mul_nonneg (inv_pos.2 (O.Z.exp_pos σ)).le ((O.isProfile_pull p').nonneg θ)
  have c := (O.isProfile_pull p).nonneg (σ * θ)
  rw [Set.indicator_of_notMem (by exact k)]
  refine mul_eq_zero_of_right _ (le_antisymm ((F.le a b c).trans ?_) (F.nonneg a b c))
  by_cases n : θ ∈ O.part.S
  · simp [O.pull_of_notMem (z := σ * θ) fun m => k ⟨(mul_mem_cancel_right n).1 m, n⟩]
  · simp [O.pull_of_notMem n]

theorem boxIntegral_eq (h : Profile ψ) (p' : Profile φ') (p : Profile φ) :
    boxIntegral (GraphBoxes.ℓ R.big) (ψ ∘ posFlow.out) (φ' ∘ posFlow.out) (φ ∘ posFlow.out) =
      boxIntegral (GraphBoxes.ℓ R.curve) (ψ ∘ posFlow.out) (φ' ∘ posFlow.out) (φ ∘ posFlow.out) := by
  obtain ⟨y, f, y', r, f', e⟩ := ((GraphBoxes.Λ_eq (O.isProfile_pull h) (O.isProfile_pull p') (O.isProfile_pull p)).and
    (R.eventually_graph (GraphBoxes.Λ_eq h.raw p'.raw p.raw))).exists
  rw [← boxIntegral_pull O GraphBoxes.isEven h p' p, ← f, ← f']
  simp only [Λ, R.K_eq h, R.K_eq p, r.apply, excMod_congr (e φ')]

theorem box_le {m a b : ℝ} : 0 ≤ m → 0 ≤ a → 0 ≤ b → GraphBoxes.ℓ R.curve m a b ≤ GraphBoxes.ℓ R.big m a b :=
  GaussianFoundations.Integers.Box.le_of_boxIntegral (Z := posFlow) GraphBoxes.isEven.toIsForm GraphBoxes.isEven.toIsForm fun ψ φ' φ h p' p =>
    R.boxIntegral_eq (ψ := ψ ∘ posFlow.of) (φ' := φ' ∘ posFlow.of) (φ := φ ∘ posFlow.of) (isProfile_comp_out.1 h) (isProfile_comp_out.1 p') (isProfile_comp_out.1 p)

def square [HasCopies L] (a : R.big.Arithmetic) (e : GaussianFoundations.Integers.fieldOf R.big.A = O.N.field) : Square Θ where
  curve := R.curve
  code _ := rfl
  O := O
  normal := {
    big := R.big, arithmetic := a, const_eq := rfl, alg_le := R.alg_le, field_eq := e, tr_eq := R.tr_eq, copies := ‹_›
    K_eq k p := (R.K_eq (isProfile_comp_out.1 p) k).symm
    binomial p q := le_antisymm ((R.box_le (add_nonneg p q) p q).trans_eq (have := R.big.hasZeros (Join.weilBound ℚ).zeta; a.zeros.binomial p q))
      (GraphBoxes.nonneg ..) }

end RankTwoForms.Square.Closure
