import Gln.Results.Clauses.EllipticCurves.SatoTate.FrobeniusClasses
import Gln.Reciprocity.FontaineMazur.EllipticCurves.SatoTate.Main

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Filter Polynomial Matrix FontaineMazurTheory.SatoTate FontaineMazurTheory.Elliptic

namespace MainClauses.ArithmeticGeometry.Law

variable {K : Type} [Field K] [NumberField K]

theorem halves (W : WeierstrassCurve K) (a b : ℝ) :
    {v | normalisedTrace W v ∈ Set.Icc (a / 2) (b / 2)} = {v | traceAt W v / √(Ideal.absNorm v.asIdeal) ∈ Set.Icc a b} := by
  ext v
  rw [Set.mem_setOf_eq, Set.mem_setOf_eq, normalisedTrace, mul_comm, ← div_div, Set.mem_Icc, Set.mem_Icc, div_le_div_iff_of_pos_right two_pos, div_le_div_iff_of_pos_right two_pos]

theorem generic (W : WeierstrassCurve K) [W.IsElliptic] (meas : St_measure) (no : ∀ (e : K →+* ℂ) α, ¬HasComplexMultiplier (W.map e) α) :
    HasDensity {v | normalisedTrace W v ∈ Set.Icc (1 / 2) 1} (semicircle.real (Set.Icc (1 / 2) 1)) := by
  obtain ⟨ℓ, prime, large, image⟩ := exists_containsSpecialLinear W no
  have : Fact ℓ.Prime := ⟨prime⟩
  obtain ⟨ρ, h⟩ := exists_isTateRep ℓ W
  obtain ⟨S, hS⟩ := exists_bad ℓ W
  have := FontaineMazurTheory.semicircleLawInRankTwo K ℓ 1 (cohomology ρ) (fun v => traceAt W v / √(Ideal.absNorm v.asIdeal))
    ⟨ℚ, inferInstance, inferInstance, algebraMap ℚ _, algebraMap ℚ _, S, polynomial W, h.continuous_cohomology, fun v m => h.polynomials _ ((hS v).1 m),
      fun v _ => isIntegral_polynomial W v, fun v m => ((hS v).1 m).1.pure, fun v m => by
        rw [map_good _ ((hS v).1 m).1, pow_one, pow_one, div_mul_cancel₀ _ (sqrt_pos v).ne', Complex.ofReal_intCast]⟩
    (fun H _ ⟨v, ne, hv⟩ => ne (h.eq_zero_of_finiteIndex image large H hv)) 1 2 (by norm_num) (by norm_num) le_rfl
  rw [← (meas.2.2.2.2.1 1 2 (by norm_num) (by norm_num) le_rfl).1, ← halves, div_self two_ne_zero] at this
  exact this

theorem curves_of (meas : St_measure) (group : St_group) (density : St_density) (inert : St_inert) (level : St_level) (limit : St_limit) (special : St_special)
    (pure : FontaineMazurTheory.SatoTateForPureRepresentations) (three : ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic],
      Weakly (normalisedTrace W) semicircle ∨ Weakly (normalisedTrace W) arcsineMeasure ∨ Weakly (normalisedTrace W) mixed) : Curves := by
  intro K _ _ W _
  have ⟨_, ⟨p1, p2, p3⟩, _, ⟨n1, n2, half, n3⟩, _, _, _, _, d2, d3⟩ := meas
  have : NullSingletonClass semicircle := n1
  have : NullSingletonClass arcsineMeasure := n2
  have side {μ : Measure ℝ} [IsProbabilityMeasure μ] (w : Weakly (normalisedTrace W) μ) (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ →+* ℂ) (ρ) (h : IsTateRep W ρ)
      (G) (max : IsMaximalCompact (algebraicGroup ι (cohomology ρ)) G) :
      ((μ = semicircle → ∃ g, ∀ k, k ∈ G ↔ g * k * g⁻¹ ∈ SU2) ∧ (μ = arcsineMeasure → ∃ g, ∀ k, k ∈ G ↔ g * k * g⁻¹ ∈ U1) ∧ (μ = mixed → ∃ g, ∀ k, k ∈ G ↔ g * k * g⁻¹ ∈ NormaliserU1)) ∧
      ∀ [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν], ν.map (fun k => k.val.val.trace.re / 2) = μ := by
    obtain ⟨x, cl, equi⟩ := (law pure h ι).equidistributed G max
    obtain ⟨det, map⟩ := haar max.prop.2 equi (((eventually_isGood W).and (eventually_natCast_notMem K ℓ)).mono fun v good =>
      (classes h cl good).imp_left fun e => by simpa using congrArg Complex.re e) w.1
    refine ⟨?_, map⟩
    let _ := borel G
    have : BorelSpace G := ⟨rfl⟩
    obtain ⟨ν, _, _, -⟩ := equi
    exact group meas G max.prop.2 det ν μ (map ν)
  have build {μ : Measure ℝ} [IsProbabilityMeasure μ] {H} (w : Weakly (normalisedTrace W) μ)
      (atoms : ∀ t, μ {t} = 0 ∨ ∃ S, HasDensity S (μ.real {t}) ∧ ∀ᶠ v in cofinite, v ∈ S → normalisedTrace W v = t)
      (pick : ∀ p : Set (GL (Fin 2) ℂ) → Prop, (μ = semicircle → p SU2) ∧ (μ = arcsineMeasure → p U1) ∧ (μ = mixed → p NormaliserU1) → p H) : HasLaw W H μ :=
    ⟨⟨inferInstance, range_trace, w.1, fun a b => (density K _ μ w.1).2 a b fun t _ => atoms t, w.2⟩, fun ℓ _ => ⟨Etale.nonempty_embedding ℓ, exists_isTateRep ℓ W,
      fun ι ρ h => ⟨law pure h ι, fun G max => (side w ℓ ι ρ h G max).imp (pick fun H => ∃ g, ∀ k, k ∈ G ↔ g * k * g⁻¹ ∈ H)
        fun m => ⟨fun _ cl _ good away => (classes h cl ⟨good, away⟩).1, m⟩⟩⟩⟩
  refine ⟨fun no => ?_, fun e α cm => ?_⟩
  · rcases three K W with w | w | w
    · exact build w (fun t => .inl (measure_singleton t)) fun _ h => h.1 rfl
    · exact (d2 (tendsto_nhds_unique (generic W meas no) ((density K _ _ w.1).2 _ _ fun t _ => .inl (measure_singleton t)))).elim
    · exact (d3 (tendsto_nhds_unique (generic W meas no) ((density K _ _ w.1).2 _ _ fun t h => .inl (n3 t (by rcases h with rfl | rfl <;> norm_num))))).elim
  obtain ⟨D, s, D0, sq, iff, mult⟩ : ∃ (D : ℤ) (s : AlgebraicClosure K), D ≠ 0 ∧ s ^ 2 = D ∧ (α ∈ Set.range e ↔ s ∈ Set.range (algebraMap K _)) ∧ Multiplies W D s := by
    by_cases zero : W.c₄ = 0 ∨ W.c₆ = 0
    · exact special.2 K W e α cm zero
    · obtain ⟨X, s, t, d, sq, iff, signs⟩ := level K W e α cm (fun m => zero (.inl m)) fun m => zero (.inr m)
      exact ⟨-X.det, s, neg_ne_zero.2 d, by rw [sq, Int.cast_neg], iff, limit K W X s t signs⟩
  obtain ⟨ρ, h⟩ := exists_isTateRep 2 W
  obtain ⟨Y, t, d, comm⟩ := mult 2 ρ h
  replace d : Y.det ≠ 0 := d ▸ neg_ne_zero.2 (Int.cast_ne_zero.2 D0)
  refine ⟨fun mem => ?_, fun out => ?_⟩
  · obtain ⟨y, rfl⟩ := iff.1 mem
    obtain ⟨ι⟩ := Etale.nonempty_embedding 2
    obtain ⟨G, max⟩ := (law pure h ι).exists_group
    have no (g : GL (Fin 2) ℂ) (hg : ∀ k, g * k * g⁻¹ ∈ NormaliserU1 → k ∈ G) : False := by
      obtain ⟨a, ha, b, hb, ne⟩ := not_commutative
      have m (c) (hc : c ∈ NormaliserU1) := max.prop.1 (hg (g⁻¹ * c * g) (by simpa [mul_assoc] using hc))
      have := commutative t d (fun g => (comm g).1 (g.commutes y)) ι _ (m a ha) _ (m b hb)
      refine ne ?_
      calc a * b = g * (g⁻¹ * a * g * (g⁻¹ * b * g)) * g⁻¹ := by group
        _ = b * a := by rw [this]; group
    rcases three K W with w | w | w
    · exact ((side w 2 ι ρ h G max).1.1 rfl).elim fun g hg => (no g fun k m => (hg k).2 m.1).elim
    · exact build w (fun t => .inl (measure_singleton t)) fun _ h => h.2.1 rfl
    · exact ((side w 2 ι ρ h G max).1.2.2 rfl).elim fun g hg => (no g fun k => (hg k).2).elim
  · obtain ⟨S, dens, fr⟩ := inert K D s sq (mt iff.2 out)
    have zero : ∀ᶠ v in cofinite, v ∈ S → normalisedTrace W v = 0 := by
      filter_upwards [fr, (eventually_isGood W).and (eventually_natCast_notMem K 2)] with v fr good m
      obtain ⟨φ, fr, a⟩ := fr m
      exact supersingular h good fr d ((comm _).2 (φ.symm_apply_eq.2 (by rw [map_neg, a, neg_neg])))
    have no {μ : Measure ℝ} [IsProbabilityMeasure μ] (w : Weakly (normalisedTrace W) μ) (z : μ {0} = 0) : False := by
      have := (density K _ μ w.1).1 0 S _ dens zero
      rw [measureReal_def, z] at this
      norm_num at this
    rcases three K W with w | w | w
    · exact (no w (measure_singleton 0)).elim
    · exact (no w (measure_singleton 0)).elim
    · exact build w (fun t => (ne_or_eq t 0).imp (n3 t) fun e => ⟨S, by rwa [e, half], by rwa [e]⟩) fun _ h => h.2.2 rfl

theorem hecke_of (meas : St_measure) (h : Curves) : FontaineMazurTheory.SatoTateWithComplexMultiplication := by
  intro K _ _ W ne e α cm a b l le r
  have := isElliptic_of_ne_zero ne
  have ⟨_, m, m'⟩ := meas.2.2.2.2.1 a b l le r
  refine ((h K _).2 e α cm).imp (fun h mem => HasDensity.deviation ne ?_) fun h out => HasDensity.deviation ne ?_
  · rw [← halves, ← m]
    exact (h mem).follows.density _ _
  · rw [← halves, ← m']
    exact (h out).follows.density _ _

theorem examples_of (meas : St_measure) (special : St_special) (h : Curves) (first : (⟨0, 0, 0, 1, 1⟩ : WeierstrassCurve ℚ).IsElliptic ∧
    Weakly (normalisedTrace (⟨0, 0, 0, 1, 1⟩ : WeierstrassCurve ℚ)) semicircle) : Examples := by
  refine ⟨⟨first.1, fun e α cm => ?_⟩, fun K _ _ => ⟨⟨by
    norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]⟩, fun e => by
      simp only [WeierstrassCurve.map, map_zero, map_one]
      exact special.1⟩⟩
  have := first.1
  have c : Continuous fun t : ℝ => (Chebyshev.U ℂ (4 : ℕ)).eval (t : ℂ) := (Polynomial.continuous _).comp Complex.continuous_ofReal
  have ⟨m, m', m''⟩ := meas.2.2.2.2.2.1 4
  by_cases mem : α ∈ Set.range e
  · have := tendsto_nhds_unique (first.2.1 _ c) ((((h ℚ _).2 e α cm).1 mem).follows.mean _ c)
    rw [m, m'] at this
    norm_num at this
  · have := tendsto_nhds_unique (first.2.1 _ c) ((((h ℚ _).2 e α cm).2 mem).follows.mean _ c)
    rw [m, m''] at this
    norm_num at this

end MainClauses.ArithmeticGeometry.Law
