import Gln.Results.Clauses.AutomorphicForms.NewformSatoTate.ChebotarevDirichlet
import Gln.Results.Clauses.AutomorphicForms.NewformSatoTate.HeckeLaw

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain MeasureTheory Filter Polynomial FontaineMazurTheory.SatoTate FontaineMazurTheory.Elliptic Matrix Set
open GeneralLinearForms.MainStatements₂ (Equidistributed AllFieldsComplements ComplexUnitaryGroup₂ unitaryMatrixEigenvalues CuspidalRep)
open GeneralLinearForms.MainStatements₂.Classical2 (nm roots two Normal Kind Attached hecke)
open GeneralLinearForms.MainStatements₂.Sato2

namespace MainClauses.ArithmeticGeometry.Law.Forms

open Elliptic.Rational (two_spec primes)

theorem density_iff {P : RamanujanSelberg.Pl ℚ → Prop} {c : ℝ} : Density P c ↔ HasDensity {v | P v} c := by
  rw [hasDensity_iff, Density, hasMean_iff]
  rfl

theorem exists_haar_probability_specialUnitary : ∃ ν : Measure (SpecialUnitaryProduct₂ fun _ : Unit => 2), ν.IsHaarMeasure ∧ IsProbabilityMeasure ν := by
  have : IsTopologicalGroup (specialUnitaryGroup (Fin 2) ℂ) := { continuous_inv := continuous_subtype_val.star.subtype_mk _ }
  have cl : IsClosed (specialUnitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := ((isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
    (isClosed_eq (continuous_id.mul continuous_star) continuous_const)).inter (isClosed_eq (f := fun A : Matrix (Fin 2) (Fin 2) ℂ => A.det) (g := fun _ => (1 : ℂ)) continuous_id.matrix_det continuous_const)
  have : CompactSpace (specialUnitaryGroup (Fin 2) ℂ) := isCompact_iff_compactSpace.1 ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset cl fun A m i _ j _ => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary m.1 i j))
  exact Indep.exists_haar _

variable (M : AllFieldsComplements) {κ : Kind} {N : ℕ} {χ : DirichletCharacter ℂ N} {f b e η} (h : Normal κ χ f b e η) (ne : κ.s ≠ 0)
include M h ne

theorem arc (no : ¬IsDihedral b) : Arc (fun (_ : Unit) (v : RamanujanSelberg.Pl ℚ) => ‖b (nm v)‖) 0 2 := by
  have rt {p : ℕ} (hp : p.Prime) : ((√(p : ℝ) : ℝ) : ℂ) ≠ 0 := Elliptic.Rational.rt_ne_zero_of_prime hp
  cases κ with
  | hol w =>
    obtain ⟨⟨g, rfl⟩, mod⟩ := h.form
    have := (M.free.sato.halfPlane.holomorphic N h.pos χ w g (fun p => b p * (√(p : ℝ) : ℂ) ^ w) ⟨fun γ m z => ?_, fun z => h.ne (by simp [z]), fun p hp d z => ?_⟩
      (.inr ⟨fun z => ne (by simp [Kind.s, z]), fun ⟨m, pos, θ, n, ev⟩ => no ⟨m, pos, θ, n, ev.mono fun p a hp => ?_⟩⟩)).1
    · simpa only [fun v => mul_div_cancel_right₀ (b (nm v)) (pow_ne_zero w (rt (prime_placeNorm₂ v)))] using this
    · rw [mod γ m z, ← zpow_natCast]
      simp
    · have := congrFun (h.eigen p hp d) z
      simp only [hecke, Kind.k, add_sub_cancel_right, zpow_natCast, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [div_eq_iff (pow_ne_zero w (rt hp))] at this
      rw [this]
      ring
    · exact mul_right_cancel₀ (pow_ne_zero w (rt hp)) ((mul_assoc _ _ _).trans (a hp))
  | maass t =>
    have F := h.form
    refine (M.free.sato.halfPlane.maass N h.pos χ _ f b ⟨F.smooth, F.laplace, F.modular, F.growth, F.cuspidal, h.ne, fun p hp d z => ?_⟩
      (.inr ⟨fun z => ne (by simpa [Kind.s] using z), no⟩)).1
    have := congrFun (h.eigen p hp d) z
    simp only [hecke, Kind.k, zero_sub, _root_.zpow_neg, zpow_one, Pi.smul_apply, smul_eq_mul] at this
    have sq : ((√(p : ℝ) : ℝ) : ℂ) * (√(p : ℝ) : ℝ) = p := Elliptic.Rational.rt_mul_rt p
    have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    rw [← this, div_inv_eq_mul, div_eq_iff (rt hp), mul_assoc _ _ ((√(p : ℝ) : ℝ) : ℂ), sq]
    field_simp

theorem laws : (¬IsDihedral b → HeckeLaw χ b semicircle ∧ IndependentOfCharacter χ b) ∧ (IsDihedral b → HeckeLaw χ b mixed) := by
  have nf := M.free.classical.newforms
  have : NeZero N := ⟨h.pos.ne'⟩
  obtain ⟨-, ⟨_, -, _⟩, ⟨s₀, -, s₄⟩, ⟨_, -, half, atom⟩, -, -, ⟨four, -⟩, -⟩ := st_measure
  obtain ⟨ρ, att, -⟩ := M.free.classical.correspondence.forth κ N χ f b e η h
  have root : ∀ᶠ v in cofinite, (ρ.roots v).sum = b (nm v) ∧ (ρ.roots v).prod = χ (nm v) ∧ ¬nm v ∣ N := (eventually_not_dvd h.pos).mono fun v no => by
    rw [(att.finite v).1, roots_eq (prime_placeNorm₂ v) no]
    exact ⟨(two_spec _ _).1, (two_spec _ _).2.1, no⟩
  have fin : FiniteDet ρ.roots := ⟨N.totient, Nat.totient_pos.2 h.pos, root.mono fun v m => by
    obtain ⟨u, hu⟩ := (ZMod.isUnit_prime_iff_not_dvd (prime_placeNorm₂ v)).2 m.2.2
    rw [m.2.1, ← hu, ← map_pow, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one, map_one]⟩
  have spread : Spread ρ.roots := ((M.fields ℚ).sato.spread ρ).2 ⟨Rat.castHom ℂ, κ.s, by simp [att.exponents], -κ.s, by simp [att.exponents],
    fun e => ne (by linear_combination e / 2)⟩
  obtain ⟨t, ht, D⟩ := (M.free.sato.rankTwo ℚ).components Unit (fun _ => ρ) fun _ => att.vector.1
  rw [show (fun i => twist ρ.roots (t i)) = fun _ => ρ.roots from funext fun i => by rw [ht i fin, twist_zero]] at D
  obtain ⟨D, law⟩ := D
  have named := (M.free.sato.groups ℚ Unit _ _ D.Γ () ⟨D.compact, D.g, D.roots, D.law⟩ (twist_zero ρ.roots ▸ (M.fields ℚ).sato.square ρ 0)).named
  let T : D.Γ →* Matrix (Fin 2) (Fin 2) ℂ := (Submonoid.subtype _).comp ((Pi.evalMonoidHom _ ()).comp D.Γ.subtype)
  have hT : Continuous T := continuous_subtype_val.comp ((continuous_apply ()).comp continuous_subtype_val)
  have val : ∀ᶠ v in cofinite, (T (D.g v)).trace = b (nm v) ∧ (T (D.g v)).det = χ (nm v) := (root.and D.roots).mono fun v m => by
    rw [trace_eq_sum_roots_charpoly, det_eq_prod_roots_charpoly, show (T (D.g v)).charpoly.roots = _ from m.2 ()]
    exact ⟨m.1.1, m.1.2.1⟩
  let n : ComplexUnitaryGroup₂ 2 := ⟨-1, by simp [mem_unitaryGroup_iff]⟩
  have det : n.val.det = 1 := by simp [n, det_neg]
  have lac {c : ℝ} : Density (fun v => (ρ.roots v).sum = 0) c ↔ HasDensity {v : RamanujanSelberg.Pl ℚ | b (nm v) = 0} c :=
    density_iff.trans ⟨(·.congr (root.mono fun v m => by simp [m.1])), (·.congr (root.mono fun v m => by simp [m.1]))⟩
  refine ⟨fun no => ?_, fun ⟨m, pos, θ, one, tw⟩ => ?_⟩
  · have A (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : HasDensity ((fun v : RamanujanSelberg.Pl ℚ => ‖b (nm v)‖ / 2) ⁻¹' Iic c) ((semicircle.map abs).real (Iic c)) := by
      have := density_iff.1 (arc M h ne no (fun _ => 0) (fun _ => 2 * c) fun _ => ⟨le_rfl, by linarith, by linarith⟩)
      rw [semicircle_abs h0 h1]
      simpa using this.congr (.of_forall fun v => by simp [div_le_iff₀'])
    have := Measure.isProbabilityMeasure_map (μ := semicircle) continuous_abs.aemeasurable
    obtain ⟨y, hy, e⟩ := (named.two rfl).1 (fun l => l (lac (c := 0).2 (by
      have := A 0 le_rfl zero_le_one
      rw [semicircle_abs le_rfl zero_le_one] at this
      simpa using this.congr (.of_forall fun v => by simp [div_le_iff₀'])))) n det
    have mean (F : ℝ → ℂ) (c : Continuous F) : HasNaturalMean (fun v : RamanujanSelberg.Pl ℚ => F (‖b (nm v)‖ / 2)) (∫ t, F t ∂semicircle.map abs) := by
      obtain ⟨ν, _, _⟩ := Indep.exists_haar D.Γ
      have ct : Continuous fun y => ‖(T y).trace‖ / 2 := hT.matrix_trace.norm.div_const 2
      have := Measure.isProbabilityMeasure_map (μ := ν) ct.aemeasurable
      have B (F : ℝ → ℂ) (c : Continuous F) : HasNaturalMean (fun v : RamanujanSelberg.Pl ℚ => F (‖b (nm v)‖ / 2)) (∫ t, F t ∂ν.map fun y => ‖(T y).trace‖ / 2) := by
        rw [integral_map ct.aemeasurable c.aestronglyMeasurable]
        exact (mean_trace_det ν D.law T hT (fun a => F (‖a.1‖ / 2)) (by fun_prop)).congr (val.mono fun v m => by simp only [m.1])
      rw [← eq_of_density (ν := semicircle.map abs) B fun c => ?_]
      · exact B F c
      rcases lt_or_ge c 0 with lt | h0
      · rw [map_measureReal_apply continuous_abs.measurable measurableSet_Iic, eq_empty_of_forall_notMem (s := abs ⁻¹' Iic c) fun t m => (lt.trans_le (abs_nonneg t)).not_ge m,
          eq_empty_of_forall_notMem (s := _ ⁻¹' Iic c) fun v m => (lt.trans_le (by positivity)).not_ge m, hasDensity_iff]
        simpa using HasNaturalMean.const (F := ℚ) 0
      rcases le_total c 1 with h1 | h1
      · exact A c h0 h1
      · rw [map_measureReal_apply continuous_abs.measurable measurableSet_Iic, Measure.real,
          (prob_compl_eq_zero_iff (continuous_abs.measurable measurableSet_Iic)).1 (measure_mono_null (compl_subset_compl.2 fun t m => (abs_le.2 m).trans h1) s₀),
          eq_univ_of_forall (s := _ ⁻¹' Iic c) fun v => le_trans (by linarith [(bound nf h (prime_placeNorm₂ v)).1]) h1, hasDensity_iff,
          indicator_univ, ENNReal.toReal_one, Complex.ofReal_one]
        exact .const 1
    have H := heckeLaw nf h D.law T hT val ⟨⟨y, hy⟩, congrArg Subtype.val e⟩ semicircle_neg s₀ (fun t _ => measure_singleton t) (.inl (measure_singleton 0)) mean
    refine ⟨H, fun s k F hs c => ?_⟩
    obtain ⟨t, Γ, ht, -, haar⟩ := (M.free.sato.rankTwo ℚ).law Unit (fun _ => ρ) fun _ => att.vector.1
    rw [show (fun i => twist ρ.roots (t i)) = fun _ => ρ.roots from funext fun i => by rw [ht i fin, twist_zero]] at haar
    replace haar := (haar (fun _ => ⟨hasMean_iff.2 ?_, spread⟩) Subsingleton.pairwise).2
    · obtain ⟨ν, _, _⟩ := exists_haar_probability_specialUnitary
      obtain ⟨-, S, hS⟩ := eigenvalue_spec nf h hs
      have key (k : ℂ → ℂ) : HasNaturalMean (fun v : RamanujanSelberg.Pl ℚ => k (χ (nm v)) * F (eigenvalue χ b s v).re + -(∫ u, F ((u ()).val.trace / 2).re ∂ν) * k (χ (nm v))) 0 := by
        obtain ⟨R, hR⟩ := exists_polynomial (finite_range χ) k
        refine (hasMean_iff.1 (haar ν (fun a => R.eval (a ()).prod * F (S.eval (a ()).prod * (a ()).sum).re) ?_ (fun _ v => s (χ (nm v)))
          (root.mono fun v m _ => (hs _).trans m.2.1.symm))).congr (root.mono fun v m => ?_)
        · have p : Continuous fun x : Unit → Fin 2 → ℂ => ∏ i, x () i := by fun_prop
          have a : Continuous fun x : Unit → Fin 2 → ℂ => ∑ i, x () i := by fun_prop
          exact (R.continuous.comp p).mul (c.comp (Complex.continuous_re.comp ((S.continuous.comp p).mul a)))
        · have s0 : s (χ (nm v)) ≠ 0 := fun z => chi_ne (prime_placeNorm₂ v) m.2.2 (by rw [← hs (χ _), z, zero_pow two_ne_zero])
          have p (u : SpecialUnitaryProduct₂ fun _ : Unit => 2) : ((u ()).val.charpoly.roots.map (s (χ (nm v)) * ·)).prod = χ (nm v) := by
            rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, IsAlgClosed.card_roots_eq_natDegree, Indep.degree_eq, hs, Multiset.map_id',
              ← det_eq_prod_roots_charpoly, show (u ()).val.det = 1 from (u ()).2.2, mul_one]
          have q (u : SpecialUnitaryProduct₂ fun _ : Unit => 2) : ((u ()).val.charpoly.roots.map (s (χ (nm v)) * ·)).sum = s (χ (nm v)) * (u ()).val.trace := by
            rw [Multiset.sum_map_mul_left (f := fun x => x), Multiset.map_id', ← trace_eq_sum_roots_charpoly]
          have a (x : ℂ) : (2 * s (χ (nm v)))⁻¹ * (s (χ (nm v)) * x) = x / 2 := by field_simp
          simp only [p, m.1, m.2.1, hS, hR _ ⟨_, rfl⟩, q, a, integral_const_mul, eigenvalue,
            div_eq_inv_mul (b _)]
          ring
      have C := tendsto_nhds_unique (key fun _ => 1) (((((H.signed s hs).2.mean F c).const_mul 1).add (.const _)))
      have := (key k).add ((dirichlet M h.pos fun a => k (χ a)).const_mul (∫ u, F ((u ()).val.trace / 2).re ∂ν))
      convert this using 1
      · funext v
        ring
      · linear_combination (-(∑ᶠ u : (ZMod N)ˣ, k (χ u)) / N.totient) * C
    · have := mean (fun t => ((16 * t ^ 4 : ℝ) : ℂ)) (by fun_prop)
      rw [integral_complex_ofReal, integral_map continuous_abs.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)), integral_const_mul] at this
      simp only [Even.pow_abs (show Even 4 by decide), four] at this
      convert this.congr (b := fun v => (‖(ρ.roots v).sum‖ : ℂ) ^ 4) (root.mono fun v m => ?_) using 1
      · norm_num
      · rw [m.1]
        push_cast
        ring
  · classical
    have : NeZero m := ⟨pos.ne'⟩
    obtain ⟨c, hc⟩ : ∃ c : ℝ, HasDensity {v : RamanujanSelberg.Pl ℚ | b (nm v) = 0} c := by
      have cast {P : RamanujanSelberg.Pl ℚ → Prop} {i j : ℕ} (d : Density P (i / j)) : Density P (i / j : ℝ) := by rwa [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
      have := cast (law.density (.X ((), 1)))
      exact ⟨_, lac.1 (by simpa only [ev, MvPolynomial.eval_X, zpow_one, Multiset.map_id'] using this)⟩
    have le : 1 / 2 ≤ c := by
      have z := dirichlet M pos θ
      rw [finsum_eq_sum_of_fintype, show ∑ u : (ZMod m)ˣ, θ u = 0 from sum_hom_units_eq_zero (θ.toMonoidHom.comp (Units.coeHom _)) fun e =>
        one (MulChar.ext fun a => (DFunLike.congr_fun e a).trans (MulChar.one_apply_coe a).symm), zero_div] at z
      have := re_nonneg ((((hasDensity_iff.1 hc).const_mul 2).add z).add (.const (-1))) (((primes (.refl ℚ)).2 tw).mono fun v a => ?_)
      · simp at this
        linarith
      · by_cases b0 : b (nm v) = 0
        · have := (abs_le.1 ((Complex.abs_re_le_norm _).trans (θ.norm_le_one (nm v)))).1
          simp [b0]
          linarith
        · simp [b0, mul_right_cancel₀ b0 (a.trans (one_mul _).symm)]
    have l : Lacunary ρ.roots := fun d => by linarith [tendsto_nhds_unique hc (lac (c := 0).1 d)]
    have mean (F : ℝ → ℂ) (c : Continuous F) : HasNaturalMean (fun v : RamanujanSelberg.Pl ℚ => F (‖b (nm v)‖ / 2)) (∫ t, F t ∂mixed.map abs) := by
      rw [← mixed_abs c _ fun _ => rfl]
      exact (hasMean_iff.1 ((named.two rfl).2.1 l spread _ (by fun_prop))).congr (root.mono fun v m => by simp only [m.1])
    obtain ⟨V, -, hV⟩ := named.prime Nat.prime_two l spread
    obtain ⟨y, hy, e⟩ := hV n isDiag_one.neg det
    have := Measure.isProbabilityMeasure_map (μ := mixed) continuous_abs.aemeasurable
    have ge := (st_density ℚ _ _ mean).1 0 _ c hc (.of_forall fun v (z : b (nm v) = 0) => by simp [z])
    rw [map_measureReal_apply continuous_abs.measurable (measurableSet_singleton 0), show abs ⁻¹' {(0 : ℝ)} = {0} by ext; simp] at ge
    refine heckeLaw nf h D.law T hT val ⟨⟨y, hy⟩, (congrArg Subtype.val e).trans ?_⟩ mixed_neg s₄ atom (.inr (ge.antisymm (half ▸ le) ▸ hc)) mean
    show V.val * -1 * star V.val = -1
    rw [mul_neg_one, neg_mul, V.2.2]

end MainClauses.ArithmeticGeometry.Law.Forms
