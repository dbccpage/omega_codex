import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Spectral.ShintaniProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryPoincareSeries.Positivity

noncomputable section

open NumberField MeasureTheory Matrix Filter Topology UnitaryLift
open SymplecticTransfer (UniT supA eA rt schur lastZ normalizedHaar qv FSmooth IsCasselmanShalika δnh)
open AdelicSymplecticBasics (Fv)
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Twists.Outer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r M N q₁ q : ℕ} {ψ : UnramifiedTraceCharacter E} {β : Place E → Fin r → ℂ}
  {f : ∀ v : V E, LocalOddUnitary r v → ℂ} {v : V E}

theorem inLevel_iff_forall {k : UnitaryLift.AdelicOddUnitary E r} : InLevel M q₁ q k ↔ ∀ v, ¬IsOver M v → InLevelAt q₁ q (pV v k) := by
  refine ⟨fun h v hv => ?_, fun h => ?_⟩
  · have off (w : Ov v) := mt (isOver_iff w).2 hv
    exact ⟨mem_oddUnitaryIntegralPoints_iff.2 fun i j => semilocalCompletion_norm_le_iff.2 fun w => h.1 _ (off w) i j, fun w => h.2 _ (off w), fun w => h.3 _ (off w),
      fun w => h.4 _ (off w)⟩
  · have h' (w : Place E) (hw : ¬Divides w M) := h (orb w) (mt (isOver_iff (atO w)).1 hw)
    exact ⟨fun w hw i j => semilocalCompletion_norm_le_iff.1 (mem_oddUnitaryIntegralPoints_iff.1 (h' w hw).1 i j) (atO w), fun w hw => (h' w hw).2 (atO w),
      fun w hw => (h' w hw).3 (atO w), fun w hw => (h' w hw).4 (atO w)⟩

theorem levi_pV_mG_eq_mG_componentAt (v : V E) (y : G E r) : pV v (mG y) = mG (componentAt v y) := mapOddUnitary_oddLevi ..

def family (ψ : UnramifiedTraceCharacter E) (M q₁ q : ℕ) (f : ∀ v : V E, LocalOddUnitary r v → ℂ) (β : Place E → Fin r → ℂ) (s : ℂ) (v : V E) :
    LocalOddUnitary r v → ℂ :=
  if IsOver M v then f v else testAt (ψ.at v) q₁ q (fun w => β w.1) s

structure Setting (ψ : UnramifiedTraceCharacter E) (M N q₁ q : ℕ) (f : ∀ v : V E, LocalOddUnitary r v → ℂ) (β : Place E → Fin r → ℂ) : Prop where
  standard : ψ.χ = psi E
  two_dvd : 2 ∣ M
  dvd : M ∣ N
  pos : 0 < N
  inner : ∀ v, IsOver M v → IsCuspidalTest (ψ.at v) (f v)
  outer : ∀ v, ¬IsOver M v → IsOuterAt (ψ.at v) q₁ q fun w => β w.1
  eq_zero : ∀ w, Divides w N → β w = 0
  unit : ∀ v : V E, ¬IsOver N v → ∀ w : Ov v, ‖(q : Fv E w.1)‖ = 1

def farRight (r : ℕ) : ℕ := 2 * r * r + r + 3

namespace Setting

variable (S : Setting ψ M N q₁ q f β)
include S

theorem zero : Setting ψ M N q₁ q f 0 := { S with outer := fun v hv => (S.outer v hv).zero, eq_zero := fun _ _ => rfl }

theorem not_over (hv : ¬IsOver N v) : ¬IsOver M v := fun h => hv (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast S.dvd) h)

theorem eventually_good : ∀ᶠ v : V E in cofinite, ¬IsOver N v := (finite_isOver S.pos).eventually_cofinite_notMem

theorem family_of_zero (h : ∀ w : Ov v, β w.1 = 0) (s : ℂ) : family ψ M q₁ q f β s v = family ψ M q₁ q f 0 0 v :=
  ite_congr rfl (fun _ => rfl) fun hv => by simp only [h]; exact (S.outer v hv).testAt_zero s

theorem spherical (hv : ¬IsOver N v) (s : ℂ) : IsNormalizedSphericalOddUnitary (family ψ M q₁ q f β s v) := by
  rw [family, if_neg (S.not_over hv)]
  exact (S.outer v (S.not_over hv)).spherical (S.unit v hv)

theorem eventually_eq_one (s : ℂ) (g : UnitaryLift.AdelicOddUnitary E r) : ∀ᶠ v in cofinite, family ψ M q₁ q f β s v (pV v g) = 1 := by
  filter_upwards [S.eventually_good, eventually_finiteProj_mem_oddIntegralSubgroup g] with v hv mem
  simpa only [rt, one_mul, (S.spherical hv s).1] using congrFun ((S.spherical hv s).2 _ mem) 1

theorem fw : UnitaryWhittaker.IsLocalFunctionFamily ψ fun τ => family ψ M q₁ q f β ((farRight r : ℝ) + τ * Complex.I + (r + 1) / 2) where
  cont v g := by
    unfold family; split_ifs
    exacts [continuous_const, continuous_extension (fun y => by unfold weighted; fun_prop) g]
  lev v := by
    unfold family; split_ifs with hv
    · simpa [FSmooth] using (S.inner v hv).smooth
    · have h := S.outer v hv
      exact isOpen_fixing (isOpen_level h.dvd h.ne_zero) fun _ g _ => (h.levi _).mul_right g
  eqv τ v := by
    unfold family; split_ifs with hv
    exacts [(S.inner v hv).whittaker, fun _ => ((S.outer v hv).levi _).mul_left]
  sph := S.eventually_good.mono fun _ hv _ => S.spherical hv _
  bd := by
    refine ⟨fun v => if IsOver N v then max 1 (doubleCosetNormIntegral (OddUnitaryBorelRadical r _) (OddUnitaryIntegralPoints r v) (family ψ M q₁ q f 0 0 v)).toReal
      else Real.exp (4 * r * (residueCardAbove v ^ 2)⁻¹), fun v => ?_, ?_, fun τ v => ?_⟩
    · dsimp only; split_ifs
      exacts [le_max_left .., Real.one_le_exp (by positivity)]
    · have sum : Summable fun v : V E => 4 * r * (residueCardAbove v ^ 2)⁻¹ :=
        ((summable_placeAboveCard_rpow_neg one_lt_two).congr fun v => by rw [Real.rpow_neg (residueCardAbove_pos₂ v).le, Real.rpow_two]).mul_left _
      refine (sum.abs.mul_left 2).of_norm_bounded_eventually ?_
      filter_upwards [S.eventually_good, sum.abs.tendsto_cofinite_zero.eventually_le_const one_pos] with v hv le
      rw [if_neg hv]
      exact Real.abs_exp_sub_one_le le
    · dsimp only; split_ifs with hv
      · rw [S.family_of_zero fun w => S.eq_zero _ ((isOver_iff w).1 hv)]
        refine (ENNReal.ofReal_toReal ?_).ge.trans (ENNReal.ofReal_le_ofReal (le_max_right ..))
        unfold family; split_ifs with hv
        exacts [(S.inner v hv).quotientNorm_lt_top_of_isCuspidalTest.ne, (S.outer v hv).quotientNorm_testAt_zero_lt_top.ne]
      · rw [family, if_neg (S.not_over hv)]
        exact (S.outer v (S.not_over hv)).quotientNorm_testAt_le (S.unit v hv) (by norm_num [farRight])
  cusp := by
    obtain ⟨v, hv⟩ := exists_isOver (E := E) S.two_dvd
    obtain ⟨m₀, a, b, c, d⟩ := (S.inner v hv).cuspidal
    exact ⟨v, m₀, a, b, fun τ => by rwa [family, if_pos hv], d⟩

theorem finprod_family (s : ℂ) (y : G E r) {k} (hk : InLevel M q₁ q k) :
    ∏ᶠ v, family ψ M q₁ q f β s v (pV v (mG y * k)) = (∏ᶠ v, if IsOver M v then f v (pV v (mG y * k)) else 1) *
      (Complex.exp (-(s * outerDegree M (scale E r q * y))) * cells ψ M β (scale E r q * y)) := by
  rw [← finprod_weighted fun v hv => (S.outer v hv).odd,
    finprod_mul_of_eventually (S.eventually_good.mono fun v hv => if_neg (S.not_over hv))
      ((eventually_componentAt_mem _).mono fun v h => ite_eq_left_iff.2 fun hv => weighted_of_mem (S.outer v hv).odd h)]
  refine finprod_congr fun v => ?_
  unfold family; split_ifs with hv
  · rw [mul_one]
  · rw [one_mul, map_mul, map_mul, levi_pV_mG_eq_mG_componentAt]
    exact ((S.outer v hv).levi s).apply_levi _ (inLevel_iff_forall.1 hk v hv)

theorem exists_of_finprod {s : ℂ} {g : UnitaryLift.AdelicOddUnitary E r} (ne : ∏ᶠ v, family ψ M q₁ q f β s v (pV v g) ≠ 0) :
    ∃ u ∈ OddUnitaryBorelRadical r (Adele E), ∃ y k, InLevel M q₁ q k ∧ g = u * mG y * k := by
  have loc (v : V E) : ∃ u ∈ OddUnitaryBorelRadical r (SemilocalCompletion v), ∃ y, (¬IsOver M v → InLevelAt q₁ q ((u * mG y)⁻¹ * pV v g)) ∧
      (InLevelAt q₁ q (pV v g) → u = 1 ∧ y = 1) := by
    by_cases mem : ¬IsOver M v → InLevelAt q₁ q (pV v g)
    · exact ⟨1, one_mem _, 1, by rwa [oddLevi_one, mul_one, inv_one, one_mul], fun _ => ⟨rfl, rfl⟩⟩
    obtain ⟨hv, out⟩ := Classical.not_imp.1 mem
    have := ne_zero_of_finprod (S.eventually_eq_one s g) ne v
    rw [family, if_neg hv] at this
    obtain ⟨u, hu, y, k, hk, -, e⟩ := exists_of_extension_ne_zero this
    exact ⟨u, hu, y, fun _ => by rwa [e, inv_mul_cancel_left], fun h => (out h).elim⟩
  choose u hu y mem one using loc
  have finite := (S.eventually_good.and (eventually_finiteProj_mem_oddIntegralSubgroup g)).mono fun v h =>
    one v (inLevelAt_of_unit (S.outer v (S.not_over h.1)).dvd (S.unit v h.1) h.2)
  obtain ⟨y', ey⟩ := exists_componentAt_eq (finite.mono fun _ h => h.2)
  obtain ⟨u', hu', eu⟩ := exists_glue pV (OddUnitaryBorelRadical r (Adele E)) (finite.mono fun _ h => h.1) fun v =>
    ⟨finitePlaceInclusion v (u v), finiteIncl_mem_radU_iff.2 (hu v), finiteProj_finiteIncl _, fun _ h => finiteProj_finiteIncl_of_ne h _⟩
  refine ⟨u', hu', y', _, inLevel_iff_forall.2 fun v hv => ?_, (mul_inv_cancel_left _ g).symm⟩
  rw [map_mul, map_inv, map_mul, levi_pV_mG_eq_mG_componentAt, eu, ey]
  exact mem v hv

theorem isExtension {m : BorelRadicalQuotientMeasure E r} {κ : ℝ} {σ₀ : Sigma0 ψ r κ} (glob : UnitaryWhittaker.Glob ψ m) (h34 : UnitaryWhittaker.RealPlaceWhittakerVectorBound m σ₀ 0) (t : UnitaryWhittaker.ArchimedeanTestVectors σ₀)
    {s : ℝ → ℂ} (fw : UnitaryWhittaker.IsLocalFunctionFamily ψ fun τ => family ψ M q₁ q f β (s τ)) {h V : ℝ → ℂ}
    (hV : ∀ d : ℝ, ∫ τ, h τ * Complex.exp (-(s τ * d)) = V d) :
    IsExtension M q₁ q (profile M t.w f) (fun y => V (outerDegree M y) * cells ψ M β y)
      (t.wI (fun τ => family ψ M q₁ q f β (s τ)) h) where
  whittaker u hu g := S.standard ▸ UnitaryConverseTheorem.FundamentalDomainUnfolding.wI_unipotent_mul glob.1 fw t (h34.2 t).2.1 h hu g
  eq y k hk := by
    simp only [UnitaryWhittaker.ArchimedeanTestVectors.wI, S.finprod_family _ y hk, profile, ← hV, ← integral_mul_const, ← integral_const_mul]
    congr 1; ext τ; ring
  support g ne := by
    obtain ⟨τ, hτ⟩ := exists_ne_zero_of_integral_ne_zero (right_ne_zero_of_mul ne)
    exact S.exists_of_finprod (right_ne_zero_of_mul hτ)

end Setting

end FontaineMazurTheory.Automorphy.Twists.Outer
