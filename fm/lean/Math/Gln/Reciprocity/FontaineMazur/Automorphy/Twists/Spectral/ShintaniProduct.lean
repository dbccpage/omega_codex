import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Spectral.LocalPairing
import Gln.Reciprocity.FontaineMazur.Automorphy.Twists.Lift.Places
import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Size
import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Topology
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.LocalEmbeddings

noncomputable section

open NumberField MeasureTheory Matrix Filter Topology UnitaryLift
open SymplecticTransfer (UniT supA eA rt schur lastZ normalizedHaar qv FSmooth IsCasselmanShalika δnh)
open AdelicSymplecticBasics (Fv)
open scoped Classical

namespace FontaineMazurTheory.Automorphy.Twists.Outer

theorem exists_glue {Γ ι : Type} {H : ι → Type} [Group Γ] [∀ v, Group (H v)] (π : ∀ v, Γ →* H v) (N : Subgroup Γ)
    {z : ∀ v, H v} (finite : ∀ᶠ v in cofinite, z v = 1) (one : ∀ v, ∃ g ∈ N, π v g = z v ∧ ∀ v' ≠ v, π v' g = 1) :
    ∃ g ∈ N, ∀ v, π v g = z v := by
  have key (s : Finset ι) : ∃ g ∈ N, ∀ v, π v g = if v ∈ s then z v else 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, by simp⟩
    | insert v s hv ih =>
      obtain ⟨g, hg, eq⟩ := ih
      obtain ⟨g', hg', here, other⟩ := one v
      refine ⟨g * g', mul_mem hg hg', fun v' => ?_⟩
      rcases eq_or_ne v' v with rfl | ne <;> simp [*]
  obtain ⟨g, hg, eq⟩ := key (eventually_cofinite.1 finite).toFinset
  exact ⟨g, hg, fun v => (eq v).trans (by simp +contextual)⟩

theorem finprod_mul_of_eventually {ι : Type} {f g : ι → ℂ} (hf : ∀ᶠ i in cofinite, f i = 1) (hg : ∀ᶠ i in cofinite, g i = 1) :
    (∏ᶠ i, f i) * ∏ᶠ i, g i = ∏ᶠ i, f i * g i :=
  (finprod_mul_distrib (eventually_cofinite.1 hf) (eventually_cofinite.1 hg)).symm

theorem ne_zero_of_finprod {ι : Type} {f : ι → ℂ} (hf : ∀ᶠ i in cofinite, f i = 1) (h : ∏ᶠ i, f i ≠ 0) (i) : f i ≠ 0 :=
  fun e => h (finprod_eq_zero f i e (eventually_cofinite.1 hf))

theorem map_upper_apply {A B : Type} [CommRing A] [CommRing B] {r : ℕ} (f : A →+* B) (x : Fin r → Fin r → A) (i j) :
    (GeneralLinearGroup.map f (upper x)).val i j = if i < j then f (x i j) else (1 : Matrix _ _ B) i j := by
  change f (if i < j then x i j else if i = j then 1 else 0) = _
  simp [apply_ite f, one_apply]

theorem map_superSum {A B : Type} [CommRing A] [CommRing B] {r : ℕ} (f : A →+* B) (x : Fin r → Fin r → A) :
    f (superSum x) = supA (GeneralLinearGroup.map f (upper x)).val := by
  simp only [superSum, supA, map_sum, map_upper_apply, Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> first | omega | simp

theorem superdiagonalSum_one₇ {A : Type} [CommRing A] {r : ℕ} : supA (1 : GL (Fin r) A).val = 0 :=
  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ite_eq_right_iff.2 fun h => one_apply_ne h.ne

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r M : ℕ} {ψ : UnramifiedTraceCharacter E} {β : Place E → Fin r → ℂ}

theorem eventually_componentAt_mem (y : G E r) : ∀ᶠ v in cofinite, componentAt v y ∈ SemilocalIntegralGL (Fin r) v := by
  simp only [mem_KA', eventually_and, eventually_all]
  exact ⟨fun i j => eventually_norm_semilocalProj_le_one (y.val i j), fun i j => eventually_norm_semilocalProj_le_one ((y⁻¹).val i j)⟩

theorem hasLevel_iff_componentAt {k : G E r} : HasLevel 1 k ↔ ∀ v, componentAt v k ∈ SemilocalIntegralGL (Fin r) v := by
  simp only [hasLevel_one_iff, mem_KA', semilocalCompletion_norm_le_iff]
  exact ⟨fun h v => ⟨fun i j w => h.1 w.1 i j, fun i j w => h.2 w.1 i j⟩,
    fun h => ⟨fun w i j => (h _).1 i j (atO w), fun w i j => (h _).2 i j (atO w)⟩⟩

theorem componentAt_eq_one {v : V E} {k : G E r} (h : ∀ w : Ov v, GeneralLinearGroup.map (at_ w.1) k = 1) :
    componentAt v k = 1 :=
  semilocalGL_ext fun w => (h w).trans (map_one _).symm

theorem exists_componentAt_eq {z : ∀ v : V E, LocalSiegelLevi r v} (finite : ∀ᶠ v in cofinite, z v = 1) :
    ∃ y : G E r, ∀ v, componentAt v y = z v := by
  refine (exists_glue (fun v : V E => componentAt (r := r) v) ⊤ finite fun v => ?_).imp fun _ h => h.2
  refine ⟨Units.map (UnitaryWhittaker.Pl.localMatrixEmbeddingHom (ι := Fin r) v) (z v), trivial, Units.ext ?_, fun v' h => Units.ext ?_⟩
  exacts [UnitaryWhittaker.Pl.jMv_self v (z v).val, UnitaryWhittaker.Pl.jMv_ne h (z v).val]

def cells (ψ : UnramifiedTraceCharacter E) (M : ℕ) (β : Place E → Fin r → ℂ) (y : G E r) : ℂ :=
  ∏ᶠ v, if IsOver M v then 1 else cellsAt (ψ.at v) (fun w => β w.1) (componentAt v y)

theorem exp_outerDegree (s : ℂ) (y : G E r) : Complex.exp (-(s * outerDegree M y)) =
    ∏ᶠ v, if IsOver M v then 1 else Complex.exp (s * Real.log (abA (componentAt v y))) := by
  have det (v : V E) (w : Ov v) : (gw w (componentAt v y)).val.det = at_ w.1 y.val.det := ((at_ w.1).map_det y.val).symm
  have small (x : Adele E) : ∀ᶠ w in cofinite, ‖at_ w x‖ ≤ 1 := ev_V.2 ((eventually_norm_semilocalProj_le_one x).mono fun _ => semilocalCompletion_norm_le_iff.1)
  have finite : ∀ᶠ w in cofinite, (if Divides w M then 0 else -Real.log ‖at_ w y.val.det‖) = 0 := by
    filter_upwards [small y.val.det, small (y⁻¹).val.det] with w h h'
    have : ‖at_ w y.val.det‖ * ‖at_ w (y⁻¹).val.det‖ = 1 := by rw [← norm_mul, ← map_mul, ← det_mul, y.mul_inv]; simp
    simp [h.antisymm (by nlinarith [norm_nonneg (at_ w y.val.det)])]
  have prod {f : Place E → ℝ} (h : ∀ᶠ w in cofinite, f w = 0) :
      Complex.exp (-(s * (∑ᶠ w, f w : ℝ))) = ∏ᶠ w, Complex.exp (-(s * f w)) := by
    rw [finsum_eq_sum_of_support_subset (s := (eventually_cofinite.1 h).toFinset) f (by simp),
      finprod_eq_prod_of_mulSupport_subset (s := (eventually_cofinite.1 h).toFinset) _
        (Function.mulSupport_subset_iff'.2 (by simp +contextual))]
    simp [← Complex.exp_sum, Finset.mul_sum]
  rw [outerDegree, prod finite, finprod_V _ (finite.mono fun w h => by rw [h]; simp)]
  refine finprod_congr fun v => ?_
  simp only [← isOver_iff]
  split_ifs
  · simp
  rw [absDet_eq_prod_norm_det, Real.log_prod fun w _ => norm_ne_zero_iff.2 (GeneralLinearGroup.det_ne_zero _)]
  simp only [det, ← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum, Complex.ofReal_neg, mul_neg, neg_neg]

variable (odd : ∀ v, ¬IsOver M v → UnitaryLift.Odd (ψ.at v))
include odd

theorem eventually_cellsAt (β : Place E → Fin r → ℂ) (y : G E r) :
    ∀ᶠ v in cofinite, (if IsOver M v then 1 else cellsAt (ψ.at v) (fun w => β w.1) (componentAt v y)) = 1 :=
  (eventually_componentAt_mem y).mono fun v h => ite_eq_left_iff.2 fun hv => cellsAt_of_mem (odd v hv) h

theorem finprod_weighted (s : ℂ) (y : G E r) :
    (∏ᶠ v, if IsOver M v then 1 else weighted (ψ.at v) (fun w => β w.1) s (componentAt v y)) =
      Complex.exp (-(s * outerDegree M y)) * cells ψ M β y := by
  rw [exp_outerDegree, cells, finprod_mul_of_eventually ((eventually_componentAt_mem y).mono fun v h => by simp [absDet_eq_one_of_mem_integralGL h])
    (eventually_cellsAt odd β y)]
  exact finprod_congr fun v => by split_ifs <;> simp [weighted]

theorem cells_mul (y : G E r) {k} (hk : ∀ v, ¬IsOver M v → componentAt v k ∈ SemilocalIntegralGL (Fin r) v) :
    cells ψ M β (y * k) = cells ψ M β y :=
  finprod_congr fun v => ite_congr rfl (fun _ => rfl) fun hv => by rw [map_mul, cellsAt_mul (odd v hv) _ (hk v hv)]

theorem cells_eq (β : Place E → Fin r → ℂ) : cells ψ M β = fun y =>
    ∏ᶠ w, if Divides w M then 1 else Classical.epsilon (IsCasselmanShalika (ψ.loc w) (β w)) (component w y) := by
  ext y
  have finite : ∀ᶠ w in cofinite, (if Divides w M then 1 else Classical.epsilon (IsCasselmanShalika (ψ.loc w) (β w)) (component w y)) = 1 := by
    rw [ev_V]
    filter_upwards [eventually_componentAt_mem y] with v h w
    exact ite_eq_left_iff.2 fun hw => RankinSelbergTheory.cs_k (isCasselmanShalika_epsilon (odd v (mt (isOver_iff w).1 hw)) w _) (mem_semilocalIntegralGL_iff.1 h w)
  rw [finprod_V _ finite]
  refine finprod_congr fun v => ?_
  simp only [← isOver_iff]
  split_ifs
  exacts [by simp, rfl]

theorem isUnitCell (std : ψ.χ = psi E) (hr : r ≠ 0) : IsUnitCell M (cells ψ M (0 : Place E → Fin r → ℂ)) where
  one := finprod_eq_one_of_forall_eq_one fun v => ite_eq_left_iff.2 fun hv => cellsAt_of_mem (odd v hv) (by simp)
  inner y k hk := cells_mul odd y fun v hv => by
    rw [componentAt_eq_one fun w => hk _ (mt (isOver_iff w).2 hv)]; exact one_mem _
  spherical y k hk := cells_mul odd y fun v _ => hasLevel_iff_componentAt.1 hk v
  whittaker x y hx := by
    have inf : (superSum x).1 = 0 := (map_superSum (RingHom.fst _ _) x).trans (by rw [hx.infinite, superdiagonalSum_one₇])
    have inf' (w) : LocalHarmonicAnalysis.FlathNumberField.eC w (superSum x) = 0 := congrArg (·.2 w) inf
    rw [← std, UnitaryWhittaker.Pl.chi_prod, Finset.prod_eq_one fun w _ => by rw [inf', Pi.single_zero]; exact ψ.χ.map_zero_eq_one,
      one_mul, cells, cells, finprod_mul_of_eventually ((ψ.ev_odd.and (eventually_norm_semilocalProj_le_one _)).mono fun _ h => semilocalChar_eq_one_of_norm_le_one h.1 h.2)
        (eventually_cellsAt odd 0 y)]
    refine finprod_congr fun v => ?_
    rw [map_superSum, ← componentAt]
    split_ifs with hv
    · rw [componentAt_eq_one fun w => hx.finite _ ((isOver_iff w).1 hv), superdiagonalSum_one₇, semilocalAddChar_zero₂, mul_one]
    · rw [map_mul]
      exact isWhittaker_cellsAt (odd v hv) _ (fun i j h => (map_upper_apply ..).trans (if_neg h.not_gt)) _
  support y hy ne := by
    have loc (v : V E) : ∃ u : LocalSiegelLevi r v, UniT u ∧ u * componentAt v y ∈ SemilocalIntegralGL (Fin r) v ∧ (componentAt v y ∈ SemilocalIntegralGL (Fin r) v → u = 1) := by
      by_cases mem : componentAt v y ∈ SemilocalIntegralGL (Fin r) v
      · exact ⟨1, fun _ _ _ => rfl, by rwa [one_mul], fun _ => rfl⟩
      have hv : ¬IsOver M v := fun hv => mem (by
        rw [componentAt_eq_one fun w => hy.finite _ ((isOver_iff w).1 hv)]; exact one_mem _)
      have := ne_zero_of_finprod (eventually_cellsAt odd 0 y) ne v
      rw [if_neg hv] at this
      obtain ⟨u, k, hk, hu, e⟩ := exists_of_unitCell (odd v hv) hr this
      exact ⟨u⁻¹, (LeviUnipotentSubgroup r v).inv_mem hu, by rwa [e, inv_mul_cancel_left], fun h => (mem h).elim⟩
    choose u hu mem one using loc
    obtain ⟨x, hx⟩ := exists_componentAt_eq ((eventually_componentAt_mem y).mono one)
    refine ⟨fun i j => x.val i j, hasLevel_iff_componentAt.2 fun v => ?_⟩
    have : componentAt v (upper fun i j => x.val i j) = u v := Units.ext <| Matrix.ext fun i j => by
      rw [componentAt, map_upper_apply]
      split_ifs with h
      exacts [congrArg (·.val i j) (hx v), (hu v i j (not_lt.1 h)).symm]
    rw [map_mul, this]; exact mem v

end FontaineMazurTheory.Automorphy.Twists.Outer
