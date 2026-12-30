import Gln.Results.AllFields.ArchimedeanComponents.FiniteVectors
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.IntegrabilityModuloCentre
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.XiExponent
import Gln.Functoriality.Statements.ArchimedeanParameters.LocalComparison

set_option autoImplicit false

open Matrix MeasureTheory
open scoped InnerProductSpace

noncomputable section
namespace MainClauses.ArithmeticGeometry.Infinity
open SymplecticTransfer (URep)
open AutomorphicRepresentationsGL (UnitaryMaximalCompact rhoB)
open LocalHarmonicAnalysis.NumberFieldFlath (KFiniteVectorSpace DL hasDerivAt_lieAction kV rho_mem_VK_of_mem_KU kFinite_submodule_eq_top_of_invariant generalLinearMatrixGroup₂)
open LocalHarmonicAnalysis.Lr (MaximalCompactGL ph dk)
open RamanujanSelberg.HarishChandraXiIntegrability (HarishChandraXi₃ SLn)
open RamanujanSelberg.HarishChandraXiIntegrability.XiIntegrability (dg diagonalExp_add xi_left xi_cont)
open MainClauses.ArithmeticGeometry.Eigen (IsAlmostSquareIntegrable IsAlmostSquareIntegrableOnSL)
open Bridge

namespace Mod
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

local instance proper : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜

section
variable (σ : URep (GL (Fin n) 𝕜))

theorem dense : Dense (KFiniteVectorSpace σ : Set σ.E) := by
  borelize (GL (Fin n) 𝕜)
  exact WhittakerFunctionals.dense_kFinite_vectors σ (UnitaryMaximalCompact 𝕜 (Fin n)) AutomorphicRepresentationsGL.Loc.isCompact_unitaryMaximalCompact

theorem centre (z : 𝕜ˣ) : ∃ c : ℂ, ∀ u, σ.ρ (GeneralLinearGroup.scalar (Fin n) z) u = c • u :=
  WhittakerFunctionals.schur_op σ (WhittakerFunctionals.rL σ _) fun g x => by
    show σ.ρ _ (σ.ρ g x) = σ.ρ g (σ.ρ _ x)
    rw [← (LocalHarmonicAnalysis.ur σ).mul, ← (LocalHarmonicAnalysis.ur σ).mul, GeneralLinearGroup.scalar_commute]

theorem irreducible (U : Submodule ℂ σ.E) (h1 : ↑U ⊆ finite σ)
    (h2 : ∀ u ∈ U, (∀ k ∈ AutomorphicRepresentation.UnitaryMatrices n 𝕜, σ.ρ k u ∈ U) ∧ ∀ X u', Acts σ X u u' → u' ∈ U) : U = ⊥ ∨ ↑U = finite σ := by
  by_cases e : U.comap (KFiniteVectorSpace σ).subtype = ⊥
  · refine .inl (eq_bot_iff.2 fun u hu => ?_)
    have : (⟨u, (mem_finite σ).1 (h1 hu)⟩ : KFiniteVectorSpace σ) = 0 := e.le hu
    exact congrArg Subtype.val this
  · have := kFinite_submodule_eq_top_of_invariant σ _ (fun k hk u hu => (h2 u.1 hu).1 k (mem_maximalCompact_iff₈.2 hk)) (fun X u hu => (h2 u.1 hu).2 X _ (hasDerivAt_lieAction σ X u)) e
    exact .inr (h1.antisymm fun u hu => this.ge (Submodule.mem_top (x := (⟨u, (mem_finite σ).1 hu⟩ : KFiniteVectorSpace σ))))

theorem admissible (d : ℕ) (r : GL (Fin n) 𝕜 → Matrix (Fin d) (Fin d) ℂ) : ∃ U : Submodule ℂ σ.E, FiniteDimensional ℂ U ∧
    ∀ T : (Fin d → ℂ) →ₗ[ℂ] σ.E, (∀ k ∈ AutomorphicRepresentation.UnitaryMatrices n 𝕜, ∀ y, T (r k *ᵥ y) = σ.ρ k (T y)) → ∀ y, T y ∈ U := by
  let Φ : (Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] ℂ) →ₗ[ℂ] (UnitaryMaximalCompact 𝕜 (Fin n) → ℂ) :=
    { toFun := fun l k => l (r k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨W, a, b⟩ := LocalHarmonicAnalysis.HarishChandraAdmissibility.exists_finiteDimensional_of_coefficient_mem (generalLinearMatrixGroup₂ 𝕜 n) σ (LinearMap.range Φ)
  refine ⟨W, a, fun T hT y => b _ fun z => ⟨⟨⟨fun A => ⟪z, T (A *ᵥ y)⟫_ℂ, fun A B => ?_⟩, fun c A => ?_⟩, funext fun k => ?_⟩⟩
  · rw [add_mulVec, map_add, inner_add_right]
  · show ⟪z, T ((c • A) *ᵥ y)⟫_ℂ = c * ⟪z, T (A *ᵥ y)⟫_ℂ
    rw [smul_mulVec, map_smul, inner_smul_right]
  · exact congrArg (fun x => ⟪z, x⟫_ℂ) (hT k (mem_maximalCompact_iff₈.2 k.2) y)

theorem harishChandra : HarishChandra σ where
  dense := finite_eq σ ▸ dense σ
  subspace := ⟨_, finite_eq σ⟩
  stable u hu := ⟨fun _ hk => (mem_finite σ).2 (rho_mem_VK_of_mem_KU σ (mem_maximalCompact_iff₈.1 hk) ((mem_finite σ).1 hu)),
    fun X => ⟨_, (mem_finite σ).2 (DL σ X ⟨u, (mem_finite σ).1 hu⟩).2, hasDerivAt_lieAction σ X ⟨u, (mem_finite σ).1 hu⟩⟩⟩
  irreducible := irreducible σ
  admissible := admissible σ
  centre := centre σ

theorem adR : CyclicBaseChange.V.AdR (LocalHarmonicAnalysis.ur σ) where
  cen := centre σ
  den x hx := by
    obtain ⟨a, h1, h2⟩ := (dense σ).inter_open_nonempty {a : σ.E | ⟪a, x⟫_ℂ ≠ 0}
      (isOpen_ne_fun (by fun_prop) continuous_const) ⟨x, inner_self_ne_zero.2 hx⟩
    exact ⟨a, h2, h1⟩
  adm x _ L hL := by
    obtain ⟨W, a, b⟩ := LocalHarmonicAnalysis.HarishChandraAdmissibility.exists_finiteDimensional_of_coefficient_mem (generalLinearMatrixGroup₂ 𝕜 n) σ L
    exact ⟨W, a, fun y _ h => b y h⟩
end

theorem rho_re (a : Fin n) : (rhoB n a).re = ((n : ℝ) - 1) / 2 - a.val := by simp [rhoB]

theorem rho_real (a : Fin n) : ((rhoB n a).re : ℂ) = rhoB n a := by
  rw [rho_re]; simp [rhoB]

theorem sphericalVector_mem_principalSeries : (fun g : GL (Fin n) 𝕜 => (ph 0 g : ℂ)) ∈ AutomorphicRepresentationsGL.principalSeriesKFinite fun (_ : Fin n) (_ : 𝕜) => 1 := by
  obtain ⟨f, h1, h2, -, h3⟩ := (LocalHarmonicAnalysis.Lr.ext (𝕜 := 𝕜) n).2.2 (fun _ _ => 1) (fun _ => 1)
    (fun _ => ⟨rfl, by simp, contDiffOn_const, by simp⟩) (by simp)
  have h4 := h3 (AutomorphicRepresentationsGL.Loc.smoothG_const 1) (FiniteDimensional.span_of_finite ℂ
    ((Set.finite_singleton fun _ => (1 : ℂ)).subset (by rintro _ ⟨k, rfl⟩; rfl)))
  have e : (fun g : GL (Fin n) 𝕜 => (ph 0 g : ℂ)) = f := funext fun g => by
    obtain ⟨b, k, hk, hb, rfl⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ g
    rw [h1 b k hb, h2 k hk, mul_one, AutomorphicRepresentationsGL.BadulescuRenardClassification.cB, ph, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [LocalHarmonicAnalysis.Lr.B.dI_triangular_mul_compact hb hk, Complex.ofReal_cpow (norm_nonneg _), one_mul, Pi.zero_apply, zero_add, Complex.ofReal_mul, rho_real,
      Complex.ofReal_natCast]
  rw [e]
  exact h4

theorem xi_centre (z : 𝕜ˣ) (g : GL (Fin n) 𝕜) : HarishChandraXi₃ (GeneralLinearGroup.scalar (Fin n) z * g) = HarishChandraXi₃ g := by
  unfold HarishChandraXi₃
  refine integral_congr_ae (.of_forall fun k => ?_)
  have e : (GeneralLinearGroup.scalar (Fin n) z).val = diagonal fun _ => z.val := rfl
  show ph 0 (k.1 * (_ * g)) = ph 0 (k.1 * g)
  rw [← mul_assoc, ← GeneralLinearGroup.scalar_commute, mul_assoc,
    LocalHarmonicAnalysis.Lr.F.ph_triangular_mul_eq LocalHarmonicAnalysis.Lr.ext 0 (by rw [e]; exact blockTriangular_diagonal _)]
  simp only [e, diagonal_apply_eq, Pi.zero_apply, zero_add]
  rw [← Real.rpow_sum_of_pos (norm_pos_iff.2 z.ne_zero), ← Finset.mul_sum]
  have : ∑ a : Fin n, (rhoB n a).re = 0 := by
    simp only [rho_re, Finset.sum_sub_distrib, RamanujanSelberg.HarishChandraXiIntegrability.LatticeSumConvergence.sumFin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [this, mul_zero, Real.rpow_zero, one_mul]

theorem exists_scalar_mul_compact_mul_specialLinear (hn : 0 < n) (g : GL (Fin n) 𝕜) :
    ∃ z : 𝕜ˣ, ∃ k ∈ MaximalCompactGL 𝕜 n, ∃ s ∈ SLn 𝕜 n, g = GeneralLinearGroup.scalar (Fin n) z * (k * s) := by
  obtain ⟨k, hk, k', hk', H, a, -, ha, rfl⟩ := RamanujanSelberg.HarishChandraXiIntegrability.kakDecomposition_holds 𝕜 n g
  obtain rfl := RamanujanSelberg.HarishChandraXiIntegrability.XiIntegrability.eq_diagonalExp_of_isDiagonalExp ha
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨m, hm⟩ : ∃ m : ℝ, ∑ i, (H i - m) = 0 := ⟨(∑ i, H i) / n, by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring⟩
  let z : 𝕜ˣ := Units.mk0 ((Real.exp m : ℝ) : 𝕜) (RCLike.ofReal_ne_zero.2 (Real.exp_ne_zero m))
  have e1 : dg (𝕜 := 𝕜) (fun _ : Fin n => m) = GeneralLinearGroup.scalar (Fin n) z := Units.ext rfl
  have e2 : dg (𝕜 := 𝕜) H = GeneralLinearGroup.scalar (Fin n) z * dg fun i => H i - m := by
    rw [← e1, ← diagonalExp_add]
    congr 1
    funext i
    simp
  have e3 : dg (𝕜 := 𝕜) (fun i => H i - m) ∈ SLn 𝕜 n := MonoidHom.mem_ker.2 (Units.ext (by
    show det (diagonal fun i => ((Real.exp (H i - m) : ℝ) : 𝕜)) = 1
    rw [det_diagonal, ← RCLike.ofReal_prod, ← Real.exp_sum, hm, Real.exp_zero, RCLike.ofReal_one]))
  refine ⟨z, k * k', mul_mem hk hk', k'⁻¹ * dg (fun i => H i - m) * k', Subgroup.Normal.conj_mem' inferInstance _ e3 k', ?_⟩
  rw [e2, ← mul_assoc k, ← GeneralLinearGroup.scalar_commute]
  simp only [mul_assoc, mul_inv_cancel_left]

theorem onSL_mul_left {c : GL (Fin n) 𝕜 → ℂ} (h : IsAlmostSquareIntegrableOnSL c) {s : GL (Fin n) 𝕜} (hs : s ∈ SLn 𝕜 n) : IsAlmostSquareIntegrableOnSL fun x => c (s * x) := by
  unfold IsAlmostSquareIntegrableOnSL at h ⊢
  let _ : MeasurableSpace (SLn 𝕜 n) := borel _
  have : BorelSpace (SLn 𝕜 n) := ⟨rfl⟩
  intro ν hν p hp
  exact (h ν hν p hp).comp_measurePreserving (measurePreserving_mul_left ν (⟨s, hs⟩ : SLn 𝕜 n))

theorem onSL_of_almostSquareIntegrable {c : GL (Fin n) 𝕜 → ℂ} (h : RamanujanSelberg.L2e c) : IsAlmostSquareIntegrableOnSL c := h

theorem onSL_harishChandraXi : IsAlmostSquareIntegrableOnSL fun g : GL (Fin n) 𝕜 => (HarishChandraXi₃ g : ℂ) := onSL_of_almostSquareIntegrable (RamanujanSelberg.StandardModuleCoefficientBound.xiL
  ⟨RamanujanSelberg.HarishChandraXiIntegrability.kakDecomposition_holds 𝕜, RamanujanSelberg.HarishChandraXiIntegrability.ser 𝕜, RamanujanSelberg.HarishChandraXiIntegrability.sph 𝕜, RamanujanSelberg.HarishChandraXiIntegrability.minorBoundOfSpherical_holds 𝕜, RamanujanSelberg.HarishChandraXiIntegrability.xiI 𝕜, RamanujanSelberg.HarishChandraXiIntegrability.cov 𝕜, RamanujanSelberg.HarishChandraXiIntegrability.lat 𝕜, RamanujanSelberg.HarishChandraXiIntegrability.volumeBoundOfCoveringAndLattice_holds 𝕜, RamanujanSelberg.HarishChandraXiIntegrability.xiIntegrabilityOfKAK_holds 𝕜⟩ n)

theorem almost_of (hn : 0 < n) {c : GL (Fin n) 𝕜 → ℂ} (hc : Continuous c)
    (hz : ∀ (z : 𝕜ˣ) g, c (GeneralLinearGroup.scalar (Fin n) z * g) = c g) (hK : ∀ k ∈ MaximalCompactGL 𝕜 n, ∀ g, c (k * g) = c g)
    (h : IsAlmostSquareIntegrableOnSL c) : IsAlmostSquareIntegrable c := by
  refine (Eigen.centre_aux c hn hc fun z g => by rw [hz]).2 fun g => ?_
  obtain ⟨z, k, hk, s, hs, rfl⟩ := exists_scalar_mul_compact_mul_specialLinear hn g
  have e : (fun x => c (GeneralLinearGroup.scalar (Fin n) z * (k * s) * x)) = fun x => c (s * x) := funext fun x => by
    rw [mul_assoc, hz, mul_assoc, hK k hk]
  rw [e]
  exact onSL_mul_left h hs

theorem xi_almost (hn : 0 < n) : IsAlmostSquareIntegrable fun g : GL (Fin n) 𝕜 => (HarishChandraXi₃ g : ℂ) :=
  almost_of hn (c := fun g => (HarishChandraXi₃ g : ℂ)) (Complex.continuous_ofReal.comp' xi_cont)
    (fun z g => congrArg Complex.ofReal (xi_centre z g)) (fun _ hk g => congrArg Complex.ofReal (xi_left g hk)) onSL_harishChandraXi

variable (𝕜 n) in
def trivialRep : URep (GL (Fin n) 𝕜) where
  E := ℂ
  ρ := 1
  cont _ := continuous_const
  nontriv := inferInstance
  irr W _ _ := eq_bot_or_eq_top W

theorem noncompact (hn : 2 ≤ n) : NoncompactSpace (SLn 𝕜 n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨fun h => noncompact_univ 𝕜 ?_⟩
  have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.zero_ne_one
  have c : Continuous fun x : SLn 𝕜 (m + 2) => x.1.val 0 1 :=
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem 0 1
  refine (Set.eq_univ_of_forall fun y => ?_) ▸ h.image c
  refine ⟨⟨GeneralLinearGroup.mkOfDetNeZero (transvection 0 1 y) (by rw [det_transvection_of_ne _ _ h01]; exact one_ne_zero),
    MonoidHom.mem_ker.2 (Units.ext (det_transvection_of_ne _ _ h01 y))⟩, Set.mem_univ _, ?_⟩
  show transvection (0 : Fin (m + 2)) 1 y 0 1 = y
  simp [transvection, one_apply_ne h01]

theorem const_zero (hn : 2 ≤ n) {c : ℂ} (h : IsAlmostSquareIntegrableOnSL fun _ : GL (Fin n) 𝕜 => c) : c = 0 := by
  unfold IsAlmostSquareIntegrableOnSL at h
  let _ : MeasurableSpace (SLn 𝕜 n) := borel _
  have : BorelSpace (SLn 𝕜 n) := ⟨rfl⟩
  have : LocallyCompactSpace (SLn 𝕜 n) :=
    (isClosed_singleton.preimage GeneralLinearGroup.continuous_det : IsClosed (SLn 𝕜 n : Set (GL (Fin n) 𝕜))).locallyCompactSpace
  have := noncompact (𝕜 := 𝕜) hn
  refine ((memLp_const_iff (by simp) ENNReal.ofReal_ne_top).1 (h Measure.haar inferInstance 3 (by norm_num))).resolve_right ?_
  rw [measure_univ_of_isMulLeftInvariant]
  exact lt_irrefl _

end Mod

theorem s_module : St_module := fun _ _ _ _ σ => ⟨Mod.harishChandra σ, Mod.adR σ⟩

theorem s_xi : St_xi := fun 𝕜 _ n hn => ⟨unitary_eq_maximalCompact, LocalHarmonicAnalysis.Lr.hm_isHaarMeasure _, LocalHarmonicAnalysis.Lr.isProbabilityMeasure_hm _,
  ⟨fun g => (ph 0 g : ℂ), (ArchimedeanWeilGroup.PrincipalSeriesLocalDictionary.principalSeries_models_eq _).ge Mod.sphericalVector_mem_principalSeries, fun k hk => by
    simp [ph, LocalHarmonicAnalysis.Lr.B.dI_eq_one_of_mem_maximalCompact (mem_maximalCompact_iff₈.1 hk)], fun _ => integral_complex_ofReal.symm⟩, Mod.xi_almost hn⟩

theorem s_trivial : St_trivial := fun 𝕜 _ n _ hn => ⟨Mod.trivialRep 𝕜 n, fun ⟨u, h0, h⟩ =>
  h0 (inner_self_eq_zero.1 (Mod.const_zero hn (c := ⟪u, u⟫_ℂ) h))⟩

end MainClauses.ArithmeticGeometry.Infinity
