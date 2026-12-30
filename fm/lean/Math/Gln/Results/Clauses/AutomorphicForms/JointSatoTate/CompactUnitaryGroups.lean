import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.WeylCriterion
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.DihedralLacunary
import Gln.Results.Clauses.EllipticCurves.SatoTate.FrobeniusClasses
import Gln.Results.Clauses.EllipticCurves.SatoTate.CompactSubgroupsSL2
import Gln.Results.Clauses.EllipticCurves.SatoTate.Measures

set_option autoImplicit false

noncomputable section

open NumberField MeasureTheory Filter Matrix
open GeneralLinearForms.MainStatements₂ (ComplexUnitaryGroup₂ unitaryMatrixEigenvalues Equidistributed)
open GeneralLinearForms.MainStatements₂.Classical2 (two)
open GeneralLinearForms.MainStatements₂.Sato2 (LawIn UnitaryGroupProduct₃)

namespace MainClauses.ArithmeticGeometry.Joint
open Law

theorem compact_unitary (n : ℕ) : CompactSpace (ComplexUnitaryGroup₂ n) := isCompact_iff_compactSpace.1
  ((isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary fun _ h i j => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary h i j))

variable {K Γ : Type} [Field K] [NumberField K] [Group Γ] [TopologicalSpace Γ] {d : ℕ}

theorem isClosed_stable (r : Γ →ₜ* ComplexUnitaryGroup₂ d) (V : Submodule ℂ (Fin d → ℂ)) (y) : IsClosed {x | (r x).val *ᵥ y ∈ V} :=
  V.closed_of_finiteDimensional.preimage ((hom_cont r).matrix_mulVec continuous_const)

theorem isClosed_character (r : Γ →ₜ* ComplexUnitaryGroup₂ d) (c : ℂ) : IsClosed {x | (r x).val.trace = c} := isClosed_eq (hom_cont r).matrix_trace continuous_const

open Classical in
theorem exists_diagonal {J : Type} [Fintype J] (n : J → ℕ) : ∃ j : (∀ i, ComplexUnitaryGroup₂ (n i)) →* Matrix (Σ i, Fin (n i)) (Σ i, Fin (n i)) ℂ, Continuous j ∧ Function.Injective j ∧
    (∀ x, j x⁻¹ = (j x)ᴴ) ∧ ∀ x, (j x).trace = ∑ i, (x i).val.trace :=
  ⟨⟨⟨fun x => blockDiagonal' fun i => (x i).val, blockDiagonal'_one⟩, fun x y => blockDiagonal'_mul (fun i => (x i).val) fun i => (y i).val⟩,
    Continuous.matrix_blockDiagonal' (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)),
    fun x y e => funext fun i => Subtype.ext (congrFun (blockDiagonal'_injective (a₁ := fun i => (x i).val) (a₂ := fun i => (y i).val) e) i), fun x => (blockDiagonal'_conjTranspose fun i => (x i).val).symm,
    fun x => trace_blockDiagonal' fun i => (x i).val⟩

theorem lawIn_unit (H : Subgroup (ComplexUnitaryGroup₂ d)) [CompactSpace H] {g : RamanujanSelberg.Pl K → H} (law : Equidistributed g) {α : RamanujanSelberg.Pl K → Multiset ℂ} (e : ∀ᶠ v in cofinite, unitaryMatrixEigenvalues (g v).val = α v) :
    ∃ Γ, LawIn (fun _ : Unit => d) (fun _ => α) Γ ∧ Γ.map (Pi.evalMonoidHom _ ()) = H := by
  let p : H →* UnitaryGroupProduct₃ fun _ : Unit => d := MonoidHom.pi fun _ => H.subtype
  have hp : Continuous p := continuous_pi fun _ => continuous_subtype_val
  have c : CompactSpace p.range := isCompact_iff_compactSpace.1 (isCompact_range hp)
  have l := Indep.equidistributed_map law ⟨p.rangeRestrict, hp.subtype_mk _⟩ p.rangeRestrict_surjective
  refine ⟨p.range, ⟨c, fun v => p.rangeRestrict (g v), e.mono fun v a _ => a, l⟩, ?_⟩
  rw [MonoidHom.map_range]
  exact H.range_subtype

theorem conjugate (H : Subgroup (ComplexUnitaryGroup₂ 2)) [CompactSpace H] {g : RamanujanSelberg.Pl K → H} (law : Equidistributed g) {y : RamanujanSelberg.Pl K → ℝ} (e : ∀ᶠ v in cofinite, unitaryMatrixEigenvalues (g v).val = two (2 * y v) 1)
    {μ} (F : Follows y μ) {S} (pick : ∀ p : Set (GL (Fin 2) ℂ) → Prop, (μ = semicircle → p SU2) ∧ (μ = arcsineMeasure → p U1) ∧ (μ = mixed → p NormaliserU1) → p S)
    {G : Subgroup (GL (Fin 2) ℂ)} (h : ∃ g, ∀ x, x ∈ G ↔ g * x * g⁻¹ ∈ S) : ∃ g : GL (Fin 2) ℂ, ∀ x, x ∈ G ↔ ∃ y ∈ H, y.val = (g * x * g⁻¹).val := by
  let m : H →* Matrix (Fin 2) (Fin 2) ℂ := (Submonoid.subtype _).comp H.subtype
  have hm : Continuous m := continuous_subtype_val.comp continuous_subtype_val
  have hp : Continuous m.toHomUnits := Units.continuous_iff.2 ⟨hm, hm.comp continuous_inv⟩
  have cpt : IsCompact (m.toHomUnits.range : Set (GL (Fin 2) ℂ)) := isCompact_range hp
  have : CompactSpace m.toHomUnits.range := isCompact_iff_compactSpace.1 cpt
  have equi := Indep.isEquidistributed (Indep.equidistributed_map law ⟨m.toHomUnits.rangeRestrict, hp.subtype_mk _⟩ m.toHomUnits.rangeRestrict_surjective)
  have := F.probability
  obtain ⟨det, map⟩ := haar cpt equi (y := y) (e.mono fun v b => by
    obtain ⟨-, t, p, -⟩ := eig_spec (g v).val
    rw [b] at t p
    rw [(Elliptic.Rational.two_spec _ _).1] at t
    rw [(Elliptic.Rational.two_spec _ _).2.1] at p
    refine ⟨?_, p.symm⟩
    show (g v).val.val.trace.re / 2 = _
    simp [← t]) F.mean
  let _ := borel m.toHomUnits.range
  have : BorelSpace m.toHomUnits.range := ⟨rfl⟩
  obtain ⟨ν, _, _⟩ := Indep.exists_haar m.toHomUnits.range
  obtain ⟨a, ha⟩ := pick (fun S => ∃ g : GL (Fin 2) ℂ, ∀ x, x ∈ m.toHomUnits.range ↔ g * x * g⁻¹ ∈ S) (st_group st_measure _ cpt det ν μ (map ν))
  obtain ⟨b, hb⟩ := h
  refine ⟨a⁻¹ * b, fun x => (hb x).trans (.trans ?_ ((ha (a⁻¹ * b * x * (a⁻¹ * b)⁻¹)).symm.trans
    ⟨fun ⟨y, e⟩ => ⟨y, y.2, congrArg Units.val e⟩, fun ⟨y, hy, e⟩ => ⟨⟨y, hy⟩, Units.ext e⟩⟩))⟩
  rw [show a * (a⁻¹ * b * x * (a⁻¹ * b)⁻¹) * a⁻¹ = b * x * b⁻¹ by group]

end MainClauses.ArithmeticGeometry.Joint
