import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.ClassicalForms.OperatorsAtInfinity
import Gln.Results.AllFields.ClassicalForms.ChevalleyUnits

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix Complex MeasureTheory Topology
open scoped Classical

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Slicing
open RamanujanSelberg (G Pl Ad lie uni blockScalarDiagonal Blk InfAt)
open AutomorphicRepresentation (InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion SmFin UnitaryMatrices height rt AtInf)
open FlathDecomposition (realPlaceEmbedding₂ complexPlaceAdelicEmbedding)
open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsUnitary IsSmooth)
open GeneralLinearForms.Main.Top (adelic_analysis_logarithm_statement lattice_closed_cocompact)
open GeneralLinearForms.RankinSelbergDefinitions (pinf)

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {χ : GL (Fin n) (InfiniteAdeleSpace F) → ℂ}

theorem invariant (hn : 0 < n) (h : IsCuspForm χ) : ∃ M ≠ 0, ∀ γ, ratF γ ∈ K F n M → ∀ g, χ (arch γ * g) = χ g := by
  obtain ⟨N, N0, hN⟩ := h.level
  obtain ⟨ω, hω, fo⟩ := h.central
  obtain ⟨M, M0, NM, hM⟩ := units hn N0 (ω.comp (Units.map ((mixedEmbedding F).comp (algebraMap (𝓞 F) F)).toMonoidHom)) fo
  refine ⟨M, M0, fun γ hγ g => ?_⟩
  obtain ⟨q, hq, hd⟩ := lift_matrix fun a b => ((ratF_mem M0 γ).1 hγ a b).1
  obtain ⟨q', hq', -⟩ := lift_matrix fun a b => ((ratF_mem M0 γ).1 hγ a b).2
  have : q.det * q'.det = 1 := RingOfIntegers.coe_injective (by rw [map_mul, RingHom.map_det, RingHom.map_det, hq, hq', ← det_mul, Units.mul_inv, det_one, map_one])
  let Q := GeneralLinearGroup.mk'' q (IsUnit.of_mul_eq_one _ this)
  obtain rfl : GeneralLinearGroup.map (algebraMap (𝓞 F) F) Q = γ := Units.ext hq
  obtain ⟨u, hu, uN, uω⟩ := hM (GeneralLinearGroup.det Q) (by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← det_one (n := Fin n), RingHom.map_det]
    refine (RingHom.map_det _ q).trans (congrArg det (Matrix.ext fun a b => ?_))
    exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hd a b)))
  have mem : GeneralLinearGroup.map (algebraMap (𝓞 F) F) ((blockScalarDiagonal n u)⁻¹ * Q) ∈ Γ N := by
    refine ⟨?_, fun a b => ((ratF_mem N0 _).1 ?_ a b).1⟩
    · have : GeneralLinearGroup.det (blockScalarDiagonal n u : GL (Fin n) _) = u ^ n := Units.ext (by simp [diagonal_eq_scalar₂])
      rw [← GeneralLinearGroup.val_det_apply, GeneralLinearGroup.map_det, map_mul, map_inv, this, hu, inv_mul_cancel, map_one, Units.val_one]
    · rw [map_mul, map_mul, map_inv, map_inv]
      exact mul_mem (inv_mem (scalarDiagonal_mem_congruenceSubgroup N0 uN)) (ratF_mem' N0 Q fun a b => (Nat.cast_dvd_cast NM).trans (hd a b))
  have := hω (Units.map ((mixedEmbedding F).comp (algebraMap (𝓞 F) F)).toMonoidHom u) (arch (GeneralLinearGroup.map (algebraMap (𝓞 F) F) ((blockScalarDiagonal n u)⁻¹ * Q)) * g)
  rw [hN _ mem, show ω _ = 1 from uω, Circle.coe_one, one_mul, ← mul_assoc, ← arch_scalarMatrix, ← map_mul, ← map_mul, mul_inv_cancel_left] at this
  exact this

variable (χ) in
def extension (M : ℕ) (g : G F n) : ℂ := if h : ∃ γ, ratF γ * finPart g ∈ K F n M then χ (arch h.choose * infPart g) else 0

theorem extension_eq {M : ℕ} (h : ∀ γ, ratF γ ∈ K F n M → ∀ g, χ (arch γ * g) = χ g) {g : G F n} {γ} (hγ : ratF γ * finPart g ∈ K F n M) :
    extension χ M g = χ (arch γ * infPart g) := by
  have e : ∃ γ, ratF γ * finPart g ∈ K F n M := ⟨γ, hγ⟩
  rw [extension, dite_eq_left e, ← h (γ * e.choose⁻¹) (by simpa using mul_mem hγ (inv_mem e.choose_spec)), map_mul, map_inv, mul_assoc, inv_mul_cancel_left]

variable (χ) in
def family (M : ℕ) : Submodule ℂ (G F n → ℂ) where
  carrier := {φ | Invariant φ ∧ K F n M ≤ stab φ ∧ ∀ y, slice φ y ∈ Submodule.span ℂ (Set.range fun σ g => χ (arch σ * g))}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => Submodule.zero_mem _⟩
  add_mem' a b := ⟨fun γ g => congrArg₂ (· + ·) (a.1 γ g) (b.1 γ g), fun _ h => congrArg₂ (· + ·) (a.2.1 h) (b.2.1 h), fun y => Submodule.add_mem _ (a.2.2 y) (b.2.2 y)⟩
  smul_mem' c _ a := ⟨fun γ g => congrArg (c * ·) (a.1 γ g), fun _ h => congrArg (c • ·) (a.2.1 h), fun y => Submodule.smul_mem _ c (a.2.2 y)⟩

variable (B : Basic F n) {M : ℕ}
include B

theorem extension_mem (h : ∀ γ, ratF γ ∈ K F n M → ∀ g, χ (arch γ * g) = χ g) : extension χ M ∈ family χ M ∧ slice (extension χ M) 1 = χ := by
  refine ⟨⟨fun σ g => ?_, fun y hy => funext fun g => ?_, fun y => ?_⟩, funext fun g => ?_⟩
  · by_cases e : ∃ γ, ratF γ * finPart g ∈ K F n M
    · obtain ⟨γ, e⟩ := e
      rw [extension_eq h e, extension_eq h (γ := γ * σ⁻¹) (by simpa [finPart_rat, mul_assoc] using e), map_mul infPart, infPart_rat B, map_mul, map_inv, mul_assoc, inv_mul_cancel_left]
    · rw [extension, extension, dite_eq_right e, dite_eq_right fun ⟨γ, e'⟩ => e ⟨γ * σ, by simpa [finPart_rat, mul_assoc] using e'⟩]
  · simp only [rt, extension, map_mul, finPart_jAf, infPart_jAf B, mul_one, ← mul_assoc, Subgroup.mul_mem_cancel_right _ hy]
  · by_cases e : ∃ γ, ratF γ * y ∈ K F n M
    · obtain ⟨γ, e⟩ := e
      refine Submodule.subset_span ⟨γ, funext fun g => ?_⟩
      rw [slice, extension_eq h (γ := γ) (by simpa [finPart_jAf, finPart_jArch] using e), (B.parts.2.1 g y).1]
    · rw [show slice (extension χ M) y = 0 from funext fun g => dite_eq_right (by simpa [finPart_jAf, finPart_jArch] using e)]
      exact Submodule.zero_mem _
  · rw [slice, extension_eq h (γ := 1) (by simp [finPart_jArch]), (B.parts.2.1 g 1).1, map_one, one_mul]

theorem family_centre {ω : (InfiniteAdeleSpace F)ˣ →* Circle} (hω : ∀ z g, χ (blockScalarDiagonal n z * g) = ω z * χ g) {φ} (h : φ ∈ family χ M) (a : (Ad F)ˣ) (y) :
    slice (fun g => φ (blockScalarDiagonal n a * g)) y = (ω (Units.map pinf.toMonoidHom a) : ℂ) • slice φ (blockScalarDiagonal n (Units.map finiteAdeleProjection.toMonoidHom a) * y) := by
  funext g
  rw [slice, slice_scalarMatrix B φ]
  refine Submodule.span_induction (p := fun ψ _ => ψ (blockScalarDiagonal n (Units.map pinf.toMonoidHom a) * g) = (ω (Units.map pinf.toMonoidHom a) : ℂ) * ψ g) ?_ (by simp) (fun _ _ _ _ a b => ?_) (fun c _ _ a => ?_) (h.2.2 _)
  · rintro _ ⟨σ, rfl⟩
    beta_reduce
    rw [← hω, ← mul_assoc, ← mul_assoc, scalarDiagonal_mul_comm]
  · rw [Pi.add_apply, Pi.add_apply, a, b, mul_add]
  · rw [Pi.smul_apply, Pi.smul_apply, a, mul_smul_comm]

theorem family_left (c : Central χ) {φ} (h : φ ∈ family χ M) (a : (Ad F)ˣ) : (fun g => φ (blockScalarDiagonal n a * g)) ∈ family χ M := by
  obtain ⟨ω, hω, -⟩ := c
  refine ⟨fun γ g => ?_, fun y hy => funext fun g => ?_, fun y => ?_⟩
  · beta_reduce
    rw [← mul_assoc, scalarDiagonal_mul_comm, mul_assoc, h.1]
  · rw [rt, ← mul_assoc]
    exact congrFun (h.2.1 hy) _
  · rw [family_centre B hω h]
    exact Submodule.smul_mem _ _ (h.2.2 _)

theorem family_aut (S : Slices F n) (hM : M ≠ 0) (c : IsCuspForm χ) {φ} (h : φ ∈ family χ M) : Aut φ ∧ Shares (up χ) φ := by
  obtain ⟨V, hV⟩ := S.space
  have le : Submodule.span ℂ (Set.range fun σ g => χ (arch σ * g)) ≤ V := Submodule.span_le.2 (by
    rintro _ ⟨σ, rfl⟩
    exact (hV _).2 (S.left χ σ c))
  have r (T) (t : IsOperatorAtInfinity T) (e : T (up χ) = 0) : T φ = 0 := by
    have key (y) : T (up (slice φ y)) = 0 := by
      refine Submodule.span_induction (p := fun ψ _ => T (up ψ) = 0) ?_ (t.zero B) (fun _ _ p q a b => ?_) (fun c _ p a => ?_) (h.2.2 y)
      · rintro _ ⟨σ, rfl⟩
        rw [show up (fun g => χ (arch σ * g)) = fun g => up χ (jArch (arch σ) * g) from funext fun g => congrArg χ (by rw [map_mul, infPart_jArch B]), t.left, e]
        rfl
      · exact (t.add _ _ ((hV _).1 (le p)).smooth ((hV _).1 (le q)).smooth).trans (by rw [a, b, add_zero])
      · exact (t.smul c _ ((hV _).1 (le p)).smooth).trans (by rw [a, smul_zero])
    funext g
    rw [← slice_parts B (T φ) g]
    exact congrFun ((t.part φ _).symm.trans (key _)) g
  have a := S.glue φ h.1 ((openLevel_iff φ).2 (mem_of_superset ((isOpen_K hM).mem_nhds (one_mem _)) h.2.1)) (fun y => (hV _).1 (le (h.2.2 y)))
    (kFinite_of B r c.finite.compactFinite) (laplaceFinite_of B r c.laplace)
  exact ⟨a, shares_of B r ((B.smooth φ).1.1 a.finite).1⟩

omit B in
theorem finiteIndex (H : Subgroup (Ad F)ˣ) (o : IsOpen (H : Set (Ad F)ˣ)) (le : GeneralLinearForms.Rx.lat F 1 ≤ H) : H.FiniteIndex := by
  have := (lattice_closed_cocompact F 1 one_pos).2
  have c : Continuous (Subgroup.quotientMapOfLE le) := QuotientGroup.continuous_mk.quotient_lift _
  have : CompactSpace ((Ad F)ˣ ⧸ H) := Function.Surjective.compactSpace c fun q => QuotientGroup.induction_on q fun a => ⟨a, rfl⟩
  have := QuotientGroup.discreteTopology o
  have : Finite ((Ad F)ˣ ⧸ H) := finite_of_compact_of_discrete
  exact H.finiteIndex_of_finite_quotient

omit B in
theorem continuous_character {A R : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Field R] [TopologicalSpace R] [IsTopologicalRing R] (η : A →* R)
    {f : A → R} (c : Continuous f) {x : R} (hx : x ≠ 0) (h : ∀ᶠ a in 𝓝 1, f a = η a * x) : Continuous η :=
  continuous_of_continuousAt_one _ ((c.div_const x).continuousAt.congr (h.mono fun _ => (div_eq_iff hx).2))

end Slicing
open Slicing RamanujanSelberg

theorem s_extend (_m : St_mean) (b : St_basic) (s : St_slices) : St_extend := fun F _ _ n hn χ c => by
  have B := b F n hn
  obtain ⟨M, M0, hM⟩ := invariant hn c
  obtain ⟨mem, one⟩ := extension_mem B hM
  generalize extension χ M = φ at mem one
  obtain rfl | φ0 := eq_or_ne φ 0
  · exact ⟨0, nofun, nofun, one.symm, nofun⟩
  obtain ⟨ω, hω, -⟩ := c.central
  let P := (Units.map (algebraMap F (Ad F)).toMonoidHom).range
  let U := (K F n M).comap ((centre n).comp (Units.map finiteAdeleProjection.toMonoidHom))
  have o : IsOpen ((P ⊔ U : Subgroup _) : Set (Ad F)ˣ) := Subgroup.isOpen_mono le_sup_right ((isOpen_K M0).preimage (continuous_scalarMatrix₅.comp (continuous_finiteProjection₃.units_map _)))
  have := finiteIndex _ o (sup_le_sup_left (Subgroup.zpowers_le.2 (by
    show centre n (Units.map finiteAdeleProjection.toMonoidHom _) ∈ K F n M
    rw [show Units.map finiteAdeleProjection.toMonoidHom (GeneralLinearForms.RankinSelbergDefinitions.zr F 1) = 1 from Units.ext (DFunLike.ext _ _ ((GeneralLinearForms.Main.Top.adelic_analysis_logarithm_statement F).zr 1).2.2), map_one]
    exact one_mem _)) _)
  have rat (x : Fˣ) (g) : φ (centre n (Units.map (algebraMap F (Ad F)).toMonoidHom x) * g) = φ g := (congrArg (fun k => φ (k * g)) (map_scalarDiagonal₃ _ x).symm).trans (mem.1 _ g)
  obtain ⟨r, ψ, η, e, h⟩ := split (centre n) φ0 (P ⊔ U) fun a ha => by
    obtain ⟨_, ⟨x, rfl⟩, u, hu, rfl⟩ := Subgroup.mem_sup.1 ha
    refine ⟨ω (Units.map GeneralLinearForms.RankinSelbergDefinitions.pinf.toMonoidHom u), fun g => ?_⟩
    rw [map_mul, mul_assoc, rat]
    show φ (blockScalarDiagonal n u * g) = _
    rw [← slice_parts B (fun g => φ (blockScalarDiagonal n u * g)), family_centre B hω mem, scalarDiagonal_mul_comm, ← slice_parts B φ g]
    refine congrArg (_ * ·) (Eq.trans ?_ (congrFun (mem.2.1 hu) _))
    rw [slice, AutomorphicRepresentation.rt, map_mul, mul_assoc]
    rfl
  obtain ⟨g, hg⟩ := Function.ne_iff.1 φ0
  obtain ⟨sm, lev, -⟩ := (B.smooth φ).1.1 (family_aut B (s F n hn) M0 c mem).1.finite
  refine ⟨r, ψ, η, ?_, fun i => ?_⟩
  · rw [← one, e]
    exact funext fun g => by simp only [slice, Finset.sum_apply]
  obtain ⟨sp, un, ch, on⟩ := h i
  have a := family_aut B (s F n hn) M0 c (Submodule.span_le.2 (by
    rintro _ ⟨a, rfl⟩
    exact family_left B c.central mem a) sp)
  refine ⟨a.1, ⟨?_, un, fun x => mul_right_cancel₀ hg ?_⟩, ch, a.2⟩
  · have : IsTopologicalRing ℂ := NonUnitalSeminormedRing.toIsTopologicalRing
    exact continuous_character _ (((B.smooth φ).2.2.1 sm lev).comp (continuous_scalarMatrix₅.mul (continuous_const (y := g)))) hg
      (mem_of_superset (o.mem_nhds (one_mem _)) fun a ha => on a ha g)
  · rw [← on _ (Subgroup.mem_sup_left ⟨x, rfl⟩), rat, one_mul]

end MainClauses.ArithmeticGeometry.Congruence
