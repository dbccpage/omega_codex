import Gln.Results.AllFields.ArchimedeanComponents.Steps

set_option autoImplicit false

open Matrix
open scoped InnerProductSpace

noncomputable section
namespace MainClauses.ArithmeticGeometry.Infinity
open SymplecticTransfer (URep)
open AutomorphicRepresentationsGL (UnitaryMaximalCompact matrixExpGL)
open LocalHarmonicAnalysis.NumberFieldFlath (KFiniteVectorSpace DL hasDerivAt_lieAction kV cf rt_cf_eq_cf_kV matrixCoefficient_injective Ch)
open LocalHarmonicAnalysis.Lr (MatrixCoefficientModule)
open AutomorphicRepresentation (UnitaryMatrices)

namespace Bridge
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (σ : URep (GL (Fin n) 𝕜))

theorem mem_maximalCompact_iff₈ {k : GL (Fin n) 𝕜} : k ∈ UnitaryMatrices n 𝕜 ↔ k ∈ UnitaryMaximalCompact 𝕜 (Fin n) :=
  Matrix.mem_unitaryGroup_iff'.trans AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.symm

theorem unitary_eq_maximalCompact : (UnitaryMaximalCompact 𝕜 (Fin n) : Set (GL (Fin n) 𝕜)) = UnitaryMatrices n 𝕜 := Set.ext fun _ => mem_maximalCompact_iff₈.symm

theorem finite_eq : finite σ = (KFiniteVectorSpace σ : Set σ.E) := by
  unfold finite
  rw [← unitary_eq_maximalCompact]
  rfl

theorem mem_finite {u : σ.E} : u ∈ finite σ ↔ u ∈ KFiniteVectorSpace σ := by rw [finite_eq]; rfl

theorem acts_iff (X : Matrix (Fin n) (Fin n) 𝕜) (u : KFiniteVectorSpace σ) (u' : σ.E) : Acts σ X u.1 u' ↔ u' = (DL σ X u).1 :=
  ⟨fun h => HasDerivAt.unique h (hasDerivAt_lieAction σ X u), fun h => h ▸ hasDerivAt_lieAction σ X u⟩

theorem one_isCharacter : Ch (1 : GL (Fin n) 𝕜 → ℂ) := ⟨AutomorphicRepresentationsGL.Loc.smoothG_const 1, by simp, by simp⟩

theorem hasDerivAt_matrixCoefficient (a : σ.E) (X : Matrix (Fin n) (Fin n) 𝕜) (u : KFiniteVectorSpace σ) (g : GL (Fin n) 𝕜) :
    HasDerivAt (fun t : ℝ => cf σ 1 a u (g * matrixExpGL X t)) (cf σ 1 a (DL σ X u) g) 0 := by
  have h := (hasDerivAt_const (0 : ℝ) (σ.ρ g⁻¹ a)).inner ℂ (hasDerivAt_lieAction σ X u)
  refine (h.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_
  · show 1 * ⟪a, σ.ρ (g * _) u.1⟫_ℂ = ⟪σ.ρ g⁻¹ a, _⟫_ℂ
    rw [LocalHarmonicAnalysis.NumberFieldFlath.in_inv, inv_inv, (LocalHarmonicAnalysis.ur σ).mul, one_mul]
  · show _ = 1 * ⟪a, σ.ρ g (DL σ X u).1⟫_ℂ
    rw [inner_zero_left, add_zero, LocalHarmonicAnalysis.NumberFieldFlath.in_inv, inv_inv, one_mul]

variable (a : σ.E) (P : Submodule ℂ (GL (Fin n) 𝕜 → ℂ))

theorem exists_isLieCompactModuleMap_of_mapFrom (T : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] σ.E) (hT : MapFrom σ P T) :
    ∃ T', AutomorphicRepresentationsGL.IsGKModuleMap (.id _) P (MatrixCoefficientModule σ a) T' ∧ ∀ f ∈ P, ∃ u : KFiniteVectorSpace σ, T f = u.1 ∧ T' f = cf σ 1 a u := by
  obtain ⟨s, hs⟩ := (KFiniteVectorSpace σ).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have hs' : ∀ u : KFiniteVectorSpace σ, s u.1 = u := DFunLike.congr_fun hs
  have key : ∀ f (u : KFiniteVectorSpace σ), T f = u.1 → (cf σ 1 a ∘ₗ s ∘ₗ T) f = cf σ 1 a u := fun f u e => by
    show cf σ 1 a (s (T f)) = _
    rw [e, hs']
  refine ⟨cf σ 1 a ∘ₗ s ∘ₗ T, fun f hf => ?_, fun f hf => ⟨⟨T f, (mem_finite σ).1 (hT f hf).1⟩, rfl, key _ _ rfl⟩⟩
  obtain ⟨h1, h2, h3⟩ := hT f hf
  let u : KFiniteVectorSpace σ := ⟨T f, (mem_finite σ).1 h1⟩
  rw [key f u rfl]
  refine ⟨⟨u, rfl⟩, fun k hk => ?_, fun X g => ?_⟩
  · exact (key _ (kV σ hk u) (h2 k (mem_maximalCompact_iff₈.2 hk))).trans (rt_cf_eq_cf_kV σ one_isCharacter a hk u).symm
  · rw [key (AutomorphicRepresentationsGL.lieDerivativeAlong (.id _) X f) (DL σ X u) ((acts_iff σ X u _).1 (h3 X))]
    exact hasDerivAt_matrixCoefficient σ a X u g

variable {a} in
theorem exists_mapFrom_of_isLieCompactModuleMap (ha : a ≠ 0) (T' : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] (GL (Fin n) 𝕜 → ℂ)) (hT : AutomorphicRepresentationsGL.IsGKModuleMap (.id _) P (MatrixCoefficientModule σ a) T') :
    ∃ T, MapFrom σ P T ∧ ∀ f ∈ P, ∃ u : KFiniteVectorSpace σ, T f = u.1 ∧ T' f = cf σ 1 a u := by
  obtain ⟨s, hs⟩ := (cf σ 1 a).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (matrixCoefficient_injective σ one_isCharacter ha))
  have hs' : ∀ u : KFiniteVectorSpace σ, s (cf σ 1 a u) = u := DFunLike.congr_fun hs
  have key : ∀ f (u : KFiniteVectorSpace σ), T' f = cf σ 1 a u → ((KFiniteVectorSpace σ).subtype ∘ₗ s ∘ₗ T') f = u.1 := fun f u e => by
    show (s (T' f)).1 = _
    rw [e, hs']
  refine ⟨(KFiniteVectorSpace σ).subtype ∘ₗ s ∘ₗ T', fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨⟨u, e⟩, h2, h3⟩ := hT f hf
    rw [key f u e.symm]
    rw [← e] at h2 h3
    refine ⟨(mem_finite σ).2 u.2, fun k hk => ?_, fun X => (acts_iff σ X u _).2 ?_⟩
    · exact key _ (kV σ (mem_maximalCompact_iff₈.1 hk) u) ((h2 k (mem_maximalCompact_iff₈.1 hk)).trans (rt_cf_eq_cf_kV σ one_isCharacter a _ u))
    · exact key _ _ (funext fun g => (h3 X g).unique (hasDerivAt_matrixCoefficient σ a X u g))
  · obtain ⟨u, e⟩ := (hT f hf).1
    exact ⟨u, key f u e.symm, e.symm⟩

end Bridge

open Bridge in
theorem s_bridge : St_bridge := fun 𝕜 _ n _ σ => ⟨finite_eq σ, acts_iff σ, fun a ha P => ⟨exists_isLieCompactModuleMap_of_mapFrom σ a P, exists_mapFrom_of_isLieCompactModuleMap σ P ha, by
  constructor
  · rintro ⟨T, hT, f, hf, f0⟩
    obtain ⟨T', h1, h2⟩ := exists_isLieCompactModuleMap_of_mapFrom σ a P T hT
    obtain ⟨u, e1, e2⟩ := h2 f hf
    refine ⟨T', h1, f, hf, fun z => f0 ?_⟩
    rw [e1, matrixCoefficient_injective σ one_isCharacter ha (e2.symm.trans (z.trans (map_zero _).symm))]
    rfl
  · rintro ⟨T', hT, f, hf, f0⟩
    obtain ⟨T, h1, h2⟩ := exists_mapFrom_of_isLieCompactModuleMap σ P ha T' hT
    obtain ⟨u, e1, e2⟩ := h2 f hf
    refine ⟨T, h1, f, hf, fun z => f0 ?_⟩
    rw [e2, show u = 0 from Subtype.ext (e1.symm.trans z), map_zero]⟩⟩

end MainClauses.ArithmeticGeometry.Infinity
