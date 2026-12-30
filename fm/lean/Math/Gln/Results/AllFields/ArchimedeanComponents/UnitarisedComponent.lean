import Gln.Results.AllFields.ArchimedeanComponents.Steps
import Gln.Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement

set_option autoImplicit false

open Set Filter Matrix
open scoped InnerProductSpace

noncomputable section
namespace MainClauses.ArithmeticGeometry.Infinity
open SymplecticTransfer (URep)
open LocalHarmonicAnalysis (UnitaryContinuousRep)
open AutomorphicRepresentation (UnitaryMatrices rt)
open RamanujanSelberg (lie)
open ContinuousLinearMap (adjoint)

namespace Comp
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {σ σ' : URep (GL (Fin n) 𝕜)}

theorem finite_map (A : σ.E →L[ℂ] σ'.E) (h : ∀ g u, A (σ.ρ g u) = σ'.ρ g (A u)) {u : σ.E} (hu : u ∈ finite σ) :
    A u ∈ finite σ' :=
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => σ.ρ k u) '' UnitaryMatrices n 𝕜)) := hu
  Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => σ.ρ k u) '' UnitaryMatrices n 𝕜)).map A.toLinearMap)
    (Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact ⟨_, Submodule.subset_span ⟨k, hk, rfl⟩, h k u⟩))

theorem acts_map (A : σ.E →L[ℂ] σ'.E) (h : ∀ g u, A (σ.ρ g u) = σ'.ρ g (A u)) {X : Matrix (Fin n) (Fin n) 𝕜} {u u' : σ.E}
    (hu : Acts σ X u u') : Acts σ' X (A u) (A u') :=
  ((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hu).congr_of_eventuallyEq (.of_forall fun _ => (h _ u).symm)

variable {H : Type} [Group H] {j : GL (Fin n) 𝕜 →* H} {V : Submodule ℂ (H → ℂ)} {R : UnitaryContinuousRep (GL (Fin n) 𝕜)}
  {i : (H → ℂ) →ₗ[ℂ] R.E}

theorem mapTo_comp (A : σ.E →L[ℂ] σ'.E) (h : ∀ g u, A (σ.ρ g u) = σ'.ρ g (A u)) {T : σ'.E →ₗ[ℂ] (H → ℂ)}
    (hT : MapTo σ' j V T) : MapTo σ j V (T ∘ₗ A.toLinearMap) := fun u hu =>
  have a := hT _ (finite_map A h hu)
  ⟨a.1, fun k hk => (congrArg T (h k u)).trans (a.2.1 k hk), fun X _ e => a.2.2 X _ (acts_map A h e)⟩

theorem spans_of (h : Spans σ j V) (e : Equivalent σ σ') : Spans σ' j V := by
  obtain ⟨e, he⟩ := e
  refine le_trans h (Submodule.span_mono ?_)
  rintro _ ⟨T, hT, u, hu, rfl⟩
  refine ⟨_, mapTo_comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap (fun g v => ?_) hT, e u,
    finite_map e.toContinuousLinearEquiv.toContinuousLinearMap he hu, congrArg T (e.symm_apply_apply u)⟩
  show e.symm (σ'.ρ g v) = σ.ρ g (e.symm v)
  exact e.injective (by rw [he, e.apply_symm_apply, e.apply_symm_apply])

theorem weak (U : Unitarised j V R i) {T : σ.E →ₗ[ℂ] (H → ℂ)} (hT : MapTo σ j V T) : WeakMap σ R (i ∘ₗ T) := fun u hu =>
  have a := hT u hu
  ⟨fun k hk => (congrArg i (a.2.1 k hk)).trans (U.compact _ a.1 k hk), fun X u' e y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, a.2.2 X u' e]; exact U.der _ a.1 X y⟩

theorem pick (U : Unitarised j V R i) (h : Spans σ j V) {φ : H → ℂ} (hφ : φ ∈ V) (h0 : φ ≠ 0) :
    ∃ T, MapTo σ j V T ∧ ∃ u ∈ finite σ, ⟪i φ, i (T u)⟫_ℂ ≠ 0 := by
  by_contra c
  refine h0 (U.inj φ hφ (inner_self_eq_zero (𝕜 := ℂ).1 ?_))
  refine (Submodule.span_le (p := LinearMap.ker ((innerSL ℂ (i φ)).toLinearMap ∘ₗ i))).2 ?_ (h hφ)
  rintro _ ⟨T, hT, u, hu, rfl⟩
  exact by_contra fun z => c ⟨T, hT, u, hu, z⟩

theorem adj_comp {S : σ.E →L[ℂ] R.E} {S' : σ'.E →L[ℂ] R.E} (h : ∀ g u, S (σ.ρ g u) = R.ρ g (S u))
    (h' : ∀ g u, S' (σ'.ρ g u) = R.ρ g (S' u)) (g : GL (Fin n) 𝕜) (u : σ.E) :
    (adjoint S' ∘L S) (σ.ρ g u) = σ'.ρ g ((adjoint S' ∘L S) u) :=
  (congrArg (adjoint S') (h g u)).trans (LocalHarmonicAnalysis.adj_tw S' _ _ (h' g) _)

theorem acts_adj (U : Unitarised j V R i) {S : σ.E →L[ℂ] R.E} (h : ∀ g u, S (σ.ρ g u) = R.ρ g (S u)) {φ : H → ℂ} (hφ : φ ∈ V)
    {X : Matrix (Fin n) (Fin n) 𝕜} {u' : σ.E} (e : Acts σ X (adjoint S (i φ)) u') : u' = adjoint S (i (lie j X φ)) :=
  ext_inner_left ℂ fun y => by
    have a := (hasDerivAt_const (0 : ℝ) y).inner ℂ e
    rw [inner_zero_left, add_zero] at a
    rw [ContinuousLinearMap.adjoint_inner_right]
    refine a.unique ((U.der φ hφ X (S y)).congr_of_eventuallyEq (.of_forall fun t => ?_))
    show ⟪y, σ.ρ (AutomorphicRepresentationsGL.matrixExpGL X t) (adjoint S (i φ))⟫_ℂ = ⟪S y, R.ρ (AutomorphicRepresentationsGL.matrixExpGL X t) (i φ)⟫_ℂ
    rw [← LocalHarmonicAnalysis.adj_tw S _ _ (h _), ContinuousLinearMap.adjoint_inner_right]
end Comp
open _root_.MainClauses.ArithmeticGeometry.Infinity.Comp

theorem s_component (_b : St_bridge) (m : St_module) (e : St_extend) (s : St_schur) : St_component :=
  fun 𝕜 _ n hn H _ j V R i σ U hσ => by
  have ex : ∀ (σ : URep (GL (Fin n) 𝕜)) T, MapTo σ j V T → ∃ S : σ.E →L[ℂ] R.E, (∀ g u, S (σ.ρ g u) = R.ρ g (S u)) ∧
      ∀ u ∈ finite σ, S u = i (T u) := fun σ T hT => e 𝕜 n hn σ R _ (weak U hT)
  obtain ⟨φ, hφ, φ0⟩ := (Submodule.ne_bot_iff _).1 U.ne
  obtain ⟨T, hT, u, hu, u0⟩ := pick U hσ hφ φ0
  obtain ⟨S, S1, S2⟩ := ex σ T hT
  refine ⟨fun σ' => ⟨fun h' => ?_, spans_of hσ⟩, fun T T' hT hT' => ?_, fun M => ⟨?_, ?_⟩⟩
  · obtain ⟨T', hT', u', hu', z⟩ := pick U h' (hT u hu).1 fun z => u0 (by rw [z, map_zero, inner_zero_right])
    obtain ⟨S', S1', S2'⟩ := ex σ' T' hT'
    refine (s 𝕜 n hn σ).2 σ' _ (adj_comp S1 S1') fun o => z ?_
    rw [← S2 u hu, ← S2' u' hu', ← ContinuousLinearMap.adjoint_inner_left,
      show adjoint S' (S u) = 0 from DFunLike.congr_fun o u, inner_zero_left]
  · obtain ⟨S, S1, S2⟩ := ex σ T hT
    obtain ⟨S', S1', S2'⟩ := ex σ T' hT'
    obtain ⟨c, -, hc⟩ := LocalHarmonicAnalysis.hom_inner (A := σ) (π := R) (j := MonoidHom.id _) (T := S') (T' := S) S1' S1
    exact ⟨c, fun u hu v hv g => by rw [← S2 u hu, ← S2' v hv, ← S1, hc]; rfl⟩
  · rintro ⟨P, ⟨f, hf, f0⟩, hP⟩
    obtain ⟨T, hT, u, hu, z⟩ := pick U hσ (hP f hf).1 f0
    obtain ⟨S, S1, S2⟩ := ex σ T hT
    have hc := (m 𝕜 n hn σ).1
    obtain ⟨Q, hQ⟩ := hc.subspace
    have fin : ∀ ψ ∈ V, adjoint S (i ψ) ∈ finite σ := fun ψ hψ => hQ.ge
      ((Submodule.span_le (p := Q.comap ((adjoint S).toLinearMap ∘ₗ i))).2 (by
        rintro _ ⟨T', hT', v, hv, rfl⟩
        obtain ⟨S', S1', S2'⟩ := ex σ T' hT'
        show adjoint S (i (T' v)) ∈ Q
        rw [← S2' v hv]
        exact hQ.le (finite_map _ (adj_comp S1' S1) hv)) (hσ hψ))
    refine ⟨(adjoint S).toLinearMap ∘ₗ i ∘ₗ P, fun f hf => ⟨fin _ (hP f hf).1, fun k hk => ?_, fun X => ?_⟩, f, hf, fun o => z ?_⟩
    · show adjoint S (i (P (rt k f))) = σ.ρ k (adjoint S (i (P f)))
      rw [(hP f hf).2.1 k hk, U.compact _ (hP f hf).1 k hk, LocalHarmonicAnalysis.adj_tw S _ _ (S1 k)]
    · show Acts σ X (adjoint S (i (P f))) (adjoint S (i (P (lie (.id _) X f))))
      obtain ⟨u', -, a⟩ := (hc.stable _ (fin _ (hP f hf).1)).2 X
      rw [(hP f hf).2.2 X, ← acts_adj U S1 (hP f hf).1 a]; exact a
    · rw [← S2 u hu, ← ContinuousLinearMap.adjoint_inner_left, show adjoint S (i (P f)) = 0 from o, inner_zero_left]
  · rintro ⟨P, hP, f, hf, f0⟩
    refine ⟨T ∘ₗ P, ⟨f, hf, fun o => u0 ?_⟩, fun f hf => ?_⟩
    · have := LocalHarmonicAnalysis.hom_zero (A := σ) (π := R) (j := MonoidHom.id _) (T := S) S1 f0 (by
        rw [S2 _ (hP f hf).1, show T (P f) = 0 from o, map_zero])
      rw [← S2 u hu, this, _root_.zero_apply, inner_zero_right]
    · have a := hT _ (hP f hf).1
      exact ⟨a.1, fun k hk => (congrArg T ((hP f hf).2.1 k hk)).trans (a.2.1 k hk), fun X => a.2.2 X _ ((hP f hf).2.2 X)⟩

end MainClauses.ArithmeticGeometry.Infinity
