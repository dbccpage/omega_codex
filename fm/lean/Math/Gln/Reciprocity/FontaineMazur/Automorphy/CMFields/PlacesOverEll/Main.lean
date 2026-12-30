import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Existence
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Block
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.Separation
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.Pure

open NumberField Filter Topology
open scoped Pointwise

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Completion Parameters Local.Parameters

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ w r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {π : AutomorphicRepresentationsGL.UC F} {v : Place F}
  (ρ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ))

namespace Above

theorem matrixOf_inclusion (g : Gal(CharactersWithLocalConditions.Qb/F)) : matrixOf ρ (inclusion CharactersWithLocalConditions.Qb F g) = (ρ g).val :=
  (AlgEquiv.restrictScalars_injective ℚ).extend_apply _ _ g

theorem isExtended_matrixOf : IsExtended (galois F) (matrixOf ρ) := by
  refine ⟨fun _ no => Function.extend_apply' _ _ _ no, (matrixOf_inclusion ρ 1).trans (by simp), ?_⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← map_mul, matrixOf_inclusion, matrixOf_inclusion, matrixOf_inclusion, map_mul, Units.val_mul]

theorem extendedTrace_eq_trace : extendedTrace ρ = fun g => (matrixOf ρ g).trace := funext fun g => by
  rcases em (g ∈ galois F) with ⟨g, rfl⟩ | no
  · rw [matrixOf_inclusion, extendedTrace_inclusion]
  · rw [extendedTrace_of_notMem ρ g no, (isExtended_matrixOf ρ).zero g no, Matrix.trace_zero]

theorem exists_deg_neg (x : WeilDeligneTheory.Pt) : ∃ g : x.W, WeilDeligneTheory.deg x.k x.P g < 0 := ⟨⟨_, (WeilDeligneTheory.weil.phi x).1⟩, (WeilDeligneTheory.weil.phi x).2.1.trans_lt (by decide)⟩

end Above

variable {ρ} [Borrowed] [Transfers] [Inputs.EllipticCurves] [Correspondence] [Modularity]

open Above in
set_option synthInstance.maxHeartbeats 200000 in
theorem IsAttached.matchesAbove (h : IsAttached σ.toRingHom w (extendedTrace ρ) π) (hF : IsTotallyReal F ∨ IsCMField F) (cont : Continuous ρ)
    (deRham : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ ρ) (eq : v.residueChar = ℓ) : MatchesAbove σ.toRingHom ρ w ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) := by
  rw [extendedTrace_eq_trace] at h
  obtain ⟨bad, ar⟩ := h.choose_spec.1.1
  have := ar.finiteIndex
  have := Fintype.ofFinite (CharactersWithLocalConditions.G ⧸ galois F)
  have := Classical.decEq (CharactersWithLocalConditions.G ⧸ galois F)
  have hM := isExtended_matrixOf ρ
  have le := (galois_eq F).ge
  have a : AtEll.IsAdmissible hM.induced := fun y z => entry_mem (f := (matrixOf ρ · y.2 z.2)) cont deRham
    (fun g => congrFun₂ (matrixOf_inclusion ρ g) _ _) (fun g no => congrFun₂ (hM.zero g no) _ _) y.1.out⁻¹ z.1.out
  refine ⟨exists_isFontaine _ ?_ a (hM.onto_mul_into 1) (fun g m => hM.onto_mul_induced (le m)) fun g m => ?_, fun V hV => ?_⟩
  · exact map_natCast (algebraMap (𝓞 F) CharactersWithLocalConditions.Zb) ℓ ▸ (WeilDeligneTheory.ptV F v).ov.ge ((Completion.natCast_mem_iff v ℓ).2 eq.dvd)
  · have := hM.induced_mul_into (x := 1) (g := g)
    rw [inv_one, one_mul, mul_one] at this
    exact this (le m)
  obtain ⟨x, carries⟩ := exists_carries_place v
  obtain ⟨E, frame, block⟩ := hM.exists_block (v := WeilDeligneTheory.ptV F v) ar.isOpen le a (hM.trace_induced ▸ ar.induce) hV carries eq
  refine isParameterOf_of_bound σ V ((h.tempered hF).1 v) w (fun g neg => ?_) ((exists_deg_neg _).imp fun g neg => ⟨neg, ?_⟩)
  all_goals obtain ⟨j, φ, pos, deg, same, size, norm⟩ := carries.exists_degree g.2 neg
  · have key := h.parameterTrace_eq_of_twists_cm hF (t := fun y φ => partialTrace frame (projector _ (Fin r) y) j (E.lift φ))
      (fun y => ((continuous_partialTrace frame _ j).comp E.continuous_lift).continuousOn)
      (fun χ hχ ⟨_, twisted⟩ P belongs φ deg => hM.trace_twist ar.isOpen (isComplete _) E a frame hχ twisted belongs pos deg)
      carries deg (same ▸ mem_galois_of_mem_weil g.2)
    rwa [(block g j φ pos deg same).1, same, div_eq_mul_inv, ← norm] at key
  · have key := (block g j φ pos deg same).2 σ.toRingHom
    rwa [← size] at key

end FontaineMazurTheory.Automorphy.CMFields
