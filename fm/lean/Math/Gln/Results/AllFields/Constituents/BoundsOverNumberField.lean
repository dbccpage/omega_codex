import Gln.Results.AllFields.OpenVarieties.Models
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.Dimension

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory UnitarySimilitudeShimura ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace MainClauses.ArithmeticGeometry.FiniteType

open Mixed (OperatorSpace)

theorem IsCharacter.map {G G' E E' : Type} [Group G] [Group G'] [Field E] [Field E'] (φ : E →+* E') (θ : G' →* G) {χ : G → E} {χ' : G' → E'}
    (same : ∀ g, χ' g = φ (χ (θ g))) (h : IsCharacter χ) : IsCharacter χ' := by
  obtain ⟨n, ρ, h⟩ := h
  exact ⟨n, (Matrix.GeneralLinearGroup.map φ).comp (ρ.comp θ), fun g => (same g).trans ((congrArg φ (h _)).trans (AddMonoidHom.map_trace φ _))⟩

def Piece.along {K K' : Type} [Field K] [Field K'] (s : K' ≃+* K) (t : Piece K) : Piece K' :=
  ⟨t.Y, t.g ≫ spectrumMap₂ s.toRingHom, t.e, t.b, t.m, Field.Geometry.variety s t.variety⟩

theorem IsBounded.map {K K' G G' : Type} [Field K] [Field K'] [Group G] [Group G'] {E E' : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Type}
    [∀ (ℓ : ℕ) [Fact ℓ.Prime], Field (E ℓ)] [∀ (ℓ : ℕ) [Fact ℓ.Prime], Field (E' ℓ)] (φ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], E ℓ →+* E' ℓ) (θ : G' →* G) (s : K' ≃+* K)
    {p q p' q' : Prop} {d : ℕ} {χ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℕ → G → E ℓ} {ψ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Piece K → G → E ℓ}
    {χ' : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℕ → G' → E' ℓ} {ψ' : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Piece K' → G' → E' ℓ} (hp : p' → p) (hq : q' → q)
    (hχ : ∀ (ℓ : ℕ) [Fact ℓ.Prime] i g, χ' ℓ i g = φ ℓ (χ ℓ i (θ g))) (hψ : ∀ (ℓ : ℕ) [Fact ℓ.Prime] t g, ψ' ℓ (t.along s) g = φ ℓ (ψ ℓ t (θ g)))
    (h : IsBounded p q d χ ψ) : IsBounded p' q' d χ' ψ' := by
  obtain ⟨L, L', C, fits, low, h⟩ := h
  refine ⟨fun i => (L i).map (Piece.along s), fun i => (L' i).map (Piece.along s), C.map fun t => (t.1.along s, t.2),
    fun i => List.forall_mem_map.2 fun t m => ?_, fun i => List.forall_mem_map.2 fun t m x => low i t m (hq x), fun ℓ _ => ⟨fun i => ?_, fun g => ?_⟩⟩
  · obtain ⟨a, b, c, e, z⟩ := fits i t m
    exact ⟨a, b, c, e, fun x => z (hp x)⟩
  · have same (l : List (Piece K)) (g) : ((l.map (Piece.along s)).map (ψ' ℓ · g)).sum - χ' ℓ i g = φ ℓ ((l.map (ψ ℓ · (θ g))).sum - χ ℓ i (θ g)) := by
      simp only [map_sub, map_list_sum, List.map_map, Function.comp_def, hχ, hψ]
    exact ⟨((h ℓ).1 i).1.map (φ ℓ) θ (same _), ((h ℓ).1 i).2.map (φ ℓ) θ (same _)⟩
  · simpa only [map_sum, map_mul, map_pow, map_neg, map_one, map_intCast, map_list_sum, List.map_map, Function.comp_def, hχ, hψ] using congrArg (φ ℓ) ((h ℓ).2 (θ g))

namespace BoundOver

variable {F : Type} [Field F] {X : Scheme.{0}} (ℓ : ℕ) [Fact ℓ.Prime]

def total (f : X ⟶ Spec (.of F)) (i : ℕ) : OperatorSpace Gal(AlgebraicClosure F/F) ℚ_[ℓ] := ⟨(EtaleCohomologyTheory.W ℓ).H (bc f (algebraMap F (AlgebraicClosure F))) i,
  fun g => (EtaleCohomologyTheory.W ℓ).pull (galMap f (algebraMap F (AlgebraicClosure F)) (g : AlgebraicClosure F →+* AlgebraicClosure F)) i⟩

def twisted (t : Piece F) (g : Gal(AlgebraicClosure F/F)) : PadicAlgCl ℓ := tateCharacter F ℓ t.m g * algebraMap ℚ_[ℓ] _ (character (total ℓ t.g t.b) g)

theorem character_eq {G : Type} [Group G] {r : ℕ} {A : OperatorSpace G ℚ_[ℓ]} {ρ : G →* GL (Fin r) (PadicAlgCl ℓ)} (h : A.HasMatrix ρ) (g : G) :
    algebraMap ℚ_[ℓ] _ (character A g) = (ρ g).val.trace := by
  obtain ⟨b, hb⟩ := h
  rw [hb, character, LinearMap.trace_eq_matrix_trace _ b]
  exact AddMonoidHom.map_trace _ _

open Field.Geometry in
theorem along_iso {G G' : Type} (θ : G → G') {Y : Scheme.{0}} (c : X ≅ Y) (u : G → (X ⟶ X)) (u' : G' → (Y ⟶ Y)) (key : ∀ g, u g ≫ c.hom = c.hom ≫ u' (θ g)) (i : ℕ) :
    Along θ ⟨(EtaleCohomologyTheory.W ℓ).H Y i, fun g => (EtaleCohomologyTheory.W ℓ).pull (u' g) i⟩ ⟨(EtaleCohomologyTheory.W ℓ).H X i, fun g => (EtaleCohomologyTheory.W ℓ).pull (u g) i⟩ := by
  have comm (g) : (EtaleCohomologyTheory.W ℓ).pull c.hom i ∘ₗ (EtaleCohomologyTheory.W ℓ).pull (u' (θ g)) i = (EtaleCohomologyTheory.W ℓ).pull (u g) i ∘ₗ (EtaleCohomologyTheory.W ℓ).pull c.hom i := by rw [← pull_comp, ← pull_comp, key]
  exact ⟨LinearEquiv.ofLinearMap ((EtaleCohomologyTheory.W ℓ).pull c.hom i) ((EtaleCohomologyTheory.W ℓ).pull c.inv i) (by rw [← pull_comp, c.hom_inv_id, pull_id])
    (by rw [← pull_comp, c.inv_hom_id, pull_id]), fun g => LinearMap.congr_fun (comm g)⟩

variable {k : CharactersWithLocalConditions.Fld} {σ : k ≃+* F} {θ : Gal(CharactersWithLocalConditions.Qb/k) ≃* Gal(AlgebraicClosure F/F)} (chart : Field.IsChart σ θ)
include chart

theorem along (f : X ⟶ Spec (.of k)) (i : ℕ) : Along θ (total ℓ (f ≫ spectrumMap₂ σ.symm.toRingHom) i) (Mixed.cohomology f ℓ i) := by
  obtain ⟨J, hJ, hθ⟩ := Field.Galois.Along.symm chart
  obtain ⟨c, key⟩ := Field.Geometry.fibre σ.symm J hJ f
  rw [total, Mixed.cohomology]
  exact along_iso ℓ θ c (Mixed.gal f) _ (fun g => key (θ g) g fun z => by rw [← hθ, θ.symm_apply_apply]) i

theorem tate [NumberField F] (m : ℤ) (g) : tateCharacter F ℓ m (θ g) = algebraMap ℚ_[ℓ] _ ((Mixed.cyclotomic k ℓ g)⁻¹ ^ m) := by
  rw [tateCharacter, Field.Galois.Along.cyclotomic chart, map_zpow₀, map_inv₀, inv_zpow', IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)]
  rfl

theorem twisted_along [NumberField F] (t : Piece k) (g) :
    twisted ℓ (t.along σ.symm) (θ g) = algebraMap ℚ_[ℓ] _ (character (Mixed.negTateTwist (Mixed.cohomology t.g ℓ t.b) t.m) g) := by
  refine (congrArg₂ (· * algebraMap ℚ_[ℓ] _ ·) (tate ℓ chart t.m g) ((along ℓ chart t.g t.b).character g)).trans ((map_mul _ _ _).symm.trans (congrArg _ ?_))
  exact (map_smul (LinearMap.trace ℚ_[ℓ] (Mixed.cohomology t.g ℓ t.b).V) _ _).symm

end BoundOver

open BoundOver in
theorem boundOver (M : St_Move) (B : St_Bound) : St_BoundOver := fun F _ _ => by
  obtain ⟨k, _, σ, θ, chart⟩ := Move.exists_chart F
  refine ⟨twisted, fun ℓ _ t r ρ ⟨ρ₀, coh, tw⟩ g => ?_, fun X f U ⟨a, b, c⟩ => ⟨?_, fun d hd => ?_⟩⟩
  · rw [tw, Matrix.trace_smul, twisted, character_eq ℓ (A := total ℓ t.g t.b) coh, smul_eq_mul]
  · exact (Proper.Dimension.finite f).imp fun d h => U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans h
  · have := Field.Geometry.isIso σ
    have fin : Mixed.IsSeparatedOfFiniteType (f ≫ spectrumMap₂ σ.toRingHom) := ⟨inferInstance, inferInstance, inferInstance⟩
    refine (B k X (Field.toModel f σ) U d fin hd).map (fun ℓ _ => algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) θ.symm.toMonoidHom σ.symm
      (fun _ => inferInstanceAs (IsProper (f ≫ spectrumMap₂ σ.toRingHom))) (fun ⟨_, e⟩ => ⟨inferInstanceAs (Smooth (f ≫ spectrumMap₂ σ.toRingHom)), e⟩)
      (fun ℓ _ i g => congrArg _ ?_) fun ℓ _ t g => ?_
    · exact (congrArg _ (θ.apply_symm_apply g).symm).trans (Along.character (M F k σ θ chart X f U ℓ i) (θ.symm g))
    · exact (congrArg _ (θ.apply_symm_apply g).symm).trans (twisted_along ℓ chart t (θ.symm g))

end MainClauses.ArithmeticGeometry.FiniteType
