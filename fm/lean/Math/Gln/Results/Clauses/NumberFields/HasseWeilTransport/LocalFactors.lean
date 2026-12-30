import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Defs
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.EntireHalfPlaneFactors

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Topology Complex InfinitePlace
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Field
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentationsGL (RP CP plE)
open LocalLanglandsTheory (Completes)

namespace LocalFactorTransport
section
variable {K F : Type} [Field K] [Field F] (σ : K ≃+* F)

def infinitePlaceEquiv : InfinitePlace K ≃ InfinitePlace F where
  toFun v := v.comap σ.symm.toRingHom
  invFun v := v.comap σ.toRingHom
  left_inv v := congrArg v.comap σ.symm_toRingHom_comp_toRingHom
  right_inv v := congrArg v.comap σ.toRingHom_comp_symm_toRingHom

theorem isReal_iff_infinitePlaceEquiv (v : InfinitePlace K) : v.IsReal ↔ (infinitePlaceEquiv σ v).IsReal := (isReal_comap_iff σ.symm).symm

theorem isComplex_iff_infinitePlaceEquiv (v : InfinitePlace K) : v.IsComplex ↔ (infinitePlaceEquiv σ v).IsComplex := by
  rw [← not_isReal_iff_isComplex, ← not_isReal_iff_isComplex, isReal_iff_infinitePlaceEquiv σ]

theorem infinitePlaceEquiv_embedding (v : InfinitePlace K) : (infinitePlaceEquiv σ v).embedding = v.embedding.comp σ.symm.toRingHom ∨
    (infinitePlaceEquiv σ v).embedding = ComplexEmbedding.conjugate (v.embedding.comp σ.symm.toRingHom) := by
  have h := embedding_mk_eq (v.embedding.comp σ.symm.toRingHom)
  rwa [← comap_mk, mk_embedding] at h

def complexEmbeddingEquiv : (K →+* ℂ) ≃ (F →+* ℂ) where
  toFun τ := τ.comp σ.symm.toRingHom
  invFun τ := τ.comp σ.toRingHom
  left_inv τ := by ext x; simp
  right_inv τ := by ext x; simp
end

theorem completes_comp {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] (e : HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 F))
    (L : HeightOneSpectrum (𝓞 F) → ℂ → ℂ) (μ : Multiset ℂ) (T : Multiset ℝ) (C : ℝ) (η : ℂ) (Λ : ℂ → ℂ) :
    Completes (fun v => L (e v)) μ T C η Λ ↔ Completes L μ T C η Λ :=
  and_congr_right' <| and_congr_right' <| and_congr_right' <| and_congr_right' <| and_congr_right' <|
    forall₂_congr fun s _ => e.hasProd_iff (f := fun v => (L v s)⁻¹)

variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] (σ : k ≃+* F) (D : Factors F) (w : ℤ)

def realPlaceEquiv : RP k ≃ RP F := (infinitePlaceEquiv σ).subtypeEquiv (isReal_iff_infinitePlaceEquiv σ)
def complexPlaceEquiv : CP k ≃ CP F := (infinitePlaceEquiv σ).subtypeEquiv (isComplex_iff_infinitePlaceEquiv σ)

theorem along_bijective : Function.Bijective (fun D : Factors F => D.along σ) := by
  have a (D : Factors F) : D.along σ = ⟨D.linv ∘ (plE σ).symm, D.eps ∘ (plE σ).symm, D.hodge ∘ complexEmbeddingEquiv σ, D.plus ∘ realPlaceEquiv σ, D.minus ∘ realPlaceEquiv σ⟩ := rfl
  constructor
  · rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
    simp only [a, LocalFactors.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    rw [(Equiv.surjective _).injective_comp_right h1, (Equiv.surjective _).injective_comp_right h2, (Equiv.surjective _).injective_comp_right h3,
      (Equiv.surjective _).injective_comp_right h4, (Equiv.surjective _).injective_comp_right h5]
  · rintro ⟨l, e, h, p, m⟩
    refine ⟨⟨l ∘ plE σ, e ∘ plE σ, h ∘ (complexEmbeddingEquiv σ).symm, p ∘ (realPlaceEquiv σ).symm, m ∘ (realPlaceEquiv σ).symm⟩, ?_⟩
    simp only [a, Function.comp_assoc, Equiv.self_comp_symm, Equiv.symm_comp_self, Function.comp_id]

theorem along_lower (v : RP k) : (D.along σ).lower w v = D.lower w (realPlaceEquiv σ v) :=
  congrArg (fun τ => (D.hodge τ).filter (2 * · < w)) (comap_embedding_of_isReal σ.symm.toRingHom (v.2.comap _)).symm

theorem along_complex (h : D.Symmetric w) (g : ℤ → ℂ) (hg : ∀ a, g (w - a) = g a) (v : CP k) :
    (((D.along σ).hodge v.1.embedding).map g).prod = ((D.hodge (complexPlaceEquiv σ v).1.embedding).map g).prod := by
  show ((D.hodge (v.1.embedding.comp σ.symm.toRingHom)).map g).prod = ((D.hodge (infinitePlaceEquiv σ v.1).embedding).map g).prod
  rcases infinitePlaceEquiv_embedding σ v.1 with e | e
  · rw [e]
  · rw [e, h, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => (hg a).symm)

theorem along_gamma (h : D.Symmetric w) : (D.along σ).gamma w = D.gamma w := by
  funext s
  refine congrArg₂ (· * ·) (Fintype.prod_equiv (realPlaceEquiv σ) _ _ fun v => ?_) (Fintype.prod_equiv (complexPlaceEquiv σ) _ _ fun v => ?_)
  · rw [along_lower]; rfl
  · exact along_complex σ D w h _ (fun a => by rw [sub_sub_cancel, min_comm]) v

theorem along_epsInf (h : D.Symmetric w) : (D.along σ).epsInf w = D.epsInf w := by
  refine congrArg₂ (· * ·) (Fintype.prod_equiv (realPlaceEquiv σ) _ _ fun v => ?_) (Fintype.prod_equiv (complexPlaceEquiv σ) _ _ fun v => ?_)
  · rw [along_lower]; rfl
  · exact along_complex σ D w h _ (fun a => by rw [show w - 2 * (w - a) = -(w - 2 * a) by ring, abs_neg]) v

theorem along_completes (μ : Multiset ℂ) (T : Multiset ℝ) (C : ℝ) (η : ℂ) (Λ : ℂ → ℂ) :
    Completes (fun v z => (D.along σ).linv v (z + w / 2)) μ T C η Λ ↔ Completes (fun v z => D.linv v (z + w / 2)) μ T C η Λ :=
  completes_comp (plE σ).symm (fun v z => D.linv v (z + w / 2)) μ T C η Λ

theorem along_hasProd (s a : ℂ) : HasProd (fun v => ((D.along σ).linv v s)⁻¹) a ↔ HasProd (fun v => (D.linv v s)⁻¹) a :=
  (plE σ).symm.hasProd_iff (f := fun v => (D.linv v s)⁻¹)

theorem along_unramified : (∀ᶠ v in cofinite, (D.along σ).eps v = 1) ↔ ∀ᶠ v in cofinite, D.eps v = 1 :=
  ⟨fun h => ((plE σ).injective.tendsto_cofinite.eventually h).mono fun v e => (congrArg D.eps ((plE σ).symm_apply_apply v)).symm.trans e,
    fun h => (plE σ).symm.injective.tendsto_cofinite.eventually h⟩

theorem along_eps (s : ℂ) : ∏ᶠ v, (D.along σ).eps v s = ∏ᶠ v, D.eps v s := finprod_comp_equiv (f := fun v => D.eps v s) (plE σ).symm

theorem along_isCompleted (h : D.Symmetric w) (T : Multiset ℝ) (C : ℝ) (η : ℂ) (Λ : ℂ → ℂ) :
    MainClauses.ArithmeticGeometry.IsCompleted (D.along σ) w T C η Λ ↔ IsCompleted D w T C η Λ := by
  constructor
  · rintro ⟨⟨μ, a, b⟩, c, d, e⟩
    exact ⟨⟨μ, along_gamma σ D w h ▸ a, (along_completes σ D w _ _ _ _ _).1 b⟩, c, (along_unramified σ D).1 d,
      fun s => by rw [e, along_epsInf σ D w h, along_eps]⟩
  · rintro ⟨⟨μ, a, b⟩, c, d, e⟩
    exact ⟨⟨μ, (along_gamma σ D w h).symm ▸ a, (along_completes σ D w _ _ _ _ _).2 b⟩, c, (along_unramified σ D).2 d,
      fun s => by rw [e, along_epsInf σ D w h, along_eps]⟩

omit [NumberField k] in
include σ in
theorem finrank_eq : Module.finrank ℚ k = Module.finrank ℚ F := σ.toRatAlgEquiv.toLinearEquiv.finrank_eq

theorem along_analytic (m n : ℕ) (M : Growth.OfFactors Growth.IsModerate (D.along σ) w m n) (S : Growth.OfFactors Growth.IsSelberg (D.along σ) w m n) :
    IsAnalytic (fun v z => D.linv v (z + w / 2)) m n := by
  have p (s : ℂ) : ((Multiset.replicate m (0 : ℝ)).map fun τ : ℝ => s - 1 - τ * I).prod = (s - 1) ^ m := by simp
  refine ⟨fun μ C η Λ h => finrank_eq σ ▸ M.complete μ C η Λ ((along_completes σ D w _ _ _ _ _).2 h), ?_, ?_⟩
  · obtain ⟨f, a, b, c, d, e⟩ := M.finite
    obtain ⟨g, a', e', l⟩ := S.lindelof
    simp only [p] at e e' l
    obtain rfl : f = g := eq_of_half a a' fun s hs =>
      (div_left_inj' (pow_ne_zero m (sub_ne_zero.2 fun z => by simp [z] at hs))).1 ((e s hs).unique (e' s hs))
    exact ⟨f, a, b, c, d, fun s hs => (along_hasProd σ D _ _).1 (e s hs), l⟩
  · obtain ⟨Z, a, b, c, d, -, e⟩ := S.member m rfl
    exact ⟨Z, fun s hs => (along_hasProd σ D _ _).1 (a s hs).2, b, finrank_eq σ ▸ c, d, fun μ C η Λ h => e μ C η Λ ((along_completes σ D w _ _ _ _ _).2 h)⟩

end LocalFactorTransport
end MainClauses.ArithmeticGeometry.Field
