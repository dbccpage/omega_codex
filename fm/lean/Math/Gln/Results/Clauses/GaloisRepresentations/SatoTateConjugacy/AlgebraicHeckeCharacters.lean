import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.InfinityTypeExtension
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.InfinitesimalCharacter
import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.Main

set_option autoImplicit false

noncomputable section

open NumberField

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param
open CharactersWithLocalConditions (Fld)

namespace SatoTateConjugacyConstructions

theorem phase (p q : ℤ) (z : ℂˣ) : ((z ^ p * AutomorphicRepresentationsGL.uC z ^ q : ℂˣ) : ℂ) / ‖((z ^ p * AutomorphicRepresentationsGL.uC z ^ q : ℂˣ) : ℂ)‖ = AutomorphicRepresentationsGL.chC (p - q) 0 z := by
  have ne : (‖(z : ℂ)‖ : ℂ) ^ (p + q) ≠ 0 := zpow_ne_zero _ (by simp)
  rw [zpow_mul_zpow_eq_chC, AutomorphicRepresentationsGL.chC, AutomorphicRepresentationsGL.chC, show 2 * ((p + q : ℂ) / 2) = (p + q : ℤ) by push_cast; ring, Complex.cpow_intCast]
  simp [norm_zpow, ne]

theorem move (e e' : Qb →+* ℂ) : ∃ y : GQ, ∀ a, e' a = e (y a) := by
  let _ := e.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := .of_algebraMap_eq fun x => by simp
  exact ⟨e'.toRatAlgHom.restrictNormal' Qb, fun a => (e'.toRatAlgHom.restrictNormal_commutes Qb a).symm⟩

theorem scalar {r : ℕ} {G : Type} {ρ : G → Mat 1} {d : G → Fin r → ℂ} (h : Iso ρ fun g => Matrix.diagonal (d g)) (g i) : (ρ g).det = d g i := by
  obtain ⟨X, Y, -, e, f⟩ := h
  have a := congrFun (congrFun e i) i
  have b := congrFun (congrFun (f g) 0) i
  simp only [Matrix.mul_diagonal] at b
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at a b
  rw [Matrix.det_fin_one]
  linear_combination Y i 0 * b - (ρ g 0 0 - d g i) * a

theorem overField (D : Datum) (k : Fld) [NumberField k] (I : Param.OverField D k) (h : GQ → ℤ) (w : ℤ) (inv : ∀ x, ∀ v ∈ CharactersWithLocalConditions.Gal k, h (x * v) = h x) (even : ∀ x, Even (h x - w))
    (odd : IsOdd D h) : ∃ ξ : (CharactersWithLocalConditions.Gal k).comap D.gal →ₜ* Circle, HasType ξ h := by
  choose s hs using I.localMaps.2.2.1
  choose b hb using even
  have key (τ : k →+* ℂ) (g : GQ) (e : ∀ a : k, τ a = D.e (g a)) : h (D.gal (s τ)) = h g := by
    rw [← inv g (g⁻¹ * D.gal (s τ)) ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a m => ?_), mul_inv_cancel_left]
    exact g.symm_apply_eq.2 (D.e.injective ((DFunLike.congr_fun (hs τ) ⟨a, m⟩).trans (e ⟨a, m⟩)))
  have pure (γ : ℂ ≃+* ℂ) (τ : k →+* ℂ) : h (D.gal (s (γ.toRingHom.comp (ComplexEmbedding.conjugate τ)))) = -h (D.gal (s (γ.toRingHom.comp τ))) := by
    obtain ⟨y, hy⟩ := move D.e (γ.toRingHom.comp D.e)
    have t (a : k) : τ a = D.e (D.gal (s τ) a) := (DFunLike.congr_fun (hs τ) a).symm
    rw [key _ (y * D.gal D.j * D.gal (s τ)) fun a => ?_, key _ (y * D.gal (s τ)) fun a => ?_, ← odd y⁻¹]
    · congr 1; group
    · exact (congrArg γ (t a)).trans (hy _)
    · refine .trans (congrArg γ ?_) (hy (D.gal D.j (D.gal (s τ) a)))
      rw [D.j_gal, ← t]; rfl
  obtain ⟨χ, e⟩ := exists_hecke ReciprocityAllWeights.GaloisConjugates.extension (a := fun τ : k →+* ℂ => b (D.gal (s τ)) + w) (w := w) fun γ τ => by
    have := pure γ τ
    have := hb (D.gal (s (γ.toRingHom.comp τ)))
    have := hb (D.gal (s (γ.toRingHom.comp (ComplexEmbedding.conjugate τ))))
    omega
  obtain ⟨η, f⟩ := unitary χ
  have par (τ : k →+* ℂ) : η.cusp.parameterAtEmbedding τ = {(h (D.gal (s τ)), 0)} := AutomorphicRepresentationsGL.Hecke.embeddingParam_cusp_eq LocalCoefficients.locInf η τ _ _ fun z => by
    rw [f, e _ (AutomorphicRepresentationsGL.iE_snd_eq_one τ z), power_embedding_apply, phase]
    have : h (D.gal (s (AutomorphicRepresentationsGL.conjugation₂ τ))) = -h (D.gal (s τ)) := pure (.refl ℂ) τ
    have := hb (D.gal (s τ))
    have := hb (D.gal (s (AutomorphicRepresentationsGL.conjugation₂ τ)))
    congr 1; omega
  obtain ⟨E, hE⟩ := I.characters
  have u : BaseChangeAndInduction.UH η := fun a => by rw [f]; simp
  refine ⟨det.comp (E ⟨η, u⟩), fun x t z hz => ?_⟩
  obtain ⟨r, a, p, iso⟩ := (hE ⟨η, u⟩).1.complex x
  have q : ({(h (D.gal x), 0)} : Multiset (ℤ × ℂ)) = Finset.univ.val.map a := by
    rw [← p, ← key (D.emb (inc k) x) (D.gal x) fun _ => rfl, ← par]
    exact (Multiset.singleton_bind (AutomorphicTensorProduct.cf η.cusp one_pos) fun π => π.f.parameterAtEmbedding _).symm
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 (q ▸ Multiset.mem_singleton_self _)
  have := scalar iso t i
  rw [← hz, mat, dite_eq_left z.2, hi, AutomorphicRepresentationsGL.chC, mul_zero, Complex.cpow_zero, mul_one] at this
  exact this

end SatoTateConjugacyConstructions

theorem s_make : St_make := fun D all N h w o inv even odd => by
  have e : CharactersWithLocalConditions.Gal (IntermediateField.fixedField N) = N := InfiniteGalois.fixingSubgroup_fixedField ⟨N, N.isClosed_of_isOpen o⟩
  generalize IntermediateField.fixedField N = k at e
  subst e
  have := (InfiniteGalois.isOpen_iff_finite k).1 o
  have : NumberField k := {}
  exact SatoTateConjugacyConstructions.overField D k (all k).par h w inv even odd

end MainClauses.ArithmeticGeometry.Name
