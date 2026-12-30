import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TensorAndSymmetricSquare.DualSemisimplePolarisation
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.CharacterWeights
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
open DworkFamily.St NumberField
noncomputable section
namespace NonPolarizableAndCovers
namespace DeRhamCharacterPurity
open RegularReciprocity RegularReciprocity.St
variable {p : ℕ} [Fact p.Prime]

theorem card_mul {X : Type} [Fintype X] (f : X → ℤ) (s : X → X) (hs : Function.Involutive s) (w : ℤ)
    (h : ∀ x, f x + f (s x) = w) : (Fintype.card X : ℤ) * w = 2 * ∑ x, f x := by
  have e : ∑ x, f (s x) = ∑ x, f x := Equiv.sum_comp (hs.toPerm s) f
  calc (Fintype.card X : ℤ) * w = ∑ x, (f x + f (s x)) := by simp [h, Finset.sum_const, Finset.card_univ]
    _ = 2 * ∑ x, f x := by rw [Finset.sum_add_distrib, e]; ring

def ExtendableEmbedding (K : Fld) (p : ℕ) [Fact p.Prime] : Type :=
  {τ : K →+* Ql p // ∃ j : Qb →+* Ql p, j.comp (algebraMap K Qb) = τ}

def embeddingWeight {K : Fld} (a : (Qb →+* Ql p) → ℤ) (x : ExtendableEmbedding K p) : ℤ := a (Classical.choose x.2)

def conjugationViaIso (ι : Ql p ≃+* ℂ) : Ql p →+* Ql p := ι.symm.toRingHom.comp ((starRingEnd ℂ).comp ι.toRingHom)

theorem conjugationViaIso_conjugationViaIso (ι : Ql p ≃+* ℂ) (z : Ql p) : conjugationViaIso ι (conjugationViaIso ι z) = z := by
  simp [conjugationViaIso]

def sInv {K : Fld} (ι : Ql p ≃+* ℂ) (x : ExtendableEmbedding K p) : ExtendableEmbedding K p :=
  ⟨(conjugationViaIso ι).comp x.1, by
    obtain ⟨j, hj⟩ := x.2
    exact ⟨(conjugationViaIso ι).comp j, by rw [← hj]; rfl⟩⟩

theorem sInv_inv {K : Fld} (ι : Ql p ≃+* ℂ) : Function.Involutive (sInv (K := K) ι) := fun x =>
  Subtype.ext (RingHom.ext fun z => conjugationViaIso_conjugationViaIso ι (x.1 z))

theorem conj_eq {K : Fld} [NumberField K] (ι : Ql p ≃+* ℂ) (τ : K →+* Ql p) :
    ι.toRingHom.comp ((conjugationViaIso ι).comp τ) = ComplexEmbedding.conjugate (ι.toRingHom.comp τ) := by
  ext z
  simp [conjugationViaIso, ComplexEmbedding.conjugate_coe_eq]

theorem card_w {K : Fld} [NumberField K] [Fintype (ExtendableEmbedding K p)] {a : (Qb →+* Ql p) → ℤ} (ι : Ql p ≃+* ℂ)
    {b : (K →+* ℂ) → ℤ} {w : ℤ} (h : ∀ τ, b τ + b (ComplexEmbedding.conjugate τ) = w)
    (e : ∀ j, a j = b (ι.toRingHom.comp (j.comp (algebraMap K Qb)))) :
    (Fintype.card (ExtendableEmbedding K p) : ℤ) * w = 2 * ∑ x : ExtendableEmbedding K p, embeddingWeight a x := by
  have hf : ∀ x : ExtendableEmbedding K p, embeddingWeight a x = b (ι.toRingHom.comp x.1) := fun x => by
    rw [embeddingWeight, e, Classical.choose_spec x.2]
  refine card_mul _ (sInv ι) (sInv_inv ι) w fun x => ?_
  rw [hf, hf, ← h (ι.toRingHom.comp x.1)]
  congr 2
  exact conj_eq ι x.1

end DeRhamCharacterPurity

theorem deRhamCharacterPure_holds : DeRhamCharacterPure := by
  intro p _ K a θ f g
  have : NumberField K := ⟨⟩
  have : Finite (DeRhamCharacterPurity.ExtendableEmbedding K p) := Subtype.finite
  let _ := Fintype.ofFinite (DeRhamCharacterPurity.ExtendableEmbedding K p)
  obtain ⟨ι₀⟩ := CellEstimates.HeckeCongruences.exists_iota p
  obtain ⟨b₀, w₀, h₀, e₀⟩ := HeckeCharacterWeights.exists_pure_weights_deRham_char f g ι₀
  refine ⟨w₀, fun c ⟨φ, hφ⟩ j => ?_⟩
  obtain ⟨ι, hι⟩ := AbelianSurfaceModularity.GaloisCharacterHeckeWeights.exIota j φ
  obtain ⟨b, w, h, e⟩ := HeckeCharacterWeights.exists_pure_weights_deRham_char f g ι
  have k1 : a (j.comp (c : Qb →+* Qb)) + a j = w := by
    rw [e, e, add_comm, ← h (ι.toRingHom.comp (j.comp (algebraMap K Qb)))]
    congr 2
    ext z
    simp [ComplexEmbedding.conjugate_coe_eq, hι, hφ]
  have n0 : (Fintype.card (DeRhamCharacterPurity.ExtendableEmbedding K p) : ℤ) ≠ 0 := by
    have : Nonempty (DeRhamCharacterPurity.ExtendableEmbedding K p) := ⟨⟨_, j, rfl⟩⟩
    exact_mod_cast Fintype.card_ne_zero
  have k2 : w = w₀ := mul_left_cancel₀ n0 ((DeRhamCharacterPurity.card_w ι h e).trans (DeRhamCharacterPurity.card_w ι₀ h₀ e₀).symm)
  omega

end NonPolarizableAndCovers
end
