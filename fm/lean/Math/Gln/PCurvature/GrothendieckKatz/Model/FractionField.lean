import Gln.PCurvature.GrothendieckKatz.Basic.Defs

noncomputable section

open scoped Matrix

namespace GrothendieckKatz

namespace FractionField

variable {k S M ι : Type} [Field k] [CommRing S] [Algebra k S] [CommRing M] [Algebra k M]
  [Algebra S M] {D E : Derivation k S S} {D' E' : Derivation k M M}

theorem extends_add (hD : Extends D D') (hE : Extends E E') : Extends (D + E) (D' + E') :=
  fun z => by simp only [Derivation.add_apply, map_add, hD z, hE z]

theorem extends_smul (hD : Extends D D') (a : S) : Extends (a • D) (algebraMap S M a • D') :=
  fun z => by simp only [Derivation.smul_apply, smul_eq_mul, map_mul, hD z]

theorem extends_lie (hD : Extends D D') (hE : Extends E E') : Extends ⁅D, E⁆ ⁅D', E'⁆ :=
  fun z => by simp only [Derivation.commutator_apply, map_sub, hD _, hE _]

theorem eq_of_extends [FaithfulSMul S M] (hD : Extends D D') (hE : Extends E D') : D = E :=
  Derivation.ext fun z => FaithfulSMul.algebraMap_injective S M ((hD z).symm.trans (hE z))

theorem map_smul_matrix (a : S) (N : Matrix ι ι S) :
    (a • N).map (algebraMap S M) = algebraMap S M a • N.map (algebraMap S M) :=
  Matrix.ext fun i j => map_mul (algebraMap S M) a (N i j)

theorem lie_smul_smul (a b : S) (D E : Derivation k S S) :
    ⁅a • D, b • E⁆ = (a * b) • ⁅D, E⁆ + (a * D b) • E - (b * E a) • D := by
  ext z
  simp only [Derivation.commutator_apply, Derivation.add_apply, Derivation.sub_apply,
    Derivation.smul_apply, smul_eq_mul, Derivation.leibniz]
  ring

variable [Fintype ι]

def curvature (A : Derivation k S S → Matrix ι ι S) (D E : Derivation k S S) : Matrix ι ι S :=
  (A E).map D - (A D).map E + (A D * A E - A E * A D) - A ⁅D, E⁆

theorem curvature_smul_smul (A : Derivation k S S →ₗ[S] Matrix ι ι S) (a b : S)
    (D E : Derivation k S S) : curvature A (a • D) (b • E) = (a * b) • curvature A D E := by
  ext i j
  simp only [curvature, lie_smul_smul, A.map_add, A.map_sub, A.map_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    Derivation.smul_apply, smul_eq_mul, Derivation.leibniz]
  ring

theorem curvature_of_extends {A : Derivation k S S → Matrix ι ι S}
    {A' : Derivation k M M → Matrix ι ι M}
    (h : ∀ D D', Extends D D' → A' D' = (A D).map (algebraMap S M)) (hD : Extends D D')
    (hE : Extends E E') : curvature A' D' E' = (curvature A D E).map (algebraMap S M) := by
  ext i j
  simp [curvature, h _ _ hD, h _ _ hE, h _ _ (extends_lie hD hE), Matrix.mul_apply, hD _, hE _]

end FractionField

open FractionField

variable {k S L : Type} [Field k] [CommRing S] [IsDomain S] [Algebra k S] [Algebra.Smooth k S]
  [Field L] [Algebra k L] [Algebra S L] [IsScalarTower k S L] [IsFractionRing S L]
  {ι : Type} [Fintype ι]

variable (S) in
theorem exists_extends_smul (D' : Derivation k L L) :
    ∃ (f : S) (D : Derivation k S S), f ≠ 0 ∧ Extends D (algebraMap S L f • D') := by
  obtain ⟨ℓ, f, h⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule
    (nonZeroDivisors S) (Algebra.linearMap S L) (D'.compAlgebraMap S).liftKaehlerDifferential
  refine ⟨f, ℓ.compDer (KaehlerDifferential.D k S), nonZeroDivisors.coe_ne_zero f, fun z => ?_⟩
  refine Eq.trans ?_ (LinearMap.congr_fun h (KaehlerDifferential.D k S z)).symm
  rw [LinearMap.smul_apply, Derivation.liftKaehlerDifferential_comp_D]
  exact (Algebra.smul_def (f : S) (D' (algebraMap S L z))).symm

theorem FractionField.exists_matrix {A : Derivation k S S → Matrix ι ι S} (hA : IsConnection A)
    (D' : Derivation k L L) : ∃ N : Matrix ι ι L, ∀ (f : S) (D : Derivation k S S),
      Extends D (algebraMap S L f • D') → algebraMap S L f • N = (A D).map (algebraMap S L) := by
  obtain ⟨g, E, hg, hE⟩ := exists_extends_smul S D'
  refine ⟨(algebraMap S L g)⁻¹ • (A E).map (algebraMap S L), fun f D hD => ?_⟩
  have h : f • E = g • D := eq_of_extends (extends_smul hE f)
    (by rw [smul_comm]; exact extends_smul hD g)
  rw [smul_comm, inv_smul_eq_iff₀ (by simpa using hg), ← map_smul_matrix, ← map_smul_matrix,
    ← hA.smul, ← hA.smul, h]

variable (L) in
theorem FractionField.exists_linearMap {A : Derivation k S S → Matrix ι ι S} (hA : IsConnection A) :
    ∃ A' : Derivation k L L →ₗ[L] Matrix ι ι L,
      ∀ D D', Extends D D' → A' D' = (A D).map (algebraMap S L) := by
  choose A' hA' using exists_matrix (L := L) hA
  have hadd (D' E' : Derivation k L L) : A' (D' + E') = A' D' + A' E' := by
    obtain ⟨f, D, hf, hD⟩ := exists_extends_smul S D'
    obtain ⟨g, E, hg, hE⟩ := exists_extends_smul S E'
    have hD := extends_smul hD g
    have hE := extends_smul hE f
    rw [smul_smul, ← map_mul] at hD hE
    rw [mul_comm] at hD
    have h := extends_add hD hE
    rw [← smul_add] at h
    rw [← smul_right_inj (by simp [hf, hg] : algebraMap S L (f * g) ≠ 0), smul_add, hA' _ _ _ h,
      hA' _ _ _ hD, hA' _ _ _ hE, hA.add, Matrix.map_add _ (map_add _)]
  have hsmul (a : L) (D' : Derivation k L L) : A' (a • D') = a • A' D' := by
    obtain ⟨f, D, hf, hD⟩ := exists_extends_smul S D'
    obtain ⟨⟨b, c⟩, hc⟩ := IsLocalization.surj (nonZeroDivisors S) a
    have ha : algebraMap S L (c * f) * a = algebraMap S L (b * f) := by
      rw [map_mul, map_mul]
      linear_combination algebraMap S L f * hc
    have h := extends_smul hD b
    rw [smul_smul, ← map_mul] at h
    rw [← smul_right_inj (by simp [hf] : algebraMap S L (c * f) ≠ 0), smul_smul, ha, hA' _ _ _ h]
    exact hA' _ _ _ (by rwa [smul_smul, ha])
  exact ⟨⟨⟨A', hadd⟩, hsmul⟩, fun D D' h => by simpa using hA' D' 1 D (by simpa using h)⟩

variable (L) in
theorem IsConnection.exists_genericFibre {A : Derivation k S S → Matrix ι ι S}
    (hA : IsConnection A) : ∃ A' : Derivation k L L → Matrix ι ι L, IsConnection A' ∧
      ∀ D D', Extends D D' → A' D' = (A D).map (algebraMap S L) := by
  obtain ⟨A', hA'⟩ := exists_linearMap L hA
  refine ⟨A', ⟨A'.map_add, A'.map_smul, fun D' E' => ?_⟩, hA'⟩
  obtain ⟨f, D, hf, hD⟩ := exists_extends_smul S D'
  obtain ⟨g, E, hg, hE⟩ := exists_extends_smul S E'
  have hflat : curvature A D E = 0 := sub_eq_zero.2 (hA.lie D E).symm
  have h := curvature_of_extends hA' hD hE
  rw [curvature_smul_smul, hflat, Matrix.map_zero _ (map_zero _),
    smul_eq_zero_iff_right (by simp [hf, hg])] at h
  exact (sub_eq_zero.1 h).symm

end GrothendieckKatz
