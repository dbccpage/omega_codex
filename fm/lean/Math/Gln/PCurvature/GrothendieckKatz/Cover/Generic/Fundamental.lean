import Gln.PCurvature.GrothendieckKatz.Model.FractionField

noncomputable section

open scoped Matrix

namespace GrothendieckKatz.Generic

variable {k S L M ι : Type} [Field k] [CommRing S] [Algebra k S] [Field L] [Algebra k L]
  [Algebra S L] [Field M] [Algebra k M] [Algebra L M]

def IsGenericFibre (A : Derivation k S S → Matrix ι ι S) (A' : Derivation k L L → Matrix ι ι L) :
    Prop :=
  ∀ δ : Derivation k L L, ∃ (f : S) (D : Derivation k S S),
    algebraMap S L f ≠ 0 ∧ Extends D (algebraMap S L f • δ) ∧
      ∀ i j, algebraMap S L (A D i j) = algebraMap S L f * A' δ i j

variable (L) in
theorem exists_isGenericFibre [CharZero k] [IsDomain S] [Algebra.Smooth k S] [IsScalarTower k S L]
    [IsFractionRing S L] (A : Derivation k S S → Matrix ι ι S) :
    ∃ A' : Derivation k L L → Matrix ι ι L, IsGenericFibre A A' := by
  choose f D hf hD using fun δ : Derivation k L L => exists_extends_smul S δ
  refine ⟨fun δ => (algebraMap S L (f δ))⁻¹ • (A (D δ)).map (algebraMap S L), fun δ => ?_⟩
  have hne := (map_ne_zero_iff _ (IsFractionRing.injective S L)).2 (hf δ)
  exact ⟨f δ, D δ, hne, hD δ, fun i j => (mul_inv_cancel_left₀ hne _).symm⟩

theorem exists_extends_coe_eq [IsFractionRing S L] [IsScalarTower k L M] {D : Derivation k S S}
    {δ : Derivation k L L} (hδ : Extends D δ) (D' : Derivation ℤ M M)
    (h : ∀ f, D' (algebraMap L M (algebraMap S L f)) = algebraMap L M (algebraMap S L (D f))) :
    ∃ δ' : Derivation k M M, Extends δ δ' ∧ ⇑δ' = ⇑D' := by
  have hext (z : L) : D' (algebraMap L M z) = algebraMap L M (δ z) := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    simp only [map_div₀, Derivation.leibniz_div, h, hδ a, hδ b, smul_eq_mul, map_mul, map_pow,
      map_inv₀, map_sub]
  have hconst (c : k) : D' (algebraMap k M c) = 0 := by
    rw [IsScalarTower.algebraMap_apply k L M, hext, Derivation.map_algebraMap, map_zero]
  have hsmul (c : k) (z : M) : D' (c • z) = c • D' z := by
    rw [Algebra.smul_def c z, Derivation.leibniz, hconst, smul_zero, add_zero, algebraMap_smul]
  exact ⟨Derivation.mk' ⟨⟨D', map_add D'⟩, hsmul⟩ D'.leibniz, hext, rfl⟩

variable [Fintype ι] [DecidableEq ι] {A : Derivation k L L → Matrix ι ι L} {Z : Matrix ι ι M}

theorem IsGenericFibre.isFundamental [Algebra S M] [IsScalarTower S L M]
    {A₀ : Derivation k S S → Matrix ι ι S} (hA : IsGenericFibre A₀ A) (hZ : IsFundamental A₀ Z) :
    IsFundamental A Z := by
  refine ⟨hZ.1, fun δ δ' hδ' => ?_⟩
  obtain ⟨f, D, hf, hD, hAD⟩ := hA δ
  have hext : Extends D (algebraMap S M f • δ') := fun z => by
    simp only [IsScalarTower.algebraMap_apply S L M, ← hD z, Derivation.smul_apply, smul_eq_mul,
      hδ' _, map_mul]
  ext i j
  have h := Matrix.ext_iff.2 (hZ.2 D _ hext) i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Derivation.smul_apply, smul_eq_mul,
    IsScalarTower.algebraMap_apply S L M, hAD, map_mul] at h ⊢
  apply mul_left_cancel₀ ((map_ne_zero (algebraMap L M)).2 hf)
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _

theorem derivation_mulVec (hZ : IsFundamental A Z) {δ : Derivation k L L} {δ' : Derivation k M M}
    (h : Extends δ δ') (v : ι → L) (i : ι) :
    δ' ((Z *ᵥ (algebraMap L M ∘ v)) i) = (Z *ᵥ (algebraMap L M ∘ (δ ∘ v + A δ *ᵥ v))) i := by
  have hmap : algebraMap L M ∘ (δ ∘ v + A δ *ᵥ v) =
      δ' ∘ algebraMap L M ∘ v + (A δ).map (algebraMap L M) *ᵥ (algebraMap L M ∘ v) := by
    ext j
    simp only [Function.comp_apply, Pi.add_apply, map_add, h _, RingHom.map_mulVec]
  rw [hmap, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← hZ.2 δ δ' h]
  simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, mul_comm]

theorem isFundamental_of_map [CharZero k] (Ω : Type) [Field Ω] [Algebra k Ω] [Algebra L Ω]
    [Algebra M Ω] [IsScalarTower k M Ω] [IsScalarTower L M Ω] [Algebra.IsAlgebraic M Ω]
    (hZ : IsFundamental A (Z.map (algebraMap M Ω))) : IsFundamental A Z := by
  refine ⟨IsUnit.of_map (algebraMap M Ω) _ ?_, fun δ δ' hδ' => ?_⟩
  · rw [RingHom.map_det]
    exact hZ.1
  obtain ⟨Δ, hΔ⟩ := exists_extension_field Ω δ'
  have hext : Extends δ Δ := fun z => by
    simp only [IsScalarTower.algebraMap_apply L M Ω, hΔ, hδ' z]
  ext i j
  apply (algebraMap M Ω).injective
  simpa only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, hΔ,
    IsScalarTower.algebraMap_apply L M Ω] using Matrix.ext_iff.2 (hZ.2 δ Δ hext) i j

variable (L) in
def EntriesGenerate (Z : Matrix ι ι M) : Prop :=
  ∀ F : IntermediateField L M, (∀ i j, Z i j ∈ F) → F = ⊤

theorem EntriesGenerate.mul_map (hZ : EntriesGenerate L Z) {P : Matrix ι ι L}
    (hP : IsUnit P.det) : EntriesGenerate L (Z * P.map (algebraMap L M)) := by
  refine fun F hF => hZ F fun i j => ?_
  have h : Z * P.map (algebraMap L M) * P⁻¹.map (algebraMap L M) = Z := by
    rw [Matrix.mul_assoc, ← Matrix.map_mul, Matrix.mul_nonsing_inv P hP]
    simp
  rw [← h, Matrix.mul_apply]
  exact sum_mem fun l _ => mul_mem (hF i l) (F.algebraMap_mem _)

theorem exists_entriesGenerate [CharZero k] [IsScalarTower k L M] [Algebra.IsAlgebraic L M]
    (hZ : IsFundamental A Z) :
    ∃ (N : Type) (_ : Field N) (_ : Algebra k N) (_ : Algebra L N) (_ : IsScalarTower k L N)
      (Y : Matrix ι ι N), FiniteDimensional L N ∧ IsFundamental A Y ∧ EntriesGenerate L Y := by
  let N := IntermediateField.adjoin L (Set.range fun ij : ι × ι => Z ij.1 ij.2)
  let Y : Matrix ι ι N :=
    Matrix.of fun i j => ⟨Z i j, IntermediateField.subset_adjoin _ _ ⟨(i, j), rfl⟩⟩
  have : IsScalarTower k N M := .of_algebraMap_eq fun _ => rfl
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, Y,
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z,
    isFundamental_of_map (Z := Y) M hZ, fun F hF => ?_⟩
  have hle : N ≤ IntermediateField.lift F := IntermediateField.adjoin_le_iff.2 <|
    Set.range_subset_iff.2 fun ij => (IntermediateField.mem_lift (Y ij.1 ij.2)).2 (hF ij.1 ij.2)
  exact eq_top_iff.2 fun z _ => (IntermediateField.mem_lift z).1 (hle z.2)

end GrothendieckKatz.Generic
